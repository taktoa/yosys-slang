//
// Yosys slang frontend
//
// Copyright Martin Povišer <povik@cutebit.org>
// Distributed under the terms of the ISC license, see LICENSE
//
// Lowering of Verilog user-defined primitives (UDPs, IEEE 1364-2005 clause 8)
// into ordinary Yosys netlists.
//
// A UDP is an event-driven, four-valued state machine: on every change of an
// input it re-evaluates its state table using the new input values, the
// *previous* input values (to recognise transitions), and the current output
// state.  We reproduce exactly that behaviour with a small netlist:
//
//      assign out = G(in, prev_in, state);   // combinational table evaluation
//      prev_in <= in;                         // $ff: previous input vector
//      state   <= out;                        // $ff: previous output / state
//
// The two registers are `$ff` cells (formal/simulation flip-flops with an
// implicit global clock that advances once per simulation event).  Because
// `out` is purely combinational it reflects the result of the current event
// immediately, while the registers lag by one event and therefore hold the
// "previous" values that the next evaluation needs.  Under `yosys sim` (which
// advances the global clock once per input change) this matches Icarus
// Verilog's native UDP simulation bit-for-bit, including all x behaviour.
//
// The table is matched with case-equality (`$eqx`) so that the four values
// 0/1/x are distinguished exactly; z inputs are mapped to x before matching,
// just as the standard requires.
//
// Most of the validation the original Yosys lowering had to perform (input
// field counts, non-deterministic tables, edge coverage, port directions, ...)
// is already done by slang while it elaborates the `PrimitiveSymbol`, so this
// file is concerned only with turning the elaborated table into logic.

#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/numeric/ConstantValue.h"
#include "slang/numeric/SVInt.h"

#include "slang_frontend.h"

namespace slang_frontend {

using State = RTLIL::State;
using Yosys::stringf;
using Yosys::GetSize;

namespace {

// The empty SigSpec is used as a "null"/"matches unconditionally" sentinel
// throughout the table-matching helpers; real one-bit values always have
// size 1.
static bool is_null(const RTLIL::SigSpec &s) { return s.size() == 0; }

struct UdpLowering {
	const ast::PrimitiveSymbol &prim;
	RTLIL::Module *m;
	int autoidx = 0;

	int n_in = 0;
	std::vector<RTLIL::SigSpec> sig;	// z->x mapped input signals (used for matching)
	RTLIL::SigSpec out;			// output port signal

	UdpLowering(const ast::PrimitiveSymbol &prim, RTLIL::Module *m) : prim(prim), m(m) {}

	RTLIL::IdString uid() { return RTLIL::IdString(stringf("$udp$%d", autoidx++)); }

	RTLIL::SigSpec mk_and(RTLIL::SigSpec a, RTLIL::SigSpec b)
	{
		if (is_null(a)) return b;
		if (is_null(b)) return a;
		return m->And(uid(), a, b);
	}
	RTLIL::SigSpec mk_or(RTLIL::SigSpec a, RTLIL::SigSpec b)
	{
		if (is_null(a)) return b;
		if (is_null(b)) return a;
		return m->Or(uid(), a, b);
	}
	// case-equality: (sig === value), always a definite 0/1
	RTLIL::SigSpec mk_eqx(RTLIL::SigSpec sig, State value)
	{
		return m->Eqx(uid(), sig, RTLIL::SigSpec(value));
	}
	// `cond ? then_val : else_val`, dropping the choice when the condition is
	// the null sentinel (the bucket was empty).
	RTLIL::SigSpec sel(RTLIL::SigSpec cond, RTLIL::SigSpec then_val, RTLIL::SigSpec else_val)
	{
		if (is_null(cond)) return else_val;
		return m->Mux(uid(), else_val, then_val, cond);
	}

	// One-bit expression that is true iff `s` matches the level symbol.
	// Returns the null sentinel for the unconstrained symbol '?'.
	RTLIL::SigSpec level_match(char symbol, RTLIL::SigSpec s)
	{
		switch (tolower(symbol)) {
		case '0': return mk_eqx(s, State::S0);
		case '1': return mk_eqx(s, State::S1);
		case 'x': return mk_eqx(s, State::Sx);
		case '?': return RTLIL::SigSpec(); // matches anything
		case 'b': // 0 or 1 (not x)
			return mk_or(mk_eqx(s, State::S0), mk_eqx(s, State::S1));
		}
		log_error("yosys-slang: unexpected level symbol `%c' in UDP `%s' table\n",
				  symbol, log_id(m->name));
	}

	// The (from, to) value pairs an edge field can match.  slang stores edges
	// either as a parenthesised pair "(XY)" or as one of the single-character
	// shorthands r/f/p/n/*.
	std::vector<std::pair<char, char>> edge_pairs(const std::string &field)
	{
		if (!field.empty() && field.front() == '(')
			return {{field[1], field[2]}};
		switch (tolower(field[0])) {
		case '*': return {{'?', '?'}};
		case 'r': return {{'0', '1'}};
		case 'f': return {{'1', '0'}};
		case 'p': return {{'0', '1'}, {'0', 'x'}, {'x', '1'}};
		case 'n': return {{'1', '0'}, {'1', 'x'}, {'x', '0'}};
		}
		log_error("yosys-slang: unexpected edge symbol `%s' in UDP `%s' table\n",
				  field.c_str(), log_id(m->name));
	}

	static bool is_edge_field(const std::string &field)
	{
		if (!field.empty() && field.front() == '(')
			return true;
		if (field.size() == 1) {
			char c = tolower(field[0]);
			return c == 'r' || c == 'f' || c == 'p' || c == 'n' || c == '*';
		}
		return false;
	}

	// One-bit expression that is true iff the transition (piv -> cur) matches
	// the edge field.
	RTLIL::SigSpec edge_match(const std::string &field, RTLIL::SigSpec piv, RTLIL::SigSpec cur)
	{
		RTLIL::SigSpec acc;
		for (auto &p : edge_pairs(field)) {
			RTLIL::SigSpec mtch = mk_and(level_match(p.first, piv), level_match(p.second, cur));
			// an edge is always a change of value
			mtch = mk_and(mtch, m->Nex(uid(), piv, cur));
			acc = mk_or(acc, mtch);
		}
		return acc;
	}

	// Split a TableEntry's normalized input string into one field per input
	// port.  Each field is either a single character or a parenthesised
	// transition "(XY)".
	std::vector<std::string> split_inputs(std::string_view inputs)
	{
		std::vector<std::string> fields;
		for (size_t i = 0; i < inputs.size();) {
			if (inputs[i] == '(') {
				size_t close = inputs.find(')', i);
				log_assert(close != std::string_view::npos);
				fields.push_back(std::string(inputs.substr(i, close - i + 1)));
				i = close + 1;
			} else {
				fields.push_back(std::string(1, inputs[i]));
				i++;
			}
		}
		return fields;
	}

	// `piv` is empty for a combinational table (no edges, no previous inputs);
	// `state` is empty for a combinational table.
	RTLIL::SigSpec row_match(const ast::PrimitiveSymbol::TableEntry &row,
							 const std::vector<RTLIL::SigSpec> &piv, RTLIL::SigSpec state)
	{
		auto fields = split_inputs(row.inputs);
		log_assert(GetSize(fields) == n_in);
		RTLIL::SigSpec acc;
		for (int i = 0; i < n_in; i++) {
			if (is_edge_field(fields[i]))
				acc = mk_and(acc, edge_match(fields[i], piv[i], sig[i]));
			else
				acc = mk_and(acc, level_match(fields[i][0], sig[i]));
		}
		if (row.state)
			acc = mk_and(acc, level_match(row.state, state));
		return acc; // null means "matches unconditionally"
	}

	// OR of the match expressions of all rows from `rows` whose output symbol
	// is `want`.  Returns the null sentinel for an empty bucket.  This matches
	// Icarus Verilog, which groups table rows by output value rather than by
	// table order.
	RTLIL::SigSpec bucket_match(const std::vector<const ast::PrimitiveSymbol::TableEntry*> &rows,
								char want, const std::vector<RTLIL::SigSpec> &piv, RTLIL::SigSpec state)
	{
		RTLIL::SigSpec acc;
		for (auto *row : rows) {
			if (row->output != want)
				continue;
			RTLIL::SigSpec mtch = row_match(*row, piv, state);
			if (is_null(mtch))
				mtch = RTLIL::SigSpec(State::S1); // unconditional match
			acc = mk_or(acc, mtch);
		}
		return acc;
	}

	// Reduce the UDP's initial-value expression to a single 4-state bit.  The
	// standard restricts `initial q = <init>;` to 1'b0, 1'b1, 1'bx, 1 or 0.
	State init_state()
	{
		if (!prim.initVal || !prim.initVal->isInteger())
			return State::Sx;
		const slang::SVInt &sv = prim.initVal->integer();
		if (sv.getBitWidth() < 1)
			return State::Sx;
		switch (sv[0].value) {
		case 0: return State::S0;
		case 1: return State::S1;
		default: return State::Sx;
		}
	}

	RTLIL::Wire *add_port(const std::string &name, bool is_input, int port_id)
	{
		RTLIL::Wire *w = m->addWire(RTLIL::escape_id(name), 1);
		w->port_input = is_input;
		w->port_output = !is_input;
		w->port_id = port_id;
		return w;
	}

	// A $ff (implicit global clock flip-flop): q <= d on every simulation
	// event, carrying the given initial value.
	void add_ff(RTLIL::SigSpec d, RTLIL::SigSpec q, State init)
	{
		q.as_wire()->attributes[ID::init] = RTLIL::Const(init, 1);
		m->addFf(uid(), d, q);
	}

	void run()
	{
		m->set_bool_attribute(RTLIL::escape_id("udp"));

		// Resolve ports.  A UDP has exactly one output, declared first.
		const auto &ports = prim.ports;
		log_assert(GetSize(ports) >= 2);
		log_assert(ports[0]->direction == ast::PrimitivePortDirection::Out ||
				   ports[0]->direction == ast::PrimitivePortDirection::OutReg);

		int port_id = 1;
		out = add_port(std::string(ports[0]->name), false, port_id++);

		std::vector<RTLIL::SigSpec> ins;
		for (int i = 1; i < GetSize(ports); i++)
			ins.push_back(add_port(std::string(ports[i]->name), true, port_id++));
		n_in = GetSize(ins);

		// "The z values passed to UDP inputs shall be treated the same as x
		// values."  Map each input through (in === 1'bz) ? 1'bx : in and use
		// the mapped signal everywhere the table is matched.  (The constants
		// also force these cells to be evaluated in the first simulation step.)
		for (int i = 0; i < n_in; i++) {
			RTLIL::Wire *zx = m->addWire(RTLIL::IdString(stringf("$udp$zx%d", i)), 1);
			m->connect(zx, m->Mux(uid(), ins[i], RTLIL::SigSpec(State::Sx),
								  mk_eqx(ins[i], State::Sz)));
			sig.push_back(zx);
		}

		if (!prim.isSequential)
			build_combinational();
		else
			build_sequential();

		m->fixup_ports();
	}

	void build_combinational()
	{
		// out = 0 if any 0-row matches, else 1 if any 1-row matches, else x.
		// (x-output rows do not force x; they simply are not 0- or 1-rows.)
		std::vector<const ast::PrimitiveSymbol::TableEntry*> rows;
		for (auto &row : prim.table)
			rows.push_back(&row);

		RTLIL::SigSpec expr =
			sel(bucket_match(rows, '0', {}, {}), RTLIL::SigSpec(State::S0),
			sel(bucket_match(rows, '1', {}, {}), RTLIL::SigSpec(State::S1),
				RTLIL::SigSpec(State::Sx)));
		m->connect(out, expr);
	}

	void build_sequential()
	{
		// State registers: one $ff per input for the previous input value, plus
		// one $ff for the previous output (the current state).
		std::vector<RTLIL::SigSpec> piv;
		for (int i = 0; i < n_in; i++)
			piv.push_back(m->addWire(RTLIL::IdString(stringf("$udp$piv%d", i)), 1));
		RTLIL::SigSpec state = m->addWire(RTLIL::escape_id("$udp$state"), 1);

		// level rows (priority) override edge rows (priority).
		std::vector<const ast::PrimitiveSymbol::TableEntry*> level_rows, edge_rows;
		for (auto &row : prim.table) {
			if (row.isEdgeSensitive)
				edge_rows.push_back(&row);
			else
				level_rows.push_back(&row);
		}

		// A UDP only re-evaluates its table when one of its inputs *changes*;
		// otherwise the output holds.  So:
		//   out = event ? table(in, prev_in, state) : state
		// where event = (in !== prev_in).  The constant bit padded onto each
		// side forces this comparison (and hence the whole output) to be
		// evaluated in the very first simulation step, when all inputs are
		// still x and would otherwise never be re-evaluated; there the event
		// is false, so the output correctly holds the initial state.
		RTLIL::SigSpec in_concat, piv_concat;
		for (int i = 0; i < n_in; i++) {
			in_concat.append(sig[i]);
			piv_concat.append(piv[i]);
		}
		in_concat.append(RTLIL::SigSpec(State::S0));
		piv_concat.append(RTLIL::SigSpec(State::S0));
		RTLIL::SigSpec event = m->Nex(uid(), in_concat, piv_concat);

		// table(): rows are tried by output value in a fixed priority that
		// matches Icarus Verilog's evaluator (vvp/udp.cc):
		//   level 0 > level 1 > level x > level hold > edge 0 > edge 1 > edge hold > x
		// Level entries dominate edge entries; an edge entry on an input that
		// did not transition cannot match (handled inside the per-row match).
		RTLIL::SigSpec table =
			sel(bucket_match(level_rows, '0', piv, state), RTLIL::SigSpec(State::S0),
			sel(bucket_match(level_rows, '1', piv, state), RTLIL::SigSpec(State::S1),
			sel(bucket_match(level_rows, 'x', piv, state), RTLIL::SigSpec(State::Sx),
			sel(bucket_match(level_rows, '-', piv, state), state,
			sel(bucket_match(edge_rows,  '0', piv, state), RTLIL::SigSpec(State::S0),
			sel(bucket_match(edge_rows,  '1', piv, state), RTLIL::SigSpec(State::S1),
			sel(bucket_match(edge_rows,  '-', piv, state), state,
				RTLIL::SigSpec(State::Sx))))))));
		m->connect(out, m->Mux(uid(), state, table, event));

		// The output is combinational; also give it the initial value so the
		// very first sampled output is correct even before it is evaluated.
		State init = init_state();
		out.as_wire()->attributes[ID::init] = RTLIL::Const(init, 1);

		// previous-input registers (store the z->x mapped values)
		for (int i = 0; i < n_in; i++)
			add_ff(sig[i], piv[i], State::Sx);

		// state register (previous output)
		add_ff(out, state, init);
	}
};

} // anonymous namespace

RTLIL::Module *generate_udp_module(RTLIL::Design *design, const ast::PrimitiveSymbol &prim)
{
	RTLIL::IdString modname = RTLIL::escape_id(std::string(prim.name));
	if (RTLIL::Module *existing = design->module(modname))
		return existing;

	RTLIL::Module *m = design->addModule(modname);
	UdpLowering(prim, m).run();
	return m;
}

} // namespace slang_frontend
