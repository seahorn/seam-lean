# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Parsing and classification in the replay driver (no sea-mlir or Lean needed)."""
import copy, json, re, subprocess, tempfile, unittest
from pathlib import Path
import replay_a as r

TRUE = {'op': 'bool', 'sort': 'bool', 'value': True}
X = {'op': 'var', 'sort': 'bv', 'bits': 8, 'name': 'nd.0_0'}


def export(firings, lane='seam'):
    flags, ainb = r.LANE_FLAGS[lane]
    return {'schema': 5, 'lane': lane, 'sea_vc': flags, 'ainb': ainb, 'address_bits': 8,
            'firings': firings, 'firings_unexpressible': sum('unexpressible' in f for f in firings)}


class EnvelopeTests(unittest.TestCase):
    def setUp(self):
        self.data = export([{'id': 0, 'rules': ['a', 'b'], 'lhs': X, 'rhs': X, 'premise': TRUE}])

    def test_accepts(self):
        r.check_envelope(self.data, 'seam', 0)

    def test_stride_lane(self):
        data = export(self.data['firings'], lane='seam-stride')
        r.check_envelope(data, 'seam-stride', 0)
        data['sea_vc'] = 'sea-vc --seam'
        with self.assertRaises(ValueError): r.check_envelope(data, 'seam-stride', 0)

    def test_lane_metadata(self):
        self.data['ainb'] = False
        with self.assertRaises(ValueError): r.check_envelope(self.data, 'seam', 0)

    def test_unexpressible_needs_status_3(self):
        self.data['firings'].append({'id': 1, 'rules': ['c'], 'unexpressible': 'no node'})
        self.data['firings_unexpressible'] = 1
        with self.assertRaises(ValueError): r.check_envelope(self.data, 'seam', 0)
        r.check_envelope(self.data, 'seam', 3)

    def test_duplicate_id(self):
        self.data['firings'].append(copy.deepcopy(self.data['firings'][0]))
        with self.assertRaises(ValueError): r.check_envelope(self.data, 'seam', 0)

    def test_missing_premise(self):
        del self.data['firings'][0]['premise']
        with self.assertRaises(ValueError): r.check_envelope(self.data, 'seam', 0)


def expand(text, name):
    """The term `name` of an emitted firing with its definitions `tK` unfolded."""
    defs = dict(re.findall(r'^def (\w+)(?: : [^:=]+)? := (.*)$', text, re.M))
    return re.sub(r'\bt\d+\b', lambda m: expand(text, m.group(0)), defs[name])


SEG = {'op': 'segment', 'sort': 'ptr', 'bits': 8, 'name': 'obj.g', 'addr': '16'}
ADDR_G = {'op': 'addr', 'sort': 'bv', 'bits': 8, 'args': [SEG]}
# addr(obj.g) = x: a premise that is not the layout fact.
ADDR_EQ_G = {'op': 'eq', 'sort': 'bool', 'args': [ADDR_G, X]}


class SegmentTests(unittest.TestCase):
    def test_schema_3_refused(self):
        data = export([])
        data['schema'] = 3
        with self.assertRaises(ValueError): r.check_envelope(data, 'seam', 0)

    def test_segment_is_its_twin(self):
        text, reason = r.firing_lean(0, {'lhs': ADDR_G, 'rhs': ADDR_G, 'premise': TRUE})
        self.assertIsNone(reason)
        self.assertIn('(.var .ptr 0)', text)
        self.assertNotIn('BitVec.ofNat 8 16', text)  # no layout fact without LAYOUT

    def test_layout_firing_conjoins_the_layout_facts(self):
        f = {'lhs': ADDR_G, 'rhs': {'op': 'bv', 'sort': 'bv', 'bits': 8, 'value': '16'},
             'premise': TRUE, 'premises': ['LAYOUT']}
        text, reason = r.firing_lean(0, f)
        self.assertIsNone(reason)
        # View.layoutFact 0 16 = .eq (.addr (.var .ptr 0)) (.bv 16), conjoined to the premise
        premise = expand(text, 'premise')
        self.assertEqual(premise, '(.boolAnd (.bool true) '
                                  '(.eq (.addr (.var .ptr 0)) (.bv (BitVec.ofNat 8 16))))')
        without, _ = r.firing_lean(0, dict(f, premises=[]))
        self.assertEqual(expand(without, 'premise'), '(.bool true)')

    def test_premise_check_covers_the_layout_facts(self):
        f = {'lhs': ADDR_G, 'rhs': ADDR_G, 'premise': TRUE, 'premises': ['LAYOUT']}
        self.assertEqual(r.proved_premise(f), r.with_layouts(TRUE, (ADDR_G, ADDR_G, TRUE)))
        self.assertEqual(r.proved_premise(dict(f, premises=[])), TRUE)

    def test_premise_check_states_the_layout_fact(self):
        fact = '(.eq (.addr (.var .ptr 0)) (.bv (BitVec.ofNat 8 16)))'
        f = {'lhs': ADDR_G, 'rhs': ADDR_G, 'premise': ADDR_EQ_G, 'premises': ['LAYOUT']}
        text, reason = r.premise_check(0, f)
        self.assertIsNone(reason)
        self.assertIn(fact, expand(text, 'lhs'))
        text, reason = r.premise_check(0, dict(f, premises=[]))
        self.assertIsNone(reason)
        self.assertNotIn(fact, expand(text, 'lhs'))
        self.assertIsNone(r.premise_check(0, dict(f, premise=TRUE, premises=[])))

    def test_layout_firing_without_segment_is_skipped(self):
        text, reason = r.firing_lean(0, {'lhs': X, 'rhs': X, 'premise': TRUE, 'premises': ['LAYOUT']})
        self.assertIsNone(text)
        self.assertIn('without a segment', reason)


class FiringTextTests(unittest.TestCase):
    def test_sort_mismatch_is_skipped(self):
        text, reason = r.firing_lean(0, {'lhs': X, 'rhs': TRUE, 'premise': TRUE})
        self.assertIsNone(text)
        self.assertEqual(reason, 'lhs and rhs sorts differ')

    def test_statement_and_variables(self):
        text, reason = r.firing_lean(4, {'lhs': X, 'rhs': X, 'premise': TRUE})
        self.assertIsNone(reason)
        self.assertIn('theorem holds : Term.ObsEquiv (fun ρ => premise.eval ρ = true) lhs rhs', text)
        self.assertIn('refine Replay.of_bv', text)
        self.assertIn('ρ (.bv 8) 0 = x', text)
        self.assertIn('replay_firing 4 in', text)

    def test_memory_variable_is_encoded(self):
        m = {'op': 'var', 'sort': 'memory', 'name': 'mem'}
        text, _ = r.firing_lean(0, {'lhs': m, 'rhs': m, 'premise': TRUE})
        self.assertIn('Replay.memory_cases (ρ .memory 0)', text)
        self.assertIn('intro addr', text)


class ResultTests(unittest.TestCase):
    def line(self, **kw):
        rec = {'index': 0, 'status': 'proved', 'ms': 5, 'errors': [], 'axioms': ['propext']}
        rec.update(kw)
        return 'REPLAY ' + json.dumps(rec)

    def test_parse_and_duplicate(self):
        self.assertEqual(set(r.parse_results('noise\n' + self.line())), {0})
        with self.assertRaises(ValueError): r.parse_results(self.line() + '\n' + self.line())

    def test_classify(self):
        rec = lambda **kw: json.loads(self.line(**kw)[7:])
        self.assertEqual(r.classify(rec())[0], 'proved')
        self.assertEqual(r.classify(rec(axioms=['F0.holds._native.bv_decide.ax_3']))[0], 'proved')
        self.assertEqual(r.classify(rec(axioms=['F1.holds._native.bv_decide.ax_3']))[0], 'failed')
        self.assertEqual(r.classify(rec(axioms=['sorryAx']))[0], 'failed')
        self.assertEqual(r.classify(rec(status='error', errors=[
            'The prover found a counterexample, consider the following assignment:']))[0], 'counterexample')
        self.assertEqual(r.classify(rec(status='error', errors=[
            'The prover found a potentially spurious counterexample:']))[0], 'inconclusive')
        self.assertEqual(r.classify(rec(status='error', errors=['simp failed']))[0], 'failed')

    def test_every_listed_label_counts(self):
        rows = [{'program': 'p', 'lane': 'seam', 'id': 0, 'rules': ['a', 'b', 'a'], 'premises': [],
                 'status': 'proved', 'ms': 3, 'detail': ''}]
        s = r.summarize(rows, [])
        self.assertEqual(s['labels_in_rules'], {'a': {'proved': 1}, 'b': {'proved': 1}})


def bv_var(w, name):
    return {'op': 'var', 'sort': 'bv', 'bits': w, 'name': name}


def bool_var(name):
    return {'op': 'var', 'sort': 'bool', 'name': name}


# Export operator -> (Term constructor, BitVec/Bool reference with X, Y operands).
BINARY = {'udiv': ('udiv', 'BitVec.smtUDiv X Y'), 'sdiv': ('sdiv', 'BitVec.smtSDiv X Y'),
          'urem': ('urem', 'BitVec.umod X Y'), 'srem': ('srem', 'BitVec.srem X Y'),
          'bvand': ('bvAnd', 'X &&& Y'), 'bvor': ('bvOr', 'X ||| Y'), 'bvxor': ('bvXor', 'X ^^^ Y'),
          'shl': ('shl', 'X <<< Y'), 'lshr': ('lshr', 'X >>> Y'),
          'ashr': ('ashr', "BitVec.sshiftRight' X Y")}
COMPARE = {'eq': ('eq', 'decide (X = Y)'), 'ne': ('ne', 'decide (X ≠ Y)'),
           'ult': ('ult', 'BitVec.ult X Y'), 'ule': ('ule', 'BitVec.ule X Y'),
           'ugt': ('ugt', 'BitVec.ult Y X'), 'uge': ('uge', 'BitVec.ule Y X'),
           'slt': ('slt', 'BitVec.slt X Y'), 'sle': ('sle', 'BitVec.sle X Y'),
           'sgt': ('sgt', 'BitVec.slt Y X'), 'sge': ('sge', 'BitVec.sle Y X'),
           'umul_no_overflow': ('umulNoOverflow', '!BitVec.umulOverflow X Y'),
           'smul_no_overflow': ('smulNoOverflow', 'decide (X.toInt * Y.toInt ≤ 2 ^ (W - 1) - 1)'),
           'smul_no_underflow': ('smulNoUnderflow', 'decide (-(2 ^ (W - 1)) ≤ X.toInt * Y.toInt)')}
# Boolean export operator -> (Term constructor, Bool reference with P, Q operands).
BOOL2 = {'implies': ('boolImpl', '!P || Q'), 'eq': ('boolEq', 'P == Q'), 'ne': ('boolNe', 'P != Q')}


class NativeOperatorImportTest(unittest.TestCase):
    """Every export operator maps to its own Term constructor; none is lowered
    into others (no ite, no argument swap)."""

    def test_one_constructor_per_operator(self):
        x, y, p, q = bv_var(8, 'x'), bv_var(8, 'y'), bool_var('p'), bool_var('q')
        cases = [({'op': op, 'sort': 'bv', 'bits': 8, 'args': [x, y]}, f'(.{c} t0 t1)')
                 for op, (c, _) in BINARY.items()]
        cases += [({'op': op, 'sort': 'bool', 'args': [x, y]}, f'(.{c} t0 t1)')
                  for op, (c, _) in COMPARE.items()]
        cases += [({'op': 'zext', 'sort': 'bv', 'bits': 12, 'args': [x]}, '(.zext 4 t0)'),
                  ({'op': 'sext', 'sort': 'bv', 'bits': 8, 'args': [x]}, '(.sext 0 t0)'),
                  ({'op': 'not', 'sort': 'bool', 'args': [p]}, '(.boolNot t0)'),
                  ({'op': 'and', 'sort': 'bool', 'args': [p, q]}, '(.boolAnd t0 t1)'),
                  ({'op': 'or', 'sort': 'bool', 'args': [p, q, p]}, '(.boolOr (.boolOr t0 t1) t0)')]
        cases += [({'op': op, 'sort': 'bool', 'args': [p, q]}, f'(.{c} t0 t1)')
                  for op, (c, _) in BOOL2.items()]
        for t, body in cases:
            with self.subTest(op=t['op']):
                em = r.TermEmitter(8)
                name = em.emit(t)
                self.assertTrue(em.definitions[-1].startswith(f'def {name} '))
                self.assertTrue(em.definitions[-1].endswith(f':= {body}'), em.definitions[-1])

    def test_agree_with_bitvec_exhaustively(self):
        """At operand widths 1-3 (extensions: results up to width 5), for every
        operand value, each translation evaluates to the BitVec or Bool
        reference (kernel `decide` over all values)."""
        em = r.TermEmitter(8)
        cases = []
        for w in range(1, 4):
            x, y = bv_var(w, f'x{w}'), bv_var(w, f'y{w}')
            for op, (_, ref) in BINARY.items():
                cases.append((em.emit({'op': op, 'sort': 'bv', 'bits': w, 'args': [x, y]}), w, ref))
            for op, (_, ref) in COMPARE.items():
                cases.append((em.emit({'op': op, 'sort': 'bool', 'args': [x, y]}), w, ref))
            for W in range(w, 6):
                for op, ref in (('zext', 'zeroExtend'), ('sext', 'signExtend')):
                    t = em.emit({'op': op, 'sort': 'bv', 'bits': W, 'args': [x]})
                    cases.append((t, w, f'BitVec.{ref} {W} X'))
        p, q, s = bool_var('p'), bool_var('q'), bool_var('s')
        bools = [(em.emit({'op': 'not', 'sort': 'bool', 'args': [p]}), '!P'),
                 (em.emit({'op': 'and', 'sort': 'bool', 'args': [p, q, s]}), 'P && Q && S'),
                 (em.emit({'op': 'or', 'sort': 'bool', 'args': [p, q, s]}), 'P || Q || S')]
        bools += [(em.emit({'op': op, 'sort': 'bool', 'args': [p, q]}), ref)
                  for op, (_, ref) in BOOL2.items()]
        defs = ', '.join(d.split()[1] for d in em.definitions)
        lines = ['import SeaM.Pointer.Syntax', 'open SeaM SeaM.Pointer',
                 'set_option linter.unusedSimpArgs false', *em.definitions]
        for name, w, ref in cases:
            sx, sy = em.symbols[f'x{w}'][1], em.symbols[f'y{w}'][1]
            lhs = ref.replace('X', f'(ρ (.bv {w}) {sx} : BitVec {w})').replace('Y', f'(ρ (.bv {w}) {sy} : BitVec {w})').replace('(W - 1)', f'({w} - 1)')
            # simp may close a goal outright; the rest decides over all values.
            lines += [f'example (ρ : Environment 8) : {name}.eval ρ = {lhs} := by',
                      f'  obtain ⟨x, hx⟩ : ∃ v : BitVec {w}, ρ (.bv {w}) {sx} = v := ⟨_, rfl⟩',
                      f'  obtain ⟨y, hy⟩ : ∃ v : BitVec {w}, ρ (.bv {w}) {sy} = v := ⟨_, rfl⟩',
                      f'  simp only [{defs}, Term.eval, hx, hy]',
                      '  all_goals (clear hx hy; revert x y; decide)']
        slot = {v: em.symbols[v][1] for v in 'pqs'}
        for name, ref in bools:
            lhs = ref
            for v in 'pqs':
                lhs = lhs.replace(v.upper(), f'(ρ .bool {slot[v]})')
            lines += [f'example (ρ : Environment 8) : {name}.eval ρ = ({lhs}) := by',
                      f'  simp only [{defs}, Term.eval]',
                      f'  all_goals cases ρ .bool {slot["p"]} <;> cases ρ .bool {slot["q"]} <;> cases ρ .bool {slot["s"]} <;> rfl']
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / 'Native.lean'
            path.write_text('\n'.join(lines) + '\n')
            p = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=r.ROOT, text=True,
                               capture_output=True)
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)

    def test_rejects_malformed(self):
        x4, y8, p = bv_var(4, 'x'), bv_var(8, 'y'), bool_var('p')
        for t in ({'op': 'slt', 'sort': 'bool', 'args': [x4, y8]},          # widths differ
                  {'op': 'udiv', 'sort': 'bv', 'bits': 8, 'args': [x4, x4]},  # result width
                  {'op': 'ugt', 'sort': 'bv', 'bits': 1, 'args': [x4, x4]},   # result sort
                  {'op': 'sle', 'sort': 'bool', 'args': [x4]},              # arity
                  {'op': 'zext', 'sort': 'bv', 'bits': 2, 'args': [x4]},    # narrows
                  {'op': 'sext', 'sort': 'bv', 'bits': 8, 'args': [TRUE]},  # not a bit-vector
                  {'op': 'ne', 'sort': 'bool', 'args': [p, x4]},            # mixed operands
                  {'op': 'eq', 'sort': 'bv', 'bits': 1, 'args': [p, p]},    # result sort
                  {'op': 'umul_no_overflow', 'sort': 'bool', 'args': [x4, y8]},  # widths differ
                  {'op': 'smul_no_overflow', 'sort': 'bv', 'bits': 1, 'args': [x4, x4]},  # result sort
                  {'op': 'smul_no_underflow', 'sort': 'bool', 'args': [p, p]},  # Boolean operands
                  {'op': 'implies', 'sort': 'bool', 'args': [p, x4]},       # bit-vector operand
                  {'op': 'implies', 'sort': 'bool', 'args': [p, p, p]},     # arity
                  {'op': 'and', 'sort': 'bool', 'args': [p, x4]},           # bit-vector operand
                  {'op': 'not', 'sort': 'bool', 'args': [x4]}):             # bit-vector operand
            with self.subTest(t=t), self.assertRaises(ValueError):
                r.TermEmitter(8).emit(t)


if __name__ == '__main__':
    unittest.main()
