# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Unit tests of the solver-lane mapping (cases.py).

Independent reference evaluators read the three renderings back (the Lean
term, the sea-expr-eval line, the SMT-LIB term) and must agree on every
generated case; under each control mutation they must disagree on some.
With SEA_EXPR_EVAL and SEA_Z3 set to the binaries, the same checks also run
a few cases through the real tools.
"""
import os
import re
import subprocess
import unittest

import cases as gen


def mask(w):
    return (1 << w) - 1


def signed(v, w):
    return v - (1 << w) if v >> (w - 1) & 1 else v


def smt_bv(op, a, b, w):
    """SMT-LIB bit-vector operators on unsigned w-bit values, written from the
    standard's definitions (as sea-mlir lib/Dialect/Sea/Semantics.cpp:18-71)."""
    def udiv(x, y):
        return mask(w) if y == 0 else x // y

    def urem(x, y):
        return x if y == 0 else x % y

    def neg(x):
        return -x & mask(w)
    nx, ny = a >> (w - 1) & 1, b >> (w - 1) & 1
    if op == 'sdiv':
        r = {(0, 0): lambda: udiv(a, b), (1, 0): lambda: neg(udiv(neg(a), b)),
             (0, 1): lambda: neg(udiv(a, neg(b))), (1, 1): lambda: udiv(neg(a), neg(b))}[nx, ny]()
    elif op == 'srem':
        r = {(0, 0): lambda: urem(a, b), (1, 0): lambda: neg(urem(neg(a), b)),
             (0, 1): lambda: urem(a, neg(b)), (1, 1): lambda: neg(urem(neg(a), neg(b)))}[nx, ny]()
    else:
        r = {'add': lambda: a + b, 'sub': lambda: a - b, 'mul': lambda: a * b,
             'and': lambda: a & b, 'or': lambda: a | b, 'xor': lambda: a ^ b,
             'udiv': lambda: udiv(a, b), 'urem': lambda: urem(a, b),
             'shl': lambda: 0 if b >= w else a << b, 'lshr': lambda: 0 if b >= w else a >> b,
             'ashr': lambda: (mask(w) if nx else 0) if b >= w else signed(a, w) >> b}[op]()
    return r & mask(w)


def smt_cmp(op, a, b, w):
    sa, sb = signed(a, w), signed(b, w)
    return {'eq': a == b, 'ne': a != b, 'ult': a < b, 'ule': a <= b, 'ugt': a > b, 'uge': a >= b,
            'slt': sa < sb, 'sle': sa <= sb, 'sgt': sa > sb, 'sge': sa >= sb}[op]


def mul_pred(op, a, b, w):
    """z3's multiplication predicates (bvumul_noovfl, bvsmul_noovfl,
    bvsmul_noudfl) and the SMT-LIB 2.7 overflow flags bvumulo and bvsmulo,
    on the exact integer product."""
    p, sp = a * b, signed(a, w) * signed(b, w)
    lo, hi = -(1 << (w - 1)), (1 << (w - 1)) - 1
    return {'umul_noovfl': p < 1 << w, 'smul_noovfl': sp <= hi, 'smul_noudfl': sp >= lo,
            'umulo': p >= 1 << w, 'smulo': not lo <= sp <= hi}[op]


LEAN_MUL = {'umulNoOverflow': 'umul_noovfl', 'smulNoOverflow': 'smul_noovfl',
            'smulNoUnderflow': 'smul_noudfl'}


def smt_ext(op, a, w, k):
    return a | (mask(k) << w if op == 'sext' and a >> (w - 1) & 1 else 0)


LEAN_BV = {'add': 'add', 'sub': 'sub', 'mul': 'mul', 'bvAnd': 'and', 'bvOr': 'or', 'bvXor': 'xor',
           'udiv': 'udiv', 'sdiv': 'sdiv', 'urem': 'urem', 'srem': 'srem', 'shl': 'shl',
           'lshr': 'lshr', 'ashr': 'ashr'}
LEAN_CMP = ('eq', 'ne', 'ult', 'ule', 'ugt', 'uge', 'slt', 'sle', 'sgt', 'sge')


def ref_lean(term):
    """Evaluate a rendered Lean case term (`bvn (...)` or `bn (...)`)."""
    m = re.fullmatch(r'(bvn|bn) (.*)', term)
    tokens = re.findall(r'\(|\)|[^\s()]+', m[2])
    pos = 0

    def node():
        nonlocal pos
        assert tokens[pos] == '('
        pos += 1
        head = tokens[pos]
        pos += 1
        args = []
        while tokens[pos] != ')':
            args.append(node() if tokens[pos] == '(' else tokens[pos])
            pos += 1 if not isinstance(args[-1], tuple) else 0
        pos += 1
        if head == '.bv':
            v, w = args[0].split('#')
            return ('bv', int(v), int(w))
        if head == '.bool':
            return ('bool', args[0] == 'true')
        op = head[1:]
        if op == 'extract':
            start, length, (_, v, _w) = int(args[0]), int(args[1]), args[2]
            return ('bv', (v >> start) & mask(length), length)   # extractLsb'
        if op == 'concat':
            (_, a, _wa), (_, b, wb) = args
            return ('bv', (a << wb) | b, _wa + wb)
        if op == 'ite':
            return args[1] if args[0][1] else args[2]
        if op in ('zext', 'sext'):
            k, (_, a, w) = int(args[0]), args[1]
            return ('bv', smt_ext(op, a, w, k), w + k)
        if op.startswith('bool'):
            x = [a[1] for a in args]
            r = {'boolNot': lambda: not x[0], 'boolAnd': lambda: x[0] and x[1],
                 'boolOr': lambda: x[0] or x[1], 'boolImpl': lambda: (not x[0]) or x[1],
                 'boolEq': lambda: x[0] == x[1], 'boolNe': lambda: x[0] != x[1]}[op]()
            return ('bool', r)
        (_, a, w), (_, b, _) = args
        if op in LEAN_MUL:
            return ('bool', mul_pred(LEAN_MUL[op], a, b, w))
        if op in LEAN_CMP:
            return ('bool', smt_cmp(op, a, b, w))
        return ('bv', smt_bv(LEAN_BV[op], a, b, w), w)
    r = node()
    return int(r[1])


def ref_tool(line):
    """Evaluate a sea-expr-eval line as its header comment documents it."""
    f = line.split()
    if f[0] == 'bin':
        w, a, b = map(int, f[2:])
        assert f[1].startswith('bv')
        return smt_bv(f[1][2:], a, b, w)
    if f[0] == 'cmp':
        w, a, b = map(int, f[2:])
        return int(smt_cmp({'=': 'eq', 'distinct': 'ne'}.get(f[1], f[1][2:]), a, b, w))
    if f[0] == 'mulo':
        w, a, b = map(int, f[2:])
        return int(mul_pred({'u': 'umulo', 's': 'smulo'}[f[1]], a, b, w))
    if f[0] in ('zext', 'sext'):
        w, W, a = map(int, f[1:])
        assert W >= w
        return smt_ext(f[0], a, w, W - w)
    if f[0] == 'ite':
        w, c, a, b = map(int, f[1:])
        return a if c == 1 else b
    if f[0] == 'concat':
        w, w2, a, b = map(int, f[1:])
        return (a << w2) | b
    if f[0] == 'extract':
        w, low, ew, a = map(int, f[1:])
        assert ew >= 1 and low + ew <= w
        return (a >> low) & mask(ew)
    raise ValueError(line)


def ref_smt(text):
    """Evaluate a closed SMT-LIB term of the operators the cases use."""
    tokens = re.findall(r'\(|\)|[^\s()]+', text)
    pos = 0

    def node():
        nonlocal pos
        t = tokens[pos]
        pos += 1
        if t == 'true':
            return (True, None)
        if t == 'false':
            return (False, None)
        assert t == '('
        if tokens[pos] == '_':                       # (_ bvV W)
            v, w = int(tokens[pos + 1][2:]), int(tokens[pos + 2])
            pos += 4
            return (v, w)
        if tokens[pos] == '(' and tokens[pos + 2] == 'extract':   # ((_ extract hi lo) x)
            hi, lo = int(tokens[pos + 3]), int(tokens[pos + 4])
            pos += 6
            v, w = node()
            pos += 1
            assert w > hi >= lo
            return ((v >> lo) & mask(hi - lo + 1), hi - lo + 1)
        if tokens[pos] == '(':                       # ((_ zero_extend k) x), sign_extend
            ext, k = tokens[pos + 2], int(tokens[pos + 3])
            pos += 5
            v, w = node()
            pos += 1
            return (smt_ext({'zero_extend': 'zext', 'sign_extend': 'sext'}[ext], v, w, k), w + k)
        op = tokens[pos]
        pos += 1
        args = []
        while tokens[pos] != ')':
            args.append(node())
        pos += 1
        x = [a[0] for a in args]
        w = args[-1][1]
        if op == 'concat':
            return ((x[0] << args[1][1]) | x[1], args[0][1] + args[1][1])
        if op == 'ite':
            return args[1] if x[0] else args[2]
        if w is None:                                # Bool operands
            r = {'not': lambda: not x[0], 'and': lambda: x[0] and x[1], 'or': lambda: x[0] or x[1],
                 '=>': lambda: (not x[0]) or x[1], '=': lambda: x[0] == x[1],
                 'distinct': lambda: x[0] != x[1]}[op]()
            return (r, None)
        if op[2:] in ('umul_noovfl', 'smul_noovfl', 'smul_noudfl', 'umulo', 'smulo'):
            return (mul_pred(op[2:], x[0], x[1], w), None)
        if op in ('=', 'distinct') or op[2:] in LEAN_CMP:
            return (smt_cmp({'=': 'eq', 'distinct': 'ne'}.get(op, op[2:]), x[0], x[1], w), None)
        return (smt_bv(op[2:], x[0], x[1], w), w)
    return int(node()[0])


class MappingTests(unittest.TestCase):
    def test_renderings_pinned(self):
        c = gen.mk('extract', [4, 1, 2], [6])
        self.assertEqual(gen.lean_term(c), 'bvn (.extract 1 2 (.bv 6#4))')
        self.assertEqual(gen.tool_line(c), 'extract 4 1 2 6')
        self.assertEqual(gen.smt_term(c), '((_ extract 2 1) (_ bv6 4))')
        c = gen.mk('concat', [3, 2], [5, 2])
        self.assertEqual(gen.lean_term(c), 'bvn (.concat (.bv 5#3) (.bv 2#2))')
        self.assertEqual(gen.tool_line(c), 'concat 3 2 5 2')
        self.assertEqual(gen.smt_term(c), '(concat (_ bv5 3) (_ bv2 2))')
        c = gen.mk('ne', [8], [3, 4])
        self.assertEqual(gen.lean_term(c), 'bn (.ne (.bv 3#8) (.bv 4#8))')
        self.assertEqual(gen.tool_line(c), 'cmp distinct 8 3 4')
        c = gen.mk('sext', [4, 3], [9])
        self.assertEqual(gen.lean_term(c), 'bvn (.sext 3 (.bv 9#4))')
        self.assertEqual(gen.tool_line(c), 'sext 4 7 9')
        self.assertEqual(gen.smt_term(c), '((_ sign_extend 3) (_ bv9 4))')
        c = gen.mk('ugt', [4], [8, 7])
        self.assertEqual(gen.lean_term(c), 'bn (.ugt (.bv 8#4) (.bv 7#4))')
        self.assertEqual(gen.tool_line(c), 'cmp bvugt 4 8 7')
        self.assertEqual(gen.smt_term(c), '(bvugt (_ bv8 4) (_ bv7 4))')
        c = gen.mk('boolImpl', [], [1, 0])
        self.assertEqual(gen.lean_term(c), 'bn (.boolImpl (.bool true) (.bool false))')
        self.assertIsNone(gen.tool_line(c))
        self.assertEqual(gen.smt_term(c), '(=> true false)')
        c = gen.mk('umulo', [4], [15, 15])
        self.assertEqual(gen.lean_term(c), 'bn (.boolNot (.umulNoOverflow (.bv 15#4) (.bv 15#4)))')
        self.assertEqual(gen.tool_line(c), 'mulo u 4 15 15')
        self.assertEqual(gen.smt_term(c), '(bvumulo (_ bv15 4) (_ bv15 4))')
        c = gen.mk('smulNoOverflow', [4], [8, 15])
        self.assertEqual(gen.lean_term(c), 'bn (.smulNoOverflow (.bv 8#4) (.bv 15#4))')
        self.assertIsNone(gen.tool_line(c))
        self.assertEqual(gen.smt_term(c), '(bvsmul_noovfl (_ bv8 4) (_ bv15 4))')

    def test_every_case_agrees_under_reference_semantics(self):
        for c in gen.generate():
            want = ref_lean(gen.lean_term(c))
            self.assertEqual(ref_smt(gen.smt_term(c)), want, c)
            line = gen.tool_line(c)
            if line is not None:
                self.assertEqual(ref_tool(line), want, c)

    def test_edge_cases_present(self):
        """Zero divisors, INT_MIN / -1 and shift amounts at or above the width."""
        cs = gen.generate()
        has = lambda op, w, a, b: gen.mk(op, [w], [a, b]) in cs
        for w in gen.WIDTHS + gen.EDGE_WIDTHS:
            for op in ('udiv', 'sdiv', 'urem', 'srem'):
                self.assertTrue(has(op, w, mask(w), 0), (op, w))
            self.assertTrue(has('sdiv', w, 1 << (w - 1), mask(w)), w)
            self.assertTrue(has('srem', w, 1 << (w - 1), mask(w)), w)
            for op in ('shl', 'lshr', 'ashr'):
                self.assertTrue(has(op, w, mask(w), mask(w)), (op, w))
        for w in gen.WIDTHS:
            for op in ('shl', 'lshr', 'ashr'):
                self.assertTrue(has(op, w, 1 << (w - 1), w), (op, w))
        for w in gen.WIDTHS + gen.EDGE_WIDTHS:
            for op in ('umulNoOverflow', 'smulNoOverflow', 'smulNoUnderflow', 'umulo', 'smulo'):
                self.assertTrue(has(op, w, 0, mask(w)), (op, w))                  # zero
                self.assertTrue(has(op, w, mask(w), mask(w)), (op, w))            # max * max
                self.assertTrue(has(op, w, 1 << (w - 1), mask(w)), (op, w))       # INT_MIN * -1
        # the reference semantics of those edges
        self.assertEqual(smt_bv('udiv', 5, 0, 4), 15)
        self.assertEqual(smt_bv('urem', 5, 0, 4), 5)
        self.assertEqual(smt_bv('sdiv', 5, 0, 4), 15)
        self.assertEqual(smt_bv('sdiv', 12, 0, 4), 1)
        self.assertEqual(smt_bv('srem', 12, 0, 4), 12)
        self.assertEqual(smt_bv('sdiv', 8, 15, 4), 8)
        self.assertEqual(smt_bv('ashr', 9, 4, 4), 15)
        self.assertEqual(smt_bv('shl', 9, 4, 4), 0)
        self.assertFalse(mul_pred('umul_noovfl', 15, 15, 4))
        self.assertTrue(mul_pred('umul_noovfl', 0, 15, 4))
        self.assertFalse(mul_pred('smul_noovfl', 8, 15, 4))     # INT_MIN * -1 = 8
        self.assertTrue(mul_pred('smul_noudfl', 8, 15, 4))
        self.assertFalse(mul_pred('smul_noudfl', 7, 14, 4))     # 7 * -2 = -14
        self.assertFalse(mul_pred('smul_noovfl', 1, 1, 1))      # -1 * -1 = 1 at width 1
        self.assertTrue(mul_pred('smulo', 1, 1, 1))

    def test_controls_are_rejected(self):
        for name, op in gen.MUTATIONS.items():
            cs = gen.generate(only=op)
            self.assertTrue(cs)
            tool_bad = sum(ref_tool(gen.tool_line(c, name)) != ref_lean(gen.lean_term(c)) for c in cs)
            smt_bad = sum(ref_smt(gen.smt_term(c, name)) != ref_lean(gen.lean_term(c)) for c in cs)
            self.assertGreater(tool_bad, 0, name)
            self.assertGreater(smt_bad, 0, name)

    def test_digest_tracks_renderings(self):
        cs = gen.generate(only='ult')
        before = gen.cases_digest(cs)
        row = gen.OPS['ult']
        try:
            gen.OPS['ult'] = (row[0], 'cmp bvslt', 'bvslt')
            self.assertNotEqual(gen.cases_digest(cs), before)
        finally:
            gen.OPS['ult'] = row
        self.assertEqual(gen.cases_digest(cs), before)

    def test_oracles(self):
        self.assertEqual(gen.oracles('concat'), ['sea-expr-eval', 'z3'])
        self.assertEqual(gen.oracles('boolAnd'), ['z3'])
        self.assertEqual(gen.oracles('smulNoUnderflow'), ['z3'])
        self.assertEqual(gen.oracles('smulo'), ['sea-expr-eval', 'z3'])
        s = gen.summarize(gen.generate())
        self.assertEqual(s['smulo']['credits'], [])
        self.assertEqual(s['umulo']['credits'], [])
        self.assertIn('SeaM.Target.smulNoOverflow', s['smulNoOverflow']['credits'])
        self.assertEqual(set(gen.OPS), set(gen.summarize(gen.generate())))

    def test_exhaustive_and_edge_widths(self):
        s = gen.summarize(gen.generate())
        self.assertEqual(s['add']['cases_by_width']['4'], 256)
        self.assertEqual(s['ite']['cases_by_width']['3'], 2 * 64)
        self.assertEqual(s['extract']['cases_by_width']['4'], 10 * 16)
        self.assertEqual(set(s['add']['cases_by_width']), {'1', '2', '3', '4', '8', '32', '64'})
        self.assertEqual(s['boolAnd']['cases'], 4)

    def test_parsers_and_comparison(self):
        self.assertEqual(gen.parse_z3('true\n#b101\n#x0f\nfalse\n', 4), [1, 5, 15, 0])
        with self.assertRaises(ValueError):
            gen.parse_z3('(bvadd x y)', 1)
        with self.assertRaises(ValueError):
            gen.parse_values('1\n-1\n', 2, 'tool')
        cs = [gen.mk('add', [4], [1, 2]), gen.mk('boolNot', [], [1])]
        self.assertEqual(gen.spread_tool(cs, [3]), [3, None])
        with self.assertRaises(ValueError):
            gen.spread_tool(cs, [])
        with self.assertRaises(ValueError):
            gen.spread_tool(cs, [3, 4])
        self.assertEqual(gen.mismatches(cs, [3, 0], [3, None], [3, 0]), [])
        self.assertEqual(len(gen.mismatches(cs, [3, 0], [4, None], [3, 0])), 1)
        self.assertEqual(len(gen.mismatches(cs, [3, 0], [3, None], [3, 1])), 1)


@unittest.skipUnless(os.environ.get('SEA_EXPR_EVAL') and os.environ.get('SEA_Z3'),
                     'set SEA_EXPR_EVAL and SEA_Z3 to run the real tools')
class RealToolTests(unittest.TestCase):
    """A few cases through the real tools: the right convention agrees with
    Lean's (reference) values, each wrong one does not."""
    def run_tools(self, cs, mutation=None):
        tool = subprocess.run([os.environ['SEA_EXPR_EVAL']], input=gen.tool_input(cs, mutation),
                              text=True, capture_output=True, check=True).stdout
        z3 = subprocess.run([os.environ['SEA_Z3'], '-in'], input=gen.smt_input(cs, mutation),
                            text=True, capture_output=True, check=True).stdout
        return gen.parse_values(tool, len(cs), 'tool'), gen.parse_z3(z3, len(cs))

    def test_mutations_fail_on_real_tools(self):
        for name, op in gen.MUTATIONS.items():
            cs = [c for c in gen.generate(only=op) if gen.case_width(c) == 4]
            lean = [ref_lean(gen.lean_term(c)) for c in cs]
            self.assertEqual(self.run_tools(cs), (lean, lean))
            tool, z3 = self.run_tools(cs, name)
            self.assertNotEqual(tool, lean, name)
            self.assertNotEqual(z3, lean, name)


if __name__ == '__main__':
    unittest.main()
