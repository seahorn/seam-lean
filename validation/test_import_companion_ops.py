#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The companion importer accepts every scalar operator of the main importer.

Scalar-only subtrees go through import_export's TermEmitter; Lean evaluates
each root as a CompanionExpr and through CompanionExpr.compile, and both values
must equal a Python reference written from the SMT-LIB definitions. A keyed
read under `implies` maps to CompanionExpr.boolImpl; another operator over a
keyed read fails closed.
"""
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import import_companion

ROOT = Path(__file__).resolve().parents[1]
N = 8


def bv(v, w=4):
    return {'op': 'bv', 'sort': 'bv', 'bits': w, 'value': str(v)}


def b(v):
    return {'op': 'bool', 'sort': 'bool', 'value': v}


def node(op, sort, args, **extra):
    t = {'op': op, 'sort': sort, 'args': args, **extra}
    if sort == 'bv' and 'bits' not in t:
        t['bits'] = 4
    return t


def mask(w):
    return (1 << w) - 1


def signed(v, w):
    return v - (1 << w) if v >> (w - 1) & 1 else v


def udiv(x, y, w):
    return mask(w) if y == 0 else x // y


def urem(x, y, w):
    return x if y == 0 else x % y


def sdiv(x, y, w):
    q = udiv(abs(signed(x, w)) & mask(w), abs(signed(y, w)) & mask(w), w)
    return (q if (signed(x, w) < 0) == (signed(y, w) < 0) else -q) & mask(w)


def srem(x, y, w):
    r = urem(abs(signed(x, w)) & mask(w), abs(signed(y, w)) & mask(w), w)
    return (-r if signed(x, w) < 0 else r) & mask(w)


A, B = 9, 13  # -7 and -3 at width 4
BV2 = {'add': (A + B) & 15, 'sub': (A - B) & 15, 'mul': (A * B) & 15,
       'udiv': udiv(A, B, 4), 'sdiv': sdiv(A, B, 4), 'urem': urem(A, B, 4), 'srem': srem(A, B, 4),
       'bvand': A & B, 'bvor': A | B, 'bvxor': A ^ B, 'shl': 0, 'lshr': 0,
       'ashr': 15}  # shift amount 13 is at or above the width
CMP = {'eq': A == B, 'ne': A != B, 'ult': A < B, 'ule': A <= B, 'ugt': A > B, 'uge': A >= B,
       'slt': signed(A, 4) < signed(B, 4), 'sle': signed(A, 4) <= signed(B, 4),
       'sgt': signed(A, 4) > signed(B, 4), 'sge': signed(A, 4) >= signed(B, 4),
       'umul_no_overflow': A * B < 16,
       'smul_no_overflow': signed(A, 4) * signed(B, 4) <= 7,     # 21: above the range
       'smul_no_underflow': signed(A, 4) * signed(B, 4) >= -8}


def scalar_roots():
    """(term, expected value) for one instance of every scalar export operator."""
    out = [(node(op, 'bv', [bv(A), bv(B)]), v) for op, v in BV2.items()]
    out += [(node(op, 'bool', [bv(A), bv(B)]), v) for op, v in CMP.items()]
    # INT_MIN * -1 and max * max
    out += [(node('smul_no_overflow', 'bool', [bv(8), bv(15)]), False),
            (node('smul_no_underflow', 'bool', [bv(8), bv(15)]), True),
            (node('umul_no_overflow', 'bool', [bv(15), bv(15)]), False)]
    out += [(node('zext', 'bv', [bv(A)], bits=7), A),
            (node('sext', 'bv', [bv(A)], bits=7), A | 0b1110000),
            (node('extract', 'bv', [bv(A)], bits=2, start=1, length=2), (A >> 1) & 3),
            (node('concat', 'bv', [bv(A), bv(B)], bits=8), A << 4 | B)]
    for x in (False, True):
        for y in (False, True):
            out += [(node('implies', 'bool', [b(x), b(y)]), (not x) or y),
                    (node('eq', 'bool', [b(x), b(y)]), x == y),
                    (node('ne', 'bool', [b(x), b(y)]), x != y),
                    (node('and', 'bool', [b(x), b(y), b(True)]), x and y),
                    (node('or', 'bool', [b(x), b(y), b(False)]), x or y)]
        out.append((node('not', 'bool', [b(x)]), not x))
    return out


def envelope(roots, keyed=()):
    return dict(schema=3, lane='raw-companion', ptr_companion='exact', ptr_mode='opaque',
                ainb=False, rewrite=False, erased_available=False, erased_roots=[], erased_side=[],
                address_bits=N, roots=[{'term': t} for t in roots], side=[], probes=[], sources=[],
                keyed_sources=[{'term': {'op': 'var', 'sort': 'keyedMemory', 'name': k}} for k in keyed])


def run_lean(source):
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / 'CompanionOps.lean'
        path.write_text(source)
        p = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=ROOT, text=True,
                           capture_output=True)
    if p.returncode:
        raise AssertionError(p.stdout + p.stderr)
    values = {}
    # Other output lines are linter warnings about the generated source.
    for line in p.stdout.splitlines():
        m = re.fullmatch(r'(result|result_compiled) (\d+) (\d+|true|false)', line)
        if not m:
            continue
        if (m[1], int(m[2])) in values:
            raise AssertionError('duplicate observation: ' + line)
        v = m[3]
        values[m[1], int(m[2])] = (v == 'true') if v in ('true', 'false') else int(v)
    return values


class CompanionScalarOps(unittest.TestCase):
    def test_every_scalar_operator(self):
        cases = scalar_roots()
        source, kinds = import_companion.translate(envelope([t for t, _ in cases]), {}, {})
        for t, _ in cases:
            self.assertIn(t['op'], kinds)
        values = run_lean(source)
        for i, (t, want) in enumerate(cases):
            with self.subTest(op=t['op'], i=i):
                self.assertEqual(values['result', i], want)
                self.assertEqual(values['result_compiled', i], want)

    def keyed_read(self):
        k = {'op': 'var', 'sort': 'keyedMemory', 'name': 'K'}
        p = {'op': 'var', 'sort': 'ptr', 'bits': N, 'name': 'p'}
        read = node('select', 'ptr', [k, p], bits=N)
        return node('toBits', 'bv', [read], bits=N)

    def test_implies_over_a_keyed_read(self):
        guard = node('eq', 'bool', [self.keyed_read(), bv(5, N)])
        roots = [node('implies', 'bool', [guard, b(False)]),
                 node('implies', 'bool', [guard, b(True)])]
        source, _ = import_companion.translate(envelope(roots, ['K']), {'p': 3},
                                               {'K': {'default': 5, 'cells': {}}})
        self.assertIn('(.boolImpl ', source)
        self.assertNotIn('(.boolean (.bool true))', source)
        values = run_lean(source)
        self.assertEqual((values['result', 0], values['result_compiled', 0]), (False, False))
        self.assertEqual((values['result', 1], values['result_compiled', 1]), (True, True))

    def test_other_operators_over_a_keyed_read_fail_closed(self):
        for op in ('ule', 'umul_no_overflow'):
            t = node(op, 'bool', [self.keyed_read(), bv(5, N)])
            with self.subTest(op=op), self.assertRaises(ValueError):
                import_companion.translate(envelope([t], ['K']), {'p': 3},
                                           {'K': {'default': 5, 'cells': {}}})


if __name__ == '__main__':
    unittest.main()
