#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The erased importer checks Boolean sorts for and, or, not, implies and
Boolean eq/ne, and maps each to its own MapExpr constructor."""
import sys, unittest
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import import_erased


def b(v):
    return {'op': 'bool', 'sort': 'bool', 'value': v}


def bv(v):
    return {'op': 'bv', 'sort': 'bv', 'bits': 8, 'value': str(v)}


def run(term):
    data = dict(schema=1, ainb=False, address_bits=8, roots=[{'term': term}], side=[], probes=[])
    return import_erased.translate(data, {})


class BoolSorts(unittest.TestCase):
    def test_accepts_well_sorted(self):
        for op in ('and', 'or'):
            run(dict(op=op, sort='bool', args=[b(True), b(False), b(True)]))
        run(dict(op='not', sort='bool', args=[b(True)]))

    def test_native_constructors(self):
        for op, ctor in (('implies', 'boolImpl'), ('eq', 'boolEq'), ('ne', 'boolNe')):
            text, _ = run(dict(op=op, sort='bool', args=[b(True), b(False)]))
            self.assertIn(f'(.{ctor} t0 t1)', text)
        for op, ctor in (('umul_no_overflow', 'umulNoOverflow'), ('smul_no_overflow', 'smulNoOverflow'),
                         ('smul_no_underflow', 'smulNoUnderflow')):
            text, _ = run(dict(op=op, sort='bool', args=[bv(3), bv(5)]))
            self.assertIn(f'(.{ctor} t0 t1)', text)

    def test_rejects_malformed_new_operators(self):
        for t in (dict(op='implies', sort='bool', args=[b(True), bv(1)]),
                  dict(op='implies', sort='bool', args=[b(True)]),
                  dict(op='ne', sort='bool', args=[b(True), bv(1)]),
                  dict(op='umul_no_overflow', sort='bool', args=[b(True), b(True)]),
                  dict(op='smul_no_overflow', sort='bv', bits=8, args=[bv(1), bv(1)])):
            with self.subTest(t=t), self.assertRaises(ValueError):
                run(t)

    def test_rejects_bv_operand(self):
        for op in ('and', 'or'):
            with self.assertRaises(ValueError):
                run(dict(op=op, sort='bool', args=[b(True), bv(1)]))

    def test_rejects_bv_sorted_not(self):
        with self.assertRaises(ValueError):
            run(dict(op='not', sort='bv', bits=8, args=[b(True)]))
        with self.assertRaises(ValueError):
            run(dict(op='not', sort='bool', args=[bv(1)]))


if __name__ == '__main__':
    unittest.main()
