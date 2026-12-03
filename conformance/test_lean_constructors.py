#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Unit tests for lean_constructors.py on the real importers' output."""
import importlib.util
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from lean_constructors import observation_constructors  # noqa: E402


def importer(name):
    spec = importlib.util.spec_from_file_location(name, HERE.parent / 'validation' / f'{name}.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


BV = lambda v: {'op': 'bv', 'sort': 'bv', 'bits': 8, 'value': v}  # noqa: E731
X = {'op': 'var', 'sort': 'bv', 'bits': 8, 'name': 'x'}
P = {'op': 'var', 'sort': 'ptr', 'bits': 8, 'name': 'p'}
MEM = {'op': 'var', 'sort': 'memory', 'name': 'm'}
IMAGE = {'default': 0, 'cells': {str(a): 0 for a in range(256)}}


class RawLane(unittest.TestCase):
    def setUp(self):
        smap = {'op': 'smap', 'sort': 'memory', 'args': [MEM, P],
                'entries': [{'offset': '1', 'value': BV(7)}]}
        root = {'op': 'select', 'sort': 'bv', 'bits': 8, 'args': [smap, P]}
        side = {'op': 'ult', 'sort': 'bool', 'args': [X, BV(3)]}
        self.data = {'schema': 2, 'ainb': False, 'address_bits': 8,
                     'roots': [{'term': root, 'location': 'loc("r")'},
                               {'term': {'op': 'add', 'sort': 'bv', 'bits': 8, 'args': [X, BV(1)]},
                                'location': 'loc("s")'}],
                     'side': [side], 'probes': []}
        self.text, _ = importer('import_export').translate(self.data, {'x': 1, 'p': 2, 'm': IMAGE})

    def test_roots_and_sides_apart(self):
        got = observation_constructors(self.text, 'SeaM.Pointer.Term', ['loc("r")', 'loc("s")'])
        T = 'SeaM.Pointer.Term.'
        self.assertEqual(got['roots']['loc("r")'],
                         sorted([T + 'select', T + 'smap', T + 'var', T + 'bv',
                                 'SeaM.Pointer.Entries.cons', 'SeaM.Pointer.Entries.nil']))
        self.assertEqual(got['roots']['loc("s")'], sorted([T + 'add', T + 'var', T + 'bv']))
        self.assertEqual(got['other'], sorted([T + 'ult', T + 'var', T + 'bv']))


class RawLaneShapes(unittest.TestCase):
    T = 'SeaM.Pointer.Term.'

    def roots(self, root, bindings):
        data = {'schema': 2, 'ainb': False, 'address_bits': 8,
                'roots': [{'term': root, 'location': 'loc("r")'}], 'side': [], 'probes': []}
        text, _ = importer('import_export').translate(data, bindings)
        return observation_constructors(text, 'SeaM.Pointer.Term', ['loc("r")'])['roots']['loc("r")']

    def test_variable_sort_is_not_a_constructor(self):
        # The sort argument `(.var (.bv 8) 0)` must not count as Term.bv.
        root = {'op': 'add', 'sort': 'bv', 'bits': 8, 'args': [X, X]}
        self.assertEqual(self.roots(root, {'x': 1}), [self.T + 'add', self.T + 'var'])

    def test_index_flag_and_list(self):
        root = {'op': 'index', 'sort': 'ptr', 'bits': 8, 'args': [P], 'flag': 'nuw',
                'indices': [{'stride': 4, 'value': X}], 'constant': 0, 'byte_offset': 0}
        got = self.roots(root, {'x': 1, 'p': 2})
        for c in ('SeaM.Pointer.IndexFlag.nuw', 'SeaM.Pointer.Indices.cons', 'SeaM.Pointer.Indices.nil',
                  self.T + 'index'):
            self.assertIn(c, got)


class ErasedLane(unittest.TestCase):
    def test_core_leaves_are_expr(self):
        root = {'op': 'mul', 'sort': 'bv', 'bits': 8, 'args': [BV(2), X]}
        data = {'schema': 1, 'ainb': False, 'address_bits': 8,
                'roots': [{'term': root, 'location': 'loc("e")'}], 'side': [], 'probes': []}
        text, _ = importer('import_erased').translate(data, {'x': 5})
        got = observation_constructors(text, 'SeaM.MapExpr', ['loc("e")'])
        self.assertEqual(got['roots']['loc("e")'],
                         ['SeaM.Expr.bv', 'SeaM.MapExpr.core', 'SeaM.MapExpr.mul'])
        self.assertEqual(got['other'], [])


if __name__ == '__main__':
    unittest.main()
