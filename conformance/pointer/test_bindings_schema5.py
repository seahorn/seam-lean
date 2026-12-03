# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Schema-5 segment bases in the conformance loader: a segment's twin is bound to its
fixed base, which must equal the address in the node; schema 3 is unchanged."""
import unittest
from run import bindings_for, layout_names, parse_lean

N = 8


def seg(name, addr, bits=N):
    return {'op': 'segment', 'sort': 'ptr', 'bits': bits, 'name': name, 'addr': addr}


def var(name):
    return {'op': 'var', 'sort': 'ptr', 'bits': N, 'name': name}


def data(sources, roots=(), schema=5, n=N):
    return {'schema': schema, 'address_bits': n, 'sources': list(sources), 'side': [], 'probes': [],
            'roots': [{'term': t} for t in roots]}


class SegmentSources(unittest.TestCase):
    def test_segment_source_binds_twin(self):
        d = data([{'fixed': '16', 'term': seg('obj.1', '16')}], [seg('obj.1', '16')])
        self.assertEqual(bindings_for(d, ''), {'obj.1': 16})
        d = data([{'fixed': '0x10000', 'term': seg('obj.1', '0x10000', 64)}], n=64)
        self.assertEqual(bindings_for(d, ''), {'obj.1': 65536})

    def test_var_source_for_segment_name(self):
        d = data([{'fixed': '16', 'term': var('obj.1')}], [seg('obj.1', '16')])
        self.assertEqual(bindings_for(d, ''), {'obj.1': 16})
        d = data([{'fixed': '17', 'term': var('obj.1')}], [seg('obj.1', '16')])
        with self.assertRaisesRegex(ValueError, 'differs from its segment address'):
            bindings_for(d, '')

    def test_site_var_for_segment_name_rejected(self):
        d = data([{'site': 0, 'term': var('obj.1')}], [seg('obj.1', '16')])
        with self.assertRaisesRegex(ValueError, 'segment twin obj.1 without a fixed base'):
            bindings_for(d, '0=16')

    def test_literal_segment_source(self):
        # A lane without SeaM (plain, simplify) places an object as fromInt(n)
        # in schema 5 too; beside segment nodes such a source is refused.
        lit = {'op': 'bv', 'sort': 'bv', 'bits': N, 'value': '16'}
        term = {'op': 'fromInt', 'sort': 'ptr', 'bits': N, 'args': [lit]}
        d = data([{'fixed': '16', 'term': term}])
        self.assertEqual(bindings_for(d, ''), {})
        self.assertEqual(bindings_for(dict(d, schema=3), ''), {})
        d = data([{'fixed': '16', 'term': term}], [seg('obj.1', '16')])
        with self.assertRaisesRegex(ValueError, 'literal segment source beside segment nodes'):
            bindings_for(d, '')

    def test_fixed_differs_from_address(self):
        for term in (seg('obj.1', '16'), var('obj.1')):
            with self.subTest(term=term['op']):
                d = data([{'fixed': '17', 'term': term}], [seg('obj.1', '16')])
                with self.assertRaisesRegex(ValueError, 'fixed base of obj.1 differs from its segment address'):
                    bindings_for(d, '')

    def test_segment_address_checked(self):
        d = data([{'fixed': '16', 'term': seg('obj.1', '16')}], [seg('obj.1', '17')])
        with self.assertRaisesRegex(ValueError, 'segment obj.1 has two addresses'):
            bindings_for(d, '')
        d = data([{'fixed': '16', 'term': seg('obj.1', '0x10')}])
        with self.assertRaisesRegex(ValueError, 'noncanonical numeral'):
            bindings_for(d, '')

    def test_segment_source_needs_fixed(self):
        d = data([{'site': 0, 'term': seg('obj.1', '16')}])
        with self.assertRaisesRegex(ValueError, 'segment source without a fixed base'):
            bindings_for(d, '0=16')

    def test_duplicate_segment_source(self):
        src = {'fixed': '16', 'term': seg('obj.1', '16')}
        with self.assertRaisesRegex(ValueError, 'invalid/duplicate source'):
            bindings_for(data([src, src]), '')
        with self.assertRaisesRegex(ValueError, 'invalid/duplicate source'):
            bindings_for(data([src, {'fixed': '16', 'term': var('obj.1')}]), '')

    def test_schema3_unchanged(self):
        # Schema 3 knows no segment node; a fixed source of one is still refused
        # as before, and segment addresses are not consulted.
        d = data([{'fixed': '16', 'term': seg('obj.1', '16')}], schema=3)
        with self.assertRaisesRegex(ValueError, 'invalid literal segment source'):
            bindings_for(d, '')
        d = data([{'fixed': '17', 'term': var('obj.1')}], [seg('obj.1', '16')], schema=3)
        self.assertEqual(bindings_for(d, ''), {'obj.1': 17})


class LayoutObservations(unittest.TestCase):
    def test_parse_layout_lines(self):
        self.assertEqual(parse_lean('side 0 true\nlayout 0 true\nlayout 1 false'),
                         {('side', 0): True, ('layout', 0): True, ('layout', 1): False})

    def test_layout_names(self):
        d = data([], [seg('obj.2', '40'), seg('obj.1', '16'), seg('obj.2', '40')])
        self.assertEqual(layout_names(d), {'obj.2': 40, 'obj.1': 16})


if __name__ == '__main__':
    unittest.main()
