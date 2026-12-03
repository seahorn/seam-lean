#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The mfill node: both importers translate it, Lean evaluates it.

sea-seam-export writes a fill of a byte memory as
`{op: mfill, sort: memory, args: [memory, dst], data: [b0, b1, ...]}` (sea-mlir
v0.6.1, tools/sea-seam-export/sea-seam-export.cpp:458-473). The raw importer
makes it `Term.mfill`, the erased importer `MapExpr.mfill`. Lean evaluates
reads through it (the raw term, its erasure and its compiled form), here on a
fill at a segment of a schema-5 export, and on a fill that wraps around the
address space. A node with empty data, data that does not fit the address
width, a byte outside 0..255, a missing or extra field, or a sort other than
memory fails closed.
"""
import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import import_erased
import import_export
from test_import_schema5 import N, bv, node, run_lean, seg, var

DATA = [0x11, 0x22, 0x33]


def mfill(mem, dst, data=DATA, **extra):
    return {'op': 'mfill', 'sort': 'memory', 'args': [mem, dst], 'data': data, **extra}


def at(p, k):
    return node('index', 'ptr', [p], indices=[], constant=k, byte_offset=0, flag='plain')


def select(m, a):
    return node('select', 'bv', [m, a], bits=8)


def wselect(m, a, k):
    return node('wselect', 'bv', [m, a], bits=8 * k, bytes=k, alignment=1)


def memory(cells):
    return {'default': 0, 'cells': {str(i): cells.get(i, 0) for i in range(2 ** N)}}


MEM = memory({19: 7, 254: 9})


def raw_export(dst, reads):
    return dict(schema=5, ainb=False, address_bits=N, side=[], probes=[],
                roots=[{'term': t, 'location': f'loc("r{i}")'} for i, t in enumerate(reads)])


class RawMfill(unittest.TestCase):
    def test_reads_at_a_segment(self):
        p = seg('obj.1', '16')
        m = mfill(var('M', 'memory'), p)
        reads = [select(m, at(p, 0)), select(m, at(p, 2)), select(m, at(p, 3)),
                 wselect(m, at(p, 1), 2), wselect(m, at(p, 2), 2)]
        source, kinds = import_export.translate(raw_export(p, reads), {'obj.1': 16, 'M': MEM},
                                                schema=5)
        self.assertIn('mfill', kinds)
        self.assertIn('.mfill', source)
        out = run_lean([('F', source)])['F']
        # data byte 0, data byte 2, the memory below (cell 19), bytes 1-2, byte 2 and cell 19
        expected = [0x11, 0x33, 7, 0x3322, 0x0733]
        for i, v in enumerate(expected):
            for kind in ('result', 'model_erased', 'compiled'):
                self.assertEqual(out[kind, i], v, (kind, i))
        self.assertEqual(out['layout', 0], True)

    def test_fill_wraps(self):
        # bytes at 254, 255 and 0
        p = var('p')
        m = mfill(var('M', 'memory'), p)
        reads = [select(m, at(p, k)) for k in (0, 1, 2, 3)] + [select(m, at(p, -1))]
        data = dict(raw_export(p, reads), schema=3)
        source, _ = import_export.translate(data, {'p': 254, 'M': MEM}, schema=3)
        out = run_lean([('W', source)])['W']
        for i, v in enumerate([0x11, 0x22, 0x33, 0, 0]):
            for kind in ('result', 'model_erased', 'compiled'):
                self.assertEqual(out[kind, i], v, (kind, i))

    def test_fails_closed(self):
        p = var('p')
        bad = [mfill(var('M', 'memory'), p, []),
               mfill(var('M', 'memory'), p, [0] * 2 ** N),
               mfill(var('M', 'memory'), p, [256]),
               mfill(var('M', 'memory'), p, [-1]),
               mfill(var('M', 'memory'), p, ['1']),
               mfill(var('M', 'memory'), p, [True]),
               mfill(var('M', 'memory'), p, 5),
               mfill(var('M', 'memory'), p, extra=1),
               {'op': 'mfill', 'sort': 'memory', 'args': [var('M', 'memory'), p]},
               dict(mfill(var('M', 'memory'), p), sort='bv', bits=8),
               dict(mfill(var('M', 'memory'), p), sort='bool'),
               dict(mfill(var('M', 'memory'), p), args=[var('M', 'memory')])]
        for t in bad:
            data = dict(raw_export(p, [select(t, p)]), schema=3)
            with self.assertRaisesRegex(ValueError, r'mfill|arity|args', msg=str(t)) as cm:
                import_export.translate(data, {'p': 1, 'M': MEM}, schema=3)
            self.assertNotRegex(str(cm.exception), 'unsupported node')

    def test_longest_fill(self):
        # 2^n - 1 bytes is the longest fill the verifier admits
        p = var('p')
        m = mfill(var('M', 'memory'), p, [5] * (2 ** N - 1))
        data = dict(raw_export(p, [select(m, at(p, 2 ** N - 2)), select(m, at(p, -1))]), schema=3)
        source, _ = import_export.translate(data, {'p': 3, 'M': MEM}, schema=3)
        out = run_lean([('L', source)])['L']
        self.assertEqual([out['result', 0], out['result', 1]], [5, 0])


class RealExport(unittest.TestCase):
    """sea-seam-export v0.6.1 (cfe9cc3), lane seam-inb0 with --firings, of sea-mlir's
    test/SeamExport/mfill.mlir: a fill of [1, 2, 3] at segment obj.s (address 8) over a
    zero memory, read at s + 1 and s + 3. `%m1` is the fill itself, a memory root."""
    def test_roots_and_firings(self):
        d = json.loads((Path(__file__).resolve().parent / 'mfill/seam-inb0.json').read_text())
        self.assertEqual((d['schema'], d['lane']), (5, 'seam-inb0'))
        b = import_export.collect_segments(d, d['address_bits'])
        source, kinds = import_export.translate(d, b, schema=5)
        self.assertIn('mfill', kinds)
        names = [r['name'] for r in d['roots']]
        out = run_lean([('R', source)])['R']
        for kind in ('result', 'model_erased', 'compiled'):
            self.assertEqual(out[kind, names.index('%r1')], 2)
            self.assertEqual(out[kind, names.index('%r3')], 0)
        rules = []
        for f in d['firings']:
            src, _ = import_export.translate(d, b, schema=5, firing=f)
            src += '\n#eval IO.println ("firing 0 " ++ toString (lhsJson.eval env == rhsJson.eval env))\n'
            self.assertIs(run_lean([('F', src)])['F']['firing', 0], True, f['rules'])
            rules.append(f['rules'][0])
        self.assertEqual(rules, ['row.mfill-hit', 'row.mfill-skip'])


class ErasedMfill(unittest.TestCase):
    def test_reads(self):
        m = mfill(var('M', 'memory'), bv(16))
        roots = [select(m, bv(k)) for k in (16, 18, 19)]
        data = dict(schema=1, ainb=False, address_bits=N, side=[], probes=[],
                    roots=[{'term': t} for t in roots])
        source, kinds = import_erased.translate(data, {'M': MEM})
        self.assertIn('mfill', kinds)
        out = run_lean([('E', source)])['E']
        self.assertEqual([out['result', i] for i in range(3)], [0x11, 0x33, 7])

    def test_fails_closed(self):
        for t in (mfill(var('M', 'memory'), bv(16), []), mfill(var('M', 'memory'), bv(16), [300])):
            data = dict(schema=1, ainb=False, address_bits=N, side=[], probes=[],
                        roots=[{'term': select(t, bv(16))}])
            with self.assertRaisesRegex(ValueError, 'mfill') as cm:
                import_erased.translate(data, {'M': MEM})
            self.assertNotRegex(str(cm.exception), 'unsupported node')


if __name__ == '__main__':
    unittest.main()
