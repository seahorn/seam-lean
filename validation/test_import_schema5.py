#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Schema 5 (the PTR_SEGMENT export) imports as its schema-3 form.

A schema-5 segment node `segment(obj.k, a)` becomes the atom of the twin
`var obj.k`, and the layout equation `ADDR(obj.k) = a`, which schema 5 no
longer puts in `side`, comes back as `layout<i>`, the term of
View.layoutFact, in a list `layouts` apart from the sides. Lean checks that
the schema-5 import is definitionally the schema-3 import (roots, layout facts
against the schema-3 sides) and evaluates both. Malformed segments fail
closed, and schema 3 keeps rejecting segment nodes.
"""
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import import_companion
import import_export

ROOT = Path(__file__).resolve().parents[1]
N = 8


def bv(v, w=N):
    return {'op': 'bv', 'sort': 'bv', 'bits': w, 'value': str(v)}


def var(name, sort='ptr', bits=N):
    t = {'op': 'var', 'sort': sort, 'name': name}
    if sort in ('ptr', 'bv'):
        t['bits'] = bits
    return t


def seg(name, addr, bits=N):
    return {'op': 'segment', 'sort': 'ptr', 'bits': bits, 'name': name, 'addr': addr}


def node(op, sort, args, **extra):
    t = {'op': op, 'sort': sort, 'args': args, **extra}
    if sort in ('bv', 'ptr') and 'bits' not in t:
        t['bits'] = N
    return t


def layout_eq(name, addr):
    """The schema-3 side equation ADDR(obj.k) = a."""
    return node('eq', 'bool', [node('addr', 'bv', [var(name)]), bv(addr)])


def roots(p1, p2):
    """Roots over two segments (or their twins) and a free pointer p."""
    return [node('index', 'ptr', [p1], indices=[], constant=3, byte_offset=0, flag='plain'),
            node('diff', 'bv', [p2, p1]),
            node('addr', 'bv', [node('index', 'ptr', [var('p')], indices=[], constant=1,
                                     byte_offset=0, flag='plain')])]


OTHER_SIDE = node('ule', 'bool', [node('addr', 'bv', [var('p')]), bv(200)])
SEGMENTS = (('obj.1', '16'), ('obj.2', '40'))
BINDINGS = {'obj.1': 16, 'obj.2': 40, 'p': 7}


def export(schema, terms, side):
    return dict(schema=schema, ainb=False, address_bits=N, side=side, probes=[],
                roots=[{'term': t, 'location': f'loc("r{i}")'} for i, t in enumerate(terms)])


def schema5():
    return export(5, roots(seg(*SEGMENTS[0]), seg(*SEGMENTS[1])), [OTHER_SIDE])


def schema3():
    return export(3, roots(var('obj.1'), var('obj.2')),
                  [OTHER_SIDE] + [layout_eq(*s) for s in SEGMENTS])


def body(source):
    """The source without its import lines, and those import lines."""
    lines = source.splitlines()
    return ([x for x in lines if not x.startswith('import ')],
            [x for x in lines if x.startswith('import ')])


def run_lean(sections, extra=()):
    """One Lean file with each (namespace, source) section; returns the
    observation lines printed per section."""
    imports, chunks = [], []
    for ns, source in sections:
        text, imp = body(source)
        imports += [i for i in imp if i not in imports]
        chunks += [f'#eval IO.println "== {ns}"', f'namespace {ns}', *text, f'end {ns}']
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / 'Schema5.lean'
        path.write_text('\n'.join(imports + chunks + list(extra)) + '\n')
        p = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=ROOT, text=True,
                           capture_output=True)
    if p.returncode:
        raise AssertionError(p.stdout + p.stderr)
    out, current = {}, None
    for line in p.stdout.splitlines():
        m = re.fullmatch(r'== (\w+)', line)
        if m:
            current = out.setdefault(m[1], {})
            continue
        m = re.fullmatch(r'(\w+) (\d+) (\d+|true|false)', line)
        if m and current is not None:
            v = m[3]
            current[m[1], int(m[2])] = (v == 'true') if v in ('true', 'false') else int(v)
    return out


class RawSchema5(unittest.TestCase):
    def test_equivalent_to_schema3(self):
        d5, d3 = schema5(), schema3()
        s5, kinds = import_export.translate(d5, BINDINGS, schema=5)
        self.assertIn('segment', kinds)
        s3, _ = import_export.translate(d3, BINDINGS, schema=3)
        wrong, _ = import_export.translate(d5, dict(BINDINGS, **{'obj.2': 41}), schema=5)
        # Definitional check: the schema-3 sides as roots, so both have aliases.
        r5 = import_export.translate(d5, BINDINGS, schema=5, definitions_only=True)[0]
        d3_roots = export(3, [r['term'] for r in d3['roots']] + d3['side'], [])
        r3 = import_export.translate(d3_roots, BINDINGS, schema=3, definitions_only=True)[0]
        k = len(d5['roots'])
        extra = [f'example : D5.importedRoot{i} = D3.importedRoot{i} := rfl' for i in range(k)]
        extra += [f'example : D5.layout{i} = D3.importedRoot{k + 1 + i} := rfl' for i in range(2)]
        extra += ['example : D5.layouts = [D3.importedRoot4, D3.importedRoot5] := rfl',
                  'example : D5.env = D3.env := rfl']
        out = run_lean([('S5', s5), ('S3', s3), ('Wrong', wrong), ('D5', r5), ('D3', r3)], extra)
        v5, v3 = out['S5'], out['S3']
        for i in range(k):
            for kind in ('result', 'model_erased', 'compiled'):
                self.assertEqual(v5[kind, i], v3[kind, i])
        self.assertEqual((v5['side', 0], v3['side', 0]), (True, True))
        self.assertNotIn(('side', 1), v5)
        for i in range(2):
            self.assertEqual((v5['layout', i], v3['side', 1 + i]), (True, True))
        # The layout fact reads the twin's binding: a wrong base falsifies it.
        self.assertEqual((out['Wrong']['layout', 0], out['Wrong']['layout', 1]), (True, False))

    def test_layout_list_apart_from_sides(self):
        source, _ = import_export.translate(schema5(), BINDINGS, schema=5)
        self.assertIn('def layout0 : Term 8 .bool := View.layoutFact 0 (BitVec.ofNat 8 16)', source)
        self.assertIn('def layout1 : Term 8 .bool := View.layoutFact 1 (BitVec.ofNat 8 40)', source)
        self.assertIn('def layouts : List (Term 8 .bool) := [layout0, layout1]', source)

    def test_symbolic_and_shared_atom(self):
        # Without bindings the twins stay free; a later var obj.1 shares the slot.
        d = schema5()
        d['roots'].append({'term': node('diff', 'bv', [var('obj.1'), seg('obj.1', '16')]),
                           'location': 'loc("x")'})
        em = import_export.TermEmitter(N, segments=True)
        for r in d['roots']:
            em.emit(r['term'])
        self.assertEqual({k: v[:2] for k, v in em.symbols.items()},
                         {'obj.1': (('ptr', None), 0), 'obj.2': (('ptr', None), 1),
                          'p': (('ptr', None), 2)})
        self.assertEqual(em.segments, {'obj.1': 16, 'obj.2': 40})


class RawRejections(unittest.TestCase):
    def reject(self, terms, pattern, side=()):
        with self.assertRaisesRegex(ValueError, pattern):
            import_export.translate(export(5, terms, list(side)), BINDINGS, schema=5)

    def test_two_addresses(self):
        self.reject([seg('obj.1', '16'), seg('obj.1', '17')], 'segment obj.1 has two addresses')
        # Also across roots and sides.
        self.reject([seg('obj.1', '16')], 'two addresses',
                    side=[node('eq', 'bool', [node('addr', 'bv', [seg('obj.1', '17')]), bv(1)])])

    def test_collision_with_other_sort(self):
        self.reject([seg('obj.1', '16'), var('obj.1', 'bv', 8)], 'symbol name collision')
        self.reject([var('obj.1', 'bv', 8), seg('obj.1', '16')], 'symbol name collision')
        self.reject([var('obj.1', 'memory'), seg('obj.1', '16')], 'symbol name collision')

    def test_address_numeral(self):
        for addr, pattern in (('0x10', 'noncanonical numeral'), ('016', 'noncanonical numeral'),
                              ('256', 'outside unsigned 8-bit'), ('-1', 'invalid numeral'),
                              ('0X10', 'invalid numeral'), (16, 'invalid numeral'), ('', 'invalid numeral')):
            with self.subTest(addr=addr):
                self.reject([seg('obj.1', addr)], pattern)

    def test_wide_address_numeral(self):
        d = dict(schema=5, ainb=False, address_bits=64, side=[], probes=[],
                 roots=[{'term': seg('obj.1', '0x10000', 64)}])
        source, _ = import_export.translate(d, {'obj.1': 65536}, schema=5)
        self.assertIn('View.layoutFact 0 (BitVec.ofNat 64 65536)', source)
        d['roots'][0]['term']['addr'] = '65536'
        with self.assertRaisesRegex(ValueError, 'noncanonical numeral'):
            import_export.translate(d, {'obj.1': 65536}, schema=5)

    def test_bits_mismatch(self):
        self.reject([seg('obj.1', '16', bits=16)], 'segment width differs from the address width')
        self.reject([seg('obj.1', '16', bits='8')], 'segment width differs from the address width')

    def test_malformed_node(self):
        t = seg('obj.1', '16')
        for change in ({'sort': 'bv'}, {'args': []}, {'value': '16'}):
            with self.subTest(change=change):
                self.reject([dict(t, **change)], 'invalid segment node')
        missing = dict(t)
        del missing['addr']
        self.reject([missing], 'invalid segment node')
        self.reject([dict(t, name='')], 'invalid segment name')

    def test_schema_selection(self):
        d5, d3 = schema5(), schema3()
        # Schema 3 (and 2) do not know segment nodes.
        with self.assertRaisesRegex(ValueError, 'unsupported node segment'):
            import_export.translate(dict(d5, schema=3), BINDINGS, schema=3)
        # The schema is asked for and must match the data; 4 is the CFG envelope.
        with self.assertRaisesRegex(ValueError, 'expected schema 2 without A-INB'):
            import_export.translate(d5, BINDINGS)
        with self.assertRaisesRegex(ValueError, 'expected schema 3 without A-INB'):
            import_export.translate(d5, BINDINGS, schema=3)
        with self.assertRaisesRegex(ValueError, 'expected schema 5 without A-INB'):
            import_export.translate(d3, BINDINGS, schema=5)
        with self.assertRaisesRegex(ValueError, 'unsupported raw schema'):
            import_export.translate(dict(d5, schema=4), BINDINGS, schema=4)


class Schema3Regression(unittest.TestCase):
    def test_schema3_has_no_layout_section(self):
        # Schema 3 output is that of schema 2 (same terms) and has no layout facts.
        d3 = schema3()
        s3, _ = import_export.translate(d3, BINDINGS, schema=3)
        s2, _ = import_export.translate(dict(d3, schema=2), BINDINGS)
        self.assertEqual(s3, s2)
        self.assertNotIn('layout', s3)
        self.assertEqual(body(s3)[1], ['import SeaM.Pointer.Syntax'])


def companion(schema, terms, side=(), keyed=(), sources=()):
    return dict(schema=schema, lane='raw-companion', ptr_companion='exact', ptr_mode='opaque',
                ainb=False, rewrite=False, erased_available=False, erased_roots=[],
                erased_side=[], address_bits=N, roots=[{'term': t} for t in terms],
                side=list(side), probes=[], sources=list(sources),
                keyed_sources=[{'term': {'op': 'var', 'sort': 'keyedMemory', 'name': k}}
                               for k in keyed])


def keyed_read(p):
    k = {'op': 'var', 'sort': 'keyedMemory', 'name': 'K'}
    return node('toBits', 'bv', [node('select', 'ptr', [k, p], bits=N)], bits=N)


class CompanionSchema5(unittest.TestCase):
    IMAGE = {'K': {'default': 5, 'cells': {'16': 9}}}

    def test_envelope_equivalent_to_schema3(self):
        t5 = roots(seg(*SEGMENTS[0]), seg(*SEGMENTS[1])) + [keyed_read(seg(*SEGMENTS[0]))]
        t3 = roots(var('obj.1'), var('obj.2')) + [keyed_read(var('obj.1'))]
        s5, _ = import_companion.translate(companion(5, t5, [OTHER_SIDE], ['K']), BINDINGS, self.IMAGE)
        s3, _ = import_companion.translate(
            companion(3, t3, [OTHER_SIDE] + [layout_eq(*s) for s in SEGMENTS], ['K']),
            BINDINGS, self.IMAGE)
        self.assertIn('def layouts : List (Term 8 .bool) := [layout0, layout1]', s5)
        out = run_lean([('C5', s5), ('C3', s3)])
        v5, v3 = out['C5'], out['C3']
        for i in range(len(t5)):
            for kind in ('result', 'result_compiled'):
                self.assertEqual(v5[kind, i], v3[kind, i])
        self.assertEqual(v5['result', 3], 9)
        for kind in ('side', 'side_compiled'):
            self.assertEqual((v5[kind, 0], v3[kind, 0]), (True, True))
            self.assertNotIn((kind, 1), v5)
        for i in range(2):
            for kind in ('layout', 'layout_compiled'):
                self.assertEqual((v5[kind, i], v3['side' + kind[6:], 1 + i]), (True, True))

    def test_companion_rejections(self):
        def reject(data, pattern):
            with self.assertRaisesRegex(ValueError, pattern):
                import_companion.translate(data, BINDINGS, {})
        reject(companion(4, [seg('obj.1', '16')]), 'invalid companion envelope: schema')
        reject(companion(3, [seg('obj.1', '16')]), 'unsupported node segment')
        # Sources are checked though not translated.
        source = {'fixed': '17', 'term': seg('obj.1', '17')}
        reject(companion(5, [seg('obj.1', '16')], sources=[source]), 'segment obj.1 has two addresses')
        reject(companion(5, [seg('obj.1', '16'), var('obj.1', 'bv', 8)]), 'symbol name collision')
        reject(companion(5, [var('obj.1', 'bv', 8), seg('obj.1', '16')]), 'symbol name collision')
        reject(companion(5, [seg('obj.1', '0x10')]), 'noncanonical numeral')
        reject(companion(5, [seg('obj.1', '16', bits=16)]), 'segment width differs')


if __name__ == '__main__':
    unittest.main()
