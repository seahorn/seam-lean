#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The view-provenance assumption (closure/assumptions.json): every mapped
label whose reading consumes or creates a provenance, or whose gap is a
PROVENANCE one, must carry it, and the ledger fails closed on one that does
not. Its exception, a pointer rebuilt from loaded bytes (ptr.load-resolve),
is stated by name: every load-resolve row carries ptr-meta-intact and
ptr-int-copy-inb, and the ledger fails closed on one that does not."""
import json, sys, unittest
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'closure'))
import ledger


def load_with(edit):
    """ledger.load, with `edit` applied to a copy of theorem-map.json."""
    real = ledger.load

    def load(path):
        doc = real(path)
        if path == 'validation/closure/theorem-map.json':
            doc = json.loads(json.dumps(doc))
            edit(doc)
        return doc
    return load


class ViewProvenance(unittest.TestCase):
    def mapping(self):
        return json.loads((HERE / 'closure/theorem-map.json').read_text())

    def test_rows(self):
        rows = ledger.provenance_rows(self.mapping())
        for label in ('cmp.diff-base', 'arm.skip-diff-base', 'cmp.size0-vacuous', 'ptr.overlap.decided',
                      'premise.a-sep', 'premise.a-null', 'ptr.load-resolve', 'sub.same-base'):
            self.assertIn(label, rows)

    def test_carried(self):
        m = self.mapping()
        for label in ledger.provenance_rows(m) + ['ite.same']:
            self.assertIn('view-provenance', m[label].get('obligation', ''), label)

    def strip_fails(self, label, edit=None, name='view-provenance'):
        def strip(m):
            e = m[label]
            e['obligation'] = e['obligation'].replace(name, 'the view')
            if edit:
                edit(e)
        old = ledger.load
        ledger.load = load_with(strip)
        try:
            with self.assertRaisesRegex(ledger.LedgerError, label.replace('.', r'\.') + '.*' + name):
                ledger.chapter()
        finally:
            ledger.load = old

    def test_fail_closed(self):
        self.strip_fails('cmp.diff-base')

    def test_fail_closed_provenance_gap(self):
        # A PROVENANCE gap alone makes a row a provenance row, even with a
        # reading that neither consumes nor creates prov.
        def provenance_gap(e):
            e['reading'] = {'keeps': {'prov': ['SeaM.Pointer.Readings.ite_same_int']}}
            e['parity'] = dict(e['parity'], gap='PROVENANCE: test')
        self.strip_fails('ite.same', provenance_gap)

    def test_fail_closed_ite_same_named(self):
        # ite.same keeps prov (no consumes / creates, no PROVENANCE gap) and
        # still carries view-provenance by name.
        self.strip_fails('ite.same')

    def test_ite_same_guarded(self):
        # At sea-mlir 15538fc ite.same needs one canonical form and the access
        # guard: no PROVENANCE gap, no created provenance, the guard theorem cited.
        e = self.mapping()['ite.same']
        self.assertFalse(e['parity'].get('gap', '').startswith('PROVENANCE'))
        self.assertNotIn('creates', e['reading'])
        self.assertTrue(e['reading']['loses']['int']['reaches'])
        self.assertIn('SeaM.Pointer.Object.IteSameCanonExamples.iteSame_canon_ne', e['theorems'])
        self.assertIn('SeaM.Pointer.Object.sim_ite_same_then_canon', e['theorems'])
        self.assertIn('view-provenance', e['obligation'])

    def test_ite_same_prov_check(self):
        # At sea-mlir 59f16cb ite.same also needs prov(t) == prov(e): the row
        # cites the Lean side of that check (one canonical form, one provO),
        # keeps prov by it, and the refusal counter is an exclusion.
        e = self.mapping()['ite.same']
        self.assertIn('SeaM.Pointer.Object.provO_eq_of_canon', e['theorems'])
        self.assertIn('SeaM.Pointer.Object.provO_eq_of_canon', e['reading']['keeps']['prov'])
        excl = json.loads((HERE / 'closure/exclusions.json').read_text())
        self.assertIn('ite.same-prov-refused', excl)

    def test_ite_same_nested_check(self):
        # At sea-mlir 2563aae ite.same also needs one canonKeepSums form (canon
        # without canonSum's equation): the obligation names its refusal, the
        # row cites the per-leaf Lean condition (provLe_of_canon) as a kept prov
        # reading, no longer rests on the 59f16cb reading, and the refusal
        # counter is an exclusion.
        e = self.mapping()['ite.same']
        self.assertIn('ite.same-prov-nested-refused', e['obligation'])
        self.assertIn('SeaM.Pointer.Object.provLe_of_canon', e['reading']['keeps']['prov'])
        self.assertIn('canonKeepSums', e['obligation'])
        self.assertNotIn('rests on a reading', e['obligation'])
        excl = json.loads((HERE / 'closure/exclusions.json').read_text())
        self.assertIn('ite.same-prov-nested-refused', excl)

    def test_const_array_reads(self):
        # sea-mlir 2563aae reads a const array as its value (row.const-array,
        # wide.const-array) and refuses a value with a pointer marker.
        m = self.mapping()
        self.assertIn('SeaM.Pointer.Term.select_constMem', m['row.const-array']['theorems'])
        self.assertIn('SeaM.Pointer.Term.wselect_constMem', m['wide.const-array']['theorems'])
        for label in ('row.const-array', 'wide.const-array'):
            self.assertIn('constArrayCell', m[label]['obligation'], label)
        excl = json.loads((HERE / 'closure/exclusions.json').read_text())
        self.assertIn('row.const-array-ptr-refused', excl)

    def test_load_const_mem_fold(self):
        # At sea-mlir 7d234d2 the sea.load folder of a sea.mem.const folds only
        # a constant value: it creates no provenance, so its row is equal (the
        # value equations cited), with no PROVENANCE gap, and is no provenance row.
        m = self.mapping()
        fold = m['canon.fold.load-const-mem']
        self.assertIn('equal', fold['parity'])
        self.assertNotIn('gap', fold['parity'])
        self.assertNotIn('creates', fold.get('reading') or {})
        self.assertNotIn('canon.fold.load-const-mem', ledger.provenance_rows(m))
        for thm in ('SeaM.Pointer.Term.select_constMem', 'SeaM.Pointer.Term.wselect_constMem'):
            self.assertIn(thm, fold['theorems'])

    def test_load_gain_rows(self):
        m = self.mapping()
        rows = ledger.load_gain_rows(m)
        self.assertIn('ptr.load-resolve', rows)
        self.assertEqual(rows, sorted(l for l in m if l.startswith('ptr.load-resolve')))
        for label in rows:
            for name in ledger.LOAD_GAIN:
                self.assertIn(name, m[label]['obligation'], label)
            self.assertNotIn('Unsound', m[label]['parity'].get('gap', ''), label)

    def test_fail_closed_load_gain(self):
        for name in ('ptr-meta-intact', 'ptr-int-copy-inb'):
            self.strip_fails('ptr.load-resolve-concat', name=name)

    def test_chapter_passes(self):
        ledger.chapter()


if __name__ == '__main__':
    unittest.main()
