#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Gap marks on sites (closure/sitegap.py, sites.json `gap`): a mapped site may
carry a non-empty one-line reason; the ledger classes it as mapped and counts it."""
import sys, unittest
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'closure'))
import sitegap
import ledger

SITE = {'decides': 'd', 'anchor': 'a', 'theorems': ['SeaM.X.y']}


class Check(unittest.TestCase):
    def test_absent_and_good(self):
        self.assertIsNone(sitegap.check('f.cpp::g', SITE, True))
        self.assertIsNone(sitegap.check('f.cpp::g', dict(SITE, gap='why'), True))

    def test_fail_closed(self):
        for bad in ('', '  ', 3, None, 'a\nb'):
            self.assertIsNotNone(sitegap.check('f.cpp::g', dict(SITE, gap=bad), True), repr(bad))
        self.assertIn('not mapped', sitegap.check('f.cpp::g', dict(SITE, gap='why'), False))


class Ledger(unittest.TestCase):
    def test_gap_site_stays_mapped(self):
        self.assertEqual(ledger.site_class('f.cpp::g', dict(SITE, gap='why')), 'mapped')

    def test_ledger_rejects_empty_gap(self):
        with self.assertRaises(ledger.LedgerError):
            ledger.site_class('f.cpp::g', dict(SITE, gap=''))

    def test_ledger_rejects_gap_on_unmapped(self):
        with self.assertRaises(ledger.LedgerError):
            ledger.site_class('f.cpp::g', {'decides': 'd', 'anchor': 'a', 'gap': 'why'})


class Data(unittest.TestCase):
    def sites(self):
        import json
        return json.loads((HERE / 'closure/sites.json').read_text())['sites']

    def test_gap_sites_stay_mapped(self):
        for key, e in self.sites().items():
            if sitegap.has(e):
                self.assertIsNone(sitegap.check(key, e, True), key)
                self.assertEqual(ledger.site_class(key, e), 'mapped', key)

    def test_fold_site_closed_by_lost_facts(self):
        # The gap of the fold (the result sent without the facts a round lost)
        # closed when sea-mlir a8ea692 re-added them; LostRun.iff_readd covers it.
        e = self.sites()['lib/VC/FoldTopEqs.cpp::TopEqFolder::fold']
        self.assertFalse(sitegap.has(e))
        self.assertIn('SeaM.Boundary.FoldTop.LostRun.iff_readd', e['theorems'])
        self.assertEqual(ledger.site_class('lib/VC/FoldTopEqs.cpp::TopEqFolder::fold', e), 'mapped')

    def test_check_inb_discharges_closed_by_provenance_guard(self):
        # The job discharges the premises over metadata objects; SeaM reads
        # them over view bases. At sea-mlir 15538fc a decision reads a view
        # base only when it is the pointer's metadata provenance, so the gap
        # closed; view-provenance and the load-gain assumptions the job names
        # in under= stay carried by the obligation.
        key = 'tools/sea-vc/CheckInbJob.h::runJob[discharges]'
        e = self.sites()[key]
        self.assertFalse(sitegap.has(e))
        for name in ('view-provenance', 'ptr-meta-intact', 'ptr-int-copy-inb'):
            self.assertIn(name, e['obligation'])
        self.assertEqual(ledger.site_class(key, e), 'mapped')

if __name__ == '__main__':
    unittest.main()
