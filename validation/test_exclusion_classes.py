# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""Exclusion classes (validation/closure/ledger.py): a reason string is a plain exclusion (the
name rewrites nothing); {"class": "known-gap", "reason", "gap"} is a rewrite with no Lean model,
counted on its own. Any other shape, an empty reason or gap, or a mapped label is an error."""
import json, sys, unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'closure'))
import ledger

GAP = {'class': 'known-gap', 'reason': 'a rewrite', 'gap': 'no model of it'}


class ExclusionClasses(unittest.TestCase):
    def test_split(self):
        plain, gap = ledger.exclusion_classes({'a.count': 'a counter', 'b.rw': GAP}, {})
        self.assertEqual(list(plain), ['a.count'])
        self.assertEqual(list(gap), ['b.rw'])

    def test_fail_closed(self):
        bad = [dict(GAP, gap=''), dict(GAP, gap='  '), dict(GAP, reason=''),
               dict(GAP, **{'class': 'other'}), {'class': 'known-gap', 'reason': 'r'},
               dict(GAP, extra='x'), '', 3]
        for why in bad:
            with self.subTest(why=why), self.assertRaises(ledger.LedgerError):
                ledger.exclusion_classes({'b.rw': why}, {})
        with self.assertRaises(ledger.LedgerError):
            ledger.exclusion_classes({'b.rw': GAP}, {'b.rw': {}})
        with self.assertRaises(ledger.LedgerError):
            ledger.exclusion_classes({'b.*': GAP}, {})
        ledger.exclusion_classes({'b.*': 'counters of b'}, {})

    def test_committed_known_gaps(self):
        """The known gaps are the pair-keyed shadow rules and the mgen rules; the mgen counter
        name and the box.set error are plain."""
        excl = json.loads((HERE / 'closure/exclusions.json').read_text())
        plain, gap = ledger.exclusion_classes(excl, {})
        shadow = {l for l in excl if l.startswith('shadow.key-')}
        self.assertEqual(len(shadow), 7)
        mgen = {'row.mgen-hit', 'row.mgen-skip', 'row.mgen-skip-unaligned', 'row.mgen',
                'row.mgen-split', 'mem.gen-const', 'mem.gen-aligned-shape', 'mem.gen-unaligned'}
        self.assertEqual(set(gap), shadow | mgen)
        for label in shadow:
            self.assertIn('pair-keyed shadow model', gap[label]['gap'], label)
        for label in mgen:
            self.assertIn('no model of the SeaM term mgen', gap[label]['gap'], label)
        self.assertIn('vc.box-set', plain)
        self.assertIn('mgen.t.', plain)


if __name__ == '__main__':
    unittest.main()
