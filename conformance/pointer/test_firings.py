# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import copy,unittest
from firings import summarize_firings

class FiringEnvelopeTests(unittest.TestCase):
    def setUp(self):
        term={'op':'bool','sort':'bool','value':True}
        self.data={'firings':[{'id':1,'rules':['ptr.load-resolve','cmp.refl'],
                     'lhs':term,'rhs':term,'premise':term}], 'firings_unexpressible':0}
    def test_counts_primary_rule_only(self):
        s=summarize_firings(self.data,0)
        self.assertEqual(s['rule_firings_observed'],{'ptr.load-resolve':1})
        self.assertEqual(s['expressible_rule_firings'],{'ptr.load-resolve':1})
    def test_unexpressible_is_not_expressible(self):
        self.data['firings'][0]={'id':1,'rules':['ptr.load-resolve'],'unexpressible':'unsupported'}
        self.data['firings_unexpressible']=1
        s=summarize_firings(self.data,3)
        self.assertEqual(s['expressible_rule_firings'],{})
        self.assertEqual(s['rule_firings_observed'],{'ptr.load-resolve':1})
    def test_status_disagreement(self):
        with self.assertRaises(ValueError):summarize_firings(self.data,3)
    def test_count_disagreement(self):
        self.data['firings_unexpressible']=1
        with self.assertRaises(ValueError):summarize_firings(self.data,0)
    def test_duplicate_id(self):
        self.data['firings'].append(copy.deepcopy(self.data['firings'][0]))
        with self.assertRaises(ValueError):summarize_firings(self.data,0)
    def test_missing_terms(self):
        del self.data['firings'][0]['premise']
        with self.assertRaises(ValueError):summarize_firings(self.data,0)

if __name__=='__main__':unittest.main()
