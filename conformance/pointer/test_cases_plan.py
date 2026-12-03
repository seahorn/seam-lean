# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The suite plan: the scalar fixtures run at the pin (conformance/pin.json); a fixture
listed past the pin is a planned skip unless SEAM_EXPORT_NODES=1; the scalar
fixtures do not move the indices of earlier cases."""
import unittest

import cases


def stems(plan):
    return {case.stem for _, case, *_ in plan}


class PlanTests(unittest.TestCase):
    def setUp(self):
        self.saved = cases.RUN_PAST_PIN, cases.PAST_PIN

    def tearDown(self):
        cases.RUN_PAST_PIN, cases.PAST_PIN = self.saved

    def test_scalar_fixtures_run_at_the_pin(self):
        cases.RUN_PAST_PIN = False
        self.assertTrue({'scalar-ops', 'bool-ops', 'mul-overflow'} <= stems(cases.planned_runs()))
        self.assertEqual({cases.refusal(case, lane, bits) for _, case, _, lane, bits in cases.planned_skips()},
                         {'vc.wide-access'})

    def test_past_pin_fixtures_are_skips_at_the_pin(self):
        cases.PAST_PIN = {'scalar-ops': 'validation.export', 'mul-overflow': 'vc.intrinsic'}
        cases.RUN_PAST_PIN = False
        self.assertFalse({'scalar-ops', 'mul-overflow'} & stems(cases.planned_runs()))
        self.assertIn('bool-ops', stems(cases.planned_runs()))
        reasons = {(case.stem, cases.refusal(case, lane, bits))
                   for _, case, _, lane, bits in cases.planned_skips()}
        self.assertIn(('scalar-ops', 'validation.export'), reasons)
        self.assertIn(('mul-overflow', 'vc.intrinsic'), reasons)
        self.assertIn(('wide-wrap', 'vc.wide-access'), reasons)

    def test_past_pin_fixtures_run_on_request(self):
        cases.PAST_PIN = {'scalar-ops': 'validation.export', 'mul-overflow': 'vc.intrinsic'}
        cases.RUN_PAST_PIN = True
        self.assertTrue({'scalar-ops', 'bool-ops', 'mul-overflow'} <= stems(cases.planned_runs()))
        self.assertEqual({cases.refusal(case, lane, bits) for _, case, _, lane, bits in cases.planned_skips()},
                         {'vc.wide-access'})

    def test_scalar_fixtures_follow_the_earlier_cases(self):
        first = next(i for i, (case, _, _) in enumerate(cases.cases)
                     if case.stem in ('scalar-ops', 'bool-ops', 'mul-overflow'))
        self.assertEqual(first, 40)
        self.assertTrue(all(case.stem in ('scalar-ops', 'bool-ops', 'mul-overflow')
                            for case, _, _ in cases.cases[first:]))


if __name__ == '__main__':
    unittest.main()
