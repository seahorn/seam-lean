# SPDX-FileCopyrightText: 2026 The seam-lean Authors
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

"""The coverage gate's reading of the solver lane evidence (coverage.solver_credits)."""
import copy
import json
import tempfile
import unittest
from pathlib import Path

import coverage

SPEC = json.loads(coverage.DATA.read_text())['solver_evidence']
SUMMARY = json.loads((coverage.ROOT / SPEC['file']).read_text())
TARGET = ['SeaM.Target.' + c for c in
          ('var bool bv ite eq ne boolNe boolNot boolAnd boolOr boolImpl boolEq ult add sub mul '
           'bvAnd bvOr bvXor udiv sdiv urem srem shl lshr ashr sext zext ule ugt uge slt sle sgt sge '
           'umulNoOverflow smulNoOverflow smulNoUnderflow '
           'extract concat cast constMem select store').split()]
CTORS = {c: 'SeaM.Target' for c in TARGET}


def credits(summary):
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / 'summary.json'
        path.write_text(json.dumps(summary))
        return coverage.solver_credits(dict(SPEC, file=str(path)), CTORS, set(CTORS))


class SolverCreditTests(unittest.TestCase):
    def test_committed_evidence(self):
        got, errors = credits(SUMMARY)
        self.assertEqual(errors, [])
        self.assertEqual(got['SeaM.Target.concat'], ['sea-expr-eval', 'z3'])
        self.assertEqual(got['SeaM.Target.boolOr'], ['z3'])
        # the umulo / smulo encoding rows credit none of their inner constructors
        self.assertEqual(got['SeaM.Target.boolAnd'], ['z3'])
        self.assertEqual(got['SeaM.Target.boolNot'], ['z3'])
        self.assertEqual(got['SeaM.Target.sdiv'], ['sea-expr-eval', 'z3'])
        self.assertEqual(got['SeaM.Target.sext'], ['sea-expr-eval', 'z3'])
        self.assertNotIn('SeaM.Target.cast', got)
        self.assertEqual(got['SeaM.Target.umulNoOverflow'], ['z3'])
        self.assertEqual(got['SeaM.Target.smulNoOverflow'], ['z3'])
        self.assertEqual(got['SeaM.Target.smulNoUnderflow'], ['z3'])

    def test_failed_operator_is_not_credited(self):
        s = copy.deepcopy(SUMMARY)
        s['operators']['bvXor']['status'] = 'fail'
        got, errors = credits(s)
        self.assertNotIn('SeaM.Target.bvXor', got)
        self.assertTrue(errors)

    def test_stale_counts_fail(self):
        s = copy.deepcopy(SUMMARY)
        s['operators']['concat']['cases'] += 1
        _, errors = credits(s)
        self.assertTrue(any('rerun the solver lane' in e for e in errors))

    def test_claimed_oracle_must_match_generator(self):
        s = copy.deepcopy(SUMMARY)
        s['operators']['boolAnd']['oracles'] = ['sea-expr-eval', 'z3']
        _, errors = credits(s)
        self.assertTrue(errors)

    def test_unrejected_control_fails(self):
        s = copy.deepcopy(SUMMARY)
        s['controls']['concat-swapped']['rejected_by']['z3'] = 0
        _, errors = credits(s)
        self.assertTrue(any('concat-swapped' in e for e in errors))

    def test_changed_digest_fails(self):
        s = copy.deepcopy(SUMMARY)
        s['cases_sha256'] = '0' * 64
        _, errors = credits(s)
        self.assertTrue(any('digest' in e for e in errors))

    def test_encoding_row_cannot_credit(self):
        s = copy.deepcopy(SUMMARY)
        s['operators']['smulo']['credits'] = s['operators']['smulo']['lean_constructors']
        _, errors = credits(s)
        self.assertTrue(any('smulo' in e for e in errors))

    def test_missing_credits_field_fails(self):
        s = copy.deepcopy(SUMMARY)
        del s['operators']['add']['credits']
        got, errors = credits(s)
        self.assertTrue(errors)

    def test_missing_operator_fails(self):
        s = copy.deepcopy(SUMMARY)
        del s['operators']['ne']
        got, errors = credits(s)
        self.assertNotIn('SeaM.Target.ne', got)
        self.assertTrue(errors)


if __name__ == '__main__':
    unittest.main()
