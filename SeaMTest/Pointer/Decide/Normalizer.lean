-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Normalizer

/-! Checked runs of the modelled normalizers (`SeaM.Pointer.Decide.Normalizer`):
the product fold of `bv.ac` and the sum fold of the erased forms compute the
C++ results on small inputs. -/
namespace SeaM.Pointer.NormalizerExamples

/-- A product tree: the numerals fold into one, last (`x * 2 * 3 = x * 6`). -/
example : Term.acMul (n := 8) (fun _ => 0) (.mul (.mul (.var (.bv 8) 0) (.bv 2)) (.bv 3)) =
    .mul (.var (.bv 8) 0) (.bv 6) := by
  simp [Term.acMul, Term.mulFactors, AcOp.fold, Term.mulOp, Term.numOf]; rfl

/-- 0 absorbs: `x * 0 = 0`. -/
example : Term.acMul (n := 8) (fun _ => 0) (.mul (.var (.bv 8) 0) (.bv 0)) = .bv 0 := by
  simp [Term.acMul, Term.mulFactors, AcOp.fold, Term.mulOp, Term.numOf]; rfl

/-- 1 is dropped: `x * 1 = x` (`indexSummand` with stride 1). -/
example : Term.acMul (n := 8) (fun _ => 0) (.mul (.var (.bv 8) 0) (.bv 1)) = .var (.bv 8) 0 := by
  simp [Term.acMul, Term.mulFactors, AcOp.fold, Term.mulOp, Term.numOf]; rfl

/-- A sum: flattened, the numerals folded (`5 + 3 = 8`) and put last. -/
example : MapExpr.normSum (n := 8) (fun _ => 0)
    (.add (.add (.core (.var (.bv 8) 0)) (.core (.bv 5))) (.add (.core (.bv 3)) (.core (.var (.bv 8) 1)))) =
    .add (.add (.core (.var (.bv 8) 0)) (.core (.var (.bv 8) 1))) (.core (.bv 8)) := by
  simp [MapExpr.normSum, MapExpr.addends, AcOp.fold, MapExpr.addOp, MapExpr.numOf]
  rfl

end SeaM.Pointer.NormalizerExamples
