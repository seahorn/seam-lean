-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.ArmUses

/-! Tests and negative controls for the ARM model (sea-mlir cfe9cc3,
`include/sea/Expr/AddrRangeMap.hh`). -/
namespace SeaM.Pointer.ArmExamples

open SeaM.Pointer.Arm

/-- Two bases at one address (16), and one base at 250. -/
def e16 : Arm.Env 8 := ⟨fun _ => 16, fun _ => 0, fun _ => true, fun _ => 0⟩
def e250 : Arm.Env 8 := ⟨fun _ => 250, fun _ => 0, fun _ => true, fun _ => 0⟩

/-- `obj.0 + 5 + ite(c, 3, 7)` at 8 bits: `{#0: [8, 12]}`. -/
example : (alpha 8 (.add (.add (.base 0) (.num 5)) (.ite 0 (.num 3) (.num 7)))).map.hasRange = true := by
  decide

/-- A numeral is its signed residue: `200` at 8 bits is the point `-56`. -/
example : findE none (match (alpha 8 (.num 200)).map with | .ents es => es | .top => []) =
    some (.rng (-56) (-56)) := by decide

/-- Overflow gives top (`x.arm.add-overflow`): `obj.0 + 100 + 100` at 8 bits
has a top interval, not `[200, 200]` (outside the signed range) nor a wrapped
`[-56, -56]`. -/
example : findE (some 0)
    (match (alpha 8 (.add (.add (.base 0) (.num 100)) (.num 100))).map with
      | .ents es => es | .top => []) = some .top := by decide

/-- base + base is top. -/
example : (alpha 8 (.add (.base 0) (.base 1))).map.isTop = true := by decide

/-- An absolute entry is never apart from a base (`:425-426`). -/
example : (AMap.disjoint 8 true (fun _ => true) (alpha 8 (.leaf 0)).map
    (alpha 8 (.base 0)).map).1 = false := by decide

/-- Same base, intervals apart: no premise. -/
example : AMap.disjoint 8 true (fun _ => true) (alpha 8 (.add (.base 0) (.num 4))).map
    (alpha 8 (.base 0)).map = (true, false, false) := by decide

/-- Two bases: A-SEP (`usedCrossBase`). -/
example : AMap.disjoint 8 true (fun _ => true) (alpha 8 (.base 0)).map
    (alpha 8 (.base 1)).map = (true, true, false) := by decide

/-- Without `crossBase` two bases are not apart. -/
example : (AMap.disjoint 8 false (fun _ => true) (alpha 8 (.base 0)).map
    (alpha 8 (.base 1)).map).1 = false := by decide

/-- Negative control: the A-SEP disjunct of `disjoint_sound` is needed. Two
bases may have the same address value (nothing but A-SEP separates them). -/
theorem cross_base_needs_asep :
    AMap.disjoint 8 true (fun _ => true) (alpha 8 (.base 0)).map (alpha 8 (.base 1)).map =
      (true, true, false) ∧
    (ATerm.base 0).eval e16 =
    (ATerm.base 1).eval e16 := by
  decide

/-- Negative control: the signed-range invariant is what makes intervals that
do not meet name different residues. `[0, 0]` and `[256, 256]` do not meet,
yet both hold of the offset `0` at 8 bits; ARM never builds the second (the
overflow check of `add` gives top). -/
theorem interval_invariant_needed :
    Rng.Holds 8 (.rng 0 0) 0 ∧ Rng.Holds 8 (.rng 256 256) 0 ∧
      Rng.meet 8 (.rng 0 0) (.rng 256 256) = .bot ∧ ¬ Rng.WF 8 (.rng 256 256) :=
  ⟨⟨0, by decide, by decide, by decide⟩, ⟨256, by decide, by decide, by decide⟩, by decide,
    by simp [Rng.WF, smax]⟩

/-- The sum of two in-range bounds can leave the signed range: `100 + 100`
at 8 bits does not fit, so `add` gives top (the integer bound 200 would break
the invariant; its residue reads as `-56`). -/
theorem overflow_check_needed :
    Rng.fits 8 (100 + 100) = false ∧
    (BitVec.ofInt 8 200).toInt = -56 := by decide

/-- The per-entry claim on a concrete environment. -/
example : Claim e250
    (alpha 8 (.add (.base 0) (.num 10))).map
    (prov e250 (.add (.base 0) (.num 10)))
    ((ATerm.add (.base 0) (.num 10)).eval
      e250) :=
  alpha_claim _ _

end SeaM.Pointer.ArmExamples
