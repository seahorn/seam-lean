-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.RangeIn

/-! Tests and a negative control for the circular range test. -/
namespace SeaM.Pointer.RangeInExamples

open SeaM.Pointer

example : circular 0 2 3 5 4 = 1 := by decide
example : circular 5 7 0 5 4 = 2 := by decide
example : circular 3 3 3 5 4 = 0 := by decide

/-- The arc of `[15, 16]` at `w = 4` wraps (residues 15 and 0): `-1`. -/
example : circular 15 16 1 1 4 = -1 := by decide

/-- Negative control: the wrap guard is needed. Without it the bottom test
`l ≥ nhi` (15 ≥ 1) would say Out, but `k = 16` (residue 0) is in a range of
length 1. -/
theorem wrap_guard_needed :
    (15 : Int) % 2 ^ 4 ≥ 1 ∧ (0 : Address 4) - 0 = BitVec.ofInt 4 16 ∧
      inRange (0 : Address 4) 1 0 := by
  decide

/-- The numeral of an exact difference `-1` at `w = 4` is `15`
(`diff_point_numeral`). -/
example : (15 : Address 4) - 0 = BitVec.ofNat 4 ((-1 : Int) % 2 ^ 4).toNat :=
  diff_point_numeral _ _ (k := -1) (by decide) ⟨Int.le_refl _, Int.le_refl _⟩

/-- Negative control: `kv` is the floor remainder of `lo`, not `lo` read as a
natural number. For `lo = -1` the difference is `15`, but `Int.toNat (-1) = 0`. -/
theorem point_numeral_needs_mod :
    (15 : Address 4) - 0 = BitVec.ofInt 4 (-1) ∧
      (15 : Address 4) - 0 ≠ BitVec.ofNat 4 (-1 : Int).toNat := by
  decide

/-- Negative control: `kv` is the difference only when the interval is one
point. With `[lo, hi] = [0, 1]` the difference `1` is not the numeral of `lo`. -/
theorem point_numeral_needs_point :
    (1 : Address 4) - 0 = BitVec.ofInt 4 1 ∧ (0 : Int) ≤ 1 ∧ (1 : Int) ≤ 1 ∧
      (1 : Address 4) - 0 ≠ BitVec.ofNat 4 ((0 : Int) % 2 ^ 4).toNat := by
  decide

end SeaM.Pointer.RangeInExamples
