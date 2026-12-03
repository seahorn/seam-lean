-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Congruent

/-! Tests and negative controls for the residue certificates
(`congruentStarts`, `incongruent`) and `zeroLow` (8-bit addresses). -/
namespace SeaM.Pointer.CongruentExamples

open SeaM.Pointer

abbrev p : Term 8 .ptr := .var .ptr 0
abbrev x : Term 8 (.bv 8) := .var (.bv 8) 1
abbrev y : Term 8 (.bv 8) := .var (.bv 8) 2
abbrev z : Term 8 (.bv 8) := .var (.bv 8) 3

/-- Names: a variable by its sort and name, everything else one name (only
variables occur as atoms below). -/
def nm : Names 8 where
  atom a := match a.s, a.t with
    | .ptr, .var _ k => 2 * k + 1
    | _, .var _ k => 2 * k
    | _, _ => 1000
  cond _ := 0

/-- `p + 8x + 1` vs `p + 8y` (the header's example): the base cancels, the
coefficients have 3 trailing zeros, the numeral difference none. -/
example : incongruent nm id 4 (Term.index p (.cons x 8 .nil) 1 0 .plain)
    (Term.index p (.cons y 8 .nil) 0 0 .plain) = true := by decide

/-- `p + 8x` vs `p + 8y + 8`: the numerals differ by a multiple of 8, so no
answer (and they meet at `x = y + 1`). -/
example : incongruent nm id 4 (Term.index p (.cons x 8 .nil) 0 0 .plain)
    (Term.index p (.cons y 8 .nil) 8 0 .plain) = false := by decide

/-- No variable part left: `incongruent` leaves it to `cancelDiff`. -/
example : incongruent nm id 4 (Term.index p .nil 1 0 .plain) (Term.index p .nil 0 0 .plain) = false := by
  decide

/-- W-ROW-CONGRUENT: `p + 8x + 4` and `p + 8y` are congruent mod 4, not mod 8. -/
example : congruentStarts nm id 4 (Term.index p (.cons x 8 .nil) 4 0 .plain)
    (Term.index p (.cons y 8 .nil) 0 0 .plain) 4 = true := by decide
example : congruentStarts nm id 4 (Term.index p (.cons x 8 .nil) 4 0 .plain)
    (Term.index p (.cons y 8 .nil) 0 0 .plain) 8 = false := by decide
/-- Widths that are not powers of two, or wider than the address space, are refused. -/
example : congruentStarts nm id 4 p p 6 = false := by decide
example : congruentStarts (n := 2) ⟨fun _ => 0, fun _ => 0⟩ id 4 (Term.var .ptr 0 : Term 2 .ptr)
    (Term.var .ptr 0) 8 = false := by decide

/-- Names that merge two different atoms (`y` named as `x`). -/
def badNm : Names 8 where
  atom a := match a.t with
    | .var _ 2 => 2
    | .var _ k => 2 * k
    | _ => 1000
  cond _ := 0

/-- The environment of the counterexample: `x = 0`, `y = 1`, `z = 0`. -/
def mergedEnv : Environment 8
  | .bv w, 2 => BitVec.ofNat w 1
  | .bv w, _ => BitVec.ofNat w 0
  | .bool, _ => false
  | .ptr, _ => fromRaw 0
  | .memory, _ => fun _ => 0

/-- **Negative control: the residue test needs one name per value**
(`Names.Sound`). With `y` named as `x`, `x + 2z + 1` vs `y` leaves only `2z`:
`t = 1`, the numeral 1 is odd, and `incongruent` answers "never equal"; but in
`mergedEnv` (`x = 0, z = 0, y = 1`) the two are equal. The C++ names an atom by
its node. -/
theorem merged_names_wrong :
    incongruent badNm id 4 (Term.add (.add x (.mul (.bv 2#8) z)) (.bv 1#8)) y = true ∧
      (Term.add (.add x (.mul (.bv 2#8) z)) (.bv 1#8)).eval mergedEnv = y.eval mergedEnv := by
  constructor <;> decide

/-- `badNm` is not sound: `x` and `y` share a name and differ in `mergedEnv`. -/
theorem badNm_not_sound : ¬ badNm.Sound := by
  intro h
  have := h.1 ⟨_, x⟩ ⟨_, y⟩ rfl mergedEnv
  revert this
  decide

/-! ### `zeroLow` -/

open SeaM.Target in
/-- `24 * x` has 3 low zero bits; `24 * x = 7` is false (`bv.eq.low-zero`). -/
example : zeroLow 3 (Target.mul (.bv (24#8)) (.var (.bv 8) 0) : Target 8 (.bv 8)) = 3 := by decide

open SeaM.Target in
example : Equiv (fun _ => True) (.eq (Target.mul (.bv (24#8)) (.var (.bv 8) 0) : Target 8 (.bv 8))
    (.bv 7#8)) (.bool false) :=
  eq_zeroLow _ 3 _ _ (by decide)

open SeaM.Target in
/-- The depth bound: at depth 0 only a numeral is counted. -/
example : zeroLow 0 (Target.mul (.bv (24#8)) (.var (.bv 8) 0) : Target 8 (.bv 8)) = 0 := by decide

open SeaM.Target in
/-- The product's count saturates at the width: `16 * 16 = 0` at 8 bits. -/
example : zeroLow 1 (Target.mul (.bv (16#8)) (.bv 16#8) : Target 8 (.bv 8)) = 8 := by decide

/-- `tz` of 0 is the width (`LeafDecider::tz`). -/
example : tzb (0#8) = 8 := by decide
example : tzb (40#8) = 3 := by decide

end SeaM.Pointer.CongruentExamples
