-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.BvRange

/-! Examples and negative controls for the structural ranges
(`SeaM.Boundary.Linear.BvRange`, sea-mlir cfe9cc3 `BvRanges::repr`).

The examples show the decider with the structural ranges deciding a pair with
no range hypothesis, once with the unsigned table and once where only the
representative table works. Each negative control takes a plausible wrong
rule and shows a concrete instance where it misses the value: udiv by zero
read as zero, a product by a numeral reduced modulo `2^w` but read as an
integer, an ite that takes one branch, and a sign extension read unsigned. -/
namespace SeaMTest.BvRange
open SeaM.Boundary.Linear SeaM.Boundary.Linear.BvRange

def none4 : Values 4 := fun _ => none
def none8 : Values 8 := fun _ => none

theorem none8_holds (ρ : IEnv 8) : ValuesHold none8 ρ := by intro a v h; cases h

/-! ## The unsigned pass

`ite c 0 100` against `200` at 8 bits. The ite has different numerals on its
branches, so its linear form is the ite as one atom. Its range is the hull
`[0, 100]`, the difference lies in `[-200, -100]`, and the unsplit forms are
never equal. Without ranges the unsplit forms are not decided. -/

def tIte : Idx 8 := .ite 0 (.num 0) (.num 100)

example : reprRange none8 tIte = (0, 100) := by decide
example : intervalCheck (unsignedRanges none8) (lin none8 tIte) (lin none8 (.num 200)) = true := by
  decide
example : intervalCheck (fun _ => none) (lin none8 tIte) (lin none8 (.num 200)) = false := by
  decide

theorem ite_never_unsigned : NeverByRepr 4 none8 tIte (.num 200) :=
  Or.inl (Or.inl (intervalCheck_cert _ _ _ (by decide)))

/-- End to end, with no range hypothesis. -/
example (ρ : IEnv 8) : tIte.eval ρ ≠ (Idx.num 200 : Idx 8).eval ρ :=
  neverByRepr_sound 4 none8 _ _ ite_never_unsigned ρ (none8_holds ρ)

/-! ## The signed pass

`ite c 250 3` against `10` at 8 bits. The numeral `250` is read as `-6`, so
the ite's representative lies in `[-6, 3]` and the difference in
`[-16, -7]`: never equal. The unsigned range of the ite is the full
`[0, 255]` (`[-6, 3]` straddles a multiple of `256`), and the unsigned pass
keeps the pair. -/

def tSigned : Idx 8 := .ite 0 (.num 250) (.num 3)

example : reprRange none8 tSigned = (-6, 3) := by decide
example : unsignedRange none8 tSigned = (0, 255) := by decide
example : intervalCheck (reprRanges none8) (lin none8 tSigned) (lin none8 (.num 10)) = true := by
  decide
example : intervalCheck (unsignedRanges none8) (lin none8 tSigned) (lin none8 (.num 10)) = false := by
  decide

theorem ite_never_signed : NeverByRepr 4 none8 tSigned (.num 10) :=
  Or.inl (Or.inr (intervalCheck_cert _ _ _ (by decide)))

example (ρ : IEnv 8) : tSigned.eval ρ ≠ (Idx.num 10 : Idx 8).eval ρ :=
  neverByRepr_sound 4 none8 _ _ ite_never_signed ρ (none8_holds ρ)

/-! ## A representative outside both windows

`ite c (100 + 100) 0` at 8 bits: the sum's representative is `200`, the hull
is `[0, 200]`. In the model with `c` true the value is `200#8`, whose `toInt`
is `-56`. So the representative table does not hold for the `toInt` reading
(`RangesHold`), only for representatives (`RepHold`). -/

def tWide : Idx 8 := .ite 0 (.add (.num 100) (.num 100)) (.num 0)
-- `wide := 0`: no term here has an operand of another width.
def ρTrue : IEnv 8 := { atoms := fun _ => 0, conds := fun _ => true, wide := fun _ _ => 0 }

example : reprRange none8 tWide = (0, 200) := by decide
example : (tWide.eval ρTrue).toInt = -56 := by decide

theorem reprRanges_not_rangesHold : ¬ RangesHold (reprRanges none8) ρTrue := by
  intro h
  have := h tWide _ rfl
  revert this
  unfold Range.Holds Range.read
  decide

example : RepHold (reprRanges none8) ρTrue := repHold_reprRanges none8 ρTrue (none8_holds ρTrue)

/-! ## Control: udiv by zero read as zero

SMT-LIB gives `x udiv 0 = ~0` (`BitVec.smtUDiv`); Lean's own `/` gives `0`.
A rule built on the second reading bounds `x udiv d` by `x` when `d` may be
`0`. At 4 bits, `5 udiv 0 = 15`, above that bound. The C++ rule gives the full
range there. -/

/-- The wrong rule: `x udiv 0 = 0`, so the quotient is at most `x`. -/
def udivRangeAsZero (xlo xhi dlo dhi : Nat) : Nat × Nat :=
  if dlo = 0 then (0, xhi) else (xlo / dhi, xhi / dlo)

example : (5#4).smtUDiv 0#4 = 15#4 := by decide
example : 5#4 / 0#4 = 0#4 := by decide
example : ¬ ((5#4).smtUDiv 0#4).toNat ≤ (udivRangeAsZero 5 5 0 0).2 := by decide
example : ((5#4).smtUDiv 0#4).toNat ≤ (udivRange 4 5 5 0 0).2 := by decide

/-! ## Control: a product by a numeral reduced modulo `2^w`

`3 · ite(c₀, 0, ite(c₁, 4, 6))` at 4 bits. The ite lies in `[0, 6]`; the C++
takes the integer product of the representatives, `[0, 18]`, and clamps it to
the full range `[0, 15]`. In the model with `c₀` false and `c₁` true the value
is `12`, inside. A rule that reduces each end of the product modulo `2^w` and
reads the result as an integer gives `[0, 2]`: not empty, yet no integer in it
agrees with `12` modulo `16`. -/

def tMulIte : Idx 4 := .ite 0 (.num 0) (.ite 1 (.num 4) (.num 6))
def tMul : Idx 4 := .mul (.num 3) tMulIte
-- `wide := 0`: no term here has an operand of another width.
def ρMul : IEnv 4 := { atoms := fun _ => 0, conds := fun c => c == 1, wide := fun _ _ => 0 }

/-- The wrong rule: each end of the product reduced modulo `2^w`. -/
def mulReducedRange (n : Nat) (k : Int) (r : Int × Int) : Int × Int :=
  ((k * r.1) % 2 ^ n, (k * r.2) % 2 ^ n)

example : reprRange none4 tMulIte = (0, 6) := by decide
example : reprRange none4 tMul = (0, 15) := by decide
example : tMul.eval ρMul = 12#4 := by decide
example : (reprRange none4 tMul).1 ≤ ((tMul.eval ρMul).toNat : Int) ∧
    ((tMul.eval ρMul).toNat : Int) ≤ (reprRange none4 tMul).2 := by decide
example : mulReducedRange 4 3 (reprRange none4 tMulIte) = (0, 2) := by decide

theorem mulReduced_misses :
    ¬ HoldsRep (mulReducedRange 4 3 (reprRange none4 tMulIte)) (tMul.eval ρMul) := by
  have e : mulReducedRange 4 3 (reprRange none4 tMulIte) = (0, 2) := by decide
  rw [e]
  rintro ⟨x, hx, h₁, h₂⟩
  simp only at h₁ h₂
  have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases this with rfl | rfl | rfl <;> revert hx <;> decide

/-! ## Control: an ite that takes one branch

`ite(c, 1, 2)` at 4 bits. A rule that takes the range of the then-branch
only gives `[1, 1]`; in the model with `c` false the value is `2`, and no
integer in `[1, 1]` represents it. The hull is `[1, 2]`. -/

def tIte12 : Idx 4 := .ite 0 (.num 1) (.num 2)
-- `wide := 0`: no term here has an operand of another width.
def ρFalse : IEnv 4 := { atoms := fun _ => 0, conds := fun _ => false, wide := fun _ _ => 0 }

example : reprRange none4 tIte12 = (1, 2) := by decide
example : reprRange none4 (.num 1 : Idx 4) = (1, 1) := by decide

theorem iteOneBranch_misses : ¬ HoldsRep (reprRange none4 (.num 1 : Idx 4)) (tIte12.eval ρFalse) := by
  have e : reprRange none4 (.num 1 : Idx 4) = (1, 1) := by decide
  rw [e]
  rintro ⟨x, hx, h₁, h₂⟩
  simp only at h₁ h₂
  have : x = 1 := by omega
  subst this
  revert hx
  decide

/-! ## Control: a sign extension read unsigned

`sext(8#4)` to 8 bits. The operand's unsigned range is `[8, 8]`, at least
`2^3`, so the C++ rule gives the signed range `[-8, -8]`. The result is
`248#8`: its signed value `-8` lies in the range, its unsigned value `248`
does not. A table that reads this range unsigned does not hold, and neither
does the zext rule (the operand's unsigned range `[8, 8]`) read signed. -/

example : (8#4).signExtend 8 = 248#8 := by decide
example : sextRange 4 8 8 = (-8, -8) := by decide
example : (Range.mk true (-8) (-8)).Holds ((8#4).signExtend 8) := by
  unfold Range.Holds Range.read; decide
example : ¬ (Range.mk false (-8) (-8)).Holds ((8#4).signExtend 8) := by
  unfold Range.Holds Range.read; decide
example : ¬ (8 ≤ ((8#4).signExtend 8).toInt) := by decide

end SeaMTest.BvRange
