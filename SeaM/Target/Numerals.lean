-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.Comparison

/-! # `eq.bvnum`: an equality of two numerals

C++ `CompareRewriteRule` (sea-mlir cfe9cc3,
`include/sea/Expr/ExprRewriteRules.hh:61-88`): two numerals of one width `w`
compare equal iff their values are equal modulo `2^w` (floor remainder, so a
negative numeral means `2^w - |v|`). A numeral `v` is the bit-vector
`BitVec.ofInt w v`. Numerals of different widths are left alone (no rewrite,
no claim). -/
namespace SeaM.Target

theorem ofInt_eq_iff_emod {w : Nat} (l r : Int) :
    BitVec.ofInt w l = BitVec.ofInt w r ↔ l % 2 ^ w = r % 2 ^ w := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofInt] at this
    have hp : (0 : Int) < 2 ^ w := by
      have := Nat.two_pow_pos w
      have h2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
      omega
    have h2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
    rw [h2] at this
    have a := Int.emod_nonneg l (by omega : (2 : Int) ^ w ≠ 0)
    have b := Int.emod_nonneg r (by omega : (2 : Int) ^ w ≠ 0)
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt]
    have h2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
    rw [h2, h]

theorem eq_bvnum {n w : Nat} (l r : Int) :
    Equiv (fun _ => True)
      (.eq (.bv (BitVec.ofInt w l)) (.bv (BitVec.ofInt w r)) : Target n .bool)
      (.bool (decide (l % 2 ^ w = r % 2 ^ w))) := by
  intro ρ hp
  rw [eq_literals _ _ ρ hp]
  simp only [Target.eval]
  apply Bool.eq_iff_iff.mpr
  simp [ofInt_eq_iff_emod]

end SeaM.Target
