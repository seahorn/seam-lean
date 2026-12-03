-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Scalar.Slice

/-! Extension views use existing concat, extract and ITE syntax.
The parameter is the number of added high bits, so narrowing is unrepresentable. -/
namespace SeaM.Pointer.Term

def zeroExtendBy {n w : Nat} (extra : Nat) (x : Term n (.bv w)) :
    Term n (.bv (extra+w)) :=
  .concat (.bv (0 : BitVec extra)) x

/-- For width zero the extracted bit is zero, matching BitVec.msb = false. -/
def signBit {n w : Nat} (x : Term n (.bv w)) : Term n .bool :=
  .eq (.extract (w-1) 1 x) (.bv 1)

def signExtendBy {n w : Nat} (extra : Nat) (x : Term n (.bv w)) :
    Term n (.bv (extra+w)) :=
  .concat (.ite (signBit x) (.bv (BitVec.allOnes extra)) (.bv 0)) x

theorem signBit_eval {n w : Nat} (x : Term n (.bv w)) (ρ : Environment n) :
    (signBit x).eval ρ = (x.eval ρ).msb := by
  change ((x.eval ρ).extractLsb' (w-1) 1 == 1) = (x.eval ρ).msb
  exact (BitVec.getLsbD_eq_extractLsb' (x.eval ρ) (w-1)).symm.trans
    (BitVec.msb_eq_getLsbD_last (x.eval ρ)).symm

theorem zeroExtendBy_eval {n w : Nat} (extra : Nat) (x : Term n (.bv w))
    (ρ : Environment n) :
    (zeroExtendBy extra x).eval ρ = (x.eval ρ).setWidth (extra+w) := by
  rw [BitVec.setWidth_eq_append (by omega)]
  simp [zeroExtendBy, Term.eval]

theorem signExtendBy_eval {n w : Nat} (extra : Nat) (x : Term n (.bv w))
    (ρ : Environment n) :
    (signExtendBy extra x).eval ρ = (x.eval ρ).signExtend (extra+w) := by
  change (if (signBit x).eval ρ then BitVec.allOnes extra else 0) ++ x.eval ρ = _
  rw [signBit_eval]
  ext i hi
  cases hs : (x.eval ρ).msb <;>
    simp [BitVec.getElem_append, BitVec.getElem_signExtend, hs]

theorem zeroExtendBy_literal {n w : Nat} (extra : Nat) (x : BitVec w) :
    ObsEquiv (fun _ => True) (zeroExtendBy extra (.bv x) : Term n (.bv (extra+w)))
      (.bv (x.setWidth (extra+w))) := by
  intro ρ _
  exact zeroExtendBy_eval extra (.bv x) ρ

theorem signExtendBy_literal {n w : Nat} (extra : Nat) (x : BitVec w) :
    ObsEquiv (fun _ => True) (signExtendBy extra (.bv x) : Term n (.bv (extra+w)))
      (.bv (x.signExtend (extra+w))) := by
  intro ρ _
  exact signExtendBy_eval extra (.bv x) ρ

theorem zeroExtendBy_zero {n w : Nat} (x : Term n (.bv w)) :
    ObsEquiv (fun _ => True) (.cast (by omega) (zeroExtendBy 0 x)) x := by
  intro ρ _
  simp [observe, Term.eval, zeroExtendBy]

theorem signExtendBy_zero {n w : Nat} (x : Term n (.bv w)) :
    ObsEquiv (fun _ => True) (.cast (by omega) (signExtendBy 0 x)) x := by
  intro ρ _
  simp [observe, Term.eval, signExtendBy]

theorem zeroExtendBy_low_bits {n w : Nat} (extra : Nat) (x : Term n (.bv w)) :
    ObsEquiv (fun _ => True) (.extract 0 w (zeroExtendBy extra x)) x := by
  intro ρ _
  exact BitVec.extractLsb'_append_eq_right

theorem signExtendBy_low_bits {n w : Nat} (extra : Nat) (x : Term n (.bv w)) :
    ObsEquiv (fun _ => True) (.extract 0 w (signExtendBy extra x)) x := by
  intro ρ _
  exact BitVec.extractLsb'_append_eq_right

/-- This includes the sign edge: extending 0x80 to sixteen bits. -/
theorem signed_unsigned_differ :
    (128 : BitVec 8).signExtend 16 = 65408 ∧
      (128 : BitVec 8).setWidth 16 = 128 := by decide

theorem empty_source_extensions (extra : Nat) (x : BitVec 0) :
    x.setWidth extra = 0 ∧ x.signExtend extra = 0 := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by simp [BitVec.eq_nil x])]
  simp [BitVec.eq_nil x]

end SeaM.Pointer.Term
