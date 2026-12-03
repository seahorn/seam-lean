-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.Bv

/-! Canonical erased-target scalar equations. -/
namespace SeaM.Target

def zeroExtendBy {n w : Nat} (extra : Nat) (x : Target n (.bv w)) :
    Target n (.bv (extra+w)) :=
  .concat (.bv (0 : BitVec extra)) x

/-- For width zero the extracted bit is zero, matching BitVec.msb = false. -/
def signBit {n w : Nat} (x : Target n (.bv w)) : Target n .bool :=
  .eq (.extract (w-1) 1 x) (.bv 1)

def signExtendBy {n w : Nat} (extra : Nat) (x : Target n (.bv w)) :
    Target n (.bv (extra+w)) :=
  .concat (.ite (signBit x) (.bv (BitVec.allOnes extra)) (.bv 0)) x

theorem signBit_eval {n w : Nat} (x : Target n (.bv w)) (ρ : Env n) :
    (signBit x).eval ρ = (x.eval ρ).msb := by
  change ((x.eval ρ).extractLsb' (w-1) 1 == 1) = (x.eval ρ).msb
  exact (BitVec.getLsbD_eq_extractLsb' (x.eval ρ) (w-1)).symm.trans
    (BitVec.msb_eq_getLsbD_last (x.eval ρ)).symm

theorem zeroExtendBy_eval {n w : Nat} (extra : Nat) (x : Target n (.bv w))
    (ρ : Env n) :
    (zeroExtendBy extra x).eval ρ = (x.eval ρ).setWidth (extra+w) := by
  rw [BitVec.setWidth_eq_append (by omega)]
  simp [zeroExtendBy, Target.eval]

theorem signExtendBy_eval {n w : Nat} (extra : Nat) (x : Target n (.bv w))
    (ρ : Env n) :
    (signExtendBy extra x).eval ρ = (x.eval ρ).signExtend (extra+w) := by
  change (if (signBit x).eval ρ then BitVec.allOnes extra else 0) ++ x.eval ρ = _
  rw [signBit_eval]
  ext i hi
  cases hs : (x.eval ρ).msb <;>
    simp [BitVec.getElem_append, BitVec.getElem_signExtend, hs]

theorem zeroExtendBy_literal {n w : Nat} (extra : Nat) (x : BitVec w) :
    Equiv (fun _ => True) (zeroExtendBy extra (.bv x) : Target n (.bv (extra+w)))
      (.bv (x.setWidth (extra+w))) := by
  intro ρ _
  exact zeroExtendBy_eval extra (.bv x) ρ

theorem signExtendBy_literal {n w : Nat} (extra : Nat) (x : BitVec w) :
    Equiv (fun _ => True) (signExtendBy extra (.bv x) : Target n (.bv (extra+w)))
      (.bv (x.signExtend (extra+w))) := by
  intro ρ _
  exact signExtendBy_eval extra (.bv x) ρ

theorem zeroExtendBy_zero {n w : Nat} (x : Target n (.bv w)) :
    Equiv (fun _ => True) (.cast (by omega) (zeroExtendBy 0 x)) x := by
  intro ρ _
  simp [Target.eval, zeroExtendBy]

theorem signExtendBy_zero {n w : Nat} (x : Target n (.bv w)) :
    Equiv (fun _ => True) (.cast (by omega) (signExtendBy 0 x)) x := by
  intro ρ _
  simp [Target.eval, signExtendBy]

theorem zeroExtendBy_low_bits {n w : Nat} (extra : Nat) (x : Target n (.bv w)) :
    Equiv (fun _ => True) (.extract 0 w (zeroExtendBy extra x)) x := by
  intro ρ _
  exact BitVec.extractLsb'_append_eq_right

theorem signExtendBy_low_bits {n w : Nat} (extra : Nat) (x : Target n (.bv w)) :
    Equiv (fun _ => True) (.extract 0 w (signExtendBy extra x)) x := by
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

/-- The import-facing form carries production's target-width invariant. -/
def zeroExtendTo {n w : Nat} (target : Nat) (h : w ≤ target) (x : Target n (.bv w)) :
    Target n (.bv target) := .cast (by omega) (zeroExtendBy (target-w) x)

def signExtendTo {n w : Nat} (target : Nat) (h : w ≤ target) (x : Target n (.bv w)) :
    Target n (.bv target) := .cast (by omega) (signExtendBy (target-w) x)

theorem zeroExtendTo_eval {n w : Nat} (target : Nat) (h : w ≤ target)
    (x : Target n (.bv w)) (ρ : Env n) :
    (zeroExtendTo target h x).eval ρ = (x.eval ρ).setWidth target := by
  simp only [zeroExtendTo, Target.eval, zeroExtendBy_eval]
  simp

theorem signExtendTo_eval {n w : Nat} (target : Nat) (h : w ≤ target)
    (x : Target n (.bv w)) (ρ : Env n) :
    (signExtendTo target h x).eval ρ = (x.eval ρ).signExtend target := by
  simp only [signExtendTo, Target.eval, signExtendBy_eval]
  ext i hi
  simp [BitVec.getElem_cast, BitVec.getElem_signExtend]

theorem zeroExtendTo_literal {n w : Nat} (target : Nat) (h : w ≤ target) (x : BitVec w) :
    Equiv (fun _ => True) (zeroExtendTo target h (.bv x) : Target n (.bv target))
      (.bv (x.setWidth target)) := by
  intro ρ _
  exact zeroExtendTo_eval target h (.bv x) ρ

theorem signExtendTo_literal {n w : Nat} (target : Nat) (h : w ≤ target) (x : BitVec w) :
    Equiv (fun _ => True) (signExtendTo target h (.bv x) : Target n (.bv target))
      (.bv (x.signExtend target)) := by
  intro ρ _
  exact signExtendTo_eval target h (.bv x) ρ

/-- bv.zext.num over the native constructor: zero extension of a literal by
`k` bits is the literal at the wider width. sea-mlir's rule
(`include/sea/Expr/BvRules.hh:158-178` at cfe9cc3) fires on a numeral of
width at least 1 and a target width at least as wide; this holds at every width. -/
theorem zext_literal {n w : Nat} (k : Nat) (x : BitVec w) :
    Equiv (fun _ => True) (.zext k (.bv x) : Target n (.bv (w + k)))
      (.bv (x.setWidth (w + k))) := by
  intro ρ _
  rfl

/-- bv.sext.num over the native constructor: sign extension of a literal by
`k` bits is the literal read signed at the wider width (the C++ rule above
subtracts `2^w` from a numeral at or above `2^(w-1)`). -/
theorem sext_literal {n w : Nat} (k : Nat) (x : BitVec w) :
    Equiv (fun _ => True) (.sext k (.bv x) : Target n (.bv (w + k)))
      (.bv (x.signExtend (w + k))) := by
  intro ρ _
  rfl

/-- The native extensions agree with the import-facing views: `zext k` is
`zeroExtendTo (w + k)`. -/
theorem zext_eq_zeroExtendTo {n w : Nat} (k : Nat) (x : Target n (.bv w)) :
    Equiv (fun _ => True) (.zext k x) (zeroExtendTo (w + k) (by omega) x) := by
  intro ρ _
  rw [zeroExtendTo_eval]
  rfl

theorem sext_eq_signExtendTo {n w : Nat} (k : Nat) (x : Target n (.bv w)) :
    Equiv (fun _ => True) (.sext k x) (signExtendTo (w + k) (by omega) x) := by
  intro ρ _
  rw [signExtendTo_eval]
  rfl

end SeaM.Target
