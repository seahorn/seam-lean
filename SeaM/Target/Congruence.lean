-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.Bv

namespace SeaM.Target

theorem Equiv.refl {n : Nat} {s : Ty} (P : Env n → Prop) (a : Target n s) :
    Equiv P a a := by intro ρ _; rfl

theorem Equiv.symm {n : Nat} {s : Ty} {P : Env n → Prop} {a b : Target n s}
    (h : Equiv P a b) : Equiv P b a := by intro ρ hp; exact (h ρ hp).symm

theorem Equiv.trans {n : Nat} {s : Ty} {P : Env n → Prop} {a b c : Target n s}
    (h₁ : Equiv P a b) (h₂ : Equiv P b c) : Equiv P a c := by
  intro ρ hp
  exact (h₁ ρ hp).trans (h₂ ρ hp)

theorem Equiv.weaken {n : Nat} {s : Ty} {P Q : Env n → Prop} {a b : Target n s}
    (h : Equiv P a b) (hq : ∀ ρ, Q ρ → P ρ) : Equiv Q a b := by
  intro ρ hp
  exact h ρ (hq ρ hp)

theorem Equiv.ite_congr {n : Nat} {s : Ty} {P : Env n → Prop}
    {c d : Target n .bool} {a b x y : Target n s}
    (hc : Equiv P c d) (ha : Equiv P a b) (hx : Equiv P x y) :
    Equiv P (.ite c a x) (.ite d b y) := by
  intro ρ hp
  simp only [Target.eval, hc ρ hp, ha ρ hp, hx ρ hp]

/-- Semantic branch equality is the obligation behind a non-syntactic ite.same.
A sameAddr/canon decision must supply this certificate, not merely its label. -/
theorem ite_same_of_equiv {n : Nat} {s : Ty} {P : Env n → Prop}
    (c : Target n .bool) {a b : Target n s} (hab : Equiv P a b) :
    Equiv P (.ite c a b) a := by
  intro ρ hp
  simp only [Target.eval, ← hab ρ hp]
  split <;> rfl

theorem Equiv.add_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.add a c) (.add b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.sub_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.sub a c) (.sub b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.mul_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.mul a c) (.mul b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.eq_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.eq a c) (.eq b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.ne_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.ne a c) (.ne b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.ult_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.ult a c) (.ult b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.udiv_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.udiv a c) (.udiv b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.sdiv_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.sdiv a c) (.sdiv b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.urem_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.urem a c) (.urem b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.srem_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.srem a c) (.srem b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.shl_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.shl a c) (.shl b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.lshr_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.lshr a c) (.lshr b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.ashr_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.ashr a c) (.ashr b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.ule_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.ule a c) (.ule b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.ugt_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.ugt a c) (.ugt b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.uge_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.uge a c) (.uge b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.slt_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.slt a c) (.slt b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.sle_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.sle a c) (.sle b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.sgt_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.sgt a c) (.sgt b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.sge_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.sge a c) (.sge b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.umulNoOverflow_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.umulNoOverflow a c) (.umulNoOverflow b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.smulNoOverflow_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.smulNoOverflow a c) (.smulNoOverflow b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.smulNoUnderflow_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.smulNoUnderflow a c) (.smulNoUnderflow b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.sext_congr {n w : Nat} {P : Env n → Prop}
    {a b : Target n (.bv w)} (k : Nat) (h : Equiv P a b) :
    Equiv P (.sext k a) (.sext k b) := by
  intro ρ hp
  simp only [Target.eval, h ρ hp]

theorem Equiv.zext_congr {n w : Nat} {P : Env n → Prop}
    {a b : Target n (.bv w)} (k : Nat) (h : Equiv P a b) :
    Equiv P (.zext k a) (.zext k b) := by
  intro ρ hp
  simp only [Target.eval, h ρ hp]

theorem Equiv.boolAnd_congr {n : Nat} {P : Env n → Prop}
    {a b c d : Target n .bool} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.boolAnd a c) (.boolAnd b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.boolOr_congr {n : Nat} {P : Env n → Prop}
    {a b c d : Target n .bool} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.boolOr a c) (.boolOr b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.boolImpl_congr {n : Nat} {P : Env n → Prop}
    {a b c d : Target n .bool} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.boolImpl a c) (.boolImpl b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.boolEq_congr {n : Nat} {P : Env n → Prop}
    {a b c d : Target n .bool} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.boolEq a c) (.boolEq b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.boolNe_congr {n : Nat} {P : Env n → Prop}
    {a b c d : Target n .bool} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.boolNe a c) (.boolNe b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.boolNot_congr {n : Nat} {P : Env n → Prop}
    {a b : Target n .bool} (h : Equiv P a b) :
    Equiv P (.boolNot a) (.boolNot b) := by
  intro ρ hp
  simp only [Target.eval, h ρ hp]

theorem Equiv.extract_congr {n w : Nat} {P : Env n → Prop}
    {a b : Target n (.bv w)} (start len : Nat) (h : Equiv P a b) :
    Equiv P (.extract start len a) (.extract start len b) := by
  intro ρ hp
  simp only [Target.eval, h ρ hp]

theorem Equiv.concat_congr {n hi lo : Nat} {P : Env n → Prop}
    {a b : Target n (.bv hi)} {c d : Target n (.bv lo)}
    (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.concat a c) (.concat b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem Equiv.cast_congr {n w v : Nat} {P : Env n → Prop}
    {a b : Target n (.bv w)} (hw : w = v) (h : Equiv P a b) :
    Equiv P (.cast hw a) (.cast hw b) := by
  intro ρ hp
  simp only [Target.eval, h ρ hp]

end SeaM.Target
