-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Exact

/-! Canonical erased-target scalar equations. -/
namespace SeaM.Target

/-- Pointwise equality of target values under the stated environment premise. -/
def Equiv {n : Nat} {s : Ty} (P : Env n → Prop) (a b : Target n s) : Prop :=
  ∀ ρ, P ρ → a.eval ρ = b.eval ρ


theorem bv_eq_refl {n w : Nat} (x : Target n (.bv w)) :
    Target.Equiv (fun _ => True) (.eq x x) (.bool true) := by
  intro ρ _
  simp [Target.eval]

theorem bv_eq_order {n w : Nat} (x y : Target n (.bv w)) :
    Target.Equiv (fun _ => True) (.eq x y) (.eq y x) := by
  intro ρ _
  exact Bool.beq_comm

theorem bv_sub_self {n w : Nat} (x : Target n (.bv w)) :
    Target.Equiv (fun _ => True) (.sub x x) (.bv 0) := by
  intro ρ _
  simp [Target.eval]

/-- Two-numeral folding; sub_literal_right is the production sub.const equation. -/
theorem bv_sub_const {n w : Nat} (x y : BitVec w) :
    Target.Equiv (fun _ => True) (.sub (.bv x) (.bv y) : Target n (.bv w))
      (.bv (x-y)) := by
  intro ρ _
  rfl

/-- Common-summand cancellation is modular: no no-wrap premise is needed. -/
theorem bv_sub_same_base {n w : Nat} (b x y : Target n (.bv w)) :
    Target.Equiv (fun _ => True) (.sub (.add b x) (.add b y)) (.sub x y) := by
  intro ρ _
  exact SeaM.Pointer.address_add_sub_cancel _ _ _

theorem bv_mul_assoc {n w : Nat} (x y z : Target n (.bv w)) :
    Target.Equiv (fun _ => True) (.mul (.mul x y) z) (.mul x (.mul y z)) := by
  intro ρ _
  exact BitVec.mul_assoc _ _ _

theorem bv_mul_comm {n w : Nat} (x y : Target n (.bv w)) :
    Target.Equiv (fun _ => True) (.mul x y) (.mul y x) := by
  intro ρ _
  exact BitVec.mul_comm _ _

theorem bv_mul_one {n w : Nat} (x : Target n (.bv w)) :
    Target.Equiv (fun _ => True) (.mul x (.bv 1)) x := by
  intro ρ _
  simp [Target.eval]

theorem bv_mul_zero {n w : Nat} (x : Target n (.bv w)) :
    Target.Equiv (fun _ => True) (.mul x (.bv 0)) (.bv 0) := by
  intro ρ _
  simp [Target.eval]

theorem bv_mul_const {n w : Nat} (x y : BitVec w) :
    Target.Equiv (fun _ => True) (.mul (.bv x) (.bv y) : Target n (.bv w))
      (.bv (x*y)) := by
  intro ρ _
  rfl

theorem ite_same_condition_left {n : Nat} {s : Ty}
    (c : Target n .bool) (x y z : Target n s) :
    Target.Equiv (fun _ => True) (.ite c (.ite c x y) z) (.ite c x z) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem ite_same_condition_right {n : Nat} {s : Ty}
    (c : Target n .bool) (x y z : Target n s) :
    Target.Equiv (fun _ => True) (.ite c x (.ite c y z)) (.ite c x z) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

end SeaM.Target

namespace SeaM.Pointer.Term

/-- A pointer-side scalar equation may be a corollary of its canonical target law.
Compilation witnesses keep the memory-observation restriction explicit. -/
theorem of_target_equiv {n : Nat} {s : PTy} (a b : Term n s)
    (ta tb : Target n (s.erase n))
    (ha : a.erase.compileObservation = some ta)
    (hb : b.erase.compileObservation = some tb)
    (h : Target.Equiv (fun _ => True) ta tb) :
    ObsEquiv (fun _ => True) a b := by
  intro ρ _
  rw [← a.compile_correct ta ha ρ, ← b.compile_correct tb hb ρ]
  exact h _ trivial

end SeaM.Pointer.Term
