-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.Bv

/-! Premise-free scalar normalization equations. These certify chosen rewrites;
they do not implement or prove a canonicalization algorithm. -/
namespace SeaM.Pointer

theorem Term.bv_eq_refl {n w : Nat} (x : Term n (.bv w)) :
    Term.ObsEquiv (fun _ => True) (.eq x x) (.bool true) := by
  intro ρ _
  simp [observe, Term.eval]

theorem Term.bv_eq_order {n w : Nat} (x y : Term n (.bv w)) :
    Term.ObsEquiv (fun _ => True) (.eq x y) (.eq y x) := by
  intro ρ _
  exact Bool.beq_comm

theorem Term.bv_sub_self {n w : Nat} (x : Term n (.bv w)) :
    Term.ObsEquiv (fun _ => True) (.sub x x) (.bv 0) :=
  Term.of_target_equiv _ _ _ _ rfl rfl
    (Target.bv_sub_self x.erase.expand.lower)

/-- Two-numeral folding; not the symbolic-left production sub.const rule. -/
theorem Term.bv_sub_const {n w : Nat} (x y : BitVec w) :
    Term.ObsEquiv (fun _ => True) (.sub (.bv x) (.bv y) : Term n (.bv w))
      (.bv (x-y)) := by
  intro ρ _
  rfl

/-- Common-summand cancellation is modular: no no-wrap premise is needed. -/
theorem Term.bv_sub_same_base {n w : Nat} (b x y : Term n (.bv w)) :
    Term.ObsEquiv (fun _ => True) (.sub (.add b x) (.add b y)) (.sub x y) := by
  intro ρ _
  exact address_add_sub_cancel _ _ _

theorem Term.bv_mul_assoc {n w : Nat} (x y z : Term n (.bv w)) :
    Term.ObsEquiv (fun _ => True) (.mul (.mul x y) z) (.mul x (.mul y z)) := by
  intro ρ _
  exact BitVec.mul_assoc _ _ _

theorem Term.bv_mul_comm {n w : Nat} (x y : Term n (.bv w)) :
    Term.ObsEquiv (fun _ => True) (.mul x y) (.mul y x) := by
  intro ρ _
  exact BitVec.mul_comm _ _

theorem Term.bv_mul_one {n w : Nat} (x : Term n (.bv w)) :
    Term.ObsEquiv (fun _ => True) (.mul x (.bv 1)) x := by
  intro ρ _
  simp [observe, Term.eval]

theorem Term.bv_mul_zero {n w : Nat} (x : Term n (.bv w)) :
    Term.ObsEquiv (fun _ => True) (.mul x (.bv 0)) (.bv 0) := by
  intro ρ _
  simp [observe, Term.eval]

theorem Term.bv_mul_const {n w : Nat} (x y : BitVec w) :
    Term.ObsEquiv (fun _ => True) (.mul (.bv x) (.bv y) : Term n (.bv w))
      (.bv (x*y)) := by
  intro ρ _
  rfl

theorem Term.ite_same_condition_left {n : Nat} {s : PTy}
    (c : Term n .bool) (x y z : Term n s) :
    Term.ObsEquiv (fun _ => True) (.ite c (.ite c x y) z) (.ite c x z) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]

theorem Term.ite_same_condition_right {n : Nat} {s : PTy}
    (c : Term n .bool) (x y z : Term n s) :
    Term.ObsEquiv (fun _ => True) (.ite c x (.ite c y z)) (.ite c x z) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]

end SeaM.Pointer
