-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.Bv

/-! Canonical erased-target scalar equations. -/
namespace SeaM.Target

/-- Compatibility name for the explicit BV inequality constructor. -/
def bvNe {n w : Nat} (a b : Target n (.bv w)) : Target n .bool :=
  .ne a b

theorem boolNot_eval {n : Nat} (a : Target n .bool) (ρ : Env n) :
    (boolNot a).eval ρ = !a.eval ρ := by
  cases ha : a.eval ρ <;>
    simp [Target.eval, ha]

theorem boolAnd_eval {n : Nat} (a b : Target n .bool) (ρ : Env n) :
    (boolAnd a b).eval ρ = (a.eval ρ && b.eval ρ) := by
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;>
    simp [Target.eval, ha, hb]

theorem boolOr_eval {n : Nat} (a b : Target n .bool) (ρ : Env n) :
    (boolOr a b).eval ρ = (a.eval ρ || b.eval ρ) := by
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;>
    simp [Target.eval, ha, hb]

theorem boolImpl_eval {n : Nat} (a b : Target n .bool) (ρ : Env n) :
    (boolImpl a b).eval ρ = (!a.eval ρ || b.eval ρ) := by
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;>
    simp [Target.eval, ha, hb]

theorem boolEq_eval {n : Nat} (a b : Target n .bool) (ρ : Env n) :
    (boolEq a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;>
    simp [Target.eval, ha, hb]

theorem boolean_not_true {n : Nat} :
    Equiv (fun _ => True) (boolNot (.bool true) : Target n .bool) (.bool false) := by
  intro ρ _
  rfl

theorem boolean_not_false {n : Nat} :
    Equiv (fun _ => True) (boolNot (.bool false) : Target n .bool) (.bool true) := by
  intro ρ _
  rfl

theorem boolean_eq_comm {n : Nat} (a b : Target n .bool) :
    Equiv (fun _ => True) (boolEq a b) (boolEq b a) := by
  intro ρ _
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;>
    simp [Target.eval, ha, hb]

theorem boolean_not_not {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolNot (boolNot a)) (a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_and_comm {n : Nat} (a b : Target n .bool) :
    Equiv (fun _ => True) (boolAnd a b) (boolAnd b a) := by
  intro ρ _
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;> simp [Target.eval, ha, hb]

theorem boolean_or_comm {n : Nat} (a b : Target n .bool) :
    Equiv (fun _ => True) (boolOr a b) (boolOr b a) := by
  intro ρ _
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;> simp [Target.eval, ha, hb]

theorem boolean_and_assoc {n : Nat} (a b c : Target n .bool) :
    Equiv (fun _ => True) (boolAnd (boolAnd a b) c) (boolAnd a (boolAnd b c)) := by
  intro ρ _
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;> cases hc : c.eval ρ <;> simp [Target.eval, ha, hb, hc]

theorem boolean_or_assoc {n : Nat} (a b c : Target n .bool) :
    Equiv (fun _ => True) (boolOr (boolOr a b) c) (boolOr a (boolOr b c)) := by
  intro ρ _
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;> cases hc : c.eval ρ <;> simp [Target.eval, ha, hb, hc]

theorem boolean_and_true {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolAnd a (.bool true)) (a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_or_false {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolOr a (.bool false)) (a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_and_false {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolAnd a (.bool false)) (.bool false) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_or_true {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolOr a (.bool true)) (.bool true) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_and_self {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolAnd a a) (a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_or_self {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolOr a a) (a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_and_complement {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolAnd a (boolNot a)) (.bool false) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_or_complement {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolOr a (boolNot a)) (.bool true) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_not_ite {n : Nat} (c a b : Target n .bool) :
    Equiv (fun _ => True) (boolNot (.ite c a b)) (.ite c (boolNot a) (boolNot b)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem boolean_eq_true {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolEq a (.bool true)) (a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_eq_false {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolEq a (.bool false)) (boolNot a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_impl_true_left {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolImpl (.bool true) a) (a) := by
  intro ρ _
  simp [Target.eval]

theorem boolean_impl_false_left {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolImpl (.bool false) a) (.bool true) := by
  intro ρ _
  simp [Target.eval]

theorem boolean_impl_true_right {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolImpl a (.bool true)) (.bool true) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_impl_false_right {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolImpl a (.bool false)) (boolNot a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_impl_self {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (boolImpl a a) (.bool true) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolean_ite_and {n : Nat} (c a : Target n .bool) :
    Equiv (fun _ => True) (.ite c a (.bool false)) (boolAnd c a) := by
  intro ρ _
  simp [Target.eval]

theorem boolean_ite_or {n : Nat} (c a : Target n .bool) :
    Equiv (fun _ => True) (.ite c (.bool true) a) (boolOr c a) := by
  intro ρ _
  simp [Target.eval]

theorem boolean_ite_neg_or {n : Nat} (c a : Target n .bool) :
    Equiv (fun _ => True) (.ite c a (.bool true)) (boolOr (boolNot c) a) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem boolean_ite_neg_and {n : Nat} (c a : Target n .bool) :
    Equiv (fun _ => True) (.ite c (.bool false) a) (boolAnd (boolNot c) a) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem boolean_ite_condition_left {n : Nat} (c a : Target n .bool) :
    Equiv (fun _ => True) (.ite c c a) (boolOr c a) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem boolean_ite_condition_right {n : Nat} (c a : Target n .bool) :
    Equiv (fun _ => True) (.ite c a c) (boolAnd c a) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

/-- Both branches retain their original value type, including memory. -/
theorem ite_neg_condition {n : Nat} {s : Ty}
    (c : Target n .bool) (a b : Target n s) :
    Equiv (fun _ => True) (.ite (boolNot c) a b) (.ite c b a) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem ite_merge_or {n : Nat} {s : Ty}
    (c d : Target n .bool) (a b : Target n s) :
    Equiv (fun _ => True) (.ite c a (.ite d a b))
      (.ite (boolOr c d) a b) := by
  intro ρ _
  cases hc : c.eval ρ <;> cases hd : d.eval ρ <;>
    simp [Target.eval, hc, hd]

theorem ite_merge_and {n : Nat} {s : Ty}
    (c d : Target n .bool) (a b : Target n s) :
    Equiv (fun _ => True) (.ite c (.ite d a b) b)
      (.ite (boolAnd c d) a b) := by
  intro ρ _
  cases hc : c.eval ρ <;> cases hd : d.eval ρ <;>
    simp [Target.eval, hc, hd]

theorem bvNe_eval {n w : Nat} (a b : Target n (.bv w)) (ρ : Env n) :
    (bvNe a b).eval ρ = !(a.eval ρ == b.eval ρ) := by
  rfl

/-- The former ITE views are now justified encodings of real constructors. -/
theorem not_view {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (.boolNot a) (.ite a (.bool false) (.bool true)) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem impl_view {n : Nat} (a b : Target n .bool) :
    Equiv (fun _ => True) (.boolImpl a b) (.ite a b (.bool true)) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [Target.eval, ha]

theorem boolEq_view {n : Nat} (a b : Target n .bool) :
    Equiv (fun _ => True) (.boolEq a b) (.ite a b (.boolNot b)) := by
  intro ρ _
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;> simp [Target.eval, ha, hb]

theorem bool_eq_refl {n : Nat} (a : Target n .bool) :
    Equiv (fun _ => True) (.boolEq a a) (.bool true) := by
  intro ρ _
  simp [Target.eval]

theorem ite_true {n : Nat} {s : Ty} (a b : Target n s) :
    Equiv (fun _ => True) (.ite (.bool true) a b) a := by intro ρ _; rfl

theorem ite_false {n : Nat} {s : Ty} (a b : Target n s) :
    Equiv (fun _ => True) (.ite (.bool false) a b) b := by intro ρ _; rfl

/-- SeaM ite.neg-cond: the nested condition is the opposite of the outer one. -/
theorem ite_opposite_nested {n : Nat} {s : Ty} (c : Target n .bool) (a b d : Target n s) :
    Equiv (fun _ => True) (.ite c a (.ite (.boolNot c) b d)) (.ite c a b) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem ite_opposite_nested_symmetric {n : Nat} {s : Ty}
    (c : Target n .bool) (a b d : Target n s) :
    Equiv (fun _ => True) (.ite (.boolNot c) a (.ite c b d)) (.ite (.boolNot c) a b) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem boolNe_eval {n : Nat} (a b : Target n .bool) (ρ : Env n) :
    (boolNe a b).eval ρ = !(a.eval ρ == b.eval ρ) := rfl

theorem eq_ite_left {n w : Nat} (c : Target n .bool) (a b d : Target n (.bv w)) :
    Equiv (fun _ => True) (.eq (.ite c a b) d) (.ite c (.eq a d) (.eq b d)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem boolEq_ite_left {n : Nat} (c a b d : Target n .bool) :
    Equiv (fun _ => True) (.boolEq (.ite c a b) d) (.ite c (.boolEq a d) (.boolEq b d)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

/-- Production cmp.neq now relates distinct Target terms. -/
theorem ne_to_not_eq {n w : Nat} (a b : Target n (.bv w)) :
    Equiv (fun _ => True) (.ne a b) (.boolNot (.eq a b)) := by intro ρ _; rfl

theorem boolNe_to_not_eq {n : Nat} (a b : Target n .bool) :
    Equiv (fun _ => True) (.boolNe a b) (.boolNot (.boolEq a b)) := by intro ρ _; rfl

theorem cmp_bool {n : Nat} :
    Equiv (fun _ => True) (.boolEq (.bool true) (.bool false) : Target n .bool)
      (.bool false) := by intro ρ _; rfl

theorem eq_ite_both {n w : Nat} (c : Target n .bool) (a b d e : Target n (.bv w)) :
    Equiv (fun _ => True) (.eq (.ite c a b) (.ite c d e))
      (.ite c (.eq a d) (.eq b e)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

theorem boolEq_ite_both {n : Nat} (c a b d e : Target n .bool) :
    Equiv (fun _ => True) (.boolEq (.ite c a b) (.ite c d e))
      (.ite c (.boolEq a d) (.boolEq b e)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [Target.eval, hc]

end SeaM.Target
