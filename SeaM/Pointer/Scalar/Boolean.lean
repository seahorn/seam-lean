-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Scalar.Bv

/-! Boolean rules. `boolNot`, `boolAnd`, `boolOr`, `boolImpl`, `boolEq` and
`boolNe` are Term constructors; `bvNe` is a view (an abbreviation with proved
meaning) over `boolNot` and `eq`. -/
namespace SeaM.Pointer.Term

/-- Inequality is negated BV equality, as in the production boundary. -/
def bvNe {n w : Nat} (a b : Term n (.bv w)) : Term n .bool :=
  boolNot (.eq a b)

theorem boolNot_eval {n : Nat} (a : Term n .bool) (ρ : Environment n) :
    (boolNot a).eval ρ = !a.eval ρ := by
  cases ha : a.eval ρ <;>
    simp [Term.eval, ha]

theorem boolAnd_eval {n : Nat} (a b : Term n .bool) (ρ : Environment n) :
    (boolAnd a b).eval ρ = (a.eval ρ && b.eval ρ) := by
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;>
    simp [Term.eval, ha, hb]

theorem boolOr_eval {n : Nat} (a b : Term n .bool) (ρ : Environment n) :
    (boolOr a b).eval ρ = (a.eval ρ || b.eval ρ) := by
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;>
    simp [Term.eval, ha, hb]

theorem boolImpl_eval {n : Nat} (a b : Term n .bool) (ρ : Environment n) :
    (boolImpl a b).eval ρ = (!a.eval ρ || b.eval ρ) := by
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;>
    simp [Term.eval, ha, hb]

theorem boolEq_eval {n : Nat} (a b : Term n .bool) (ρ : Environment n) :
    (boolEq a b).eval ρ = (a.eval ρ == b.eval ρ) := by
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;>
    simp [Term.eval, ha, hb]

theorem boolNe_eval {n : Nat} (a b : Term n .bool) (ρ : Environment n) :
    (boolNe a b).eval ρ = !(a.eval ρ == b.eval ρ) := by
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;>
    simp [Term.eval, ha, hb]

theorem boolean_not_true {n : Nat} :
    ObsEquiv (fun _ => True) (boolNot (.bool true) : Term n .bool) (.bool false) := by
  intro ρ _
  rfl

theorem boolean_not_false {n : Nat} :
    ObsEquiv (fun _ => True) (boolNot (.bool false) : Term n .bool) (.bool true) := by
  intro ρ _
  rfl

theorem boolean_eq_comm {n : Nat} (a b : Term n .bool) :
    ObsEquiv (fun _ => True) (boolEq a b) (boolEq b a) := by
  intro ρ _
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;>
    simp [observe, Term.eval, ha, hb]

theorem boolean_not_not {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolNot (boolNot a)) (a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_and_comm {n : Nat} (a b : Term n .bool) :
    ObsEquiv (fun _ => True) (boolAnd a b) (boolAnd b a) := by
  intro ρ _
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;> simp [observe, Term.eval, ha, hb]

theorem boolean_or_comm {n : Nat} (a b : Term n .bool) :
    ObsEquiv (fun _ => True) (boolOr a b) (boolOr b a) := by
  intro ρ _
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;> simp [observe, Term.eval, ha, hb]

theorem boolean_and_assoc {n : Nat} (a b c : Term n .bool) :
    ObsEquiv (fun _ => True) (boolAnd (boolAnd a b) c) (boolAnd a (boolAnd b c)) := by
  intro ρ _
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;> cases hc : c.eval ρ <;> simp [observe, Term.eval, ha, hb, hc]

theorem boolean_or_assoc {n : Nat} (a b c : Term n .bool) :
    ObsEquiv (fun _ => True) (boolOr (boolOr a b) c) (boolOr a (boolOr b c)) := by
  intro ρ _
  cases ha : a.eval ρ <;> cases hb : b.eval ρ <;> cases hc : c.eval ρ <;> simp [observe, Term.eval, ha, hb, hc]

theorem boolean_and_true {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolAnd a (.bool true)) (a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_or_false {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolOr a (.bool false)) (a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_and_false {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolAnd a (.bool false)) (.bool false) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_or_true {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolOr a (.bool true)) (.bool true) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_and_self {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolAnd a a) (a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_or_self {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolOr a a) (a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_and_complement {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolAnd a (boolNot a)) (.bool false) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_or_complement {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolOr a (boolNot a)) (.bool true) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_not_ite {n : Nat} (c a b : Term n .bool) :
    ObsEquiv (fun _ => True) (boolNot (.ite c a b)) (.ite c (boolNot a) (boolNot b)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]

theorem boolean_eq_true {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolEq a (.bool true)) (a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_eq_false {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolEq a (.bool false)) (boolNot a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_impl_true_left {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolImpl (.bool true) a) (a) := by
  intro ρ _
  simp [observe, Term.eval]

theorem boolean_impl_false_left {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolImpl (.bool false) a) (.bool true) := by
  intro ρ _
  simp [observe, Term.eval]

theorem boolean_impl_true_right {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolImpl a (.bool true)) (.bool true) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_impl_false_right {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolImpl a (.bool false)) (boolNot a) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_impl_self {n : Nat} (a : Term n .bool) :
    ObsEquiv (fun _ => True) (boolImpl a a) (.bool true) := by
  intro ρ _
  cases ha : a.eval ρ <;> simp [observe, Term.eval, ha]

theorem boolean_ite_and {n : Nat} (c a : Term n .bool) :
    ObsEquiv (fun _ => True) (.ite c a (.bool false)) (boolAnd c a) := by
  intro ρ _
  simp [observe, Term.eval]

theorem boolean_ite_or {n : Nat} (c a : Term n .bool) :
    ObsEquiv (fun _ => True) (.ite c (.bool true) a) (boolOr c a) := by
  intro ρ _
  simp [observe, Term.eval]

theorem boolean_ite_neg_or {n : Nat} (c a : Term n .bool) :
    ObsEquiv (fun _ => True) (.ite c a (.bool true)) (boolOr (boolNot c) a) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]

theorem boolean_ite_neg_and {n : Nat} (c a : Term n .bool) :
    ObsEquiv (fun _ => True) (.ite c (.bool false) a) (boolAnd (boolNot c) a) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]

theorem boolean_ite_condition_left {n : Nat} (c a : Term n .bool) :
    ObsEquiv (fun _ => True) (.ite c c a) (boolOr c a) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]

theorem boolean_ite_condition_right {n : Nat} (c a : Term n .bool) :
    ObsEquiv (fun _ => True) (.ite c a c) (boolAnd c a) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]

/-- Both branches retain their original value type, including memory. -/
theorem ite_neg_condition {n : Nat} {s : PTy}
    (c : Term n .bool) (a b : Term n s) :
    ObsEquiv (fun _ => True) (.ite (boolNot c) a b) (.ite c b a) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]

theorem ite_merge_or {n : Nat} {s : PTy}
    (c d : Term n .bool) (a b : Term n s) :
    ObsEquiv (fun _ => True) (.ite c a (.ite d a b))
      (.ite (boolOr c d) a b) := by
  intro ρ _
  cases hc : c.eval ρ <;> cases hd : d.eval ρ <;>
    simp [observe, Term.eval, hc, hd]

theorem ite_merge_and {n : Nat} {s : PTy}
    (c d : Term n .bool) (a b : Term n s) :
    ObsEquiv (fun _ => True) (.ite c (.ite d a b) b)
      (.ite (boolAnd c d) a b) := by
  intro ρ _
  cases hc : c.eval ρ <;> cases hd : d.eval ρ <;>
    simp [observe, Term.eval, hc, hd]

theorem bvNe_eval {n w : Nat} (a b : Term n (.bv w)) (ρ : Environment n) :
    (bvNe a b).eval ρ = !(a.eval ρ == b.eval ρ) := by
  rfl

end SeaM.Pointer.Term
