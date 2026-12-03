-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.Linear
import SeaM.Pointer.Decide.Equality

/-! Erased comparison decisions, with explicit semantic evidence for views.
The divisibility argument reuses PointerDecisions; no recognizer is modeled. -/
namespace SeaM.Target

theorem eq_of_equiv {P : Env n → Prop} {a b : Target n (.bv w)}
    (h : Equiv P a b) : Equiv P (.eq a b) (.bool true) := by
  intro ρ hp
  simp [Target.eval, h ρ hp]

theorem eq_literals {n w : Nat} (a b : BitVec w) :
    Equiv (fun _ => True) (.eq (.bv a) (.bv b) : Target n .bool) (.bool (a == b)) := by
  intro ρ _
  rfl

theorem eq_cancel_add {n w : Nat} (base x y : Target n (.bv w)) :
    Equiv (fun _ => True) (.eq (.add base x) (.add base y)) (.eq x y) := by
  intro ρ _
  apply Bool.eq_iff_iff.mpr
  simp [Target.eval, BitVec.add_right_inj]

/-- Same-base and common-summand decisions must supply both view equations. -/
theorem eq_common_view {P : Env n → Prop} {a b base x y : Target n (.bv w)}
    (ha : Equiv P a (.add base x)) (hb : Equiv P b (.add base y)) :
    Equiv P (.eq a b) (.eq x y) :=
  (ha.eq_congr hb).trans ((eq_cancel_add base x y).weaken (fun _ _ => trivial))

theorem eq_same_base_literals {n w : Nat} (base : Target n (.bv w)) (x y : BitVec w) :
    Equiv (fun _ => True) (.eq (.add base (.bv x)) (.add base (.bv y)))
      (.bool (x == y)) :=
  (eq_cancel_add base (.bv x) (.bv y)).trans (eq_literals x y)

/-- A constant modular difference decides both the equal and unequal cases. -/
theorem eq_constant_difference {P : Env n → Prop} {a b : Target n (.bv w)}
    (d : BitVec w) (he : Equiv P (.sub a b) (.bv d)) :
    Equiv P (.eq a b) (.bool (d == 0)) := by
  intro ρ hp
  have hd := he ρ hp
  apply Bool.eq_iff_iff.mpr
  change (a.eval ρ == b.eval ρ) = true ↔ (d == 0) = true
  simp only [beq_iff_eq]
  change a.eval ρ - b.eval ρ = d at hd
  rw [← hd, BitVec.sub_eq_iff_eq_add]
  simp

/-- Coefficients are width-w literals; variables may be arbitrary uninterpreted terms. -/
def linearCombination {n w : Nat} (xs : List (BitVec w × Target n (.bv w))) :
    Target n (.bv w) := addList (xs.map (fun cx => .mul (.bv cx.1) cx.2))

theorem linearCombination_eval {n w : Nat}
    (xs : List (BitVec w × Target n (.bv w))) (ρ : Env n) :
    (linearCombination xs).eval ρ =
      Pointer.linearValue (xs.map (fun cx => (cx.1, cx.2.eval ρ))) := by
  induction xs with
  | nil => rfl
  | cons cx xs ih =>
    change cx.1 * cx.2.eval ρ + (linearCombination xs).eval ρ =
      cx.1 * cx.2.eval ρ + Pointer.linearValue (xs.map (fun cy => (cy.1, cy.2.eval ρ)))
    rw [ih]

theorem linearCombination_append {n w : Nat}
    (xs ys : List (BitVec w × Target n (.bv w))) :
    Equiv (fun _ => True) (linearCombination (xs ++ ys))
      (.add (linearCombination xs) (linearCombination ys)) := by
  simpa only [linearCombination, List.map_append] using
    addList_append (xs.map (fun cx => .mul (.bv cx.1) cx.2))
      (ys.map (fun cx => .mul (.bv cx.1) cx.2))

theorem linearCombination_scale {n w : Nat} (c : BitVec w)
    (xs : List (BitVec w × Target n (.bv w))) :
    Equiv (fun _ => True) (.mul (.bv c) (linearCombination xs))
      (linearCombination (xs.map (fun cx => (c*cx.1, cx.2)))) := by
  intro ρ _
  induction xs with
  | nil => simp [linearCombination, addList, Target.eval]
  | cons cx xs ih =>
    change c * (cx.1 * cx.2.eval ρ + (linearCombination xs).eval ρ) =
      (c*cx.1) * cx.2.eval ρ + (linearCombination (xs.map (fun cy => (c*cy.1, cy.2)))).eval ρ
    simp only [Target.eval] at ih
    rw [BitVec.mul_add, ← BitVec.mul_assoc, ih]

theorem linearCombination_sub {n w : Nat}
    (xs ys : List (BitVec w × Target n (.bv w))) :
    Equiv (fun _ => True) (.sub (linearCombination xs) (linearCombination ys))
      (linearCombination (xs ++ ys.map (fun cy => (-cy.1, cy.2)))) := by
  intro ρ _
  have hs := linearCombination_scale (-1) ys ρ trivial
  have ha := linearCombination_append xs (ys.map (fun cy => (-cy.1, cy.2))) ρ trivial
  simp only [Target.eval] at hs ha ⊢
  simp at hs
  rw [ha, ← hs, BitVec.sub_eq_add_neg]

theorem linearCombination_merge {n w : Nat} (a b : BitVec w)
    (x : Target n (.bv w)) (xs : List (BitVec w × Target n (.bv w))) :
    Equiv (fun _ => True) (linearCombination ((a,x)::(b,x)::xs))
      (linearCombination ((a+b,x)::xs)) := by
  intro ρ _
  change a*x.eval ρ + (b*x.eval ρ + (linearCombination xs).eval ρ) =
    (a+b)*x.eval ρ + (linearCombination xs).eval ρ
  rw [BitVec.add_mul, BitVec.add_assoc]

theorem linearCombination_perm {n w : Nat}
    {xs ys : List (BitVec w × Target n (.bv w))} (h : xs.Perm ys) :
    Equiv (fun _ => True) (linearCombination xs) (linearCombination ys) :=
  addList_perm (h.map _)

/-- Constant cancellation can consume the same multiset witnesses as equality. -/
theorem sub_linear_cancel {n w : Nat} {xs ys common : List (Target n (.bv w))}
    (hx : xs.Perm common) (hy : ys.Perm common) (ca cb : BitVec w) :
    Equiv (fun _ => True) (.sub (linearForm xs ca) (linearForm ys cb)) (.bv (ca-cb)) := by
  intro ρ _
  have ha := addList_perm hx ρ trivial
  have hb := addList_perm hy ρ trivial
  simp only [Target.eval, linearForm, ha, hb]
  exact Pointer.address_add_sub_cancel _ _ _

/-- The difference equation is an obligation, not a trusted collector output. -/
theorem eq_linear_apart {P : Env n → Prop} {a b : Target n (.bv w)}
    {k : Nat} (hk : k ∣ 2^w) (d : BitVec w)
    (xs : List (BitVec w × Target n (.bv w)))
    (hc : ∀ cx ∈ xs, k ∣ cx.1.toNat) (hd : ¬ k ∣ d.toNat)
    (he : Equiv P (.sub a b) (.add (linearCombination xs) (.bv d))) :
    Equiv P (.eq a b) (.bool false) := by
  intro ρ hp
  have hdiff := he ρ hp
  change a.eval ρ - b.eval ρ = (linearCombination xs).eval ρ + d at hdiff
  rw [linearCombination_eval] at hdiff
  have hne := Pointer.address_ne_of_linear_difference hk (a.eval ρ) (b.eval ρ) d
    (xs.map (fun cx => (cx.1, cx.2.eval ρ))) hdiff (by
      intro cy hy
      obtain ⟨cx, hcx, rfl⟩ := List.mem_map.mp hy
      exact hc cx hcx) hd
  simp [Target.eval, hne]

/-- Production's trailing-zero choice uses the divisor 2^t. -/
theorem eq_power_two_apart {P : Env n → Prop} {a b : Target n (.bv w)}
    (ht : t ≤ w) (d : BitVec w) (xs : List (BitVec w × Target n (.bv w)))
    (hc : ∀ cx ∈ xs, 2^t ∣ cx.1.toNat) (hd : ¬ 2^t ∣ d.toNat)
    (he : Equiv P (.sub a b) (.add (linearCombination xs) (.bv d))) :
    Equiv P (.eq a b) (.bool false) :=
  eq_linear_apart (Nat.pow_dvd_pow 2 ht) d xs hc hd he

theorem linearCombination_sub_const {n w : Nat}
    (xs ys : List (BitVec w × Target n (.bv w))) (da db : BitVec w) :
    Equiv (fun _ => True)
      (.sub (.add (linearCombination xs) (.bv da)) (.add (linearCombination ys) (.bv db)))
      (.add (linearCombination (xs ++ ys.map (fun cy => (-cy.1, cy.2)))) (.bv (da - db))) := by
  intro ρ _
  have hs := linearCombination_sub xs ys ρ trivial
  simp only [Target.eval] at hs ⊢
  rw [← hs]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  ac_rfl

/-- First remove a shared base, then discharge the residual comparison. -/
theorem same_base_residue_example {n : Nat} (base x y : Target n (.bv 8)) :
    Equiv (fun _ => True)
      (.eq (.add base (.add (.mul (.bv 8) x) (.bv 1)))
        (.add base (.mul (.bv 8) y))) (.bool false) := by
  apply (eq_cancel_add base _ _).trans
  apply eq_power_two_apart (t := 3) (by decide) 1 [(8,x),(248,y)]
  · intro cx hc
    simp at hc
    rcases hc with rfl | rfl
    · change 8 ∣ 8; decide
    · change 8 ∣ 248; decide
  · decide
  · have hx : Equiv (fun _ : Env n => True) (.mul (.bv 8) x) (linearCombination [(8,x)]) :=
      (add_zero _).symm
    have hy : Equiv (fun _ : Env n => True) (.mul (.bv 8) y)
        (.add (linearCombination [(8,y)]) (.bv 0)) :=
      ((add_zero _).symm).trans ((add_zero _).symm)
    have h := ((hx.add_congr (Equiv.refl _ (.bv 1))).sub_congr hy).trans
      (linearCombination_sub_const [(8,x)] [(8,y)] 1 0)
    have hc : (-(8 : BitVec 8)) = 248 := by decide
    have hd : (1 : BitVec 8) - 0 = 1 := by decide
    simpa only [List.map, List.cons_append, List.nil_append, hc, hd] using h

/-- The numerical conditions alone say nothing about an unrelated comparison. -/
theorem unrelated_comparison_control :
    8 ∣ (8 : BitVec 8).toNat ∧ ¬ 8 ∣ (1 : BitVec 8).toNat ∧
      ((0 : BitVec 8) == 0) = true ∧
      (0 : BitVec 8) - 0 ≠ 8 * 0 + 1 := by decide

theorem cancel_constant_example {n : Nat} (x y : Target n (.bv 8)) (ca cb : BitVec 8) :
    Equiv (fun _ => True) (.eq (.add (.add x y) (.bv ca)) (.add (.add y x) (.bv cb)))
      (.bool ((ca-cb) == 0)) := by
  -- These views unfold the fold and remove its zero via add_zero/add_associate.
  have ha : Equiv (fun _ : Env n => True) (.add (.add x y) (.bv ca)) (linearForm [x,y] ca) := by
    intro ρ _; simp [linearForm, addList, Target.eval]
  have hb : Equiv (fun _ : Env n => True) (.add (.add y x) (.bv cb)) (linearForm [y,x] cb) := by
    intro ρ _; simp [linearForm, addList, Target.eval]
  exact eq_constant_difference _ ((ha.sub_congr hb).trans
    (sub_linear_cancel (List.Perm.refl [x,y]) (List.Perm.swap x y []) ca cb))

theorem cancel_constant_true {n : Nat} (x y : Target n (.bv 8)) :
    Equiv (fun _ => True) (.eq (.add (.add x y) (.bv 4)) (.add (.add y x) (.bv 4)))
      (.bool true) := cancel_constant_example x y 4 4

theorem cancel_constant_false {n : Nat} (x y : Target n (.bv 8)) :
    Equiv (fun _ => True) (.eq (.add (.add x y) (.bv 3)) (.add (.add y x) (.bv 5)))
      (.bool false) := cancel_constant_example x y 3 5

theorem common_view_bare_base {n w : Nat} (base y : Target n (.bv w)) :
    Equiv (fun _ => True) (.eq base (.add base y)) (.eq (.bv 0) y) :=
  eq_common_view (add_zero base).symm (Equiv.refl _ _)

/-- Without coefficient divisibility, the remaining residue conditions do not suffice. -/
theorem no_apart_without_coefficients :
    ¬ (∀ (a b d : BitVec 8) (xs : List (BitVec 8 × BitVec 8)),
        a-b = Pointer.linearValue xs+d → ¬ 8 ∣ d.toNat → a ≠ b) := by
  intro h
  exact h 0 0 4 [(4,255)] (by decide) (by decide) rfl

end SeaM.Target
