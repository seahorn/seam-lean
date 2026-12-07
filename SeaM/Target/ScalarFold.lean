-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.Additive
import SeaM.Target.Congruence

/-! Semantic list-fold laws for scalar normalization. A caller supplies a
permutation or local algebraic step; no sorting algorithm is represented. -/
namespace SeaM.ScalarFold

theorem perm {α : Type} (op : α → α → α) (z : α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (comm : ∀ a b, op a b = op b a)
    {xs ys : List α} (h : xs.Perm ys) :
    xs.foldr op z = ys.foldr op z := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [List.foldr, ih]
  | swap a b xs =>
      simp only [List.foldr]
      rw [← assoc, comm b a, assoc]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Associativity permits combining adjacent entries without reordering them. -/
theorem combine {α : Type} (op : α → α → α) (z : α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (a b : α) (xs : List α) :
    (a :: b :: xs).foldr op z = (op a b :: xs).foldr op z := by
  exact (assoc a b (xs.foldr op z)).symm

theorem drop_unit {α : Type} (op : α → α → α) (z : α)
    (unit : ∀ a, op z a = a) (xs : List α) :
    (z :: xs).foldr op z = xs.foldr op z := unit _

theorem absorber {α : Type} (op : α → α → α) (z absorbing : α)
    (absorbs : ∀ a, op absorbing a = absorbing) (xs : List α) :
    (absorbing :: xs).foldr op z = absorbing := absorbs _

/-- Joining lists preserves their order; commutativity is not required. -/
theorem append {α : Type} (op : α → α → α) (z : α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (unit : ∀ a, op z a = a) (xs ys : List α) :
    (xs ++ ys).foldr op z = op (xs.foldr op z) (ys.foldr op z) := by
  induction xs with
  | nil => exact (unit _).symm
  | cons a xs ih =>
      simp only [List.cons_append, List.foldr, ih]
      exact (assoc _ _ _).symm

/-- Evaluate a syntax fold by folding its values. -/
theorem hom {α β : Type} (f : α → β) (op : α → α → α)
    (out : β → β → β) (z : α)
    (h : ∀ a b, f (op a b) = out (f a) (f b)) (xs : List α) :
    f (xs.foldr op z) = (xs.map f).foldr out (f z) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.foldr, List.map_cons, h, ih]

end SeaM.ScalarFold

namespace SeaM.Target

def addList {n w : Nat} (xs : List (Target n (.bv w))) : Target n (.bv w) :=
  xs.foldr Target.add (.bv 0)

def mulList {n w : Nat} (xs : List (Target n (.bv w))) : Target n (.bv w) :=
  xs.foldr Target.mul (.bv 1)

theorem addList_eval {n w : Nat} (xs : List (Target n (.bv w))) (ρ : Env n) :
    (addList xs).eval ρ = (xs.map (Target.eval ρ)).foldr (· + ·) 0 :=
  ScalarFold.hom (Target.eval ρ) Target.add (· + ·) (.bv 0) (fun _ _ => rfl) xs

theorem mulList_eval {n w : Nat} (xs : List (Target n (.bv w))) (ρ : Env n) :
    (mulList xs).eval ρ = (xs.map (Target.eval ρ)).foldr (· * ·) 1 :=
  ScalarFold.hom (Target.eval ρ) Target.mul (· * ·) (.bv 1) (fun _ _ => rfl) xs

theorem addList_perm {n w : Nat} {xs ys : List (Target n (.bv w))} (h : xs.Perm ys) :
    Equiv (fun _ => True) (addList xs) (addList ys) := by
  intro ρ _
  rw [addList_eval, addList_eval]
  exact ScalarFold.perm (· + ·) 0 BitVec.add_assoc BitVec.add_comm (h.map _)

theorem mulList_perm {n w : Nat} {xs ys : List (Target n (.bv w))} (h : xs.Perm ys) :
    Equiv (fun _ => True) (mulList xs) (mulList ys) := by
  intro ρ _
  rw [mulList_eval, mulList_eval]
  exact ScalarFold.perm (· * ·) 1 BitVec.mul_assoc BitVec.mul_comm (h.map _)

theorem addList_fold_literals {n w : Nat} (a b : BitVec w) (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (addList (.bv a :: .bv b :: xs)) (addList (.bv (a+b) :: xs)) := by
  intro ρ _
  simp only [addList, List.foldr, Target.eval]
  exact (BitVec.add_assoc _ _ _).symm

theorem mulList_fold_literals {n w : Nat} (a b : BitVec w) (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (mulList (.bv a :: .bv b :: xs)) (mulList (.bv (a*b) :: xs)) := by
  intro ρ _
  simp only [mulList, List.foldr, Target.eval]
  exact (BitVec.mul_assoc _ _ _).symm

theorem addList_drop_zero {n w : Nat} (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (addList (.bv 0 :: xs)) (addList xs) := by
  intro ρ _
  simp [addList, Target.eval]

theorem mulList_drop_one {n w : Nat} (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (mulList (.bv 1 :: xs)) (mulList xs) := by
  intro ρ _
  simp [mulList, Target.eval]

theorem mulList_zero {n w : Nat} (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (mulList (.bv 0 :: xs)) (.bv 0) := by
  intro ρ _
  simp [mulList, Target.eval]

theorem addList_append {n w : Nat} (xs ys : List (Target n (.bv w))) :
    Equiv (fun _ => True) (addList (xs ++ ys)) (.add (addList xs) (addList ys)) := by
  intro ρ _
  simp only [Target.eval, addList_eval, List.map_append]
  exact ScalarFold.append (· + ·) 0 BitVec.add_assoc (by intro a; simp) _ _

/-- add.cancel-neg (sea-mlir ad732ed `include/sea/Expr/SeaMRules.hh`, `add`):
the summands `x` and `0 - x` of a flat sum, at any two positions (the
permutation `h`), drop together; the rest is unchanged. Exact for every `x`:
`x + (0 - x) = 0` modulo `2^w`. The C++ matches the term `x` itself (the same
hash-consed node) and removes one pair at a time, so a firing that removes
several pairs is this step repeated. -/
theorem addList_cancel_neg {n w : Nat} (x : Target n (.bv w)) {xs ys : List (Target n (.bv w))}
    (h : xs.Perm (x :: .sub (.bv 0) x :: ys)) :
    Equiv (fun _ => True) (addList xs) (addList ys) := by
  intro ρ _
  rw [addList_perm h ρ trivial]
  simp only [addList, List.foldr, Target.eval]
  rw [← BitVec.add_assoc]
  simp [BitVec.add_right_neg]

theorem mulList_append {n w : Nat} (xs ys : List (Target n (.bv w))) :
    Equiv (fun _ => True) (mulList (xs ++ ys)) (.mul (mulList xs) (mulList ys)) := by
  intro ρ _
  simp only [Target.eval, mulList_eval, List.map_append]
  exact ScalarFold.append (· * ·) 1 BitVec.mul_assoc (by intro a; simp) _ _

theorem addList_singleton {n w : Nat} (x : Target n (.bv w)) :
    Equiv (fun _ => True) (addList [x]) x := by
  intro ρ _
  simp [addList, Target.eval]

theorem mulList_singleton {n w : Nat} (x : Target n (.bv w)) :
    Equiv (fun _ => True) (mulList [x]) x := by
  intro ρ _
  simp [mulList, Target.eval]

/-- An emitter can compose a permutation with folding under two unchanged heads. -/
theorem mulList_certificate_example {n : Nat} (x y : Target n (.bv 8)) :
    Equiv (fun _ => True) (mulList [x, .bv 3, y, .bv 2])
      (mulList [x, y, .bv 6]) := by
  have hp := mulList_perm (List.Perm.cons x (List.Perm.swap y (.bv 3) [.bv 2]))
  have hf := mulList_fold_literals (n := n) (w := 8) 3 2 []
  exact hp.trans (Equiv.mul_congr (Equiv.refl _ x)
    (Equiv.mul_congr (Equiv.refl _ y) hf))

end SeaM.Target
