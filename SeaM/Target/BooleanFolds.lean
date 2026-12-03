-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.ScalarFold

/-! N-ary Boolean rules on the explicit Target constructors. -/
namespace SeaM.Target

def boolAndList {n : Nat} (xs : List (Target n .bool)) : Target n .bool :=
  xs.foldr Target.boolAnd (.bool true)

theorem boolAndList_eval {n : Nat} (xs : List (Target n .bool)) (ρ : Env n) :
    (boolAndList xs).eval ρ = (xs.map (Target.eval ρ)).foldr (· && ·) true :=
  ScalarFold.hom (Target.eval ρ) Target.boolAnd (· && ·) (.bool true) (fun _ _ => rfl) xs

theorem boolAndList_perm {n : Nat} {xs ys : List (Target n .bool)} (h : xs.Perm ys) :
    Equiv (fun _ => True) (boolAndList xs) (boolAndList ys) := by
  intro ρ _
  rw [boolAndList_eval, boolAndList_eval]
  exact ScalarFold.perm (· && ·) true Bool.and_assoc Bool.and_comm (h.map _)

theorem boolAndList_append {n : Nat} (xs ys : List (Target n .bool)) :
    Equiv (fun _ => True) (boolAndList (xs ++ ys)) (.boolAnd (boolAndList xs) (boolAndList ys)) := by
  intro ρ _
  simp only [Target.eval, boolAndList_eval, List.map_append]
  exact ScalarFold.append (· && ·) true Bool.and_assoc (by intro a; simp) _ _

theorem boolAndList_singleton {n : Nat} (x : Target n .bool) :
    Equiv (fun _ => True) (boolAndList [x]) x := by
  intro ρ _
  simp [boolAndList, Target.eval]

theorem boolAndList_drop_unit {n : Nat} (xs : List (Target n .bool)) :
    Equiv (fun _ => True) (boolAndList (.bool true :: xs)) (boolAndList xs) := by
  intro ρ _
  simp [boolAndList, Target.eval]

theorem boolAndList_absorber {n : Nat} (xs : List (Target n .bool)) :
    Equiv (fun _ => True) (boolAndList (.bool false :: xs)) (.bool false) := by
  intro ρ _
  simp [boolAndList, Target.eval]

theorem boolAndList_duplicate {n : Nat} (x : Target n .bool) (xs : List (Target n .bool)) :
    Equiv (fun _ => True) (boolAndList (x :: x :: xs)) (boolAndList (x :: xs)) := by
  intro ρ _
  cases hx : x.eval ρ <;> simp [boolAndList, Target.eval, hx]

theorem boolAndList_complement {n : Nat} (x : Target n .bool) (xs : List (Target n .bool)) :
    Equiv (fun _ => True) (boolAndList (x :: .boolNot x :: xs)) (.bool false) := by
  intro ρ _
  cases hx : x.eval ρ <;> simp [boolAndList, Target.eval, hx]

def boolOrList {n : Nat} (xs : List (Target n .bool)) : Target n .bool :=
  xs.foldr Target.boolOr (.bool false)

theorem boolOrList_eval {n : Nat} (xs : List (Target n .bool)) (ρ : Env n) :
    (boolOrList xs).eval ρ = (xs.map (Target.eval ρ)).foldr (· || ·) false :=
  ScalarFold.hom (Target.eval ρ) Target.boolOr (· || ·) (.bool false) (fun _ _ => rfl) xs

theorem boolOrList_perm {n : Nat} {xs ys : List (Target n .bool)} (h : xs.Perm ys) :
    Equiv (fun _ => True) (boolOrList xs) (boolOrList ys) := by
  intro ρ _
  rw [boolOrList_eval, boolOrList_eval]
  exact ScalarFold.perm (· || ·) false Bool.or_assoc Bool.or_comm (h.map _)

theorem boolOrList_append {n : Nat} (xs ys : List (Target n .bool)) :
    Equiv (fun _ => True) (boolOrList (xs ++ ys)) (.boolOr (boolOrList xs) (boolOrList ys)) := by
  intro ρ _
  simp only [Target.eval, boolOrList_eval, List.map_append]
  exact ScalarFold.append (· || ·) false Bool.or_assoc (by intro a; simp) _ _

theorem boolOrList_singleton {n : Nat} (x : Target n .bool) :
    Equiv (fun _ => True) (boolOrList [x]) x := by
  intro ρ _
  simp [boolOrList, Target.eval]

theorem boolOrList_drop_unit {n : Nat} (xs : List (Target n .bool)) :
    Equiv (fun _ => True) (boolOrList (.bool false :: xs)) (boolOrList xs) := by
  intro ρ _
  simp [boolOrList, Target.eval]

theorem boolOrList_absorber {n : Nat} (xs : List (Target n .bool)) :
    Equiv (fun _ => True) (boolOrList (.bool true :: xs)) (.bool true) := by
  intro ρ _
  simp [boolOrList, Target.eval]

theorem boolOrList_duplicate {n : Nat} (x : Target n .bool) (xs : List (Target n .bool)) :
    Equiv (fun _ => True) (boolOrList (x :: x :: xs)) (boolOrList (x :: xs)) := by
  intro ρ _
  cases hx : x.eval ρ <;> simp [boolOrList, Target.eval, hx]

theorem boolOrList_complement {n : Nat} (x : Target n .bool) (xs : List (Target n .bool)) :
    Equiv (fun _ => True) (boolOrList (x :: .boolNot x :: xs)) (.bool true) := by
  intro ρ _
  cases hx : x.eval ρ <;> simp [boolOrList, Target.eval, hx]

end SeaM.Target
