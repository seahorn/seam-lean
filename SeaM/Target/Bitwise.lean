-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.ScalarFold

/-! Bitwise scalar normalization on explicit Target constructors.
The list laws preserve multiplicity except where an additional idempotence
or XOR cancellation equation explicitly removes entries. -/
namespace SeaM.Target

theorem bvAnd_assoc {n w : Nat} (a b c : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvAnd (.bvAnd a b) c) (.bvAnd a (.bvAnd b c)) := by
  intro ρ _
  exact BitVec.and_assoc _ _ _

theorem bvAnd_comm {n w : Nat} (a b : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvAnd a b) (.bvAnd b a) := by
  intro ρ _
  exact BitVec.and_comm _ _

theorem bvAnd_unit {n w : Nat} (a : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvAnd a (.bv (BitVec.allOnes w))) a := by
  intro ρ _
  simp [Target.eval]

theorem bvAnd_literal {n w : Nat} (a b : BitVec w) :
    Equiv (fun _ => True) (.bvAnd (.bv a) (.bv b) : Target n (.bv w))
      (.bv (a &&& b)) := by intro ρ _; rfl

theorem Equiv.bvAnd_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.bvAnd a c) (.bvAnd b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem bvAnd_self {n w : Nat} (a : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvAnd a a) a := by
  intro ρ _
  simp [Target.eval]

def bvAndList {n w : Nat} (xs : List (Target n (.bv w))) : Target n (.bv w) :=
  xs.foldr Target.bvAnd (.bv (BitVec.allOnes w))

theorem bvAndList_eval {n w : Nat} (xs : List (Target n (.bv w))) (ρ : Env n) :
    (bvAndList xs).eval ρ = (xs.map (Target.eval ρ)).foldr (· &&& ·) (BitVec.allOnes w) :=
  ScalarFold.hom (Target.eval ρ) Target.bvAnd (· &&& ·) (.bv (BitVec.allOnes w)) (fun _ _ => rfl) xs

theorem bvAndList_perm {n w : Nat} {xs ys : List (Target n (.bv w))} (h : xs.Perm ys) :
    Equiv (fun _ => True) (bvAndList xs) (bvAndList ys) := by
  intro ρ _
  rw [bvAndList_eval, bvAndList_eval]
  exact ScalarFold.perm (· &&& ·) (BitVec.allOnes w) BitVec.and_assoc BitVec.and_comm (h.map _)

theorem bvAndList_append {n w : Nat} (xs ys : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvAndList (xs ++ ys)) (.bvAnd (bvAndList xs) (bvAndList ys)) := by
  intro ρ _
  simp only [Target.eval, bvAndList_eval, List.map_append]
  exact ScalarFold.append (· &&& ·) (BitVec.allOnes w) BitVec.and_assoc (by intro a; simp) _ _

theorem bvAndList_singleton {n w : Nat} (x : Target n (.bv w)) :
    Equiv (fun _ => True) (bvAndList [x]) x := by
  intro ρ _
  simp [bvAndList, Target.eval]

theorem bvAndList_drop_unit {n w : Nat} (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvAndList (.bv (BitVec.allOnes w) :: xs)) (bvAndList xs) := by
  intro ρ _
  simp [bvAndList, Target.eval]

theorem bvAndList_fold_literals {n w : Nat} (a b : BitVec w) (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvAndList (.bv a :: .bv b :: xs))
      (bvAndList (.bv (a &&& b) :: xs)) := by
  intro ρ _
  simp only [bvAndList, List.foldr, Target.eval]
  exact (BitVec.and_assoc _ _ _).symm

theorem bvAndList_duplicate {n w : Nat}
    (x : Target n (.bv w)) (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvAndList (x :: x :: xs)) (bvAndList (x :: xs)) := by
  intro ρ _
  simp only [bvAndList, List.foldr, Target.eval]
  rw [← BitVec.and_assoc]
  simp

theorem bvAnd_absorber {n w : Nat} (x : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvAnd x (.bv (0))) (.bv (0)) := by
  intro ρ _
  simp [Target.eval]

theorem bvAndList_absorber {n w : Nat} (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvAndList (.bv (0) :: xs)) (.bv (0)) := by
  intro ρ _
  simp [bvAndList, Target.eval]

theorem bvOr_assoc {n w : Nat} (a b c : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvOr (.bvOr a b) c) (.bvOr a (.bvOr b c)) := by
  intro ρ _
  exact BitVec.or_assoc _ _ _

theorem bvOr_comm {n w : Nat} (a b : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvOr a b) (.bvOr b a) := by
  intro ρ _
  exact BitVec.or_comm _ _

theorem bvOr_unit {n w : Nat} (a : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvOr a (.bv (0))) a := by
  intro ρ _
  simp [Target.eval]

theorem bvOr_literal {n w : Nat} (a b : BitVec w) :
    Equiv (fun _ => True) (.bvOr (.bv a) (.bv b) : Target n (.bv w))
      (.bv (a ||| b)) := by intro ρ _; rfl

theorem Equiv.bvOr_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.bvOr a c) (.bvOr b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem bvOr_self {n w : Nat} (a : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvOr a a) a := by
  intro ρ _
  simp [Target.eval]

def bvOrList {n w : Nat} (xs : List (Target n (.bv w))) : Target n (.bv w) :=
  xs.foldr Target.bvOr (.bv (0))

theorem bvOrList_eval {n w : Nat} (xs : List (Target n (.bv w))) (ρ : Env n) :
    (bvOrList xs).eval ρ = (xs.map (Target.eval ρ)).foldr (· ||| ·) (0) :=
  ScalarFold.hom (Target.eval ρ) Target.bvOr (· ||| ·) (.bv (0)) (fun _ _ => rfl) xs

theorem bvOrList_perm {n w : Nat} {xs ys : List (Target n (.bv w))} (h : xs.Perm ys) :
    Equiv (fun _ => True) (bvOrList xs) (bvOrList ys) := by
  intro ρ _
  rw [bvOrList_eval, bvOrList_eval]
  exact ScalarFold.perm (· ||| ·) (0) BitVec.or_assoc BitVec.or_comm (h.map _)

theorem bvOrList_append {n w : Nat} (xs ys : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvOrList (xs ++ ys)) (.bvOr (bvOrList xs) (bvOrList ys)) := by
  intro ρ _
  simp only [Target.eval, bvOrList_eval, List.map_append]
  exact ScalarFold.append (· ||| ·) (0) BitVec.or_assoc (by intro a; simp) _ _

theorem bvOrList_singleton {n w : Nat} (x : Target n (.bv w)) :
    Equiv (fun _ => True) (bvOrList [x]) x := by
  intro ρ _
  simp [bvOrList, Target.eval]

theorem bvOrList_drop_unit {n w : Nat} (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvOrList (.bv (0) :: xs)) (bvOrList xs) := by
  intro ρ _
  simp [bvOrList, Target.eval]

theorem bvOrList_fold_literals {n w : Nat} (a b : BitVec w) (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvOrList (.bv a :: .bv b :: xs))
      (bvOrList (.bv (a ||| b) :: xs)) := by
  intro ρ _
  simp only [bvOrList, List.foldr, Target.eval]
  exact (BitVec.or_assoc _ _ _).symm

theorem bvOrList_duplicate {n w : Nat}
    (x : Target n (.bv w)) (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvOrList (x :: x :: xs)) (bvOrList (x :: xs)) := by
  intro ρ _
  simp only [bvOrList, List.foldr, Target.eval]
  rw [← BitVec.or_assoc]
  simp

theorem bvOr_absorber {n w : Nat} (x : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvOr x (.bv (BitVec.allOnes w))) (.bv (BitVec.allOnes w)) := by
  intro ρ _
  simp [Target.eval]

theorem bvOrList_absorber {n w : Nat} (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvOrList (.bv (BitVec.allOnes w) :: xs)) (.bv (BitVec.allOnes w)) := by
  intro ρ _
  simp [bvOrList, Target.eval]

theorem bvXor_assoc {n w : Nat} (a b c : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvXor (.bvXor a b) c) (.bvXor a (.bvXor b c)) := by
  intro ρ _
  exact BitVec.xor_assoc _ _ _

theorem bvXor_comm {n w : Nat} (a b : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvXor a b) (.bvXor b a) := by
  intro ρ _
  exact BitVec.xor_comm _ _

theorem bvXor_unit {n w : Nat} (a : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvXor a (.bv (0))) a := by
  intro ρ _
  simp [Target.eval]

theorem bvXor_literal {n w : Nat} (a b : BitVec w) :
    Equiv (fun _ => True) (.bvXor (.bv a) (.bv b) : Target n (.bv w))
      (.bv (a ^^^ b)) := by intro ρ _; rfl

theorem Equiv.bvXor_congr {n w : Nat} {P : Env n → Prop}
    {a b c d : Target n (.bv w)} (h₁ : Equiv P a b) (h₂ : Equiv P c d) :
    Equiv P (.bvXor a c) (.bvXor b d) := by
  intro ρ hp
  simp only [Target.eval, h₁ ρ hp, h₂ ρ hp]

theorem bvXor_self {n w : Nat} (a : Target n (.bv w)) :
    Equiv (fun _ => True) (.bvXor a a) (.bv 0) := by
  intro ρ _
  simp [Target.eval]

def bvXorList {n w : Nat} (xs : List (Target n (.bv w))) : Target n (.bv w) :=
  xs.foldr Target.bvXor (.bv (0))

theorem bvXorList_eval {n w : Nat} (xs : List (Target n (.bv w))) (ρ : Env n) :
    (bvXorList xs).eval ρ = (xs.map (Target.eval ρ)).foldr (· ^^^ ·) (0) :=
  ScalarFold.hom (Target.eval ρ) Target.bvXor (· ^^^ ·) (.bv (0)) (fun _ _ => rfl) xs

theorem bvXorList_perm {n w : Nat} {xs ys : List (Target n (.bv w))} (h : xs.Perm ys) :
    Equiv (fun _ => True) (bvXorList xs) (bvXorList ys) := by
  intro ρ _
  rw [bvXorList_eval, bvXorList_eval]
  exact ScalarFold.perm (· ^^^ ·) (0) BitVec.xor_assoc BitVec.xor_comm (h.map _)

theorem bvXorList_append {n w : Nat} (xs ys : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvXorList (xs ++ ys)) (.bvXor (bvXorList xs) (bvXorList ys)) := by
  intro ρ _
  simp only [Target.eval, bvXorList_eval, List.map_append]
  exact ScalarFold.append (· ^^^ ·) (0) BitVec.xor_assoc (by intro a; simp) _ _

theorem bvXorList_singleton {n w : Nat} (x : Target n (.bv w)) :
    Equiv (fun _ => True) (bvXorList [x]) x := by
  intro ρ _
  simp [bvXorList, Target.eval]

theorem bvXorList_drop_unit {n w : Nat} (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvXorList (.bv (0) :: xs)) (bvXorList xs) := by
  intro ρ _
  simp [bvXorList, Target.eval]

theorem bvXorList_fold_literals {n w : Nat} (a b : BitVec w) (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvXorList (.bv a :: .bv b :: xs))
      (bvXorList (.bv (a ^^^ b) :: xs)) := by
  intro ρ _
  simp only [bvXorList, List.foldr, Target.eval]
  exact (BitVec.xor_assoc _ _ _).symm

theorem bvXorList_cancel_pair {n w : Nat}
    (x : Target n (.bv w)) (xs : List (Target n (.bv w))) :
    Equiv (fun _ => True) (bvXorList (x :: x :: xs)) (bvXorList xs) := by
  intro ρ _
  simp only [bvXorList, List.foldr, Target.eval]
  rw [← BitVec.xor_assoc]
  simp

/-- XOR preserves parity, unlike AND/OR idempotence. -/
theorem xor_not_idempotent :
    ¬ (∀ x : BitVec 8, x ^^^ x = x) := by
  intro h
  have he := h 1
  exact absurd he (by decide)

/-- A certificate folds the numerals before dropping the duplicate. -/
theorem bvAndList_certificate_example {n : Nat} (x : Target n (.bv 8)) :
    Equiv (fun _ => True) (bvAndList [x, .bv 3, x, .bv 5])
      (bvAndList [x, .bv 1]) := by
  have hp := bvAndList_perm (List.Perm.cons x (List.Perm.swap x (.bv 3) [.bv 5]))
  have hf := (Equiv.refl (fun _ : Env n => True) x).bvAnd_congr
    ((Equiv.refl (fun _ : Env n => True) x).bvAnd_congr
      (bvAndList_fold_literals (n := n) (3 : BitVec 8) 5 []))
  exact hp.trans (hf.trans (bvAndList_duplicate x [.bv 1]))

/-- OpSem reads a bv1 as Boolean by comparing it with one. -/
def toBool1 {n : Nat} (x : Target n (.bv 1)) : Target n .bool := .eq x (.bv 1)

theorem toBool1_and {n : Nat} (a b : Target n (.bv 1)) :
    Equiv (fun _ => True) (toBool1 (.bvAnd a b)) (.boolAnd (toBool1 a) (toBool1 b)) := by
  intro ρ _
  have h : ∀ x y : BitVec 1, ((x &&& y) == 1) = ((x == 1) && (y == 1)) := by decide
  exact h (a.eval ρ) (b.eval ρ)

theorem toBool1_or {n : Nat} (a b : Target n (.bv 1)) :
    Equiv (fun _ => True) (toBool1 (.bvOr a b)) (.boolOr (toBool1 a) (toBool1 b)) := by
  intro ρ _
  have h : ∀ x y : BitVec 1, ((x ||| y) == 1) = ((x == 1) || (y == 1)) := by decide
  exact h (a.eval ρ) (b.eval ρ)

theorem toBool1_xor {n : Nat} (a b : Target n (.bv 1)) :
    Equiv (fun _ => True) (toBool1 (.bvXor a b)) (.boolNe (toBool1 a) (toBool1 b)) := by
  intro ρ _
  have h : ∀ x y : BitVec 1, ((x ^^^ y) == 1) = !((x == 1) == (y == 1)) := by decide
  exact h (a.eval ρ) (b.eval ρ)

end SeaM.Target
