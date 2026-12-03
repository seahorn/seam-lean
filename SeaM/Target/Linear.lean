-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.ScalarFold
import SeaM.Target.LowZero

/-! Additive equality certificates. The caller supplies collection and
multiset-decomposition evidence; no sorting or collector is implemented. -/
namespace SeaM.Target

/-- Cancel a shared value and transfer the right literal to the left.
All arithmetic, including the literal difference, is modulo 2^w. -/
theorem eq_linear_step {n w : Nat} (common x y : Target n (.bv w))
    (ca cb : BitVec w) :
    Equiv (fun _ => True)
      (.eq (.add common (.add x (.bv ca))) (.add common (.add y (.bv cb))))
      (.eq (.add x (.bv (ca-cb))) y) := by
  intro ρ _
  simp only [Target.eval]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have h' := congrArg (fun v => v - common.eval ρ) h
    simp only [BitVec.add_comm (common.eval ρ), BitVec.add_sub_cancel] at h'
    have h'' := congrArg (fun v => v - cb) h'
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_sub_cancel, BitVec.add_right_neg] using h''
  · intro h
    have h' := congrArg (fun v => v + cb) h
    have hx : x.eval ρ + (ca-cb) + cb = x.eval ρ + ca := by
      rw [BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [hx] at h'
    exact congrArg (fun v => common.eval ρ + v) h'

/-- A collected side consists of an ordered term list and one folded literal. -/
def linearForm {n w : Nat} (xs : List (Target n (.bv w))) (c : BitVec w) :
    Target n (.bv w) := .add (addList xs) (.bv c)

theorem linearForm_atom {n w : Nat} (x : Target n (.bv w)) :
    Equiv (fun _ => True) x (linearForm [x] 0) := by
  intro ρ _
  simp [linearForm, addList, Target.eval]

theorem linearForm_literal {n w : Nat} (c : BitVec w) :
    Equiv (fun _ => True) (.bv c : Target n (.bv w)) (linearForm [] c) := by
  intro ρ _
  simp [linearForm, addList, Target.eval]

/-- Compose collection evidence, retaining order and adding constants modulo width. -/
theorem linearForm_join {n w : Nat} (xs ys : List (Target n (.bv w))) (ca cb : BitVec w) :
    Equiv (fun _ => True) (.add (linearForm xs ca) (linearForm ys cb))
      (linearForm (xs ++ ys) (ca+cb)) := by
  intro ρ _
  have he := addList_append xs ys ρ trivial
  change ((addList xs).eval ρ + ca) + ((addList ys).eval ρ + cb) =
    (addList (xs ++ ys)).eval ρ + (ca+cb)
  rw [he]
  change ((addList xs).eval ρ + ca) + ((addList ys).eval ρ + cb) =
    ((addList xs).eval ρ + (addList ys).eval ρ) + (ca+cb)
  rw [BitVec.add_assoc, ← BitVec.add_assoc ca, BitVec.add_comm ca,
    BitVec.add_assoc, BitVec.add_assoc]

theorem linearForm_split {n w : Nat} {xs common rest : List (Target n (.bv w))}
    (h : xs.Perm (common ++ rest)) (c : BitVec w) :
    Equiv (fun _ => True) (linearForm xs c)
      (.add (addList common) (linearForm rest c)) :=
  ((addList_perm h).add_congr (Equiv.refl _ (.bv c))).trans
    (((addList_append common rest).add_congr (Equiv.refl _ (.bv c))).trans
      (add_associate (addList common) (addList rest) (.bv c)))

/-- Multiplicity is certified by permutations with the *same* common list. -/
theorem eq_linear_cancel {n w : Nat}
    {as bs common left right : List (Target n (.bv w))}
    (ha : as.Perm (common ++ left)) (hb : bs.Perm (common ++ right))
    (ca cb : BitVec w) :
    Equiv (fun _ => True) (.eq (linearForm as ca) (linearForm bs cb))
      (.eq (linearForm left (ca-cb)) (addList right)) :=
  ((linearForm_split ha ca).eq_congr (linearForm_split hb cb)).trans
    (eq_linear_step (addList common) (addList left) (addList right) ca cb)

/-- Connect arbitrary original sides to the cancellation certificate.
Collection is supplied as semantic evidence under the same assumptions P. -/
theorem eq_linear_certificate {P : Env n → Prop} {a b : Target n (.bv w)}
    {as bs common left right : List (Target n (.bv w))} (ca cb : BitVec w)
    (ha : Equiv P a (linearForm as ca)) (hb : Equiv P b (linearForm bs cb))
    (pa : as.Perm (common ++ left)) (pb : bs.Perm (common ++ right)) :
    Equiv P (.eq a b) (.eq (linearForm left (ca-cb)) (addList right)) :=
  (ha.eq_congr hb).trans ((eq_linear_cancel pa pb ca cb).weaken (fun _ _ => trivial))

/-- Right residual empty: move the difference to the right and negate it. -/
theorem eq_linear_right_empty {n w : Nat} (x : Target n (.bv w)) (d : BitVec w) :
    Equiv (fun _ => True) (.eq (.add x (.bv d)) (.bv 0)) (.eq x (.bv (-d))) := by
  intro ρ _
  apply Bool.eq_iff_iff.mpr
  change (x.eval ρ + d == 0) = true ↔ (x.eval ρ == -d) = true
  simp only [beq_iff_eq]
  simpa using (BitVec.eq_sub_iff_add_eq (x := x.eval ρ) (y := d) (z := 0)).symm

/-- Left residual empty: put the right residual on the left without negating d. -/
theorem eq_linear_left_empty {n w : Nat} (y : Target n (.bv w)) (d : BitVec w) :
    Equiv (fun _ => True) (.eq (.add (.bv 0) (.bv d)) y) (.eq y (.bv d)) := by
  intro ρ _
  simp [Target.eval, BEq.beq, eq_comm]

/-- Both residuals empty: compare the modular difference with zero. -/
theorem eq_linear_both_empty {n w : Nat} (d : BitVec w) :
    Equiv (fun _ => True) (.eq (.add (.bv 0) (.bv d)) (.bv 0) : Target n .bool)
      (.bool (d == 0)) := by
  intro ρ _
  simp [Target.eval]

/-- Either residual order is sound when the literal difference changes sign. -/
theorem eq_linear_swap {n w : Nat} (x y : Target n (.bv w)) (d : BitVec w) :
    Equiv (fun _ => True) (.eq (.add x (.bv d)) y) (.eq (.add y (.bv (-d))) x) := by
  intro ρ _
  apply Bool.eq_iff_iff.mpr
  change (x.eval ρ + d == y.eval ρ) = true ↔ (y.eval ρ + -d == x.eval ρ) = true
  simp only [beq_iff_eq]
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_eq_iff_eq_add]
  exact eq_comm

/-- Two copies on the left and one on the right leave one copy, not zero. -/
theorem linear_duplicate_example {n w : Nat} (x : Target n (.bv w)) :
    Equiv (fun _ => True) (.eq (linearForm [x,x] 0) (linearForm [x] 0))
      (.eq x (.bv 0)) := by
  have h := eq_linear_cancel (common := [x]) (left := [x]) (right := [])
    (List.Perm.refl _) (List.Perm.refl _) (0 : BitVec w) 0
  have hz : (0 : BitVec w) - 0 = 0 := by simp
  simp only [hz] at h
  exact h.trans ((add_zero (addList [x])).eq_congr (Equiv.refl _ (.bv 0)) |>.trans
    ((addList_singleton x).eq_congr (Equiv.refl _ (.bv 0))))

/-- Transferring a literal requires cb-ca, not ca-cb, on the right. -/
theorem linear_literal_sign_control :
    ((5 : BitVec 8) + 3 == 8) = true ∧ ((5 : BitVec 8) == (3-8)) = false := by
  decide

/-- A full refusal consumes an equivalence from the original equation,
so a caller cannot silently omit production's preceding linear step. -/
theorem eq_linear_low_zero {P : Env n → Prop} {a b l : Target n (.bv w)}
    (v : BitVec w) (hlinear : Equiv P (.eq a b) (.eq l (.bv v)))
    (hlow : HasLowZero P k l) (hv : ¬ 2^k ∣ v.toNat) :
    Equiv P (.eq a b) (.bool false) :=
  hlinear.trans (eq_low_zero hlow v hv)

/-- **`bv.eq.low-zero2` after `bv.eq.linear`**: the linear certificate
rewrites `a = b` to `A + d = B`, and `eq_low_zero2` refutes that equation.
Production tests the rearranged sides, so the refusal consumes the
certificate, as in `eq_linear_low_zero`. -/
theorem eq_linear_low_zero2 {P : Env n → Prop} {a b A B : Target n (.bv w)}
    (d : BitVec w) (hlinear : Equiv P (.eq a b) (.eq (.add A (.bv d)) B))
    (hA : HasLowZero P k A) (hB : HasLowZero P k B) (hd : ¬ 2 ^ k ∣ d.toNat) :
    Equiv P (.eq a b) (.bool false) :=
  hlinear.trans (eq_low_zero2 hA hB d hd)

/-- The production low-zero-sum shape: collection must remove the odd constant
before low-zero evidence can reject the equation. -/
theorem linear_low_zero_sum_example {n : Nat} (x y : Target n (.bv 8)) :
    Equiv (fun _ => True)
      (.eq (addList [.mul x (.bv 8), .mul y (.bv 16), .bv 3]) (.bv 8))
      (.bool false) := by
  let a : Target n (.bv 8) := .mul x (.bv 8)
  let b : Target n (.bv 8) := .mul y (.bv 16)
  have ha := ((linearForm_atom a).add_congr (linearForm_atom b)).trans
    (linearForm_join [a] [b] 0 0)
  have hc := (ha.add_congr (linearForm_literal (n := n) (3 : BitVec 8))).trans
    (linearForm_join [a,b] [] 0 3)
  have grouped : Equiv (fun _ => True) (addList [a,b,.bv 3])
      (.add (.add a b) (.bv 3)) := by
    intro ρ _
    simp [addList, Target.eval, BitVec.add_assoc]
  have he := eq_linear_certificate (common := []) (left := [a,b]) (right := [])
    3 8 (grouped.trans hc) (linearForm_literal 8) (List.Perm.refl _) (List.Perm.refl _)
  have hr := he.trans (eq_linear_right_empty (addList [a,b]) (3-8))
  have h8 : HasLowZero (fun _ : Env n => True) 3 a :=
    (HasLowZero.trivial x).mul
      (HasLowZero.literal (k := 3) (v := (8 : BitVec 8)) (by unfold LowZero; decide))
  have h16 : HasLowZero (fun _ : Env n => True) 4 b :=
    (HasLowZero.trivial y).mul
      (HasLowZero.literal (k := 4) (v := (16 : BitVec 8)) (by unfold LowZero; decide))
  have compact : Equiv (fun _ => True) (addList [a,b]) (.add a b) :=
    (Equiv.refl _ a).add_congr (add_zero b)
  have hr' := hr.trans (compact.eq_congr (Equiv.refl _ (.bv 5)))
  exact eq_linear_low_zero 5 hr' (h8.add h16) (by decide)

end SeaM.Target
