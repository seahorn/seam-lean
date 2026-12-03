-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Target.Congruence
import SeaM.Target.Slice

/-! Ordered heterogeneous concatenation. Widths are part of the type, so
flattening never drops an ill-typed operand or permutes byte order. -/
namespace SeaM.Target

inductive ConcatList (n : Nat) : List Nat → Type where
  | nil : ConcatList n []
  | cons {w ws} : Target n (.bv w) → ConcatList n ws → ConcatList n (w :: ws)

namespace ConcatList

abbrev widthSum : List Nat → Nat
  | [] => 0
  | w :: ws => w + widthSum ws

@[simp] theorem widthSum_append (ws vs : List Nat) :
    widthSum (ws ++ vs) = widthSum ws + widthSum vs := by
  induction ws with
  | nil => simp [widthSum]
  | cons w ws ih => simp [widthSum, ih, Nat.add_assoc]

/-- The head contributes the most significant bits. The empty fold is bv0. -/
abbrev fold : ConcatList n ws → Target n (.bv (widthSum ws))
  | .nil => .bv 0
  | .cons x xs => .concat x xs.fold

abbrev append : ConcatList n ws → ConcatList n vs → ConcatList n (ws ++ vs)
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (xs.append ys)

/-- Flattening preserves operand order; only width reassociation needs a cast. -/
theorem fold_append (xs : ConcatList n ws) (ys : ConcatList n vs) :
    Equiv (fun _ => True) (xs.append ys).fold
      (.cast (by simp) (.concat xs.fold ys.fold)) := by
  intro ρ _
  induction xs with
  | nil =>
    apply BitVec.eq_of_toNat_eq
    simp [append, Target.eval]
  | cons x xs ih =>
    change x.eval ρ ++ (xs.append ys).fold.eval ρ =
      ((x.eval ρ ++ xs.fold.eval ρ) ++ ys.fold.eval ρ).cast _
    change (xs.append ys).fold.eval ρ = (xs.fold.eval ρ ++ ys.fold.eval ρ).cast _ at ih
    rw [ih, BitVec.append_assoc]
    simp

theorem fold_singleton (x : Target n (.bv w)) :
    Equiv (fun _ => True) (.cast (by simp [widthSum]) (fold (.cons x .nil))) x := by
  intro ρ _
  simp [Target.eval, widthSum]

/-- Pointwise equivalence at a fixed width sequence lifts through the fold. -/
inductive Related (P : Env n → Prop) : ConcatList n ws → ConcatList n ws → Prop where
  | nil : Related P .nil .nil
  | cons {x y : Target n (.bv w)} {xs ys : ConcatList n ws} :
      Equiv P x y → Related P xs ys → Related P (.cons x xs) (.cons y ys)

theorem fold_congr {P : Env n → Prop} {xs ys : ConcatList n ws}
    (h : Related P xs ys) : Equiv P xs.fold ys.fold := by
  induction h with
  | nil => exact Equiv.refl _ _
  | cons h _ ih => exact h.concat_congr ih

/-- Merge adjacent heads, preserving every lower-order operand. -/
theorem fold_merge (x : Target n (.bv a)) (y : Target n (.bv b))
    (xs : ConcatList n ws) :
    Equiv (fun _ => True) (fold (.cons x (.cons y xs)))
      (.cast (by simp [widthSum, Nat.add_assoc]) (fold (.cons (.concat x y) xs))) := by
  intro ρ _
  change x.eval ρ ++ (y.eval ρ ++ xs.fold.eval ρ) =
    ((x.eval ρ ++ y.eval ρ) ++ xs.fold.eval ρ).cast _
  exact BitVec.append_assoc'

theorem fold_literals (x : BitVec a) (y : BitVec b) (xs : ConcatList n ws) :
    Equiv (fun _ => True) (fold (.cons (.bv x) (.cons (.bv y) xs)))
      (.cast (by simp [widthSum, Nat.add_assoc]) (fold (.cons (.bv (x ++ y)) xs))) := by
  exact fold_merge (.bv x) (.bv y) xs

/-- Merge adjacent operands at any position, preserving prefix and suffix. -/
theorem fold_merge_at {n a b : Nat} {ps ws : List Nat} (pre : ConcatList n ps)
    (x : Target n (.bv a)) (y : Target n (.bv b)) (post : ConcatList n ws) :
    Equiv (fun _ => True) (fold (pre.append (.cons x (.cons y post))))
      (.cast (by simp [widthSum, Nat.add_assoc])
        (fold (pre.append (.cons (.concat x y) post)))) := by
  induction pre with
  | nil => exact fold_merge x y post
  | cons z zs ih =>
    intro ρ _
    change z.eval ρ ++ (fold (zs.append (.cons x (.cons y post)))).eval ρ =
      (z.eval ρ ++ (fold (zs.append (.cons (.concat x y) post))).eval ρ).cast _
    rw [ih ρ trivial]
    simp [Target.eval]

/-- Splice a nested concatenation at any position without changing order. -/
theorem fold_flatten_at {n : Nat} {ps bs ws : List Nat} (pre : ConcatList n ps)
    (B : ConcatList n bs) (post : ConcatList n ws) :
    Equiv (fun _ => True) (fold (pre.append (.cons B.fold post)))
      (.cast (by simp [widthSum]) (fold (pre.append (B.append post)))) := by
  induction pre with
  | nil =>
    intro ρ _
    have h := fold_append B post ρ trivial
    change (fold (B.append post)).eval ρ = (B.fold.eval ρ ++ post.fold.eval ρ).cast _ at h
    change B.fold.eval ρ ++ post.fold.eval ρ = ((fold (B.append post)).eval ρ).cast _
    rw [h]
    simp
  | cons z zs ih =>
    intro ρ _
    change z.eval ρ ++ (fold (zs.append (.cons B.fold post))).eval ρ =
      (z.eval ρ ++ (fold (zs.append (B.append post))).eval ρ).cast _
    rw [ih ρ trivial]
    simp [Target.eval]

/-- Casts between equal slice lengths preserve the slice value. -/
theorem extractLsb'_cast_len {w : Nat} (x : BitVec w) (s l1 l2 : Nat) (h : l1 = l2) :
    (x.extractLsb' s l1).cast h = x.extractLsb' s l2 := by subst h; rfl

/-- Inclusive extract bounds match production's adjacent-slice merge. -/
theorem prod_concat_merge {n w : Nat} (x : Target n (.bv w)) (h1 l1 h2 l2 : Nat)
    (hadj : l1 = h2 + 1) (ho1 : l1 ≤ h1) (ho2 : l2 ≤ h2) :
    Equiv (fun _ => True) (.concat (prodExtract h1 l1 x) (prodExtract h2 l2 x))
      (.cast (by omega) (prodExtract h1 l2 x)) := by
  intro ρ _
  have h := concat_adjacent_slices x l2 (h2 - l2 + 1) (h1 - l1 + 1) ρ trivial
  have e1 : l2 + (h2 - l2 + 1) = l1 := by omega
  rw [e1] at h
  simp only [prodExtract, Target.eval] at h ⊢
  rw [h, extractLsb'_cast_len]

-- Production unit test `partial-merge`:
--    concat(a, c[31:24], c[23:16], c[7:0]) ~> concat(a, c[31:16], c[7:0]).
theorem partial_merge_certificate_example {n : Nat} (a : Target n (.bv 8)) (c : Target n (.bv 32)) :
    Equiv (fun _ => True)
      (fold (.cons a (.cons (prodExtract 31 24 c) (.cons (prodExtract 23 16 c)
        (.cons (prodExtract 7 0 c) .nil)))))
      (.cast (by decide) (fold (.cons a (.cons (prodExtract 31 16 c)
        (.cons (prodExtract 7 0 c) .nil))))) := by
  have h1 := fold_merge_at (.cons a .nil) (prodExtract 31 24 c) (prodExtract 23 16 c)
    (.cons (prodExtract 7 0 c) .nil)
  have hm := prod_concat_merge c 31 24 23 16 rfl (by decide) (by decide)
  have hr : Related (fun _ : Env n => True)
      (.cons a (.cons (.concat (prodExtract 31 24 c) (prodExtract 23 16 c))
        (.cons (prodExtract 7 0 c) .nil)))
      (.cons a (.cons (prodExtract 31 16 c) (.cons (prodExtract 7 0 c) .nil))) :=
    .cons (Equiv.refl _ _) (.cons (hm.trans (by intro ρ _; simp [Target.eval])) (.cons (Equiv.refl _ _) .nil))
  exact h1.trans ((fold_congr hr).cast_congr _)

-- Production unit test `num`: concat(0x12, 0x34, a) ~> concat(0x1234, a).
theorem num_certificate_example {n : Nat} (a : Target n (.bv 8)) :
    Equiv (fun _ => True)
      (fold (.cons (.bv (0x12 : BitVec 8)) (.cons (.bv (0x34 : BitVec 8)) (.cons a .nil))))
      (.cast (by decide) (fold (.cons (.bv (0x1234 : BitVec 16)) (.cons a .nil)))) := by
  have h := fold_literals (n := n) (0x12 : BitVec 8) (0x34 : BitVec 8) (.cons a .nil)
  have hr : Related (fun _ : Env n => True)
      (.cons (.bv ((0x12 : BitVec 8) ++ (0x34 : BitVec 8))) (.cons a .nil))
      (.cons (.bv (0x1234 : BitVec 16)) (.cons a .nil)) :=
    .cons (by intro ρ _; show ((0x12 : BitVec 8) ++ (0x34 : BitVec 8)) = (0x1234 : BitVec (8 + 8)); decide) (.cons (Equiv.refl _ _) .nil)
  exact h.trans ((fold_congr hr).cast_congr _)

-- Production unit test `concat-span`: extract(21, 12, concat(a, b, c, d)) ~>
--    concat(b[5:0], c[7:4]), through the binary slice laws over the fold.
theorem concat_span_certificate_example {n : Nat} (a b c d : Target n (.bv 8)) :
    Equiv (fun _ => True)
      (prodExtract 21 12 (fold (.cons a (.cons b (.cons c (.cons d .nil))))))
      (.cast (by decide) (.concat (prodExtract 5 0 b) (prodExtract 7 4 c))) := by
  have s1 := slice_concat_low a (fold (.cons b (.cons c (.cons d .nil)))) 12 10 (by decide)
  have s2 := slice_concat_cross b (fold (.cons c (.cons d .nil))) 12 10 (by decide) (by decide)
  have s3 := slice_concat_high c (fold (.cons d .nil)) 12 4 (by decide)
  exact s1.trans (s2.trans (((Equiv.refl _ _).concat_congr s3).cast_congr _))

-- A fold with the trailing unit versus the binary shape: fold [p, q] has width
--    w1 + (w2 + 0), so relating a parts list to a binary concat needs the unit law.
theorem fold_pair {n w1 w2 : Nat} (p : Target n (.bv w1)) (q : Target n (.bv w2)) :
    Equiv (fun _ => True) (fold (.cons p (.cons q .nil))) (.cast (by simp [widthSum]) (.concat p q)) := by
  intro ρ _
  apply BitVec.eq_of_toNat_eq
  simp [Target.eval, widthSum, BitVec.toNat_append]


theorem flatten_certificate_example {n : Nat} (a b c d : Target n (.bv 8)) :
    Equiv (fun _ => True)
      (fold (.cons a (.cons (fold (.cons b (.cons c .nil))) (.cons d .nil))))
      (.cast (by decide) (fold (.cons a (.cons b (.cons c (.cons d .nil)))))) :=
  fold_flatten_at (.cons a .nil) (.cons b (.cons c .nil)) (.cons d .nil)

theorem flatten_head_example {n : Nat} (a b x : Target n (.bv 8)) :
    Equiv (fun _ => True)
      (fold (.cons (fold (.cons a (.cons b .nil))) (.cons x .nil)))
      (.cast (by decide) (fold (.cons a (.cons b (.cons x .nil))))) :=
  fold_flatten_at .nil (.cons a (.cons b .nil)) (.cons x .nil)

-- concat-span ending at the fold of the parts list (production's BCONCAT
--    output as translated), composing the example with fold_pair.
theorem concat_span_to_fold {n : Nat} (a b c d : Target n (.bv 8)) :
    Equiv (fun _ => True)
      (prodExtract 21 12 (fold (.cons a (.cons b (.cons c (.cons d .nil))))))
      (.cast (by decide) (fold (.cons (prodExtract 5 0 b) (.cons (prodExtract 7 4 c) .nil)))) := by
  intro ρ _
  have h1 := concat_span_certificate_example a b c d ρ trivial
  have h2 := fold_pair (prodExtract 5 0 b) (prodExtract 7 4 c) ρ trivial
  apply BitVec.eq_of_toNat_eq
  rw [h1]
  simp only [Target.eval] at h2 ⊢
  rw [h2]
  simp


/-- Concatenation is ordered even when the operand widths agree. -/
theorem permutation_invalid :
    ((1 : BitVec 8) ++ (2 : BitVec 8)) ≠ ((2 : BitVec 8) ++ (1 : BitVec 8)) := by
  decide

end ConcatList
end SeaM.Target
