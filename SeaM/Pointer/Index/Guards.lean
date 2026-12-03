-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.Promises

namespace SeaM.Pointer

/-- Flags do not change observable values. This does not transfer their promises. -/
theorem Term.index_flags_equal {n : Nat} (b : Term n .ptr) (xs : Indices n)
    (c k : Int) (f g : IndexFlag) :
    Term.ObsEquiv (fun _ => True) (.index b xs c k f) (.index b xs c k g) := by
  intro ρ _
  rfl

/-- Pulling an ITE from the base is a value equation, valid for every flag. -/
theorem Term.index_base_ite {n : Nat} (cond : Term n .bool) (p q : Term n .ptr)
    (xs : Indices n) (c k : Int) (f : IndexFlag) :
    Term.ObsEquiv (fun _ => True) (.index (.ite cond p q) xs c k f)
      (.ite cond (.index p xs c k f) (.index q xs c k f)) := by
  intro ρ _
  cases hc : cond.eval ρ <;> simp [observe, Term.eval, hc]

/-- Promise facts follow only the selected branch. No conjunction of both
branches' promises is inferred from an executed conditional access. -/
theorem indexPromise_ite_iff {n : Nat} (cond : Term n .bool) (p q : Term n .ptr)
    (xs : Indices n) (c : Int) (f : IndexFlag) (ρ : Environment n) :
    IndexPromise (.ite cond p q) xs c f ρ ↔
      if cond.eval ρ then IndexPromise p xs c f ρ else IndexPromise q xs c f ρ := by
  cases hc : cond.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    constructor <;> intro h
    all_goals
      exact ⟨h.positive_width, h.products, h.total, by simpa [Term.eval, hc] using h.address⟩

/-- Pull a conditional from an index operand, retaining the index operator. -/
theorem Term.index_index_ite {n : Nat} (cond : Term n .bool) (x y : Term n (.bv n))
    (s : Int) (xs : Indices n) (b : Term n .ptr) (c k : Int) (f : IndexFlag) :
    Term.ObsEquiv (fun _ => True)
      (.index b (.cons (.ite cond x y) s xs) c k f)
      (.ite cond (.index b (.cons x s xs) c k f) (.index b (.cons y s xs) c k f)) := by
  intro ρ _
  cases hc : cond.eval ρ <;> simp [observe, Term.eval, Indices.eval, hc]

theorem indexPromise_index_ite_iff {n : Nat} (cond : Term n .bool)
    (x y : Term n (.bv n)) (s : Int) (xs : Indices n) (b : Term n .ptr)
    (c : Int) (f : IndexFlag) (ρ : Environment n) :
    IndexPromise b (.cons (.ite cond x y) s xs) c f ρ ↔
      if cond.eval ρ then IndexPromise b (.cons x s xs) c f ρ
      else IndexPromise b (.cons y s xs) c f ρ := by
  cases hc : cond.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    constructor <;> intro h
    all_goals
      exact ⟨h.positive_width,
        by simpa [Indices.productsFit, Term.eval, hc] using h.products,
        by simpa [Indices.integerSum, Term.eval, hc] using h.total,
        by simpa [Indices.integerSum, Term.eval, hc] using h.address⟩

end SeaM.Pointer
