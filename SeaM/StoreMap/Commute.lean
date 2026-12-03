-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.StoreMap.Basic

namespace SeaM

/-- Writes to unequal byte addresses commute without changing either value. -/
theorem storeByte_commute {n : Nat} (m : Memory n) (i j : Address n) (v w : Byte)
    (h : i ≠ j) : storeByte (storeByte m j w) i v = storeByte (storeByte m i v) j w := by
  funext a
  by_cases hi : a = i <;> by_cases hj : a = j
  · exact False.elim (h (hi.symm.trans hj))
  all_goals simp [storeByte, hi, hj, h, Ne.symm h]

/-- WOW-COMMUTE with the exact operand order emitted by production. -/
theorem store_store_commute {n : Nat} (m : RangeExpr n .memory)
    (i j : RangeExpr n (.bv n)) (v w : RangeExpr n (.bv 8)) (ρ : Env n)
    (h : i.eval ρ ≠ j.eval ρ) :
    (RangeExpr.store (.store m j w) i v).eval ρ =
      (RangeExpr.store (.store m i v) j w).eval ρ :=
  storeByte_commute _ _ _ _ _ h

namespace SMapList
/-- Moving a write under a map leaves every entry operand evaluated in the
original environment. It does not substitute the new backing into values. -/
theorem eval_store_commute {n : Nat} (es : List (SMapEntry n)) (ρ : Env n)
    (base i : Address n) (m : Memory n) (v : Byte)
    (h : ∀ e ∈ es, i ≠ base + e.key) :
    storeByte (eval es ρ base m) i v = eval es ρ base (storeByte m i v) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [eval_cons, eval_cons, storeByte_commute _ _ _ _ _ (h e (by simp))]
    rw [ih (fun e he => h e (by simp [he]))]
end SMapList

namespace StoreMap
/-- Exact WOSMAP-COMMUTE descriptor; the base and OCL are retained. -/
def belowStore {n : Nat} (q : StoreMap n) (i : RangeExpr n (.bv n))
    (v : RangeExpr n (.bv 8)) : StoreMap n :=
  {q with memory := .store q.memory i v}

theorem store_commute {n : Nat} (q : StoreMap n) (i : RangeExpr n (.bv n))
    (v : RangeExpr n (.bv 8)) (ρ : Env n)
    (h : ∀ e ∈ q.ocl, i.eval ρ ≠ q.base.eval ρ + e.key) :
    (RangeExpr.store q.expand i v).eval ρ = (q.belowStore i v).expand.eval ρ := by
  simp only [RangeExpr.eval, expand_correct, eval, belowStore]
  exact SMapList.eval_store_commute _ _ _ _ _ _ h
end StoreMap

/-- The two scalar stores each contribute their own one-byte bound. -/
theorem store_store_object_separation {n : Nat} (A B : Obj n) (i j : Address n)
    (hreg : RegistryDisjoint A B)
    (hi : rangeCond A.base i A.size 1) (hj : rangeCond B.base j B.size 1) : i ≠ j := by
  have hs := separate_of_rangeCond A B i j (Width.one n) (Width.one n) hreg hi hj 0 (by simp [Width.one])
  intro he
  apply hs
  simp [offset, he, distance, Width.one]
end SeaM
