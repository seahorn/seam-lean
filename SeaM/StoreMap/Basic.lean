-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.MemOps.Wide

/-! A bounded StoreMap slice: newest-first raw numeral entries over the existing
range language. Expansion retains the first modular key, reverses survivors,
and emits oldest-first stores. This is not the C++ cache or DAG traversal. -/
namespace SeaM

structure SMapEntry (n : Nat) where
  offset : Int
  value : RangeExpr n (.bv 8)

namespace SMapEntry
def key {n : Nat} (e : SMapEntry n) : Address n := BitVec.ofInt n e.offset

/-- GMP floor remainder agrees with the nonnegative representative used here. -/
theorem key_toNat {n : Nat} (e : SMapEntry n) :
    e.key.toNat = (e.offset % (2^n : Int)).toNat := BitVec.toNat_ofInt _

/-- Production omits the addition when the normalized offset is zero. -/
def address {n : Nat} (base : RangeExpr n (.bv n)) (e : SMapEntry n) : RangeExpr n (.bv n) :=
  if e.key = 0 then base else .add base (.core (.bv e.key))

theorem address_eval {n : Nat} (base : RangeExpr n (.bv n)) (e : SMapEntry n) (ρ : Env n) :
    (e.address base).eval ρ = base.eval ρ + e.key := by
  simp only [address]
  split <;> simp_all [RangeExpr.eval, Expr.eval]
end SMapEntry

namespace SMapList
/-- First match is newest; comparisons use normalized keys, not raw integers. -/
def lookup {n : Nat} (k : Address n) : List (SMapEntry n) → Option (RangeExpr n (.bv 8))
  | [] => none
  | e :: es => if k = e.key then some e.value else lookup k es

/-- Production's forward scan and seen set, before the final reverse. -/
def collect {n : Nat} (seen : List (Address n)) : List (SMapEntry n) → List (SMapEntry n)
  | [] => []
  | e :: es => if e.key ∈ seen then collect seen es else e :: collect (e.key :: seen) es

theorem lookup_collect {n : Nat} (es : List (SMapEntry n)) (seen : List (Address n))
    (k : Address n) :
    lookup k (collect seen es) = if k ∈ seen then none else lookup k es := by
  induction es generalizing seen with
  | nil => simp [collect, lookup]
  | cons e es ih =>
    by_cases he : e.key ∈ seen
    · by_cases hk : k = e.key
      · subst k; simp [collect, he, ih]
      · simp [collect, he, ih, lookup, hk]
    · by_cases hk : k = e.key
      · subst k; simp [collect, he, lookup]
      · simp [collect, he, lookup, hk, ih]

def entries {n : Nat} (es : List (SMapEntry n)) : List (SMapEntry n) :=
  (collect [] es).reverse

theorem collect_cover {n : Nat} (es : List (SMapEntry n)) (seen : List (Address n)) :
    ∀ e ∈ es, e.key ∈ seen ∨ ∃ s ∈ SMapList.collect seen es, s.key = e.key := by
  induction es generalizing seen with
  | nil => simp
  | cons x xs ih =>
    intro e he
    by_cases hx : x.key ∈ seen
    · simp only [SMapList.collect, hx, ite_true]
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl hx
      · exact ih seen e he
    · simp only [SMapList.collect, hx, ite_false, List.mem_cons]
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr ⟨e, Or.inl rfl, rfl⟩
      · rcases ih (x.key :: seen) e he with h | ⟨s, hs, hk⟩
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr ⟨x, Or.inl rfl, h.symm⟩
          · exact Or.inl h
        · exact Or.inr ⟨s, Or.inr hs, hk⟩

theorem entries_cover {n : Nat} (es : List (SMapEntry n)) :
    ∀ e ∈ es, ∃ s ∈ SMapList.entries es, s.key = e.key := by
  intro e he
  rcases collect_cover es [] e he with h | ⟨s, hs, hk⟩
  · simp at h
  · exact ⟨s, by simpa [SMapList.entries] using hs, hk⟩

/-- The source meaning is a latest-match lookup, independently of a store chain. -/
def eval {n : Nat} (es : List (SMapEntry n)) (ρ : Env n) (base : Address n)
    (m : Memory n) (a : Address n) : Byte :=
  match lookup (a - base) es with
  | none => m a
  | some v => v.eval ρ

theorem eval_collect {n : Nat} (es : List (SMapEntry n)) (ρ : Env n)
    (base : Address n) (m : Memory n) : eval (collect [] es) ρ base m = eval es ρ base m := by
  funext a
  simp [eval, lookup_collect]

/-- Tail-first stores preserve the source's newest-first chronology. -/
def chain {n : Nat} (base : RangeExpr n (.bv n)) (m : RangeExpr n .memory) :
    List (SMapEntry n) → RangeExpr n .memory
  | [] => m
  | e :: es => .store (chain base m es) (e.address base) e.value

theorem chain_correct {n : Nat} (es : List (SMapEntry n)) (base : RangeExpr n (.bv n))
    (m : RangeExpr n .memory) (ρ : Env n) :
    (chain base m es).eval ρ = eval es ρ (base.eval ρ) (m.eval ρ) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    funext a
    simp only [chain, RangeExpr.eval, storeByte, SMapEntry.address_eval, ih, eval, lookup]
    have h : a - base.eval ρ = e.key ↔ a = base.eval ρ + e.key := by
      rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm e.key]
    simp only [h]
    split <;> rfl

/-- A left fold over production's oldest-first output. -/
def expand {n : Nat} (base : RangeExpr n (.bv n)) (m : RangeExpr n .memory)
    (es : List (SMapEntry n)) : RangeExpr n .memory :=
  (entries es).foldl (fun acc e => .store acc (e.address base) e.value) m

theorem fold_reverse {n : Nat} (es : List (SMapEntry n)) (base : RangeExpr n (.bv n))
    (m : RangeExpr n .memory) :
    es.reverse.foldl (fun acc e => .store acc (e.address base) e.value) m = chain base m es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [List.reverse_cons, List.foldl_append, ih, chain]

theorem expand_correct {n : Nat} (es : List (SMapEntry n)) (base : RangeExpr n (.bv n))
    (m : RangeExpr n .memory) (ρ : Env n) :
    (expand base m es).eval ρ = eval es ρ (base.eval ρ) (m.eval ρ) := by
  rw [expand, entries, fold_reverse, chain_correct, eval_collect]

theorem eval_cons {n : Nat} (e : SMapEntry n) (es : List (SMapEntry n)) (ρ : Env n)
    (base : Address n) (m : Memory n) :
    eval (e :: es) ρ base m = storeByte (eval es ρ base m) (base + e.key) (e.value.eval ρ) := by
  funext a
  have h : a - base = e.key ↔ a = base + e.key := by
    rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm e.key]
  simp only [eval, lookup, storeByte, h]
  by_cases he : a = base + e.key
  · simp only [ite_eq_left he]
  · simp only [ite_eq_right he]

theorem latest_wins {n : Nat} (e : SMapEntry n) (es : List (SMapEntry n)) (ρ : Env n)
    (base : Address n) (m : Memory n) :
    eval (e :: es) ρ base m (base + e.key) = e.value.eval ρ := by
  rw [eval_cons]
  simp [storeByte]
end SMapList

/-- Map syntax with compositional range-language operands. Map-in-map AST traversal
is not represented; expanded maps may be used as operands of later descriptors. -/
structure StoreMap (n : Nat) where
  memory : RangeExpr n .memory
  base : RangeExpr n (.bv n)
  ocl : List (SMapEntry n)

namespace StoreMap
def eval {n : Nat} (q : StoreMap n) (ρ : Env n) : Memory n :=
  SMapList.eval q.ocl ρ (q.base.eval ρ) (q.memory.eval ρ)

def expand {n : Nat} (q : StoreMap n) : RangeExpr n .memory :=
  SMapList.expand q.base q.memory q.ocl

theorem expand_correct {n : Nat} (q : StoreMap n) (ρ : Env n) :
    q.expand.eval ρ = q.eval ρ := SMapList.expand_correct _ _ _ _

def insert {n : Nat} (q : StoreMap n) (e : SMapEntry n) : StoreMap n :=
  {q with ocl := e :: q.ocl}

theorem insert_correct {n : Nat} (q : StoreMap n) (e : SMapEntry n) (ρ : Env n) :
    (q.insert e).eval ρ = storeByte (q.eval ρ) ((e.address q.base).eval ρ) (e.value.eval ρ) := by
  rw [SMapEntry.address_eval]
  exact SMapList.eval_cons _ _ _ _ _

theorem compile_read_correct {n : Nat} (q : StoreMap n) (a : RangeExpr n (.bv n)) (ρ : Env n) :
    ((RangeExpr.select q.expand a).lower).eval ρ = q.eval ρ (a.eval ρ) := by
  have h := (RangeExpr.select q.expand a).lower_correct ρ
  simpa [RangeLowered.Rel, RangeExpr.eval, expand_correct] using h
end StoreMap
end SeaM
