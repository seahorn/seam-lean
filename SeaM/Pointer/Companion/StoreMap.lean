-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.Ranges

namespace SeaM.Pointer
namespace CompanionExpr

/-- Raw integer offsets, newest entry first. Values may be companion expressions. -/
abbrev StoreEntries (n : Nat) := List (Int × CompanionExpr n (.bv 8))

/-- Expand oldest writes first, leaving the newest entry outermost. -/
def storeMap {n : Nat} (m : CompanionExpr n .memory) (base : CompanionExpr n .ptr) :
    StoreEntries n → CompanionExpr n .memory
  | [] => m
  | (k,v)::es => .store (storeMap m base es) (.index base .nil k 0 .plain) v

def lookupEntries {n : Nat} (ρ : Environment n) (κ : KeyedEnv n) (key : Address n) :
    StoreEntries n → Option Byte
  | [] => none
  | (k,v)::es => if key = BitVec.ofInt n k then some (v.eval ρ κ) else lookupEntries ρ κ key es

theorem entry_address_iff {n : Nat} (b q : CompanionExpr n .ptr) (k : Int)
    (ρ : Environment n) (κ : KeyedEnv n) :
    (q.eval ρ κ).addr - (b.eval ρ κ).addr = BitVec.ofInt n k ↔
      (q.eval ρ κ).addr = (b.eval ρ κ).addr + BitVec.ofInt n k := by
  rw [BitVec.sub_eq_iff_eq_add]
  constructor <;> intro h <;> simpa [BitVec.add_comm] using h

/-- Direct first-match semantics, independent of the byte-store expansion. -/
theorem storeMap_eval {n : Nat} (m : CompanionExpr n .memory) (b : CompanionExpr n .ptr)
    (es : StoreEntries n) (ρ : Environment n) (κ : KeyedEnv n) (a : Address n) :
    (storeMap m b es).eval ρ κ a =
      match lookupEntries ρ κ (a - (b.eval ρ κ).addr) es with
      | some v => v
      | none => m.eval ρ κ a := by
  induction es with
  | nil => rfl
  | cons kv es ih =>
    rcases kv with ⟨k,v⟩
    have hk : a - (b.eval ρ κ).addr = BitVec.ofInt n k ↔
        a = (b.eval ρ κ).addr + BitVec.ofInt n k := by
      rw [BitVec.sub_eq_iff_eq_add]
      constructor <;> intro h <;> simpa [BitVec.add_comm] using h
    have ha : ((index b .nil k 0 .plain).eval ρ κ).addr =
        (b.eval ρ κ).addr + BitVec.ofInt n k := by
      simp [eval, Indices.eval, Value.addr_add]
    change storeByte ((storeMap m b es).eval ρ κ)
      ((index b .nil k 0 .plain).eval ρ κ).addr (v.eval ρ κ) a = _
    rw [ha]
    simp only [storeByte, lookupEntries, hk, ih]
    split <;> rfl


theorem storeMap_compiled {n : Nat} (m : CompanionExpr n .memory) (b : CompanionExpr n .ptr)
    (es : StoreEntries n) (q : CompanionExpr n .ptr)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    (select (storeMap m b es) q).compile.eval σ (eraseKeyedEnv κ) =
      match lookupEntries ρ κ ((q.eval ρ κ).addr - (b.eval ρ κ).addr) es with
      | some v => v
      | none => (select m q).eval ρ κ := by
  rw [compile_correct _ ρ σ hρ κ]
  exact storeMap_eval m b es ρ κ _

theorem storeMap_entry_hit {n : Nat} (m : CompanionExpr n .memory) (b q : CompanionExpr n .ptr)
    (k : Int) (v : CompanionExpr n (.bv 8)) (es : StoreEntries n)
    (ρ : Environment n) (κ : KeyedEnv n)
    (h : (q.eval ρ κ).addr = (b.eval ρ κ).addr + BitVec.ofInt n k) :
    (select (storeMap m b ((k,v)::es)) q).eval ρ κ = v.eval ρ κ := by
  change (storeMap m b ((k,v)::es)).eval ρ κ _ = _
  rw [storeMap_eval]
  simp only [lookupEntries, (entry_address_iff b q k ρ κ).mpr h, ↓reduceIte]

theorem storeMap_entry_skip {n : Nat} (m : CompanionExpr n .memory) (b q : CompanionExpr n .ptr)
    (k : Int) (v : CompanionExpr n (.bv 8)) (es : StoreEntries n)
    (ρ : Environment n) (κ : KeyedEnv n)
    (h : (q.eval ρ κ).addr ≠ (b.eval ρ κ).addr + BitVec.ofInt n k) :
    (select (storeMap m b ((k,v)::es)) q).eval ρ κ = (select (storeMap m b es) q).eval ρ κ := by
  change (storeMap m b ((k,v)::es)).eval ρ κ _ = (storeMap m b es).eval ρ κ _
  rw [storeMap_eval, storeMap_eval]
  have hk := mt (entry_address_iff b q k ρ κ).mp h
  simp only [lookupEntries, hk, ↓reduceIte]

theorem storeMap_entry_guard {n : Nat} (m : CompanionExpr n .memory) (b q : CompanionExpr n .ptr)
    (k : Int) (v : CompanionExpr n (.bv 8)) (es : StoreEntries n)
    (ρ : Environment n) (κ : KeyedEnv n) :
    (select (storeMap m b ((k,v)::es)) q).eval ρ κ =
      (ite (unitOverlap (.index b .nil k 0 .plain) q) v
        (select (storeMap m b es) q)).eval ρ κ :=
  row_unit _ _ _ _ ρ κ

/-- 1. Write-side no-op (production `smap.noop`, SeaMRules.hh:5720-5723):
inserting at a modular key whose latest value is already `v` changes nothing. -/
theorem storeMap_noop {n : Nat} (m : CompanionExpr n .memory) (b : CompanionExpr n .ptr)
    (k : Int) (v : CompanionExpr n (.bv 8)) (es : StoreEntries n)
    (ρ : Environment n) (κ : KeyedEnv n)
    (h : lookupEntries ρ κ (BitVec.ofInt n k) es = some (v.eval ρ κ)) :
    (storeMap m b ((k,v)::es)).eval ρ κ = (storeMap m b es).eval ρ κ := by
  funext a
  rw [storeMap_eval, storeMap_eval]
  simp only [lookupEntries]
  by_cases hk : a - (b.eval ρ κ).addr = BitVec.ofInt n k
  · simp [hk, h]
  · simp [hk]

/-- 2. Production's pruning (`smapEntries`, StoreMap.hh:89-96): forward scan with a
seen set of modular keys, newest first. Mirrors `SMapList.collect` of the old model. -/
def collect {n : Nat} (seen : List (Address n)) : StoreEntries n → StoreEntries n
  | [] => []
  | (k,v)::es =>
      if BitVec.ofInt n k ∈ seen then collect seen es
      else (k,v) :: collect (BitVec.ofInt n k :: seen) es

theorem lookup_collect {n : Nat} (ρ : Environment n) (κ : KeyedEnv n) (key : Address n) :
    ∀ (es : StoreEntries n) (seen : List (Address n)),
      lookupEntries ρ κ key (collect seen es) =
        if key ∈ seen then none else lookupEntries ρ κ key es
  | [], seen => by
      simp only [collect, lookupEntries]
      split <;> rfl
  | (k,v)::es, seen => by
      simp only [collect]
      by_cases hk : BitVec.ofInt n k ∈ seen
      · simp only [hk, ↓reduceIte]; rw [lookup_collect ρ κ key es seen]
        by_cases hs : key ∈ seen
        · simp [hs]
        · have hne : key ≠ BitVec.ofInt n k := fun h => hs (h ▸ hk)
          simp [hs, lookupEntries, hne]
      · simp only [hk, ↓reduceIte]
        simp only [lookupEntries]
        rw [lookup_collect ρ κ key es (BitVec.ofInt n k :: seen)]
        by_cases hkey : key = BitVec.ofInt n k
        · subst hkey; simp [hk]
        · simp [hkey, List.mem_cons]

/-- The pruned chain (what `StoreMapExpander` writes, oldest first of the distinct
keys) means the same memory as the raw-list macro. -/
theorem storeMap_collect {n : Nat} (m : CompanionExpr n .memory) (b : CompanionExpr n .ptr)
    (es : StoreEntries n) (ρ : Environment n) (κ : KeyedEnv n) :
    (storeMap m b (collect [] es)).eval ρ κ = (storeMap m b es).eval ρ κ := by
  funext a
  rw [storeMap_eval, storeMap_eval, lookup_collect ρ κ _ es []]
  simp

/-- 3. The old `Term.smap` (newest-first `Entries`) injected through `.memory` and the
wrapper macro over the same entries agree: the two store-map models meet. -/
def ofEntries {n : Nat} : Entries n → StoreEntries n
  | .nil => []
  | .cons k v tail => (k, .bvTerm v) :: ofEntries tail

theorem lookup_ofEntries {n : Nat} (ρ : Environment n) (κ : KeyedEnv n) (key : Address n) :
    ∀ es : Entries n, lookupEntries ρ κ key (ofEntries es) = es.lookup ρ key
  | .nil => rfl
  | .cons k v tail => by
      simp only [ofEntries, lookupEntries, Entries.lookup, eval]
      rw [lookup_ofEntries ρ κ key tail]

theorem storeMap_of_term_smap {n : Nat} (m : Term n .memory) (b : Term n .ptr)
    (es : Entries n) (ρ : Environment n) (κ : KeyedEnv n) :
    (storeMap (.memory m) (.pointer b) (ofEntries es)).eval ρ κ =
      (CompanionExpr.memory (.smap m b es)).eval ρ κ := by
  funext a
  rw [storeMap_eval, lookup_ofEntries]
  rfl


end CompanionExpr
end SeaM.Pointer
