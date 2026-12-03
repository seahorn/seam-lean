-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaMTest.StoreMap.Basic

namespace SeaM.StoreMapCommuteExamples

def addr (x : Nat) : RangeExpr 3 (.bv 3) := .core (.bv (BitVec.ofNat 3 x))
def val (x : Nat) : RangeExpr 3 (.bv 8) := .core (.bv (BitVec.ofNat 8 x))
def mem : RangeExpr 3 .memory := .core (.var .memory 0)
def env : Env 3
  | .bool, _ => false
  | .bv _, _ => 0
  | .memory, _ => fun _ => 5
def entry (o : Int) (v : Nat) : SMapEntry 3 := ⟨o, val v⟩

/-- Concrete output shape uses the original addresses and value expressions. -/
theorem wow_exact : SMapDerivation (fun _ => True)
    (.store (.store mem (addr 5) (val 22)) (addr 1) (val 11))
    (.store (.store mem (addr 1) (val 11)) (addr 5) (val 22)) :=
  .rule (.wowCommute _ _ _ _ _ (fun _ _ => by change (1 : Address 3) ≠ 5; decide))

theorem wow_values :
    (RangeExpr.store (.store mem (addr 1) (val 11)) (addr 5) (val 22)).eval env 1 = 11 ∧
    (RangeExpr.store (.store mem (addr 1) (val 11)) (addr 5) (val 22)).eval env 5 = 22 := by decide

theorem equal_address_wrong :
    (RangeExpr.store (.store mem (addr 1) (val 22)) (addr 1) (val 11)).eval env 1 ≠
    (RangeExpr.store (.store mem (addr 1) (val 11)) (addr 1) (val 22)).eval env 1 := by decide

/-- Different raw address numerals alias after modular reduction. -/
theorem wrapped_alias_wrong :
    (addr 9).eval env = (addr 1).eval env ∧
    (RangeExpr.store (.store mem (addr 9) (val 22)) (addr 1) (val 11)).eval env 1 ≠
    (RangeExpr.store (.store mem (addr 1) (val 11)) (addr 9) (val 22)).eval env 1 := by decide

def q : StoreMap 3 := ⟨mem, addr 6, [entry 9 33, entry (-7) 22, entry 2 44]⟩
/-- Map entries are at 7 and 0; the duplicate modular key remains in the OCL. -/
theorem map_separate (ρ : Env 3) : ∀ e ∈ q.ocl, (addr 3).eval ρ ≠ q.base.eval ρ + e.key := by
  intro e he
  simp [q] at he
  rcases he with rfl | rfl | rfl
  all_goals
    dsimp [addr, val, q, entry, SMapEntry.key, RangeExpr.eval, Expr.eval]
    decide

theorem wosmap_exact : SMapDerivation (fun _ => True)
    (.store q.expand (addr 3) (val 99))
    (StoreMap.mk (.store mem (addr 3) (val 99)) (addr 6) q.ocl).expand :=
  .rule (.wosmapCommute q (addr 3) (val 99) (fun ρ _ => map_separate ρ))

theorem map_values :
    (q.belowStore (addr 3) (val 99)).expand.eval env 7 = 33 ∧
    (q.belowStore (addr 3) (val 99)).expand.eval env 0 = 44 ∧
    (q.belowStore (addr 3) (val 99)).expand.eval env 3 = 99 := by decide

theorem map_alias_wrong :
    (RangeExpr.store q.expand (addr 7) (val 99)).eval env 7 ≠
      (q.belowStore (addr 7) (val 99)).expand.eval env 7 := by decide

/-- Both the moved value and map value keep their original memory snapshots. -/
def dependent : StoreMap 3 := ⟨mem, addr 0, [⟨1, .select mem (addr 5)⟩]⟩
def dependentValue : RangeExpr 3 (.bv 8) := .select (.mset mem (addr 1) (addr 1) (val 77)) (addr 1)

theorem dependent_derivation : SMapDerivation (fun _ => True)
    (.store dependent.expand (addr 5) dependentValue)
    (dependent.belowStore (addr 5) dependentValue).expand := by
  apply SMapDerivation.rule
  apply SMapRule.wosmapCommute
  intro ρ _ e he
  simp [dependent] at he
  subst e
  change (5 : Address 3) ≠ 1
  decide

theorem dependent_values :
    (dependent.belowStore (addr 5) dependentValue).expand.eval env 1 = 5 ∧
    (dependent.belowStore (addr 5) dependentValue).expand.eval env 5 = 77 := by decide

def wronglyRebound : StoreMap 3 :=
  ⟨.store mem (addr 5) dependentValue, addr 0,
    [⟨1, .select (.store mem (addr 5) dependentValue) (addr 5)⟩]⟩

theorem rebinding_value_wrong :
    wronglyRebound.expand.eval env 1 ≠
      (dependent.belowStore (addr 5) dependentValue).expand.eval env 1 := by decide

/-- Composition into a scalar observation invokes the unchanged compiler. -/
theorem compiled_context (ρ : Env 3) :
    (RangeExpr.eq (.select (.store q.expand (addr 3) (val 99)) (addr 7)) (val 33)).lower.eval ρ =
    (RangeExpr.eq (.select (q.belowStore (addr 3) (val 99)).expand (addr 7)) (val 33)).lower.eval ρ := by
  have h : SMapDerivation (fun _ => True)
      (.eq (.select (.store q.expand (addr 3) (val 99)) (addr 7)) (val 33))
      (.eq (.select (q.belowStore (addr 3) (val 99)).expand (addr 7)) (val 33)) :=
    .eq (.select wosmap_exact (.refl _)) (.refl _)
  exact h.compiled _ _ rfl rfl ρ trivial

open StoreMapExamples in
theorem object_wow : SMapDerivation (fun _ => True)
    (.store (.store mem (addr 5) (val 22)) (addr 1) (val 11))
    (.store (.store mem (addr 1) (val 11)) (addr 5) (val 22)) := by
  apply SMapDerivation.wow_objects _ _ _ _ _ objectA objectB registry_valid
  all_goals intro ρ _; dsimp [rangeCond, addr, RangeExpr.eval, Expr.eval, objectA, objectB, separateMap, StoreMapExamples.addr, entry, SMapEntry.key]; decide

open StoreMapExamples in
theorem object_wosmap : SMapDerivation (fun _ => True)
    (.store separateMap.expand (addr 5) (val 99))
    (separateMap.belowStore (addr 5) (val 99)).expand := by
  apply SMapDerivation.wosmap_objects _ _ _ objectA objectB registry_valid
  · intro ρ _ e he
    change e ∈ [entry 0 11, entry 1 22] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals dsimp [rangeCond, addr, RangeExpr.eval, Expr.eval, objectA, objectB, separateMap, StoreMapExamples.addr, entry, SMapEntry.key]; decide
  · intro ρ _; dsimp [rangeCond, addr, RangeExpr.eval, Expr.eval, objectA, objectB, separateMap, StoreMapExamples.addr, entry, SMapEntry.key]; decide

/-- Dropping the outer store's bound permits wraparound into the map's object. -/
theorem missing_store_bound_wrong :
    ¬ rangeCond (4 : Address 3) 0 4 1 ∧
    (RangeExpr.store StoreMapExamples.separateMap.expand (addr 8) (val 99)).eval env 0 ≠
      (StoreMapExamples.separateMap.belowStore (addr 8) (val 99)).expand.eval env 0 := by
  unfold rangeCond
  decide

end SeaM.StoreMapCommuteExamples
