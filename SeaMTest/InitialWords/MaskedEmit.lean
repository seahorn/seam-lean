-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.MaskedEmit
import SeaMTest.InitialWords.Reuse

namespace SeaM.InitialWords.Emit.Masked.Examples
open SeaM.InitialWords.Emit.Examples (env)
open SeaM.InitialWords.Emit.Reuse.Examples (memory arrays first)

/-- Partial first reads at 12 and 0; masked then reuses them and allocates 4. -/
def mixed : Result 4 2 5 := emitMasked id first.state 0 (.bv 15) 1 id 5

def crossArray : Result 4 2 5 := emitMasked id mixed.state 1 (.bv 15) 1 id 5

def repeated : Result 4 2 5 := emitMasked id crossArray.state 1 (.bv 15) 1 id 5

theorem mixed_schedule :
    Reuse.ScheduleValid id first.state 0 (wordBase (.bv 15) 1) id (wordCount 2 (1 : Address 4) 5) := by
  simp [Reuse.ScheduleValid, Reuse.Interns, first, Reuse.emitPartial, Reuse.emitBlock,
    Reuse.emitWord, Reuse.intern, Table.add, wordBase, wordCount, IndexTerm.eval, Query.target, offset]

theorem cross_array_schedule :
    Reuse.ScheduleValid id mixed.state 1 (wordBase (.bv 15) 1) id (wordCount 2 (1 : Address 4) 5) := by
  simp [Reuse.ScheduleValid, Reuse.Interns, mixed, emitMasked, first, Reuse.emitPartial,
    Reuse.emitBlock, Reuse.emitWord, Reuse.intern, Table.add, wordBase, wordCount,
    IndexTerm.eval, Query.target, offset]

theorem repeated_schedule :
    Reuse.ScheduleValid id crossArray.state 1 (wordBase (.bv 15) 1) id (wordCount 2 (1 : Address 4) 5) := by
  simp [Reuse.ScheduleValid, Reuse.Interns, crossArray, mixed, emitMasked, first, Reuse.emitPartial,
    Reuse.emitBlock, Reuse.emitWord, Reuse.intern, Table.add, wordBase, wordCount,
    IndexTerm.eval, Query.target, offset]

theorem mixed_values : mixed.expr.eval mixed.state.table id env memory arrays =
    readWide (memory 0) 0 5 := by decide

theorem mixed_reuses_and_allocates : first.state.table.next = 2 ∧ mixed.state.table.next = 3 ∧
    mixed.state.cache.recorded = [(0,2),(0,1),(0,0)] := by decide

theorem cross_array_values : crossArray.expr.eval crossArray.state.table id env memory arrays =
    readWide (memory 1) 0 5 := by decide

theorem cross_array_metadata : crossArray.state.table.next = 3 ∧
    crossArray.state.cache.recorded = [(1,2),(1,1),(1,0),(0,2),(0,1),(0,0)] := by decide

theorem repeat_hits :
    Cache.lookup (1,0) crossArray.state.cache.memo = some ⟨1,0⟩ ∧
    Cache.lookup (1,1) crossArray.state.cache.memo = some ⟨1,1⟩ ∧
    Cache.lookup (1,2) crossArray.state.cache.memo = some ⟨1,2⟩ ∧
    repeated.state.cache.memo = crossArray.state.cache.memo ∧
    repeated.state.cache.recorded = crossArray.state.cache.recorded := by decide

theorem old_partial_preserved :
    first.expr.eval repeated.state.table id env memory arrays = readWide (memory 0) 15 5 := by decide

theorem old_masked_preserved :
    mixed.expr.eval repeated.state.table id env memory arrays = readWide (memory 0) 0 5 := by decide

/-- The same mux executes all offset arms under distinct environments. -/
def envAt (x : Nat) : Env 4
  | .bool, _ => false
  | .bv bits, _ => BitVec.ofNat bits x
  | .memory, _ => fun _ => 0

def symbolic : Result 4 2 7 := emitMasked id {} 0 (.vvar 4 0) 5 id 7

theorem symbolic_schedule :
    Reuse.ScheduleValid id ({} : State 4 2) 0 (wordBase (.vvar 4 0) 5) id
      (wordCount 2 (5 : Address 4) 7) := by
  simp [Reuse.ScheduleValid, Reuse.Interns, Reuse.emitBlock, Reuse.emitWord,
    Reuse.intern, Table.add, wordCount]

theorem all_symbolic_offsets : ∀ x : Fin 16,
    symbolic.expr.eval symbolic.state.table id (envAt x.val) memory arrays =
      readWide (memory 0) (BitVec.ofNat 4 x.val + 5) 7 := by decide

/-- A nonzero quotient and remainder, wrapping read, and the default mux arm. -/
theorem symbolic_token_addresses :
    symbolic.state.table.meaning (envAt 15) memory arrays 0 = 0 ∧
    symbolic.state.table.meaning (envAt 15) memory arrays 1 = 4 ∧
    symbolic.state.table.meaning (envAt 15) memory arrays 2 = 8 := by decide

/-- The mixed trace satisfies the general encode theorem for arbitrary memories. -/
theorem mixed_encode (ρ : Env 4) (m : Nat → Memory 4) :
    mixed.expr.eval mixed.state.table id ρ m (Cache.install id (fun k => encode 4 (m k))) =
      readWide (m 0) 0 5 := by
  have hs := (Reuse.emitPartial_shape id ({} : State 4 2) 0 (.bv 15) id 3 5
    (State.empty_valid id) Reuse.Examples.first_schedule).1
  exact emitMasked_encode (by decide) id (fun _ _ h => h) first.state 0 (.bv 0) (.bv 15)
    1 id 5 (by decide) hs mixed_schedule ρ m (by simp [Query.VerdictValid, Query.source])

/-- The default arm is the last offset, not another equality test. -/
def wrongDefault : SliceMux := .iteEq 0 (.slice 1)
  (.iteEq 1 (.slice 2) (.iteEq 2 (.slice 3) (.slice 3)))

theorem wrong_default_changes_value :
    ({ symbolic.expr with mux := wrongDefault }).eval symbolic.state.table id (envAt 15) memory arrays ≠
      symbolic.expr.eval symbolic.state.table id (envAt 15) memory arrays := by decide

theorem missing_constant_remainder_changes_value :
    ({ symbolic.expr with mux := buildMux 0 0 3 }).eval symbolic.state.table id (envAt 15) memory arrays ≠
      symbolic.expr.eval symbolic.state.table id (envAt 15) memory arrays := by decide

def withBase (b : IndexTerm 4 2) : Result 4 2 7 :=
  let out := Reuse.emitBlock id ({} : State 4 2) 0 b id 3
  ⟨{ symbolic.expr with block := out.block },out.state⟩

theorem missing_quotient_changes_value :
    let bad := withBase (.band (.query (.vvar 4 0)) 12)
    bad.expr.eval bad.state.table id (envAt 15) memory arrays ≠
      symbolic.expr.eval symbolic.state.table id (envAt 15) memory arrays := by decide

theorem missing_mask_changes_value :
    let bad := withBase (.offset (.query (.vvar 4 0)) 4)
    bad.expr.eval bad.state.table id (envAt 15) memory arrays ≠
      symbolic.expr.eval symbolic.state.table id (envAt 15) memory arrays := by decide

/-- Mutate only cache lookup while retaining the masked addresses and mux. -/
def badBlock (s : State 4 2) (a : Nat) : (count : Nat) → BlockResult 4 2 count
  | 0 => ⟨.nil,s⟩
  | count+1 =>
    let prior := badBlock s a count
    let read := Reuse.Examples.badAccess prior.state.cache (a,count)
    ⟨.snoc prior.block read.value,
      ⟨Reuse.intern prior.state.table (.offset (wordBase (.bv 15) 1) (count*4)) count, read.state⟩⟩

def badCrossArray : Result 4 2 5 :=
  let b := badBlock mixed.state 1 3
  ⟨{ crossArray.expr with block := b.block },b.state⟩

theorem index_only_changes_masked_value :
    badCrossArray.expr.eval badCrossArray.state.table id env memory arrays ≠
      crossArray.expr.eval crossArray.state.table id env memory arrays := by decide

theorem index_only_loses_masked_metadata :
    (1,0) ∉ badCrossArray.state.cache.recorded ∧
    (1,1) ∉ badCrossArray.state.cache.recorded ∧
    (1,2) ∉ badCrossArray.state.cache.recorded := by decide

/-- Full-address-space words: all three word requests share token 0. -/
def circle : Result 4 4 18 := emitMasked id {} 0 (.bv 15) 15 (fun _ => 0) 18

theorem circle_schedule :
    Reuse.ScheduleValid id ({} : State 4 4) 0 (wordBase (.bv 15) 15) (fun _ => 0)
      (wordCount 4 (15 : Address 4) 18) := by
  simp [Reuse.ScheduleValid, Reuse.Interns, Reuse.emitBlock, Reuse.emitWord, Reuse.intern,
    Table.add, wordBase, wordCount, IndexTerm.eval, Query.target, offset]

theorem circle_value_and_reuse :
    circle.expr.eval circle.state.table id env memory (fun a => encode 16 (memory a)) =
      readWide (memory 0) 14 18 ∧
    circle.state.table.next = 1 ∧ circle.state.cache.recorded = [(0,0)] := by decide

/-- Production m_parts pattern: retain the first query's j1-c1 for j2. -/
def keyJ1 : Query 4 2 Nat (.bv 4) := .add (.vvar 4 0) (.bv 5)
def keyJ2 : Query 4 2 Nat (.bv 4) := .add (.vvar 4 0) (.bv 9)
def keyS : Query 4 2 Nat (.bv 4) := .add keyJ1 (.bv 11)
def keyFirst : Result 4 2 7 := emitMasked id {} 0 keyS 5 id 7
def keySecond : Result 4 2 7 := emitMasked id keyFirst.state 0 keyS 9 (fun q => q+1) 7

theorem key_first_schedule :
    Reuse.ScheduleValid id ({} : State 4 2) 0 (wordBase keyS 5) id (wordCount 2 (5 : Address 4) 7) := by
  simp [Reuse.ScheduleValid, Reuse.Interns, Reuse.emitBlock, Reuse.emitWord,
    Reuse.intern, Table.add, wordCount]

theorem key_second_schedule :
    Reuse.ScheduleValid id keyFirst.state 0 (wordBase keyS 9) (fun q => q+1)
      (wordCount 2 (9 : Address 4) 7) := by
  simp [Reuse.ScheduleValid, Reuse.Interns, keyFirst, emitMasked, Reuse.emitBlock,
    Reuse.emitWord, Reuse.intern, Table.add, wordCount, wordBase, IndexTerm.eval,
    offset, BitVec.add_assoc]

theorem key_relations (ρ : Env 4) (m : Nat → Memory 4) :
    keyS.source ρ m + 5 = keyJ1.source ρ m ∧
    keyS.source ρ m + 9 = keyJ2.source ρ m := by
  simp only [keyS, keyJ1, keyJ2, Query.source]
  bv_omega

theorem key_sharing :
    Cache.lookup (0,1) keyFirst.state.cache.memo = some ⟨0,1⟩ ∧
    Cache.lookup (0,2) keyFirst.state.cache.memo = some ⟨0,2⟩ ∧
    keySecond.state.table.next = 4 ∧
    keySecond.state.cache.recorded = [(0,3),(0,2),(0,1),(0,0)] := by decide

theorem key_second_encode (ρ : Env 4) (m : Nat → Memory 4) :
    keySecond.expr.eval keySecond.state.table id ρ m
      (Cache.install id (fun a => encode 4 (m a))) = readWide (m 0) (keyJ2.source ρ m) 7 := by
  have hs := (emitMasked_shape id ({} : State 4 2) 0 keyS 5 id 7
    (State.empty_valid id) key_first_schedule).1
  apply emitMasked_encode (by decide) id (fun _ _ h => h) keyFirst.state 0 keyJ2 keyS
    9 (fun q => q+1) 7 (by decide) hs key_second_schedule ρ m
  exact ⟨by simp [keyS, keyJ1, Query.VerdictValid], (key_relations ρ m).2⟩

theorem key_all_offsets : ∀ x : Fin 16,
    keySecond.expr.eval keySecond.state.table id (envAt x.val) memory arrays =
      readWide (memory 0) (BitVec.ofNat 4 x.val + 9) 7 := by decide

/-- Reusing c1 rather than the current c2 is wrong even with the right shared S. -/
def staleConstant : Result 4 2 7 := emitMasked id keyFirst.state 0 keyS 5 id 7

theorem stale_constant_changes_value :
    staleConstant.expr.eval staleConstant.state.table id (envAt 2) memory arrays ≠
      keySecond.expr.eval keySecond.state.table id (envAt 2) memory arrays := by decide

/-- Historical c2-c1 bug: 9-5=4 changes both quotient and remainder routing. -/
def subtractedConstant : Result 4 2 7 := emitMasked id keyFirst.state 0 keyS 4 id 7

theorem subtracting_first_constant_changes_value :
    subtractedConstant.expr.eval subtractedConstant.state.table id (envAt 2) memory arrays ≠
      keySecond.expr.eval keySecond.state.table id (envAt 2) memory arrays := by decide

theorem low_offset_from_query_changes_value :
    ({ keySecond.expr with lowSource := keyJ2 }).eval keySecond.state.table id (envAt 2) memory arrays ≠
      keySecond.expr.eval keySecond.state.table id (envAt 2) memory arrays := by decide

/-- Replay applies to arbitrary target tables, not just encoded byte memories. -/
theorem symbolic_replay (ρ : Env 4) (raw : Nat → Memory 4) (words : Nat → Words 4 4) :
    symbolic.expr.eval symbolic.state.table id ρ raw words =
      readWide (decode (words 0)) (ρ (.bv 4) 0 + 5) 7 := by
  have h := emitMasked_replay (by decide : 2 ≤ 4) id ({} : State 4 2) 0
    (.add (.vvar 4 0) (.bv 5)) (.vvar 4 0) 5 id 7 (by decide)
    (State.empty_valid id) symbolic_schedule ρ (fun _ => true) raw words
    (by simp [Query.Uses]) (by simp [Query.ReplayValid, Query.source])
  simpa [symbolic, Query.source, replayMemory] using h

end SeaM.InitialWords.Emit.Masked.Examples
