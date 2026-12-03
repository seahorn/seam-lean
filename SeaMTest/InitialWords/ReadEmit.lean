-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.ReadEmit
import SeaMTest.InitialWords.MaskedEmit

namespace SeaM.InitialWords.Emit.Read.Examples
open SeaM.InitialWords.Emit.Examples (env)
open SeaM.InitialWords.Emit.Reuse.Examples (memory arrays)
open SeaM.InitialWords.Emit.Masked.Examples (envAt)

/-- jP = 4*x+1; the direct query uses the very node jP-1 requested by the partial path. -/
def aligned : Query 4 2 Nat (.bv 4) :=
  .add (.add (.vvar 4 0) (.vvar 4 0)) (.add (.vvar 4 0) (.vvar 4 0))
def jP : Query 4 2 Nat (.bv 4) := .add aligned (.bv 1)
def jD : Query 4 2 Nat (.bv 4) := .add jP (.bv 15)
def directReq : Request 4 2 4 := .direct jD
def partialReq : Request 4 2 3 := .sliced jP 1 3 (by decide)
def directOut : Result 4 2 4 := emitRead id {} 0 directReq id
def partialOut : Result 4 2 3 := emitRead id directOut.state 0 partialReq id

theorem direct_schedule : directReq.ScheduleValid id ({} : State 4 2) 0 id := Or.inl rfl

theorem partial_schedule : partialReq.ScheduleValid id directOut.state 0 id := by
  simp [Request.ScheduleValid, partialReq, directOut, directReq, emitRead,
    Reuse.ScheduleValid, Reuse.emitBlock, Reuse.emitWord, Reuse.intern,
    Reuse.Interns, Table.add, IndexTerm.eval, jD, Query.target, offset]
  intro ρ raw words
  bv_omega

theorem direct_aligned (ρ : Env 4) (m : Nat → Memory 4) : Aligned (jD.source ρ m) 4 := by
  simp only [jD, jP, aligned, Query.source, Aligned]
  bv_omega

theorem partial_remainder (ρ : Env 4) (m : Nat → Memory 4) :
    1 = (jP.source ρ m).toNat % 4 := by
  simp only [jP, aligned, Query.source]
  bv_omega

theorem direct_partial_hit :
    Cache.lookup (0,0) directOut.state.cache.memo = some ⟨0,0⟩ ∧
    partialOut.state.cache.memo = directOut.state.cache.memo ∧
    partialOut.state.cache.recorded = [(0,0)] ∧ partialOut.state.table.next = 1 := by decide

theorem direct_partial_values : ∀ x : Fin 16,
    directOut.expr.eval partialOut.state.table id (envAt x.val) memory arrays =
      readWide (memory 0) (BitVec.ofNat 4 (4*x.val)) 4 ∧
    partialOut.expr.eval partialOut.state.table id (envAt x.val) memory arrays =
      readWide (memory 0) (BitVec.ofNat 4 (4*x.val+1)) 3 := by decide

/-- The common pair theorem applies to different paths and widths, in any target model. -/
theorem direct_partial_pair (ρ : Env 4) (raw : Nat → Memory 4) (words : Nat → Words 4 4) :
    (directOut.expr.eval partialOut.state.table id ρ raw words,
      partialOut.expr.eval partialOut.state.table id ρ raw words) =
    ((directReq.query 0).target ρ raw words, (partialReq.query 0).target ρ raw words) :=
  emitRead_pair id ({} : State 4 2) 0 0 directReq partialReq id id
    (State.empty_valid id) direct_schedule partial_schedule ρ raw words

def secondArray : Result 4 2 4 := emitRead id partialOut.state 1 directReq id
def repeated : Result 4 2 4 := emitRead id secondArray.state 1 directReq id

theorem second_array_schedule : directReq.ScheduleValid id partialOut.state 1 id := by
  simp [Request.ScheduleValid, partialOut, partialReq, directOut, directReq, emitRead,
    Reuse.emitPartial, Reuse.emitBlock, Reuse.emitWord, Reuse.intern, Reuse.Interns, Table.add]

theorem second_array_and_repeat :
    secondArray.state.cache.recorded = [(1,0),(0,0)] ∧
    repeated.state.cache.recorded = secondArray.state.cache.recorded ∧
    repeated.state.cache.memo = secondArray.state.cache.memo ∧
    secondArray.expr.eval repeated.state.table id env memory arrays = readWide (memory 1) 0 4 := by decide

/-- The index-only cache mutation also corrupts a direct read of the second array. -/
theorem index_only_direct_changes_value :
    (Read.Expr.word (n := 4) (p := 2)
      (Reuse.Examples.badAccess partialOut.state.cache (1,0)).value).eval
      partialOut.state.table id env memory arrays ≠
      secondArray.expr.eval secondArray.state.table id env memory arrays := by decide

/-- No alignment is needed for direct encoding, even at address 1. -/
def unalignedReq : Request 4 2 4 := .direct (.bv 1)
def unalignedOut : Result 4 2 4 := emitRead id {} 0 unalignedReq id

theorem unaligned_encode (ρ : Env 4) (m : Nat → Memory 4) :
    unalignedOut.expr.eval unalignedOut.state.table id ρ m
      (Cache.install id (fun a => encode 4 (m a))) = readWide (m 0) 1 4 := by
  exact emitRead_encode (by decide) id (fun _ _ h => h) {} 0 unalignedReq id
    (State.empty_valid id) (Or.inl rfl) ρ m trivial

def arbitraryWords : Words 4 4 := fun i => BitVec.ofNat 32 (i.toNat*1000+7)

theorem unaligned_replay_fails :
    unalignedOut.expr.eval unalignedOut.state.table id env memory (fun _ => arbitraryWords) ≠
      readWide (decode arbitraryWords) 1 4 := by decide

theorem direct_replay (ρ : Env 4) (raw : Nat → Memory 4) (words : Nat → Words 4 4) :
    directOut.expr.eval directOut.state.table id ρ raw words =
      readWide (decode (words 0)) (jD.source ρ (fun a => decode (words a))) 4 := by
  have h := emitRead_replay (by decide : 2 ≤ 4) id ({} : State 4 2) 0 directReq id
    (State.empty_valid id) direct_schedule ρ (fun _ => true) raw words
    (by simp [directReq, Request.query, Query.Uses, jD, jP, aligned])
    (by exact ⟨by simp [jD, jP, aligned, Query.ReplayValid], direct_aligned ρ _⟩)
  simpa [directOut, directReq, Request.query, Query.source, replayMemory, jD, jP, aligned] using h

/-- The common masked branch returns exactly the established masked emitter result. -/
theorem masked_dispatch_agrees (ρ : Env 4) (raw : Nat → Memory 4) (words : Nat → Words 4 4) :
    let out := emitRead id Masked.Examples.keyFirst.state 0
      (.masked Masked.Examples.keyJ2 Masked.Examples.keyS 9 7 (by decide)) (fun q => q+1)
    out.expr.eval out.state.table id ρ raw words =
      Masked.Examples.keySecond.expr.eval Masked.Examples.keySecond.state.table id ρ raw words := rfl

/-- The common zero-offset sharing shape: both reads use the same j node. -/
def zeroPartial : Result 4 2 3 := emitRead id directOut.state 0 (.sliced jD 0 3 (by decide)) id

theorem zero_partial_schedule :
    (Request.sliced jD 0 3 (by decide)).ScheduleValid id directOut.state 0 id := by
  simp [Request.ScheduleValid, directOut, directReq, emitRead, Reuse.ScheduleValid,
    Reuse.Interns, Reuse.emitBlock, Reuse.emitWord, Reuse.intern, Table.add, IndexTerm.eval, offset]

theorem zero_partial_hit : zeroPartial.state.cache.memo = directOut.state.cache.memo ∧
    zeroPartial.state.cache.recorded = [(0,0)] ∧ zeroPartial.state.table.next = 1 := by decide

/-- Typical p then p+1: production does not fold (p+1)-1 back to the p ENode. -/
def typicalDirect : Result 4 2 4 := emitRead id {} 0 (.direct aligned) id
def typicalPartial : Result 4 2 3 :=
  emitRead id typicalDirect.state 0 partialReq (fun k => 1+k)

theorem typical_partial_schedule : partialReq.ScheduleValid id typicalDirect.state 0 (fun k => 1+k) := by
  simp [Request.ScheduleValid, partialReq, typicalDirect, emitRead, Reuse.ScheduleValid,
    Reuse.Interns, Reuse.emitBlock, Reuse.emitWord, Reuse.intern, Table.add]

theorem typical_distinct_tokens_equal_indices :
    typicalPartial.state.table.next = 2 ∧ typicalPartial.state.cache.recorded = [(0,1),(0,0)] ∧
    ∀ x : Fin 16, typicalPartial.state.table.meaning (envAt x.val) memory arrays 0 =
      typicalPartial.state.table.meaning (envAt x.val) memory arrays 1 ∧
      typicalPartial.expr.eval typicalPartial.state.table id (envAt x.val) memory arrays =
        readWide (memory 0) (BitVec.ofNat 4 (4*x.val+1)) 3 := by decide

end SeaM.InitialWords.Emit.Read.Examples
