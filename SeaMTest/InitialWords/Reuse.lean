-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.Reuse
import SeaMTest.InitialWords.Emit

namespace SeaM.InitialWords.Emit.Reuse.Examples
open SeaM.InitialWords.Emit.Examples (env)

def memory (a : Nat) : Memory 4 := fun i => BitVec.ofNat 8 (i.toNat + 64*a)
def arrays (a : Nat) : Words 4 4 := encode 4 (memory a)

def base : IndexTerm 4 2 := .sub (.query (.bv 15)) 3

def first : SliceResult 4 2 5 := emitPartial id {} 0 (.bv 15) id 3 5

def second : SliceResult 4 2 5 := emitPartial id first.state 1 (.bv 15) id 3 5

def repeated : SliceResult 4 2 5 := emitPartial id second.state 1 (.bv 15) id 3 5

theorem first_schedule : ScheduleValid id ({} : State 4 2) 0 base id 2 := by
  simp [ScheduleValid, Interns, emitBlock, emitWord, intern, Table.add, base]

theorem second_schedule : ScheduleValid id first.state 1 base id 2 := by
  simp [ScheduleValid, Interns, first, emitPartial, emitBlock, emitWord, intern, Table.add, base]

theorem repeated_schedule : ScheduleValid id second.state 1 base id 2 := by
  simp [ScheduleValid, Interns, second, first, emitPartial, emitBlock, emitWord, intern, Table.add, base]

theorem shared_tokens : first.state.table.next = 2 ∧ second.state.table.next = 2 ∧
    repeated.state.table.next = 2 := by decide

theorem cross_array_values :
    second.expr.eval second.state.table id env memory arrays = readWide (memory 1) 15 5 := by decide

theorem cross_array_registration : second.state.cache.recorded = [(1,1),(1,0),(0,1),(0,0)] := by decide

theorem repeated_hits : Cache.lookup (1,0) second.state.cache.memo = some ⟨1,0⟩ ∧
    Cache.lookup (1,1) second.state.cache.memo = some ⟨1,1⟩ ∧
    repeated.state.cache.memo = second.state.cache.memo ∧
    repeated.state.cache.recorded = second.state.cache.recorded := by decide

theorem earlier_value_preserved :
    first.expr.eval repeated.state.table id env memory arrays = readWide (memory 0) 15 5 := by decide

/-- Uniform encode agreement for a trace that really reuses both existing tokens. -/
theorem reused_encode (ρ : Env 4) (m : Nat → Memory 4) :
    repeated.expr.eval repeated.state.table id ρ m
      (Cache.install id (fun k => encode 4 (m k))) = readWide (m 1) 15 5 := by
  have hfirst := (emitPartial_shape id ({} : State 4 2) 0 (.bv 15) id 3 5
    (State.empty_valid id) first_schedule).1
  have hsecond := (emitPartial_shape id first.state 1 (.bv 15) id 3 5 hfirst second_schedule).1
  exact emitPartial_encode (by decide) id (fun _ _ h => h) second.state 1 (.bv 15) id 3 5
    (by decide) hsecond repeated_schedule ρ m trivial

def short : SliceResult 4 2 1 := emitPartial id {} 0 (.bv 15) id 3 1

def mixed : SliceResult 4 2 5 := emitPartial id short.state 0 (.bv 15) id 3 5

theorem mixed_schedule : ScheduleValid id short.state 0 base id 2 := by
  simp [ScheduleValid, Interns, short, emitPartial, emitBlock, emitWord, intern, Table.add, base]

/-- A single block hits token 0, then allocates token 1. -/
theorem mixed_hit_and_allocation :
    Cache.lookup (0,0) short.state.cache.memo = some ⟨0,0⟩ ∧
    Cache.lookup (0,1) short.state.cache.memo = none ∧
    short.state.table.next = 1 ∧ mixed.state.table.next = 2 ∧
    mixed.state.cache.recorded = [(0,1),(0,0)] ∧
    mixed.expr.eval mixed.state.table id env memory arrays = readWide (memory 0) 15 5 := by decide

/-- Only the lookup key is mutated; emitted concat/slice and token schedule stay fixed. -/
def badAccess (s : Cache.State) (k : Cache.Key) : Cache.Result :=
  match s.memo.find? (fun e => e.1.2 == k.2) with
  | some (_,v) => ⟨v,s,false⟩
  | none => Cache.access id s k

def badBlock (s : State 4 2) (a : Nat) : (count : Nat) → BlockResult 4 2 count
  | 0 => ⟨.nil,s⟩
  | count+1 =>
    let prior := badBlock s a count
    let read := badAccess prior.state.cache (a,count)
    ⟨.snoc prior.block read.value,
      ⟨intern prior.state.table (.offset base (count*4)) count, read.state⟩⟩

def badSecond : SliceResult 4 2 5 :=
  let b := badBlock first.state 1 2
  ⟨⟨2,b.block,3⟩,b.state⟩

theorem index_only_changes_emitted_value :
    badSecond.expr.eval badSecond.state.table id env memory arrays ≠
      second.expr.eval second.state.table id env memory arrays := by decide

theorem index_only_returns_first_array :
    badSecond.expr.eval badSecond.state.table id env memory arrays =
      readWide (memory 0) 15 5 := by decide

theorem index_only_loses_registration : (1,0) ∉ badSecond.state.cache.recorded ∧
    (1,1) ∉ badSecond.state.cache.recorded := by decide

theorem unallocated_reuse_rejected : ¬ Interns first.state.table base 3 := by
  simp [Interns, first, emitPartial, emitBlock, emitWord, intern, Table.add]

theorem different_meaning_reuse_rejected : ¬ Interns first.state.table (.query (.bv 4)) 0 := by
  intro h
  rcases h with h | ⟨_, h⟩
  · have hn : first.state.table.next = 2 := by decide
    omega
  · have he := h env memory arrays
    revert he
    decide

theorem wrong_term_reuse_value :
    let r := emitWord id first.state 0 (.query (.bv 4)) 0
    r.read.eval (r.state.table.meaning env memory arrays) arrays ≠ arrays 0 4 := by decide

/-- This request agrees at env's zero variable, but differs when the variable is 1. -/
def coincident : IndexTerm 4 2 := .query (.add (.vvar 4 0) (.bv 12))

def otherEnv : Env 4
  | .bool, _ => false
  | .bv _, _ => 1
  | .memory, _ => fun _ => 0

theorem coincident_reuse_rejected : ¬ Interns first.state.table coincident 0 := by
  intro h
  rcases h with h | ⟨_, h⟩
  · have hn : first.state.table.next = 2 := by decide
    omega
  · have he := h otherEnv memory arrays
    revert he
    decide

/-- Uniform semantic identity is stronger than equality in one environment. -/
theorem same_value_does_not_justify_reuse :
    (first.state.table.term 0).eval env memory arrays = coincident.eval env memory arrays ∧
    ¬ Interns first.state.table coincident 0 := by
  exact ⟨by decide, coincident_reuse_rejected⟩

/-- Production plus folds zero offsets unconditionally, even without rewriting. -/
def j1 : Query 4 2 Nat (.bv 4) := .add (.vvar 4 0) (.bv 1)
def j2 : Query 4 2 Nat (.bv 4) := .add j1 (.bv 15)
def foldedFirst : SliceResult 4 2 3 := emitPartial id {} 0 j1 id 1 3
def foldedRequest : IndexTerm 4 2 := .offset (.sub (.query j2) 0) 0

theorem folded_syntax_differs : foldedFirst.state.table.term 0 ≠ foldedRequest := by
  simp [foldedFirst, emitPartial, emitBlock, emitWord, intern, Table.add,
    foldedRequest, j1, j2]

theorem folded_reuse_valid : Interns foldedFirst.state.table foldedRequest 0 := by
  refine Or.inr ⟨by decide, ?_⟩
  intro ρ raw words
  change (IndexTerm.offset (.sub (.query j1) 1) 0).eval ρ raw words =
    foldedRequest.eval ρ raw words
  simp only [foldedRequest, j1, j2, IndexTerm.eval, Query.target, SeaM.offset]
  bv_omega

theorem folded_schedule : ScheduleValid id foldedFirst.state 0 (.sub (.query j2) 0) id 1 :=
  ⟨trivial, folded_reuse_valid⟩

theorem folded_read_hits :
    let out := emitPartial id foldedFirst.state 0 j2 id 0 3
    out.state.cache.memo = foldedFirst.state.cache.memo ∧
    out.state.cache.recorded = foldedFirst.state.cache.recorded ∧
    out.state.table.next = 1 := by decide

end SeaM.InitialWords.Emit.Reuse.Examples
