-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.Query

namespace SeaM.InitialWords.QueryExamples

def env : Env 8
  | .bool, _ => false
  | .bv _, _ => 0
  | .memory, _ => fun _ => 0

def memories (k : Nat) : Memory 8 :=
  if k = 1 then fun _ => 8 else fun a => BitVec.ofNat 8 (a.toNat+k)

def chosen (k : Nat) : Bool := k != 2

def address : Query 8 1 Nat (.bv 8) := .sliced 1 (.bv 0) 0 1 (by decide)

def nested : Query 8 1 Nat .bool :=
  .eq
    (.ite (.eq (.direct 0 address) (.bv 0x0908))
      (.masked 0 address address 0 1 (by decide))
      (.raw 2 (.bv 0) 1))
    (.bv 8)

theorem nested_uses : nested.Uses chosen := by
  simp only [nested, address, Query.Uses]
  decide

theorem nested_verdict_valid : nested.VerdictValid env memories := by
  simp only [nested, address, Query.VerdictValid]
  decide

theorem nested_source : nested.source env memories = true := by
  decide

theorem nested_target :
    nested.target env memories (fun k => encode 2 (memories k)) = true := by
  decide

theorem nested_encode_general (ρ : Env 8) (m : Nat → Memory 8)
    (h : nested.VerdictValid ρ m) :
    nested.target ρ m (fun k => encode 2 (m k)) = nested.source ρ m :=
  nested.encode_correct (by decide) ρ m h

theorem nested_replay_valid :
    nested.ReplayValid env (replayMemory (p := 1) chosen memories (fun k => encode 2 (memories k))) := by
  simp only [nested, address, Query.ReplayValid, Aligned]
  decide

/-- False alignment can prevent replay while leaving the encode direction exact. -/
def unaligned : Query 8 1 Nat (.bv 16) := .direct 0 (.bv 1)

theorem unaligned_verdict_valid : unaligned.VerdictValid env memories := by
  unfold unaligned
  trivial

theorem unaligned_replay_invalid : ¬ unaligned.ReplayValid env memories := by
  unfold unaligned
  simp only [Query.ReplayValid, Aligned, Query.source]
  decide

theorem unaligned_encode :
    unaligned.target env memories (fun k => encode 2 (memories k)) =
      unaligned.source env memories := unaligned.encode_correct (by decide) _ _ unaligned_verdict_valid

/-- Incorrect shared symbolic base is an UNSAT-direction obligation too. -/
def badCanonical : Query 8 1 Nat (.bv 8) :=
  .masked 0 (.bv 7) (.bv 3) 1 1 (by decide)

theorem bad_canonical_invalid : ¬ badCanonical.VerdictValid env memories := by
  unfold badCanonical
  simp only [Query.VerdictValid, Query.source]
  decide

theorem bad_canonical_changes_value :
    badCanonical.target env memories (fun k => encode 2 (memories k)) ≠
      badCanonical.source env memories := by
  decide

/-- One source key cannot simultaneously denote unrelated raw and word arrays. -/
def mixedKey : Query 8 1 Nat .bool := .eq (.raw 0 (.bv 0) 2) (.direct 0 (.bv 0))

theorem mixed_key_no_selection : ¬ ∃ select : Nat → Bool, mixedKey.Uses select := by
  rintro ⟨select, h⟩
  simp only [mixedKey, Query.Uses] at h
  have hf := h.1.1
  have ht := h.2.1
  rw [hf] at ht
  contradiction

/-- Explicitly different source keys remain distinct; no C++ memo is modeled. -/
def crossArray : Query 8 1 Nat .bool := .eq (.direct 0 (.bv 0)) (.direct 1 (.bv 0))

theorem cross_array_source_false : crossArray.source env memories = false := by
  decide

theorem cross_array_target_false :
    crossArray.target env memories (fun k => encode 2 (memories k)) = false := by
  decide

/-- The partial choice may use any offset for UNSAT, but not for replay. -/
def wrongRemainder : Query 8 1 Nat (.bv 8) := .sliced 0 (.bv 5) 0 1 (by decide)

theorem partial_verdict_not_replay :
    wrongRemainder.VerdictValid env memories ∧ ¬ wrongRemainder.ReplayValid env memories := by
  simp only [wrongRemainder, Query.VerdictValid, Query.ReplayValid, Query.source]
  decide

theorem partial_wrong_remainder_encode :
    wrongRemainder.target env memories (fun k => encode 2 (memories k)) =
      wrongRemainder.source env memories :=
  wrongRemainder.encode_correct (by decide) _ _ partial_verdict_not_replay.1

/-- A shared table falsifies the per-key encoding conclusion. Whether C++
emits the correct per-key table is an unproved connection obligation. -/
theorem shared_table_breaks :
    crossArray.target env memories (fun _ => encode 2 (memories 0)) = true ∧
    crossArray.source env memories = false := by decide

/-- Canonical bases can be shared across arrays: they do not select a word table. -/
def sharedBase : Query 8 1 Nat .bool :=
  .eq (.masked 0 (.vvar 8 0) (.vvar 8 0) 0 1 (by decide))
      (.masked 1 (.vvar 8 0) (.vvar 8 0) 0 1 (by decide))

theorem shared_base_valid (ρ : Env 8) (m : Nat → Memory 8) :
    sharedBase.VerdictValid ρ m := by
  simp [sharedBase, Query.VerdictValid]

/-- The target discards j's decoder choices; only j's source value matters. -/
def discardedIndex : Query 8 1 Nat (.bv 8) :=
  .masked 0 badCanonical (.bv 7) 0 1 (by decide)

theorem discarded_index_valid_and_exact :
    discardedIndex.VerdictValid env memories ∧
    discardedIndex.target env memories (fun k => encode 2 (memories k)) =
      discardedIndex.source env memories := by
  constructor
  · simp only [discardedIndex, Query.VerdictValid, Query.source]
    decide
  · decide

end SeaM.InitialWords.QueryExamples
