-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.Emit

namespace SeaM.InitialWords.Emit.Examples

def env : Env 4
  | .bool, _ => false
  | .bv _, _ => 0
  | .memory, _ => fun _ => 0

def memory (a : Nat) : Memory 4 := fun i => if a = 0 then BitVec.ofNat 8 i.toNat else 99

def arrays (a : Nat) : Words 4 4 := encode 4 (memory a)

def out : SliceResult 4 2 5 := emitPartial id {} 0 (.bv 15) 3 5

theorem emitted_partial_wrap :
    out.expr.eval out.state.table id env memory arrays = readWide (memory 0) 15 5 := by decide

theorem token_meanings :
    out.state.table.meaning env memory arrays 0 = 12 ∧
    out.state.table.meaning env memory arrays 1 = 0 := by decide

theorem metadata_live_and_complete :
    out.state.cache.recorded = [(0,1),(0,0)] ∧ out.state.table.next = 2 := by decide

def later : SliceResult 4 2 5 := emitPartial id out.state 1 (.bv 15) 3 5

/-- Fresh tokens make this control insensitive to the key's array component.
The index-only cache mutation is covered by Cache.Examples.index_only_* instead. -/
theorem second_array_own_values :
    later.expr.eval later.state.table id env memory arrays = readWide (memory 1) 15 5 := by decide

theorem old_result_survives_extension :
    out.expr.eval later.state.table id env memory arrays =
      out.expr.eval out.state.table id env memory arrays := by decide

theorem second_array_registered :
    later.state.cache.recorded = [(1,3),(1,2),(0,1),(0,0)] := by decide

/-- Rebinding an allocated token invalidates prior emitted reads. -/
def corrupt : Table 4 2 :=
  { out.state.table with term := fun i => if i = 0 then .query (.bv 4) else out.state.table.term i }

theorem token_overwrite_changes_result :
    out.expr.eval corrupt id env memory arrays ≠
      out.expr.eval out.state.table id env memory arrays := by decide

theorem corrupt_not_extension : ¬ out.state.table.Extends corrupt := by
  intro h
  have hv := Table.meaning_stable h 0 (by decide) env memory arrays
  revert hv
  decide

/-- Replay metadata may not refer to unallocated tokens even with an empty memo. -/
def phantom : State 4 2 := ⟨{}, ⟨[],[(0,9)]⟩⟩

theorem phantom_metadata_invalid : ¬ phantom.Valid id := by
  intro h
  have he := h.2.2 (0,9) (by decide)
  revert he
  decide

/-- An already translated operand may itself read memory. -/
def loadedIndex : Query 4 2 Nat (.bv 4) :=
  .ite (.eq (.raw 2 (.bv 0) 1) (.bv 0)) (.bv 15) (.bv 3)

theorem arbitrary_offset_encode (ρ : Env 4) (m : Nat → Memory 4) (o : Nat) :
    let r := emitPartial id ({} : State 4 2) 0 loadedIndex o 3
    r.expr.eval r.state.table id ρ m (Cache.install id (fun k => encode 4 (m k))) =
      readWide (m 0) (loadedIndex.source ρ m) 3 := by
  exact emitPartial_encode (by decide) id (fun _ _ h => h) {} 0 loadedIndex o 3
    (by decide) (State.empty_valid id) ρ m (by simp [loadedIndex, Query.VerdictValid])

/-- Local validity bounds tokens but does not compare their meaning across time. -/
theorem overwritten_state_still_locally_valid :
    ({ out.state with table := corrupt } : State 4 2).Valid id := by
  change out.state.Valid id
  exact (emitBlock_shape id ({} : State 4 2) 0 (.sub (.query (.bv 15)) 3) 2
    (State.empty_valid id)).1

/-- Remainder is necessary for replay: o=0 at j=1, words not an encoding. -/
def W : Words 4 4 := fun i => BitVec.ofNat 32 (i.toNat * 1000 + 7)
def outR : SliceResult 4 2 1 := emitPartial id {} 0 (.bv 1) 0 1
theorem replay_needs_remainder :
    outR.expr.eval outR.state.table id env (fun _ => fun _ => 0) (fun _ => W) ≠
      readWide (decode W) 1 1 := by decide

end SeaM.InitialWords.Emit.Examples
