-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.BatchEmit
import SeaMTest.InitialWords.ReadEmit

namespace SeaM.InitialWords.Emit.Read.BatchExamples
open SeaM.InitialWords.Emit.Read.Examples (directReq partialReq)
open SeaM.InitialWords.Emit.Examples (env)
open SeaM.InitialWords.Emit.Reuse.Examples (memory arrays)

def jobs : List (Job 4 2) :=
  [⟨4,0,directReq,id⟩,⟨3,0,partialReq,id⟩,⟨4,1,directReq,id⟩]
def result := emitMany id ({} : State 4 2) jobs

theorem jobs_valid : BatchValid id ({} : State 4 2) jobs :=
  ⟨Examples.direct_schedule,Examples.partial_schedule,Examples.second_array_schedule,trivial⟩

theorem batch_shape : result.2.Valid id ∧
    ∀ o ∈ result.1, o.expr.Live result.2.table.next ∧ o.expr.Recorded o.array result.2.cache.recorded := by
  have h := emitMany_shape id ({} : State 4 2) jobs (State.empty_valid id) jobs_valid
  exact ⟨h.1,h.2.2⟩

theorem batch_values : result.1.map (Output.eval result.2.table id env memory arrays) =
    [⟨4,readWide (memory 0) 0 4⟩,⟨3,readWide (memory 0) 1 3⟩,⟨4,readWide (memory 1) 0 4⟩] := by decide

theorem jobs_cached : ∀ j ∈ jobs, j.request.Cached result.2 j.array j.tokens := by
  intro j hj
  simp only [jobs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  all_goals
    simp [Request.Cached, directReq, partialReq, TokenCached, result, jobs, emitMany,
      emitRead, Reuse.emitWord, Reuse.emitPartial, Reuse.emitBlock, Reuse.intern,
      Table.add, Cache.access, Cache.lookup, Cache.expected]

theorem repeat_batch_noop : (emitMany id result.2 jobs).2 = result.2 :=
  emitMany_cached_state id result.2 jobs jobs_cached

theorem batch_encode (ρ : Env 4) (m : Nat → Memory 4) :
    result.1.map (Output.eval result.2.table id ρ m (Cache.install id (fun a => encode 4 (m a)))) =
      jobs.map (Job.source ρ m) := by
  apply emitMany_encode (by decide) id (fun _ _ h => h) ({} : State 4 2) jobs
    (State.empty_valid id) jobs_valid ρ m
  intro j hj
  simp only [jobs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  all_goals simp [directReq, partialReq, Request.query, Query.VerdictValid,
    Examples.jD, Examples.jP, Examples.aligned]

/-- Registration membership is retained for every earlier output, not just the last. -/
theorem registration_coverage : result.2.cache.recorded = [(1,0),(0,0)] ∧ result.1.length = 3 := by decide

end SeaM.InitialWords.Emit.Read.BatchExamples
