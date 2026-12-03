-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.ReadEmit

/-! Heterogeneous read batches with state-dependent schedules and retained output invariants.
This is the state-threading substrate, not recursive scalar translation. -/
namespace SeaM.InitialWords.Emit.Read

structure Job (n p : Nat) where
  bytes : Nat
  array : Nat
  request : Request n p bytes
  tokens : Nat → Nat

structure Output (n p : Nat) where
  bytes : Nat
  array : Nat
  expr : Expr n p bytes

abbrev Observation := (r : Nat) × BitVec (8*r)

def Output.eval {n p : Nat} (t : Table n p) (chosen : Nat → Nat) (ρ : Env n)
    (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) (o : Output n p) : Observation :=
  ⟨o.bytes,o.expr.eval t chosen ρ raw arrays⟩

def Job.target {n p : Nat} (chosen : Nat → Nat) (ρ : Env n)
    (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) (j : Job n p) : Observation :=
  ⟨j.bytes,(j.request.query j.array).target ρ raw (fun k => arrays (chosen k))⟩

def Job.source {n p : Nat} (ρ : Env n) (m : Nat → Memory n) (j : Job n p) : Observation :=
  ⟨j.bytes,(j.request.query j.array).source ρ m⟩

def emitMany {n p : Nat} (chosen : Nat → Nat) (s : State n p) :
    List (Job n p) → List (Output n p) × State n p
  | [] => ([],s)
  | job::rest =>
    let first := emitRead chosen s job.array job.request job.tokens
    let tail := emitMany chosen first.state rest
    (⟨job.bytes,job.array,first.expr⟩::tail.1,tail.2)

def BatchValid {n p : Nat} (chosen : Nat → Nat) (s : State n p) : List (Job n p) → Prop
  | [] => True
  | job::rest => job.request.ScheduleValid chosen s job.array job.tokens ∧
      BatchValid chosen (emitRead chosen s job.array job.request job.tokens).state rest

theorem emitMany_records_mono {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (jobs : List (Job n p)) (key : Cache.Key) (hk : key ∈ s.cache.recorded) :
    key ∈ (emitMany chosen s jobs).2.cache.recorded := by
  induction jobs generalizing s with
  | nil => exact hk
  | cons job rest ih => exact ih _ (emitRead_records_mono chosen s _ _ _ key hk)

theorem emitMany_shape {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (jobs : List (Job n p)) (hs : s.Valid chosen) (hv : BatchValid chosen s jobs) :
    let out := emitMany chosen s jobs
    out.2.Valid chosen ∧ s.table.Extends out.2.table ∧
    ∀ o ∈ out.1, o.expr.Live out.2.table.next ∧ o.expr.Recorded o.array out.2.cache.recorded := by
  induction jobs generalizing s with
  | nil => exact ⟨hs,⟨Nat.le_refl _, fun _ _ => rfl⟩,by simp [emitMany]⟩
  | cons job rest ih =>
    have hh := emitRead_shape chosen s job.array job.request job.tokens hs hv.1
    have ht := ih _ hh.1 hv.2
    refine ⟨ht.1, Table.extends_trans hh.2.1 ht.2.1, ?_⟩
    intro o ho
    change o ∈ _ :: _ at ho
    rcases List.mem_cons.mp ho with he | he
    · subst o
      exact ⟨Expr.live_mono _ hh.2.2.1 ht.2.1.1,
        Expr.recorded_mono _ _ hh.2.2.2
          (fun key hk => emitMany_records_mono chosen _ rest key hk)⟩
    · exact ht.2.2 o he

theorem emitMany_eval {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (jobs : List (Job n p)) (hs : s.Valid chosen) (hv : BatchValid chosen s jobs)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    let out := emitMany chosen s jobs
    out.1.map (Output.eval out.2.table chosen ρ raw arrays) = jobs.map (Job.target chosen ρ raw arrays) := by
  induction jobs generalizing s with
  | nil => rfl
  | cons job rest ih =>
    have hh := emitRead_shape chosen s job.array job.request job.tokens hs hv.1
    have ht := emitMany_shape chosen (emitRead chosen s job.array job.request job.tokens).state rest hh.1 hv.2
    simp only [emitMany, List.map_cons, Output.eval, Job.target]
    rw [Expr.eval_stable _ ht.2.1 hh.2.2.1,
      emitRead_eval chosen s _ _ _ hs hv.1, ih _ hh.1 hv.2]

theorem emitMany_encode {n p : Nat} (hp : p ≤ n) (chosen : Nat → Nat)
    (hinj : Function.Injective chosen) (s : State n p) (jobs : List (Job n p))
    (hs : s.Valid chosen) (hv : BatchValid chosen s jobs) (ρ : Env n) (m : Nat → Memory n)
    (hj : ∀ j ∈ jobs, (j.request.query j.array).VerdictValid ρ m) :
    let out := emitMany chosen s jobs
    out.1.map (Output.eval out.2.table chosen ρ m (Cache.install chosen (fun k => encode (2^p) (m k)))) =
      jobs.map (Job.source ρ m) := by
  dsimp only
  rw [emitMany_eval chosen s jobs hs hv]
  apply List.map_congr_left
  intro j hmem
  simp only [Job.target, Job.source]
  have he := funext (Cache.install_chosen chosen hinj (fun k => encode (2^p) (m k)))
  rw [he, (j.request.query j.array).encode_correct hp ρ m (hj j hmem)]

theorem emitMany_replay {n p : Nat} (hp : p ≤ n) (chosen : Nat → Nat)
    (s : State n p) (jobs : List (Job n p)) (hs : s.Valid chosen) (hv : BatchValid chosen s jobs)
    (ρ : Env n) (sel : Nat → Bool) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p))
    (hu : ∀ j ∈ jobs, (j.request.query j.array).Uses sel)
    (hj : ∀ j ∈ jobs, (j.request.query j.array).ReplayValid ρ
      (replayMemory sel raw (fun k => arrays (chosen k)))) :
    let out := emitMany chosen s jobs
    out.1.map (Output.eval out.2.table chosen ρ raw arrays) =
      jobs.map (Job.source ρ (replayMemory sel raw (fun k => arrays (chosen k)))) := by
  dsimp only
  rw [emitMany_eval chosen s jobs hs hv]
  apply List.map_congr_left
  intro j hmem
  simp only [Job.target, Job.source,
    (j.request.query j.array).replay_correct hp ρ sel raw _ (hu j hmem) (hj j hmem)]

/-- Cache-hit state preservation is structural. ScheduleValid separately justifies meanings. -/
def TokenCached {n p : Nat} (s : State n p) (a tok : Nat) : Prop :=
  tok < s.table.next ∧ ∃ v, Cache.lookup (a,tok) s.cache.memo = some v

def Request.Cached {n p r : Nat} (s : State n p) (a : Nat) (tokens : Nat → Nat) :
    Request n p r → Prop
  | .direct _ => TokenCached s a (tokens 0)
  | .sliced _ o r _ => ∀ k, k < (o+r-1)/(2^p)+1 → TokenCached s a (tokens k)
  | .masked _ _ c r _ => ∀ k, k < Masked.wordCount p c r → TokenCached s a (tokens k)

theorem word_cached_state {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (j : IndexTerm n p) (tok : Nat) (hc : TokenCached s a tok) :
    (Reuse.emitWord chosen s a j tok).state = s := by
  rcases hc with ⟨hlt,v,hv⟩
  have h := (Cache.access_hit chosen s.cache (a,tok) v hv).2.1
  simp only [Reuse.emitWord, Reuse.intern, ite_eq_right (show tok ≠ s.table.next by omega), h]

theorem block_cached_state {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (base : IndexTerm n p) (tokens : Nat → Nat) (count : Nat)
    (hc : ∀ k, k < count → TokenCached s a (tokens k)) :
    (Reuse.emitBlock chosen s a base tokens count).state = s := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [Reuse.emitBlock, ih (fun k hk => hc k (by omega))]
    exact word_cached_state chosen s a _ _ (hc count (by omega))

theorem emitRead_cached_state {n p r : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (q : Request n p r) (tokens : Nat → Nat) (hc : q.Cached s a tokens) :
    (emitRead chosen s a q tokens).state = s := by
  cases q with
  | direct j => exact word_cached_state chosen s a _ _ hc
  | sliced j o r hr => exact block_cached_state chosen s a _ _ _ hc
  | masked j S c r hr => exact block_cached_state chosen s a _ _ _ hc

theorem emitMany_cached_state {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (jobs : List (Job n p)) (hc : ∀ j ∈ jobs, j.request.Cached s j.array j.tokens) :
    (emitMany chosen s jobs).2 = s := by
  induction jobs with
  | nil => rfl
  | cons j rest ih =>
    simp only [emitMany, emitRead_cached_state chosen s j.array j.request j.tokens (hc j (by simp))]
    exact ih (fun k hk => hc k (by simp [hk]))

end SeaM.InitialWords.Emit.Read
