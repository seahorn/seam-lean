-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.MaskedEmit

/-! One interface for already-selected word-encoded read paths.
Path selection, raw reads and recursive operand translation are outside this layer. -/
namespace SeaM.InitialWords.Emit.Read

inductive Request (n p : Nat) : Nat → Type where
  | direct (j : Query n p Nat (.bv n)) : Request n p (2^p)
  | sliced (j : Query n p Nat (.bv n)) (o r : Nat) (hr : 0 < r) : Request n p r
  | masked (j S : Query n p Nat (.bv n)) (c : Address n) (r : Nat) (hr : 0 < r) : Request n p r

def Request.query {n p r : Nat} (a : Nat) : Request n p r → Query n p Nat (.bv (8*r))
  | .direct j => .direct a j
  | .sliced j o r hr => .sliced a j o r hr
  | .masked j S c r hr => .masked a j S c r hr

inductive Expr (n p : Nat) : Nat → Type where
  | word (read : Cache.WordSelect) : Expr n p (2^p)
  | sliced {r : Nat} (expr : SliceExpr r) : Expr n p r
  | masked {r : Nat} (expr : Masked.Expr n p r) : Expr n p r

def Expr.eval {n p r : Nat} (t : Table n p) (chosen : Nat → Nat)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    Expr n p r → BitVec (8*r)
  | .word read => read.eval (t.meaning ρ raw (fun k => arrays (chosen k))) arrays
  | .sliced e => e.eval t chosen ρ raw arrays
  | .masked e => e.eval t chosen ρ raw arrays

def Expr.Live {n p r : Nat} (bound : Nat) : Expr n p r → Prop
  | .word read => read.indexId < bound
  | .sliced e => e.block.Live bound
  | .masked e => e.block.Live bound

def Expr.Recorded {n p r : Nat} (a : Nat) (records : List Cache.Key) : Expr n p r → Prop
  | .word read => (a,read.indexId) ∈ records
  | .sliced e => e.block.Recorded a records
  | .masked e => e.block.Recorded a records

theorem Expr.live_mono {n p r lo hi : Nat} (e : Expr n p r)
    (h : e.Live lo) (hle : lo ≤ hi) : e.Live hi := by
  cases e with
  | word read => exact Nat.lt_of_lt_of_le h hle
  | sliced e => exact Block.live_mono e.block h hle
  | masked e => exact Block.live_mono e.block h hle

theorem Expr.recorded_mono {n p r : Nat} (e : Expr n p r) (a : Nat)
    {old new : List Cache.Key} (h : e.Recorded a old)
    (he : ∀ key, key ∈ old → key ∈ new) : e.Recorded a new := by
  cases e with
  | word read => exact he _ h
  | sliced e => exact Block.recorded_mono e.block a h he
  | masked e => exact Block.recorded_mono e.block a h he

theorem Expr.eval_stable {n p r : Nat} (e : Expr n p r) {t u : Table n p}
    (he : t.Extends u) (hl : e.Live t.next) (chosen : Nat → Nat)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    e.eval u chosen ρ raw arrays = e.eval t chosen ρ raw arrays := by
  cases e with
  | word read => simp only [eval, Cache.WordSelect.eval, Table.meaning_stable he _ hl]
  | sliced e => simp only [eval, SliceExpr.eval, Block.eval_stable e.block he hl]
  | masked e => exact Masked.Expr.eval_stable e he hl chosen ρ raw arrays

structure Result (n p r : Nat) where
  expr : Expr n p r
  state : State n p

/-- A direct read consumes token 0 of the schedule; block paths consume their counts. -/
def emitRead {n p r : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (q : Request n p r) (tokens : Nat → Nat) : Result n p r :=
  match q with
  | .direct j =>
    let out := Reuse.emitWord chosen s a (.query j) (tokens 0)
    ⟨.word out.read,out.state⟩
  | .sliced j o r _ =>
    let out := Reuse.emitPartial chosen s a j tokens o r
    ⟨.sliced out.expr,out.state⟩
  | .masked _ S c r _ =>
    let out := Masked.emitMasked chosen s a S c tokens r
    ⟨.masked out.expr,out.state⟩

def Request.ScheduleValid {n p r : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (tokens : Nat → Nat) : Request n p r → Prop
  | .direct j => Reuse.Interns s.table (.query j) (tokens 0)
  | .sliced j o r _ => Reuse.ScheduleValid chosen s a (.sub (.query j) o) tokens ((o+r-1)/(2^p)+1)
  | .masked _ S c r _ => Reuse.ScheduleValid chosen s a (Masked.wordBase S c) tokens (Masked.wordCount p c r)

theorem emitRead_shape {n p r : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (q : Request n p r) (tokens : Nat → Nat) (hs : s.Valid chosen)
    (hv : q.ScheduleValid chosen s a tokens) :
    let out := emitRead chosen s a q tokens
    out.state.Valid chosen ∧ s.table.Extends out.state.table ∧
    out.expr.Live out.state.table.next ∧ out.expr.Recorded a out.state.cache.recorded := by
  cases q with
  | direct j =>
    have h := Reuse.emitWord_correct chosen s a (.query j) (tokens 0) hs hv
    refine ⟨h.2.1,h.2.2.1,?_,?_⟩
    · change (Reuse.emitWord chosen s a (.query j) (tokens 0)).read.indexId < _
      rw [h.1]
      exact (Reuse.intern_correct s.table (.query j) (tokens 0) hv).2.1
    · change (a,(Reuse.emitWord chosen s a (.query j) (tokens 0)).read.indexId) ∈ _
      rw [h.1]
      exact h.2.2.2
  | sliced j o r hr => exact Reuse.emitPartial_shape chosen s a j tokens o r hs hv
  | masked j S c r hr => exact Masked.emitMasked_shape chosen s a S c tokens r hs hv

theorem emitRead_eval {n p r : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (q : Request n p r) (tokens : Nat → Nat) (hs : s.Valid chosen)
    (hv : q.ScheduleValid chosen s a tokens)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    let out := emitRead chosen s a q tokens
    out.expr.eval out.state.table chosen ρ raw arrays =
      (q.query a).target ρ raw (fun k => arrays (chosen k)) := by
  cases q with
  | direct j => exact Reuse.emitWord_eval chosen s a (.query j) (tokens 0) hs hv ρ raw arrays
  | sliced j o r hr => exact Reuse.emitPartial_query chosen s a j tokens o r hr hs hv ρ raw arrays
  | masked j S c r hr => exact Masked.emitMasked_query chosen s a j S c tokens r hr hs hv ρ raw arrays

/-- Direct reads introduce no alignment premise in the encoding direction. -/
theorem emitRead_encode {n p r : Nat} (hp : p ≤ n) (chosen : Nat → Nat)
    (hinj : Function.Injective chosen) (s : State n p) (a : Nat)
    (q : Request n p r) (tokens : Nat → Nat) (hs : s.Valid chosen)
    (hv : q.ScheduleValid chosen s a tokens) (ρ : Env n) (m : Nat → Memory n)
    (hj : (q.query a).VerdictValid ρ m) :
    let out := emitRead chosen s a q tokens
    out.expr.eval out.state.table chosen ρ m (Cache.install chosen (fun k => encode (2^p) (m k))) =
      (q.query a).source ρ m := by
  dsimp only
  rw [emitRead_eval chosen s a q tokens hs hv]
  have he := funext (Cache.install_chosen chosen hinj (fun k => encode (2^p) (m k)))
  rw [he]
  exact (q.query a).encode_correct hp ρ m hj

/-- Direct alignment and partial remainders appear only in ReplayValid. -/
theorem emitRead_replay {n p r : Nat} (hp : p ≤ n) (chosen : Nat → Nat)
    (s : State n p) (a : Nat) (q : Request n p r) (tokens : Nat → Nat)
    (hs : s.Valid chosen) (hv : q.ScheduleValid chosen s a tokens)
    (ρ : Env n) (sel : Nat → Bool) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p))
    (hu : (q.query a).Uses sel)
    (hj : (q.query a).ReplayValid ρ (replayMemory sel raw (fun k => arrays (chosen k)))) :
    let out := emitRead chosen s a q tokens
    out.expr.eval out.state.table chosen ρ raw arrays =
      (q.query a).source ρ (replayMemory sel raw (fun k => arrays (chosen k))) := by
  dsimp only
  rw [emitRead_eval chosen s a q tokens hs hv]
  exact (q.query a).replay_correct hp ρ sel raw _ hu hj

theorem block_records_mono {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (base : IndexTerm n p) (tokens : Nat → Nat) (count : Nat)
    (key : Cache.Key) (hk : key ∈ s.cache.recorded) :
    key ∈ (Reuse.emitBlock chosen s a base tokens count).state.cache.recorded := by
  induction count with
  | zero => exact hk
  | succ count ih =>
    exact Cache.access_records_mono chosen _ (a,tokens count) key ih

/-- Later emissions retain all earlier registrations, including on cache hits. -/
theorem emitRead_records_mono {n p r : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (q : Request n p r) (tokens : Nat → Nat) (key : Cache.Key)
    (hk : key ∈ s.cache.recorded) :
    key ∈ (emitRead chosen s a q tokens).state.cache.recorded := by
  cases q with
  | direct j => exact Cache.access_records_mono chosen s.cache (a,tokens 0) key hk
  | sliced j o r hr => exact block_records_mono chosen s a _ tokens _ key hk
  | masked j S c r hr => exact block_records_mono chosen s a _ tokens _ key hk

/-- Two path choices compose, with both values evaluated under the final table. -/
theorem emitRead_pair {n p r₁ r₂ : Nat} (chosen : Nat → Nat) (s : State n p)
    (a₁ a₂ : Nat) (q₁ : Request n p r₁) (q₂ : Request n p r₂)
    (tokens₁ tokens₂ : Nat → Nat) (hs : s.Valid chosen)
    (hv₁ : q₁.ScheduleValid chosen s a₁ tokens₁)
    (hv₂ : q₂.ScheduleValid chosen (emitRead chosen s a₁ q₁ tokens₁).state a₂ tokens₂)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    let first := emitRead chosen s a₁ q₁ tokens₁
    let second := emitRead chosen first.state a₂ q₂ tokens₂
    (first.expr.eval second.state.table chosen ρ raw arrays,
      second.expr.eval second.state.table chosen ρ raw arrays) =
    ((q₁.query a₁).target ρ raw (fun k => arrays (chosen k)),
      (q₂.query a₂).target ρ raw (fun k => arrays (chosen k))) := by
  have h₁ := emitRead_shape chosen s a₁ q₁ tokens₁ hs hv₁
  have h₂ := emitRead_shape chosen (emitRead chosen s a₁ q₁ tokens₁).state a₂ q₂ tokens₂ h₁.1 hv₂
  dsimp only
  rw [Expr.eval_stable _ h₂.2.1 h₁.2.2.1,
    emitRead_eval chosen s a₁ q₁ tokens₁ hs hv₁,
    emitRead_eval chosen _ a₂ q₂ tokens₂ h₁.1 hv₂]

end SeaM.InitialWords.Emit.Read
