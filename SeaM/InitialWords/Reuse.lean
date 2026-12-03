-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.Emit

/-! Emission with an explicit token schedule. Interns checks each choice against
uniform stored-term meaning; equality in a single environment is insufficient. -/
namespace SeaM.InitialWords.Emit.Reuse

def Interns {n p : Nat} (t : Table n p) (j : IndexTerm n p) (tok : Nat) : Prop :=
  tok = t.next ∨ (tok < t.next ∧ ∀ ρ raw words, (t.term tok).eval ρ raw words = j.eval ρ raw words)

def intern {n p : Nat} (t : Table n p) (j : IndexTerm n p) (tok : Nat) : Table n p :=
  if tok = t.next then t.add j else t

theorem intern_correct {n p : Nat} (t : Table n p) (j : IndexTerm n p) (tok : Nat)
    (hi : Interns t j tok) :
    t.Extends (intern t j tok) ∧ tok < (intern t j tok).next ∧
    ∀ ρ raw words, ((intern t j tok).term tok).eval ρ raw words = j.eval ρ raw words := by
  rcases hi with h | ⟨hlt, ht⟩
  · subst tok
    simp only [intern]
    exact ⟨t.add_extends j, by simp [Table.add], by intro _ _ _; simp [Table.add]⟩
  · simp only [intern, ite_eq_right (show tok ≠ t.next by omega)]
    exact ⟨⟨Nat.le_refl _, fun _ _ => rfl⟩, hlt, ht⟩

def emitWord {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (j : IndexTerm n p) (tok : Nat) : WordResult n p :=
  let r := Cache.access chosen s.cache (a,tok)
  ⟨r.value, ⟨intern s.table j tok, r.state⟩⟩

theorem emitWord_correct {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (j : IndexTerm n p) (tok : Nat) (hs : s.Valid chosen)
    (hi : Interns s.table j tok) :
    (emitWord chosen s a j tok).read = ⟨chosen a,tok⟩ ∧
    (emitWord chosen s a j tok).state.Valid chosen ∧
    s.table.Extends (emitWord chosen s a j tok).state.table ∧
    (a,tok) ∈ (emitWord chosen s a j tok).state.cache.recorded := by
  have ha := Cache.access_correct chosen s.cache (a,tok) hs.1
  have ht := intern_correct s.table j tok hi
  refine ⟨ha.1, ⟨ha.2.1, ?_, ?_⟩, ht.1, ha.2.2⟩
  · intro key v hv
    change (key,v) ∈ (Cache.access chosen s.cache (a,tok)).state.memo at hv
    unfold Cache.access at hv
    split at hv
    · exact Nat.lt_of_lt_of_le (hs.2.1 key v hv) ht.1.1
    · simp only [List.mem_cons] at hv
      rcases hv with he | hm
      · cases he; exact ht.2.1
      · exact Nat.lt_of_lt_of_le (hs.2.1 key v hm) ht.1.1
  · intro key hk
    change key ∈ (Cache.access chosen s.cache (a,tok)).state.recorded at hk
    unfold Cache.access at hk
    split at hk
    · exact Nat.lt_of_lt_of_le (hs.2.2 key hk) ht.1.1
    · simp only [List.mem_cons] at hk
      rcases hk with he | hm
      · cases he; exact ht.2.1
      · exact Nat.lt_of_lt_of_le (hs.2.2 key hm) ht.1.1

theorem emitWord_eval {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (j : IndexTerm n p) (tok : Nat) (hs : s.Valid chosen)
    (hi : Interns s.table j tok)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    let r := emitWord chosen s a j tok
    r.read.eval (r.state.table.meaning ρ raw (fun k => arrays (chosen k))) arrays =
      arrays (chosen a) (j.eval ρ raw (fun k => arrays (chosen k))) := by
  dsimp only
  rw [(emitWord_correct chosen s a j tok hs hi).1]
  simp only [emitWord, Cache.WordSelect.eval, Table.meaning]
  exact congrArg _ ((intern_correct s.table j tok hi).2.2 _ _ _)

/-- Reusing an allocated term on a pair-key hit changes neither table nor cache. -/
theorem emitWord_hit {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (j : IndexTerm n p) (tok : Nat) (v : Cache.WordSelect)
    (hlt : tok < s.table.next)
    (ht : ∀ ρ raw words, (s.table.term tok).eval ρ raw words = j.eval ρ raw words)
    (hh : Cache.lookup (a,tok) s.cache.memo = some v) :
    (emitWord chosen s a j tok).read = v ∧
    (emitWord chosen s a j tok).state = s ∧ Interns s.table j tok := by
  have ha := Cache.access_hit chosen s.cache (a,tok) v hh
  refine ⟨ha.1, ?_, Or.inr ⟨hlt, ht⟩⟩
  simp only [emitWord, intern, ite_eq_right (show tok ≠ s.table.next by omega), ha.2.1]

/-- The schedule is a reference for interner decisions, not an interning algorithm. -/
def emitBlock {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (base : IndexTerm n p) (tokens : Nat → Nat) :
    (count : Nat) → BlockResult n p count
  | 0 => ⟨.nil,s⟩
  | count+1 =>
    let prior := emitBlock chosen s a base tokens count
    let next := emitWord chosen prior.state a (.offset base (count*(2^p))) (tokens count)
    ⟨.snoc prior.block next.read, next.state⟩

/-- Every scheduled reuse refers to an allocated term with identical meaning in all environments. -/
def ScheduleValid {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (base : IndexTerm n p) (tokens : Nat → Nat) : Nat → Prop
  | 0 => True
  | count+1 => ScheduleValid chosen s a base tokens count ∧
      Interns (emitBlock chosen s a base tokens count).state.table
        (.offset base (count*(2^p))) (tokens count)

theorem emitBlock_shape {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (base : IndexTerm n p) (tokens : Nat → Nat) (count : Nat) (hs : s.Valid chosen)
    (hv : ScheduleValid chosen s a base tokens count) :
    (emitBlock chosen s a base tokens count).state.Valid chosen ∧
    s.table.Extends (emitBlock chosen s a base tokens count).state.table ∧
    (emitBlock chosen s a base tokens count).block.Live (emitBlock chosen s a base tokens count).state.table.next := by
  induction count with
  | zero => exact ⟨hs, ⟨Nat.le_refl _, fun _ _ => rfl⟩, trivial⟩
  | succ count ih =>
    have ih := ih hv.1
    have hw := emitWord_correct chosen (emitBlock chosen s a base tokens count).state a
      (.offset base (count*(2^p))) (tokens count) ih.1 hv.2
    refine ⟨hw.2.1, Table.extends_trans ih.2.1 hw.2.2.1, ?_⟩
    refine ⟨Block.live_mono _ ih.2.2 hw.2.2.1.1, ?_⟩
    change (emitWord chosen _ _ _ _).read.indexId < _
    rw [hw.1]
    exact (intern_correct _ _ _ hv.2).2.1

theorem emitBlock_eval {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (base : IndexTerm n p) (tokens : Nat → Nat) (count : Nat) (hs : s.Valid chosen)
    (hv : ScheduleValid chosen s a base tokens count)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    let r := emitBlock chosen s a base tokens count
    r.block.eval (r.state.table.meaning ρ raw (fun k => arrays (chosen k))) arrays =
      concatWords (arrays (chosen a)) (base.eval ρ raw (fun k => arrays (chosen k))) count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have ih := ih hv.1
    have hp := emitBlock_shape chosen s a base tokens count hs hv.1
    have hw := emitWord_correct chosen (emitBlock chosen s a base tokens count).state a
      (.offset base (count*(2^p))) (tokens count) hp.1 hv.2
    have hev := emitWord_eval chosen (emitBlock chosen s a base tokens count).state a
      (.offset base (count*(2^p))) (tokens count) hp.1 hv.2 ρ raw arrays
    have hstable := Block.eval_stable (emitBlock chosen s a base tokens count).block hw.2.2.1 hp.2.2
      ρ raw (fun k => arrays (chosen k)) arrays
    simp only [emitBlock]
    change ((emitWord chosen _ _ _ _).read.eval _ _ ++
      (emitBlock chosen s a base tokens count).block.eval _ _).cast _ = _
    rw [hev, hstable, ih]
    rfl

theorem emitBlock_recorded {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (base : IndexTerm n p) (tokens : Nat → Nat) (count : Nat) (hs : s.Valid chosen)
    (hv : ScheduleValid chosen s a base tokens count) :
    (emitBlock chosen s a base tokens count).block.Recorded a
      (emitBlock chosen s a base tokens count).state.cache.recorded := by
  induction count with
  | zero => trivial
  | succ count ih =>
    have ih := ih hv.1
    have hp := emitBlock_shape chosen s a base tokens count hs hv.1
    have hw := emitWord_correct chosen (emitBlock chosen s a base tokens count).state a
      (.offset base (count*(2^p))) (tokens count) hp.1 hv.2
    refine ⟨Block.recorded_mono _ a ih (fun k hk => Cache.access_records_mono chosen _ _ k hk), ?_⟩
    change (a,(emitWord chosen _ _ _ _).read.indexId) ∈ _
    rw [hw.1]
    exact hw.2.2.2


/-- The accepted fresh builder allocates exactly one token per word. -/
theorem fresh_block_next {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (base : IndexTerm n p) (count : Nat) :
    (Emit.emitBlock chosen s a base count).state.table.next = s.table.next + count := by
  induction count with
  | zero => simp [Emit.emitBlock]
  | succ count ih =>
    simp only [Emit.emitBlock, Emit.emitWord, Table.add]
    rw [ih]
    omega

theorem emitWord_fresh {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (j : IndexTerm n p) :
    emitWord chosen s a j s.table.next = Emit.emitWord chosen s a j := by
  simp [emitWord, intern, Emit.emitWord]

/-- Fresh emission is a valid special case, with exactly the same output and state. -/
theorem emitBlock_fresh {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (base : IndexTerm n p) (count : Nat) :
    emitBlock chosen s a base (fun k => s.table.next+k) count =
      Emit.emitBlock chosen s a base count ∧
    ScheduleValid chosen s a base (fun k => s.table.next+k) count := by
  induction count with
  | zero => exact ⟨rfl,trivial⟩
  | succ count ih =>
    have hn := fresh_block_next chosen s a base count
    constructor
    · simp only [emitBlock, ih.1, Emit.emitBlock]
      rw [← hn, emitWord_fresh]
    · exact ⟨ih.2, Or.inl (by rw [ih.1, hn])⟩


def emitPartial {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (j : Query n p Nat (.bv n)) (tokens : Nat → Nat) (o r : Nat) : SliceResult n p r :=
  let count := (o+r-1)/(2^p)+1
  let b := emitBlock chosen s a (.sub (.query j) o) tokens count
  ⟨⟨count,b.block,o⟩,b.state⟩

theorem emitPartial_fresh {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (j : Query n p Nat (.bv n)) (o r : Nat) :
    emitPartial chosen s a j (fun k => s.table.next+k) o r =
      Emit.emitPartial chosen s a j o r := by
  simp only [emitPartial, (emitBlock_fresh chosen s a (.sub (.query j) o) _).1,
    Emit.emitPartial]

theorem emitPartial_shape {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (j : Query n p Nat (.bv n)) (tokens : Nat → Nat) (o r : Nat) (hs : s.Valid chosen)
    (hv : ScheduleValid chosen s a (.sub (.query j) o) tokens ((o+r-1)/(2^p)+1)) :
    let out := emitPartial chosen s a j tokens o r
    out.state.Valid chosen ∧ s.table.Extends out.state.table ∧
    out.expr.block.Live out.state.table.next ∧
    out.expr.block.Recorded a out.state.cache.recorded := by
  have h := emitBlock_shape chosen s a (.sub (.query j) o) tokens ((o+r-1)/(2^p)+1) hs hv
  exact ⟨h.1,h.2.1,h.2.2,emitBlock_recorded chosen s a _ tokens _ hs hv⟩

/-- The emitted slice invokes the actual cached word blocks. Its token meanings
are derived from stored terms, uniformly for every environment. -/
theorem emitPartial_eval {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (j : Query n p Nat (.bv n)) (tokens : Nat → Nat) (o r : Nat) (hs : s.Valid chosen)
    (hv : ScheduleValid chosen s a (.sub (.query j) o) tokens ((o+r-1)/(2^p)+1))
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    let out := emitPartial chosen s a j tokens o r
    out.expr.eval out.state.table chosen ρ raw arrays =
      partialDecodeAt (arrays (chosen a)) (j.target ρ raw (fun k => arrays (chosen k))) o r := by
  dsimp only [emitPartial, SliceExpr.eval]
  rw [emitBlock_eval chosen s a (.sub (.query j) o) tokens _ hs hv]
  rfl

/-- Uniform per-key word models extend to target names in the UNSAT direction. -/
theorem emitPartial_per_array {n p : Nat} (chosen : Nat → Nat)
    (hinj : Function.Injective chosen) (s : State n p) (a : Nat)
    (j : Query n p Nat (.bv n)) (tokens : Nat → Nat) (o r : Nat) (hs : s.Valid chosen)
    (hv : ScheduleValid chosen s a (.sub (.query j) o) tokens ((o+r-1)/(2^p)+1))
    (ρ : Env n) (raw : Nat → Memory n) (words : Nat → Words n (2^p)) :
    let out := emitPartial chosen s a j tokens o r
    out.expr.eval out.state.table chosen ρ raw (Cache.install chosen words) =
      partialDecodeAt (words a) (j.target ρ raw words) o r := by
  have he : (fun k => Cache.install chosen words (chosen k)) = words :=
    funext (Cache.install_chosen chosen hinj words)
  dsimp only
  rw [emitPartial_eval chosen s a j tokens o r hs hv]
  rw [he, Cache.install_chosen chosen hinj words a]

/-- Full partial-read encode bridge, including memory-dependent query operands.
No alignment or remainder premise is required. -/
theorem emitPartial_encode {n p : Nat} (hp : p ≤ n) (chosen : Nat → Nat)
    (hinj : Function.Injective chosen) (s : State n p) (a : Nat)
    (j : Query n p Nat (.bv n)) (tokens : Nat → Nat) (o r : Nat) (hr : 0 < r) (hs : s.Valid chosen)
    (hv : ScheduleValid chosen s a (.sub (.query j) o) tokens ((o+r-1)/(2^p)+1))
    (ρ : Env n) (m : Nat → Memory n) (hj : j.VerdictValid ρ m) :
    let out := emitPartial chosen s a j tokens o r
    out.expr.eval out.state.table chosen ρ m
      (Cache.install chosen (fun k => encode (2^p) (m k))) = readWide (m a) (j.source ρ m) r := by
  dsimp only
  rw [emitPartial_per_array chosen hinj s a j tokens o r hs hv]
  rw [partialDecodeAt_encode (Nat.two_pow_pos _) _ _ _ _ hr,
    j.encode_correct hp ρ m hj]

/-- Target-model bridge to the existing query semantics, with no name injectivity.
Use Query.replay_correct for the additional replay premises and source result. -/
theorem emitPartial_query {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (j : Query n p Nat (.bv n)) (tokens : Nat → Nat) (o r : Nat) (hr : 0 < r) (hs : s.Valid chosen)
    (hv : ScheduleValid chosen s a (.sub (.query j) o) tokens ((o+r-1)/(2^p)+1))
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    let out := emitPartial chosen s a j tokens o r
    out.expr.eval out.state.table chosen ρ raw arrays =
      (Query.sliced a j o r hr).target ρ raw (fun k => arrays (chosen k)) :=
  emitPartial_eval chosen s a j tokens o r hs hv ρ raw arrays

/-- Composed replay direction: emitted syntax equals source read on the replay memory,
needing exactly the sliced query's ReplayValid (operand + remainder). -/
theorem emitPartial_replay {n p : Nat} (hp : p ≤ n) (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (j : Query n p Nat (.bv n)) (tokens : Nat → Nat) (o r : Nat) (hr : 0 < r) (hs : s.Valid chosen)
    (hv : ScheduleValid chosen s a (.sub (.query j) o) tokens ((o+r-1)/(2^p)+1))
    (ρ : Env n) (sel : Nat → Bool) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p))
    (hu : (Query.sliced a j o r hr).Uses sel)
    (h : (Query.sliced a j o r hr).ReplayValid ρ
          (replayMemory sel raw (fun k => arrays (chosen k)))) :
    let out := emitPartial chosen s a j tokens o r
    out.expr.eval out.state.table chosen ρ raw arrays =
      readWide (replayMemory sel raw (fun k => arrays (chosen k)) a)
        (j.source ρ (replayMemory sel raw (fun k => arrays (chosen k)))) r := by
  dsimp only
  rw [emitPartial_query chosen s a j tokens o r hr hs hv]
  exact Query.replay_correct hp _ ρ sel raw _ hu h


end SeaM.InitialWords.Emit.Reuse
