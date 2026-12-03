-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.Cache

/-! Explicit index terms, stable token allocation and cached word-block emission.
Query leaves are already translated scalar operands; their recursive cache
translation remains outside this builder. -/
namespace SeaM.InitialWords.Emit

inductive IndexTerm (n p : Nat) where
  | query (j : Query n p Nat (.bv n))
  | sub (j : IndexTerm n p) (o : Nat)
  | offset (j : IndexTerm n p) (o : Nat)
  | band (j : IndexTerm n p) (mask : Address n)

def IndexTerm.eval {n p : Nat} (ρ : Env n) (raw : Nat → Memory n)
    (words : Nat → Words n (2^p)) : IndexTerm n p → Address n
  | .query j => j.target ρ raw words
  | .sub j o => j.eval ρ raw words - BitVec.ofNat n o
  | .offset j o => SeaM.offset (j.eval ρ raw words) o
  | .band j mask => j.eval ρ raw words &&& mask

structure Table (n p : Nat) where
  next : Nat := 0
  term : Nat → IndexTerm n p := fun _ => .query (.bv 0)

def Table.meaning {n p : Nat} (t : Table n p) (ρ : Env n)
    (raw : Nat → Memory n) (words : Nat → Words n (2^p)) (id : Nat) : Address n :=
  (t.term id).eval ρ raw words

def Table.add {n p : Nat} (t : Table n p) (j : IndexTerm n p) : Table n p :=
  ⟨t.next+1, fun id => if id = t.next then j else t.term id⟩

/-- Only the allocated prefix has meaning; extensions cannot change it. -/
def Table.Extends {n p : Nat} (old new : Table n p) : Prop :=
  old.next ≤ new.next ∧ ∀ id, id < old.next → new.term id = old.term id

theorem Table.add_extends {n p : Nat} (t : Table n p) (j : IndexTerm n p) :
    t.Extends (t.add j) := by
  refine ⟨by simp [add], ?_⟩
  intro id hi
  simp [add, show id ≠ t.next by omega]

theorem Table.extends_trans {n p : Nat} {a b c : Table n p}
    (hab : a.Extends b) (hbc : b.Extends c) : a.Extends c := by
  refine ⟨Nat.le_trans hab.1 hbc.1, ?_⟩
  intro id hi
  rw [hbc.2 id (Nat.lt_of_lt_of_le hi hab.1), hab.2 id hi]

theorem Table.meaning_stable {n p : Nat} {a b : Table n p} (h : a.Extends b)
    (id : Nat) (hi : id < a.next) (ρ : Env n) (raw : Nat → Memory n)
    (words : Nat → Words n (2^p)) : b.meaning ρ raw words id = a.meaning ρ raw words id := by
  unfold meaning
  rw [h.2 id hi]

structure State (n p : Nat) where
  table : Table n p := {}
  cache : Cache.State := {}

def State.Valid {n p : Nat} (chosen : Nat → Nat) (s : State n p) : Prop :=
  Cache.Valid chosen s.cache ∧
  (∀ key v, (key,v) ∈ s.cache.memo → key.2 < s.table.next) ∧
  ∀ key, key ∈ s.cache.recorded → key.2 < s.table.next

theorem State.empty_valid {n p : Nat} (chosen : Nat → Nat) :
    State.Valid chosen ({} : State n p) := by
  exact ⟨Cache.empty_valid chosen, by simp, by simp⟩

structure WordResult (n p : Nat) where
  read : Cache.WordSelect
  state : State n p

/-- Allocate a new translated-term token, then use the pair-key cache.
Fresh allocation abstracts term interning; it does not promise maximal sharing. -/
def emitWord {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (j : IndexTerm n p) : WordResult n p :=
  let r := Cache.access chosen s.cache (a,s.table.next)
  ⟨r.value, ⟨s.table.add j, r.state⟩⟩

theorem emitWord_correct {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (j : IndexTerm n p) (hs : s.Valid chosen) :
    (emitWord chosen s a j).read = ⟨chosen a,s.table.next⟩ ∧
    (emitWord chosen s a j).state.Valid chosen ∧
    s.table.Extends (emitWord chosen s a j).state.table ∧
    (a,s.table.next) ∈ (emitWord chosen s a j).state.cache.recorded := by
  have ha := Cache.access_correct chosen s.cache (a,s.table.next) hs.1
  refine ⟨ha.1, ⟨ha.2.1, ?_, ?_⟩, s.table.add_extends j, ha.2.2⟩
  · intro key v hv
    change key.2 < s.table.next+1
    change (key,v) ∈ (Cache.access chosen s.cache (a,s.table.next)).state.memo at hv
    unfold Cache.access at hv
    split at hv
    · exact Nat.lt_succ_of_lt (hs.2.1 key v hv)
    · simp only [List.mem_cons] at hv
      rcases hv with he | hm
      · cases he; omega
      · exact Nat.lt_succ_of_lt (hs.2.1 key v hm)
  · intro key hk
    change key.2 < s.table.next+1
    change key ∈ (Cache.access chosen s.cache (a,s.table.next)).state.recorded at hk
    unfold Cache.access at hk
    split at hk
    · exact Nat.lt_succ_of_lt (hs.2.2 key hk)
    · simp only [List.mem_cons] at hk
      rcases hk with he | hm
      · cases he; omega
      · exact Nat.lt_succ_of_lt (hs.2.2 key hm)

/-- No per-call index-value assumption: meaning comes from the emitted term. -/
theorem emitWord_eval {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (j : IndexTerm n p) (hs : s.Valid chosen)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    let r := emitWord chosen s a j
    r.read.eval (r.state.table.meaning ρ raw (fun k => arrays (chosen k))) arrays =
      arrays (chosen a) (j.eval ρ raw (fun k => arrays (chosen k))) := by
  dsimp only
  rw [(emitWord_correct chosen s a j hs).1]
  simp [emitWord, Cache.WordSelect.eval, Table.meaning, Table.add]

/-- A typed concatenation spine, highest emitted word on the high side. -/
inductive Block : Nat → Type where
  | nil : Block 0
  | snoc {count : Nat} (prior : Block count) (read : Cache.WordSelect) : Block (count+1)

def Block.Live : {count : Nat} → Block count → Nat → Prop
  | _, .nil, _ => True
  | _, .snoc prior read, bound => prior.Live bound ∧ read.indexId < bound

def Block.eval {n w : Nat} (indices : Nat → Address n) (arrays : Nat → Words n w) :
    {count : Nat} → Block count → BitVec (8*(count*w))
  | _, .nil => 0
  | _, .snoc prior read => (read.eval indices arrays ++ prior.eval indices arrays).cast
      (by simp [Nat.add_mul]; omega)

theorem Block.live_mono {count : Nat} (b : Block count) {lo hi : Nat}
    (h : b.Live lo) (hle : lo ≤ hi) : b.Live hi := by
  induction b with
  | nil => trivial
  | snoc prior read ih => exact ⟨ih h.1, Nat.lt_of_lt_of_le h.2 hle⟩

theorem Block.eval_stable {n p count : Nat} (b : Block count) {t u : Table n p}
    (he : t.Extends u) (hl : b.Live t.next) (ρ : Env n) (raw : Nat → Memory n)
    (words : Nat → Words n (2^p)) (arrays : Nat → Words n (2^p)) :
    b.eval (u.meaning ρ raw words) arrays = b.eval (t.meaning ρ raw words) arrays := by
  induction b with
  | nil => rfl
  | snoc prior read ih =>
    simp only [Block.eval, ih hl.1, Cache.WordSelect.eval,
      Table.meaning_stable he read.indexId hl.2]

structure BlockResult (n p count : Nat) where
  block : Block count
  state : State n p

def emitBlock {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (base : IndexTerm n p) : (count : Nat) → BlockResult n p count
  | 0 => ⟨.nil,s⟩
  | count+1 =>
    let prior := emitBlock chosen s a base count
    let next := emitWord chosen prior.state a (.offset base (count*(2^p)))
    ⟨.snoc prior.block next.read, next.state⟩

theorem emitBlock_shape {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (base : IndexTerm n p) (count : Nat) (hs : s.Valid chosen) :
    (emitBlock chosen s a base count).state.Valid chosen ∧
    s.table.Extends (emitBlock chosen s a base count).state.table ∧
    (emitBlock chosen s a base count).block.Live (emitBlock chosen s a base count).state.table.next := by
  induction count with
  | zero => exact ⟨hs, ⟨Nat.le_refl _, fun _ _ => rfl⟩, trivial⟩
  | succ count ih =>
    have hw := emitWord_correct chosen (emitBlock chosen s a base count).state a
      (.offset base (count*(2^p))) ih.1
    refine ⟨hw.2.1, Table.extends_trans ih.2.1 hw.2.2.1, ?_⟩
    refine ⟨Block.live_mono _ ih.2.2 hw.2.2.1.1, ?_⟩
    change (emitWord chosen _ _ _).read.indexId < _
    rw [hw.1]
    simp [emitBlock, emitWord, Table.add]

theorem emitBlock_eval {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (base : IndexTerm n p) (count : Nat) (hs : s.Valid chosen)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    let r := emitBlock chosen s a base count
    r.block.eval (r.state.table.meaning ρ raw (fun k => arrays (chosen k))) arrays =
      concatWords (arrays (chosen a)) (base.eval ρ raw (fun k => arrays (chosen k))) count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have hp := emitBlock_shape chosen s a base count hs
    have hw := emitWord_correct chosen (emitBlock chosen s a base count).state a
      (.offset base (count*(2^p))) hp.1
    have hev := emitWord_eval chosen (emitBlock chosen s a base count).state a
      (.offset base (count*(2^p))) hp.1 ρ raw arrays
    have hstable := Block.eval_stable (emitBlock chosen s a base count).block hw.2.2.1 hp.2.2
      ρ raw (fun k => arrays (chosen k)) arrays
    simp only [emitBlock]
    change ((emitWord chosen _ _ _).read.eval _ _ ++
      (emitBlock chosen s a base count).block.eval _ _).cast _ = _
    rw [hev, hstable, ih]
    rfl

def Block.Recorded (a : Nat) (records : List Cache.Key) : {count : Nat} → Block count → Prop
  | _, .nil => True
  | _, .snoc prior read => prior.Recorded a records ∧ (a,read.indexId) ∈ records

theorem Block.recorded_mono {count : Nat} (b : Block count) (a : Nat)
    {old new : List Cache.Key} (h : b.Recorded a old)
    (he : ∀ k, k ∈ old → k ∈ new) : b.Recorded a new := by
  induction b with
  | nil => trivial
  | snoc prior read ih => exact ⟨ih h.1, he _ h.2⟩

theorem emitBlock_recorded {n p : Nat} (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (base : IndexTerm n p) (count : Nat) (hs : s.Valid chosen) :
    (emitBlock chosen s a base count).block.Recorded a
      (emitBlock chosen s a base count).state.cache.recorded := by
  induction count with
  | zero => trivial
  | succ count ih =>
    have hp := emitBlock_shape chosen s a base count hs
    have hw := emitWord_correct chosen (emitBlock chosen s a base count).state a
      (.offset base (count*(2^p))) hp.1
    refine ⟨Block.recorded_mono _ a ih (fun k hk => Cache.access_records_mono chosen _ _ k hk), ?_⟩
    change (a,(emitWord chosen _ _ _).read.indexId) ∈ _
    rw [hw.1]
    exact hw.2.2.2

structure SliceExpr (r : Nat) where
  count : Nat
  block : Block count
  start : Nat

def SliceExpr.eval {n p r : Nat} (e : SliceExpr r) (t : Table n p) (chosen : Nat → Nat)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) : BitVec (8*r) :=
  slice (e.block.eval (t.meaning ρ raw (fun k => arrays (chosen k))) arrays) e.start r

structure SliceResult (n p r : Nat) where
  expr : SliceExpr r
  state : State n p

def emitPartial {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (j : Query n p Nat (.bv n)) (o r : Nat) : SliceResult n p r :=
  let count := (o+r-1)/(2^p)+1
  let b := emitBlock chosen s a (.sub (.query j) o) count
  ⟨⟨count,b.block,o⟩,b.state⟩

theorem emitPartial_shape {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (j : Query n p Nat (.bv n)) (o r : Nat) (hs : s.Valid chosen) :
    let out := emitPartial chosen s a j o r
    out.state.Valid chosen ∧ s.table.Extends out.state.table ∧
    out.expr.block.Live out.state.table.next ∧
    out.expr.block.Recorded a out.state.cache.recorded := by
  have h := emitBlock_shape chosen s a (.sub (.query j) o) ((o+r-1)/(2^p)+1) hs
  exact ⟨h.1,h.2.1,h.2.2,emitBlock_recorded chosen s a _ _ hs⟩

/-- The emitted slice invokes the actual cached word blocks. Its token meanings
are derived from stored terms, uniformly for every environment. -/
theorem emitPartial_eval {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (j : Query n p Nat (.bv n)) (o r : Nat) (hs : s.Valid chosen)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    let out := emitPartial chosen s a j o r
    out.expr.eval out.state.table chosen ρ raw arrays =
      partialDecodeAt (arrays (chosen a)) (j.target ρ raw (fun k => arrays (chosen k))) o r := by
  dsimp only [emitPartial, SliceExpr.eval]
  rw [emitBlock_eval chosen s a (.sub (.query j) o) _ hs]
  rfl

/-- Uniform per-key word models extend to target names in the UNSAT direction. -/
theorem emitPartial_per_array {n p : Nat} (chosen : Nat → Nat)
    (hinj : Function.Injective chosen) (s : State n p) (a : Nat)
    (j : Query n p Nat (.bv n)) (o r : Nat) (hs : s.Valid chosen)
    (ρ : Env n) (raw : Nat → Memory n) (words : Nat → Words n (2^p)) :
    let out := emitPartial chosen s a j o r
    out.expr.eval out.state.table chosen ρ raw (Cache.install chosen words) =
      partialDecodeAt (words a) (j.target ρ raw words) o r := by
  have he : (fun k => Cache.install chosen words (chosen k)) = words :=
    funext (Cache.install_chosen chosen hinj words)
  dsimp only
  rw [emitPartial_eval chosen s a j o r hs]
  rw [he, Cache.install_chosen chosen hinj words a]

/-- Full partial-read encode bridge, including memory-dependent query operands.
No alignment or remainder premise is required. -/
theorem emitPartial_encode {n p : Nat} (hp : p ≤ n) (chosen : Nat → Nat)
    (hinj : Function.Injective chosen) (s : State n p) (a : Nat)
    (j : Query n p Nat (.bv n)) (o r : Nat) (hr : 0 < r) (hs : s.Valid chosen)
    (ρ : Env n) (m : Nat → Memory n) (hj : j.VerdictValid ρ m) :
    let out := emitPartial chosen s a j o r
    out.expr.eval out.state.table chosen ρ m
      (Cache.install chosen (fun k => encode (2^p) (m k))) = readWide (m a) (j.source ρ m) r := by
  dsimp only
  rw [emitPartial_per_array chosen hinj s a j o r hs]
  rw [partialDecodeAt_encode (Nat.two_pow_pos _) _ _ _ _ hr,
    j.encode_correct hp ρ m hj]

/-- Target-model bridge to the existing query semantics, with no name injectivity.
Use Query.replay_correct for the additional replay premises and source result. -/
theorem emitPartial_query {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (j : Query n p Nat (.bv n)) (o r : Nat) (hr : 0 < r) (hs : s.Valid chosen)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    let out := emitPartial chosen s a j o r
    out.expr.eval out.state.table chosen ρ raw arrays =
      (Query.sliced a j o r hr).target ρ raw (fun k => arrays (chosen k)) :=
  emitPartial_eval chosen s a j o r hs ρ raw arrays

/-- Composed replay direction: emitted syntax equals source read on the replay memory,
needing exactly the sliced query's ReplayValid (operand + remainder). -/
theorem emitPartial_replay {n p : Nat} (hp : p ≤ n) (chosen : Nat → Nat) (s : State n p)
    (a : Nat) (j : Query n p Nat (.bv n)) (o r : Nat) (hr : 0 < r) (hs : s.Valid chosen)
    (ρ : Env n) (sel : Nat → Bool) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p))
    (hu : (Query.sliced a j o r hr).Uses sel)
    (h : (Query.sliced a j o r hr).ReplayValid ρ
          (replayMemory sel raw (fun k => arrays (chosen k)))) :
    let out := emitPartial chosen s a j o r
    out.expr.eval out.state.table chosen ρ raw arrays =
      readWide (replayMemory sel raw (fun k => arrays (chosen k)) a)
        (j.source ρ (replayMemory sel raw (fun k => arrays (chosen k)))) r := by
  dsimp only
  rw [emitPartial_query chosen s a j o r hr hs]
  exact Query.replay_correct hp _ ρ sel raw _ hu h

/-- The fresh-token claim: under validity every emitter request is a miss. -/
theorem emitWord_miss {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (hs : s.Valid chosen) : Cache.lookup (a, s.table.next) s.cache.memo = none := by
  cases h : Cache.lookup (a, s.table.next) s.cache.memo with
  | none => rfl
  | some v =>
    have := hs.2.1 _ _ (Cache.lookup_mem _ _ _ h)
    simp at this

end SeaM.InitialWords.Emit
