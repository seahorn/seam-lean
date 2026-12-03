-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.Reuse

/-! Cached masked-word emission: one shared word block, constant extracts,
and an explicit equality/ITE tree. Scalar operands remain translated queries. -/
namespace SeaM.InitialWords.Emit.Masked

/-- Each leaf extracts from the same emitted block. -/
inductive SliceMux where
  | slice (start : Nat)
  | iteEq (offset : Nat) (yes no : SliceMux)

def SliceMux.eval {bits p : Nat} (x : BitVec bits) (off : BitVec p) (r : Nat) :
    SliceMux → BitVec (8*r)
  | .slice start => InitialWords.slice x start r
  | .iteEq k yes no => if off == BitVec.ofNat p k then yes.eval x off r else no.eval x off r

def buildMux (cp start : Nat) : Nat → SliceMux
  | 0 => .slice (start+cp)
  | rest+1 => .iteEq start (.slice (start+cp)) (buildMux cp (start+1) rest)

theorem buildMux_eval {bits p : Nat} (x : BitVec bits) (off : BitVec p)
    (cp r start rest : Nat) :
    (buildMux cp start rest).eval x off r = chooseSlice x off cp r start rest := by
  induction rest generalizing start with
  | zero => rfl
  | succ rest ih => simp only [buildMux, SliceMux.eval, chooseSlice, ih]

def SliceMux.Bounded (limit r : Nat) : SliceMux → Prop
  | .slice start => start+r ≤ limit
  | .iteEq _ yes no => yes.Bounded limit r ∧ no.Bounded limit r

theorem buildMux_bounded (limit cp r start rest : Nat)
    (h : ∀ k, start ≤ k → k ≤ start+rest → k+cp+r ≤ limit) :
    (buildMux cp start rest).Bounded limit r := by
  induction rest generalizing start with
  | zero => exact h start (by omega) (by omega)
  | succ rest ih =>
    exact ⟨h start (by omega) (by omega), ih (start+1) (fun k hlo hhi => h k (by omega) (by omega))⟩

def wordBase {n p : Nat} (S : Query n p Nat (.bv n)) (c : Address n) : IndexTerm n p :=
  .offset (.band (.query S) (BitVec.ofNat n (2^n-2^p))) (c.toNat/(2^p)*(2^p))

/-- The block builder's nested offsets equal production's (qlo+q)*w offset. -/
theorem word_address {n p : Nat} (S : Query n p Nat (.bv n)) (c : Address n)
    (q : Nat) (ρ : Env n) (raw : Nat → Memory n) (words : Nat → Words n (2^p)) :
    (IndexTerm.offset (wordBase S c) (q*(2^p))).eval ρ raw words =
      offset (S.target ρ raw words &&& BitVec.ofNat n (2^n-2^p))
        ((c.toNat/(2^p)+q)*(2^p)) := by
  simp [wordBase, IndexTerm.eval, offset_add, Nat.add_mul]

def wordCount {n : Nat} (p : Nat) (c : Address n) (r : Nat) : Nat :=
  (2^p-1+c.toNat%(2^p)+r-1)/(2^p)+1

structure Expr (n p r : Nat) where
  count : Nat
  block : Block count
  lowSource : Query n p Nat (.bv n)
  mux : SliceMux

def Expr.eval {n p r : Nat} (e : Expr n p r) (t : Table n p) (chosen : Nat → Nat)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) : BitVec (8*r) :=
  let words := fun k => arrays (chosen k)
  e.mux.eval (e.block.eval (t.meaning ρ raw words) arrays)
    ((e.lowSource.target ρ raw words).extractLsb' 0 p) r

structure Result (n p r : Nat) where
  expr : Expr n p r
  state : State n p

def emitMasked {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (S : Query n p Nat (.bv n)) (c : Address n) (tokens : Nat → Nat) (r : Nat) : Result n p r :=
  let b := Reuse.emitBlock chosen s a (wordBase S c) tokens (wordCount p c r)
  ⟨⟨wordCount p c r, b.block, S, buildMux (c.toNat%(2^p)) 0 (2^p-1)⟩, b.state⟩

theorem emitMasked_shape {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (S : Query n p Nat (.bv n)) (c : Address n) (tokens : Nat → Nat) (r : Nat)
    (hs : s.Valid chosen)
    (hv : Reuse.ScheduleValid chosen s a (wordBase S c) tokens (wordCount p c r)) :
    let out := emitMasked chosen s a S c tokens r
    out.state.Valid chosen ∧ s.table.Extends out.state.table ∧
    out.expr.block.Live out.state.table.next ∧
    out.expr.block.Recorded a out.state.cache.recorded := by
  have h := Reuse.emitBlock_shape chosen s a (wordBase S c) tokens (wordCount p c r) hs hv
  exact ⟨h.1,h.2.1,h.2.2,Reuse.emitBlock_recorded chosen s a _ tokens _ hs hv⟩

/-- Every emitted arm is in bounds, including branches not selected by an environment. -/
theorem emitMasked_bounds {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (S : Query n p Nat (.bv n)) (c : Address n) (tokens : Nat → Nat) (r : Nat) (hr : 0 < r) :
    let out := emitMasked chosen s a S c tokens r
    out.expr.mux.Bounded (out.expr.count*(2^p)) r := by
  apply buildMux_bounded
  intro k _ hk
  have hw := Nat.two_pow_pos p
  exact masked_arm_bounds (2^p) (Nat.two_pow_pos _) _ r k hr (by omega)

/-- Target-model equality before imposing source canonical-base or replay conditions. -/
theorem emitMasked_eval {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (S : Query n p Nat (.bv n)) (c : Address n) (tokens : Nat → Nat) (r : Nat)
    (hs : s.Valid chosen)
    (hv : Reuse.ScheduleValid chosen s a (wordBase S c) tokens (wordCount p c r))
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    let out := emitMasked chosen s a S c tokens r
    out.expr.eval out.state.table chosen ρ raw arrays =
      maskedDecode (arrays (chosen a)) (S.target ρ raw (fun k => arrays (chosen k))) c r := by
  dsimp only [emitMasked, Expr.eval]
  rw [buildMux_eval, Reuse.emitBlock_eval chosen s a _ tokens _ hs hv]
  rfl

/-- Meaning of an old emitted mux survives extension of its token table. -/
theorem Expr.eval_stable {n p r : Nat} (e : Expr n p r) {t u : Table n p}
    (he : t.Extends u) (hl : e.block.Live t.next) (chosen : Nat → Nat)
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    e.eval u chosen ρ raw arrays = e.eval t chosen ρ raw arrays := by
  simp only [Expr.eval, Block.eval_stable e.block he hl]

theorem emitMasked_query {n p : Nat} (chosen : Nat → Nat) (s : State n p) (a : Nat)
    (j S : Query n p Nat (.bv n)) (c : Address n) (tokens : Nat → Nat) (r : Nat) (hr : 0 < r)
    (hs : s.Valid chosen)
    (hv : Reuse.ScheduleValid chosen s a (wordBase S c) tokens (wordCount p c r))
    (ρ : Env n) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p)) :
    let out := emitMasked chosen s a S c tokens r
    out.expr.eval out.state.table chosen ρ raw arrays =
      (Query.masked a j S c r hr).target ρ raw (fun k => arrays (chosen k)) :=
  emitMasked_eval chosen s a S c tokens r hs hv ρ raw arrays

/-- Encoding needs the canonical relation S+c=j, as captured by VerdictValid. -/
theorem emitMasked_encode {n p : Nat} (hp : p ≤ n) (chosen : Nat → Nat)
    (hinj : Function.Injective chosen) (s : State n p) (a : Nat)
    (j S : Query n p Nat (.bv n)) (c : Address n) (tokens : Nat → Nat) (r : Nat) (hr : 0 < r)
    (hs : s.Valid chosen)
    (hv : Reuse.ScheduleValid chosen s a (wordBase S c) tokens (wordCount p c r))
    (ρ : Env n) (m : Nat → Memory n) (hj : (Query.masked a j S c r hr).VerdictValid ρ m) :
    let out := emitMasked chosen s a S c tokens r
    out.expr.eval out.state.table chosen ρ m (Cache.install chosen (fun k => encode (2^p) (m k))) =
      readWide (m a) (j.source ρ m) r := by
  dsimp only
  rw [emitMasked_query chosen s a j S c tokens r hr hs hv]
  have he := funext (Cache.install_chosen chosen hinj (fun k => encode (2^p) (m k)))
  rw [he]
  exact (Query.masked a j S c r hr).encode_correct hp ρ m hj

theorem emitMasked_replay {n p : Nat} (hp : p ≤ n) (chosen : Nat → Nat)
    (s : State n p) (a : Nat) (j S : Query n p Nat (.bv n)) (c : Address n)
    (tokens : Nat → Nat) (r : Nat) (hr : 0 < r) (hs : s.Valid chosen)
    (hv : Reuse.ScheduleValid chosen s a (wordBase S c) tokens (wordCount p c r))
    (ρ : Env n) (sel : Nat → Bool) (raw : Nat → Memory n) (arrays : Nat → Words n (2^p))
    (hu : (Query.masked a j S c r hr).Uses sel)
    (hj : (Query.masked a j S c r hr).ReplayValid ρ (replayMemory sel raw (fun k => arrays (chosen k)))) :
    let out := emitMasked chosen s a S c tokens r
    out.expr.eval out.state.table chosen ρ raw arrays =
      readWide (replayMemory sel raw (fun k => arrays (chosen k)) a)
        (j.source ρ (replayMemory sel raw (fun k => arrays (chosen k)))) r := by
  dsimp only
  rw [emitMasked_query chosen s a j S c tokens r hr hs hv]
  exact (Query.masked a j S c r hr).replay_correct hp ρ sel raw _ hu hj

end SeaM.InitialWords.Emit.Masked
