-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.Decode

/-! Recursive scalar queries with explicit per-read decoder choices.
This models composition of decoder results, not C++ choice/census traversal. -/
namespace SeaM.InitialWords

/-- Scalar variables have no memory sort; all reads are explicit constructors. -/
inductive Query (n p : Nat) (Key : Type) : Ty → Type where
  | bool (b : Bool) : Query n p Key .bool
  | bv {bits : Nat} (v : BitVec bits) : Query n p Key (.bv bits)
  | bvar (id : Nat) : Query n p Key .bool
  | vvar (bits id : Nat) : Query n p Key (.bv bits)
  | ite {s : Ty} (c : Query n p Key .bool) (a b : Query n p Key s) : Query n p Key s
  | eq {bits : Nat} (a b : Query n p Key (.bv bits)) : Query n p Key .bool
  | add {bits : Nat} (a b : Query n p Key (.bv bits)) : Query n p Key (.bv bits)
  | raw (key : Key) (j : Query n p Key (.bv n)) (r : Nat) : Query n p Key (.bv (8*r))
  | direct (key : Key) (j : Query n p Key (.bv n)) : Query n p Key (.bv (8*(2^p)))
  | sliced (key : Key) (j : Query n p Key (.bv n)) (o r : Nat) (hr : 0 < r) :
      Query n p Key (.bv (8*r))
  | masked (key : Key) (j S : Query n p Key (.bv n)) (c : Address n)
      (r : Nat) (hr : 0 < r) : Query n p Key (.bv (8*r))

/-- Source query: each read observes its original address and byte memory. -/
def Query.source {n p : Nat} {Key : Type} (ρ : Env n) (m : Key → Memory n) :
    {s : Ty} → Query n p Key s → s.Value n
  | _, .bool b => b
  | _, .bv v => v
  | _, .bvar i => ρ .bool i
  | _, .vvar bits i => ρ (.bv bits) i
  | _, .ite c a b => if c.source ρ m then a.source ρ m else b.source ρ m
  | _, .eq a b => a.source ρ m == b.source ρ m
  | _, .add a b => a.source ρ m + b.source ρ m
  | _, .raw key j r => readWide (m key) (j.source ρ m) r
  | _, .direct key j => readWide (m key) (j.source ρ m) (2^p)
  | _, .sliced key j _ r _ => readWide (m key) (j.source ρ m) r
  | _, .masked key j _ _ r _ => readWide (m key) (j.source ρ m) r

/-- Target query: unchanged arrays and decoded arrays have separate bindings. -/
def Query.target {n p : Nat} {Key : Type} (ρ : Env n) (raw : Key → Memory n)
    (words : Key → Words n (2^p)) : {s : Ty} → Query n p Key s → s.Value n
  | _, .bool b => b
  | _, .bv v => v
  | _, .bvar i => ρ .bool i
  | _, .vvar bits i => ρ (.bv bits) i
  | _, .ite c a b => if c.target ρ raw words then a.target ρ raw words else b.target ρ raw words
  | _, .eq a b => a.target ρ raw words == b.target ρ raw words
  | _, .add a b => a.target ρ raw words + b.target ρ raw words
  | _, .raw key j r => readWide (raw key) (j.target ρ raw words) r
  | _, .direct key j => words key (j.target ρ raw words)
  | _, .sliced key j o r _ => partialDecodeAt (words key) (j.target ρ raw words) o r
  | _, .masked key _ S c r _ => maskedDecode (words key) (S.target ρ raw words) c r

/-- Verdict validity needs canonical-base correctness, not alignment.
Both ITE branches are required. At masked nodes the discarded original index
needs no recursive validity; its source value still occurs in the canonical fact. -/
def Query.VerdictValid {n p : Nat} {Key : Type} (ρ : Env n) (m : Key → Memory n) :
    {s : Ty} → Query n p Key s → Prop
  | _, .ite c a b => c.VerdictValid ρ m ∧ a.VerdictValid ρ m ∧ b.VerdictValid ρ m
  | _, .eq a b | _, .add a b => a.VerdictValid ρ m ∧ b.VerdictValid ρ m
  | _, .raw _ j _ | _, .direct _ j | _, .sliced _ j _ _ _ => j.VerdictValid ρ m
  | _, .masked _ j S c _ _ => S.VerdictValid ρ m ∧
      S.source ρ m + c = j.source ρ m
  | _, _ => True

/-- Replay adds true direct alignment and the partial path's actual remainder.
Raw/word bindings for each source key must also agree with one source memory. -/
def Query.ReplayValid {n p : Nat} {Key : Type} (ρ : Env n) (m : Key → Memory n) :
    {s : Ty} → Query n p Key s → Prop
  | _, .ite c a b => c.ReplayValid ρ m ∧ a.ReplayValid ρ m ∧ b.ReplayValid ρ m
  | _, .eq a b | _, .add a b => a.ReplayValid ρ m ∧ b.ReplayValid ρ m
  | _, .raw _ j _ => j.ReplayValid ρ m
  | _, .direct _ j => j.ReplayValid ρ m ∧ Aligned (j.source ρ m) (2^p)
  | _, .sliced _ j o _ _ => j.ReplayValid ρ m ∧ o = (j.source ρ m).toNat % (2^p)
  | _, .masked _ j S c _ _ => S.ReplayValid ρ m ∧
      S.source ρ m + c = j.source ρ m
  | _, _ => True

theorem Query.encode_correct {n p : Nat} {Key : Type} (hp : p ≤ n)
    {s : Ty} (q : Query n p Key s) (ρ : Env n) (m : Key → Memory n)
    (h : q.VerdictValid ρ m) :
    q.target ρ m (fun k => encode (2^p) (m k)) = q.source ρ m := by
  induction q with
  | bool | bv | bvar | vvar => rfl
  | ite c a b hc ha hb => simp only [VerdictValid] at h; simp [target, source, hc h.1, ha h.2.1, hb h.2.2]
  | eq a b ha hb => simp only [VerdictValid] at h; simp [target, source, ha h.1, hb h.2]
  | add a b ha hb => simp only [VerdictValid] at h; simp [target, source, ha h.1, hb h.2]
  | raw key j r hj => simp only [VerdictValid] at h; simp [target, source, hj h]
  | direct key j hj => simp only [VerdictValid] at h; simp [target, source, hj h, encode_read]
  | sliced key j o r hr hj =>
    simp only [VerdictValid] at h
    simp only [target, source, hj h, partialDecodeAt_encode (Nat.two_pow_pos _) _ _ _ _ hr]
  | masked key j S c r hr hj hS =>
    simp only [VerdictValid] at h
    simp only [target, source, hS h.1, maskedDecode_encode hp _ _ _ _ hr, h.2]

/-- One query-frozen selection map; a key cannot be both raw and word encoded. -/
def Query.Uses {n p : Nat} {Key : Type} (chosen : Key → Bool) :
    {s : Ty} → Query n p Key s → Prop
  | _, .ite c a b => c.Uses chosen ∧ a.Uses chosen ∧ b.Uses chosen
  | _, .eq a b | _, .add a b => a.Uses chosen ∧ b.Uses chosen
  | _, .raw k j _ => chosen k = false ∧ j.Uses chosen
  | _, .direct k j | _, .sliced k j _ _ _ => chosen k = true ∧ j.Uses chosen
  | _, .masked k _ S _ _ _ => chosen k = true ∧ S.Uses chosen
  | _, _ => True

def replayMemory {n p : Nat} {Key : Type} (chosen : Key → Bool)
    (raw : Key → Memory n) (words : Key → Words n (2^p)) : Key → Memory n :=
  fun k => if chosen k then decode (words k) else raw k

theorem Query.replay_correct {n p : Nat} {Key : Type} (hp : p ≤ n)
    {s : Ty} (q : Query n p Key s) (ρ : Env n) (chosen : Key → Bool)
    (raw : Key → Memory n) (words : Key → Words n (2^p))
    (hu : q.Uses chosen) (h : q.ReplayValid ρ (replayMemory chosen raw words)) :
    q.target ρ raw words = q.source ρ (replayMemory chosen raw words) := by
  have hw := Nat.two_pow_pos p
  have hd := Nat.pow_dvd_pow 2 hp
  induction q with
  | bool | bv | bvar | vvar => rfl
  | ite c a b hc ha hb =>
    simp only [Uses] at hu
    simp only [ReplayValid] at h
    simp [target, source, hc hu.1 h.1, ha hu.2.1 h.2.1, hb hu.2.2 h.2.2]
  | eq a b ha hb =>
    simp only [Uses] at hu
    simp only [ReplayValid] at h
    simp [target, source, ha hu.1 h.1, hb hu.2 h.2]
  | add a b ha hb =>
    simp only [Uses] at hu
    simp only [ReplayValid] at h
    simp [target, source, ha hu.1 h.1, hb hu.2 h.2]
  | raw k j r hj =>
    simp only [Uses] at hu
    simp only [ReplayValid] at h
    simp [target, source, hj hu.2 h, replayMemory, hu.1]
  | direct k j hj =>
    simp only [Uses] at hu
    simp only [ReplayValid] at h
    simp only [target, source, hj hu.2 h.1]
    rw [← aligned_read _ hw hd (words k) _ h.2]
    simp [replayMemory, hu.1]
  | sliced k j o r hr hj =>
    simp only [Uses] at hu
    simp only [ReplayValid] at h
    simp only [target, source, hj hu.2 h.1]
    rw [partialDecodeAt_correct _ hw hd (words k) _ o r hr h.2]
    simp [replayMemory, hu.1]
  | masked k j S c r hr hj hS =>
    simp only [Uses] at hu
    simp only [ReplayValid] at h
    simp only [target, source, hS hu.2 h.1]
    rw [maskedDecode_correct hp (words k) _ c r hr, h.2]
    simp [replayMemory, hu.1]

/-- Query-level UNSAT preservation. Canonical-key facts must hold on source
models satisfying the background assumptions; no replay alignment is assumed. -/
theorem Query.unsat_sound {n p : Nat} {Key : Type} (hp : p ≤ n)
    (q : Query n p Key .bool) (B : Env n → (Key → Memory n) → Prop)
    (valid : ∀ ρ m, B ρ m → q.VerdictValid ρ m)
    (unsat : ∀ ρ raw words, B ρ raw → q.target ρ raw words ≠ true) :
    ∀ ρ m, B ρ m → q.source ρ m ≠ true := by
  intro ρ m hb ht
  apply unsat ρ m (fun k => encode (2^p) (m k)) hb
  rw [q.encode_correct hp ρ m (valid ρ m hb)]
  exact ht

/-- SAT query truth transfers when decoding premises hold. Background constraints
require a separate check; sparse solver-model reconstruction is not modeled. -/
theorem Query.sat_replay {n p : Nat} {Key : Type} (hp : p ≤ n)
    (q : Query n p Key .bool) (ρ : Env n) (chosen : Key → Bool)
    (raw : Key → Memory n) (words : Key → Words n (2^p))
    (hu : q.Uses chosen) (hv : q.ReplayValid ρ (replayMemory chosen raw words))
    (ht : q.target ρ raw words = true) :
    q.source ρ (replayMemory chosen raw words) = true := by
  rw [← q.replay_correct hp ρ chosen raw words hu hv]
  exact ht

end SeaM.InitialWords
