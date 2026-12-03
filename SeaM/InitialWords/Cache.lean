-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.Query

/-! Symbolic word-read memoization with per-source-array replay metadata.
This models the pair-key cache contract, not C++ containers or ENode lifetimes. -/
namespace SeaM.InitialWords.Cache

abbrev Key := Nat × Nat -- source array identity, translated index identity

structure WordSelect where
  arrayName : Nat
  indexId : Nat
  deriving DecidableEq, Repr

def expected (chosen : Nat → Nat) (k : Key) : WordSelect := ⟨chosen k.1, k.2⟩

def WordSelect.eval {n w : Nat} (indices : Nat → Address n)
    (arrays : Nat → Words n w) (r : WordSelect) : BitVec (8*w) :=
  arrays r.arrayName (indices r.indexId)

structure State where
  memo : List (Key × WordSelect) := []
  recorded : List Key := []
  deriving Repr

/-- A finite association-list abstraction of the pair-key map. -/
def lookup (k : Key) : List (Key × WordSelect) → Option WordSelect
  | [] => none
  | (key, value)::rest => if k = key then some value else lookup k rest

/-- Each cached select has the right frozen name/index and replay registration. -/
def Valid (chosen : Nat → Nat) (s : State) : Prop :=
  ∀ k v, (k,v) ∈ s.memo → v = expected chosen k ∧ k ∈ s.recorded

structure Result where
  value : WordSelect
  state : State
  fresh : Bool

def access (chosen : Nat → Nat) (s : State) (k : Key) : Result :=
  match lookup k s.memo with
  | some v => ⟨v, s, false⟩
  | none =>
    let v := expected chosen k
    ⟨v, ⟨(k,v)::s.memo, k::s.recorded⟩, true⟩

theorem lookup_mem (k : Key) (entries : List (Key × WordSelect)) (v : WordSelect)
    (h : lookup k entries = some v) : (k,v) ∈ entries := by
  induction entries with
  | nil => simp [lookup] at h
  | cons e rest ih =>
    rcases e with ⟨key,value⟩
    simp only [lookup] at h
    split at h
    · rename_i he
      subst key
      cases h
      simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem empty_valid (chosen : Nat → Nat) : Valid chosen {} := by
  intro k v h
  simp at h

/-- One operation preserves symbolic identity and retains registration for reused reads. -/
theorem access_correct (chosen : Nat → Nat) (s : State) (k : Key)
    (hs : Valid chosen s) :
    (access chosen s k).value = expected chosen k ∧
    Valid chosen (access chosen s k).state ∧
    k ∈ (access chosen s k).state.recorded := by
  cases h : lookup k s.memo with
  | some v =>
    have hv := hs k v (lookup_mem k s.memo v h)
    simp only [access, h]
    exact ⟨hv.1, hs, hv.2⟩
  | none =>
    simp only [access, h]
    refine ⟨trivial, ?_, by simp⟩
    intro key v hv
    simp only [List.mem_cons] at hv
    rcases hv with he | hm
    · cases he
      exact ⟨rfl, by simp⟩
    · have hh := hs key v hm
      exact ⟨hh.1, List.mem_cons_of_mem _ hh.2⟩

theorem access_records_mono (chosen : Nat → Nat) (s : State) (k old : Key)
    (h : old ∈ s.recorded) : old ∈ (access chosen s k).state.recorded := by
  unfold access
  split <;> simp_all

/-- Hits reuse the select and do not add another metadata entry. -/
theorem access_hit (chosen : Nat → Nat) (s : State) (k : Key) (v : WordSelect)
    (h : lookup k s.memo = some v) :
    (access chosen s k).value = v ∧ (access chosen s k).state = s ∧
    (access chosen s k).fresh = false := by simp [access, h]

/-- No cache request can change the index token or the chosen word-array name. -/
theorem access_eval {n w : Nat} (chosen : Nat → Nat) (s : State) (k : Key)
    (hs : Valid chosen s) (indices : Nat → Address n) (arrays : Nat → Words n w) :
    (access chosen s k).value.eval indices arrays = arrays (chosen k.1) (indices k.2) := by
  rw [(access_correct chosen s k hs).1]
  rfl

/-- Process requests in order, preserving the same frozen naming map. -/
def run (chosen : Nat → Nat) (s : State) : List Key → List WordSelect × State
  | [] => ([],s)
  | k::rest =>
    let r := access chosen s k
    let tail := run chosen r.state rest
    (r.value::tail.1, tail.2)

theorem run_correct (chosen : Nat → Nat) (s : State) (requests : List Key)
    (hs : Valid chosen s) :
    (run chosen s requests).1 = requests.map (expected chosen) ∧
    Valid chosen (run chosen s requests).2 := by
  induction requests generalizing s with
  | nil => exact ⟨rfl,hs⟩
  | cons k rest ih =>
    have ha := access_correct chosen s k hs
    have ht := ih (access chosen s k).state ha.2.1
    exact ⟨by simpa only [run, List.map_cons, ha.1] using congrArg (List.cons (expected chosen k)) ht.1,
      ht.2⟩

theorem run_records_mono (chosen : Nat → Nat) (s : State) (requests : List Key)
    (k : Key) (h : k ∈ s.recorded) : k ∈ (run chosen s requests).2.recorded := by
  induction requests generalizing s with
  | nil => exact h
  | cons head rest ih => exact ih _ (access_records_mono chosen s head k h)

/-- Replay metadata covers requests on all arrays, including cache hits. -/
theorem run_records (chosen : Nat → Nat) (s : State) (requests : List Key)
    (hs : Valid chosen s) (k : Key) (h : k ∈ requests) :
    k ∈ (run chosen s requests).2.recorded := by
  induction requests generalizing s with
  | nil => simp at h
  | cons head rest ih =>
    have ha := access_correct chosen s head hs
    simp only [List.mem_cons] at h
    rcases h with he | ht
    · subst k
      exact run_records_mono chosen (access chosen s head).state rest head ha.2.2
    · exact ih _ ha.2.1 ht

/-- Starting empty establishes the invariant and coverage without assuming a
correct prepopulated cache. Repeated requests still produce the same selects. -/
theorem run_empty_contract (chosen : Nat → Nat) (requests : List Key) :
    (run chosen {} requests).1 = requests.map (expected chosen) ∧
    Valid chosen (run chosen {} requests).2 ∧
    ∀ k, k ∈ requests → k ∈ (run chosen {} requests).2.recorded := by
  have h := run_correct chosen {} requests (empty_valid chosen)
  exact ⟨h.1, h.2, fun k hk => run_records chosen {} requests (empty_valid chosen) k hk⟩

/-- A frozen injective naming map can represent any family of independent
source arrays. Unused target names get an arbitrary zero memory. -/
noncomputable def install {n w : Nat} (chosen : Nat → Nat)
    (words : Nat → Words n w) (name : Nat) : Words n w := by
  classical
  exact if h : ∃ a, chosen a = name then words (Classical.choose h) else fun _ => 0

theorem install_chosen {n w : Nat} (chosen : Nat → Nat)
    (hinj : Function.Injective chosen) (words : Nat → Words n w) (a : Nat) :
    install chosen words (chosen a) = words a := by
  classical
  have h : ∃ b, chosen b = chosen a := ⟨a,rfl⟩
  simp only [install, dite_eq_left h]
  rw [hinj (Classical.choose_spec h)]

/-- Per-read semantic bridge, with the source array identity explicit. -/
theorem access_per_array {n w : Nat} (chosen : Nat → Nat)
    (hinj : Function.Injective chosen) (s : State) (k : Key) (hs : Valid chosen s)
    (indices : Nat → Address n) (words : Nat → Words n w) :
    (access chosen s k).value.eval indices (install chosen words) = words k.1 (indices k.2) := by
  rw [access_eval chosen s k hs, install_chosen chosen hinj words]

/-- Direct-query connection: the index token denotes the translated operand.
Establishing that token correspondence from a C++ Expr is still external. -/
theorem access_query_direct {n p : Nat} (chosen : Nat → Nat)
    (hinj : Function.Injective chosen) (s : State) (a idx : Nat) (hs : Valid chosen s)
    (indices : Nat → Address n) (ρ : Env n) (raw : Nat → Memory n)
    (words : Nat → Words n (2^p)) (j : Query n p Nat (.bv n))
    (hi : indices idx = j.target ρ raw words) :
    (access chosen s (a,idx)).value.eval indices (install chosen words) =
      (Query.direct a j).target ρ raw words := by
  rw [access_per_array chosen hinj s (a,idx) hs, hi]
  rfl

/-- Replay pulls back any target model along chosen; injectivity is unnecessary.
Fresh independent-name extension is needed only in the encode/UNSAT direction. -/
theorem access_replay {n w : Nat} (chosen : Nat → Nat) (s : State) (k : Key)
    (hs : Valid chosen s) (indices : Nat → Address n) (arrays : Nat → Words n w) :
    (access chosen s k).value.eval indices arrays =
      (fun a => arrays (chosen a)) k.1 (indices k.2) :=
  access_eval chosen s k hs indices arrays

end SeaM.InitialWords.Cache
