-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Boundary.LinearForms

/-! # Ackermann lowering of read-only arrays

sea-mlir cfe9cc3, `include/sea/Expr/Ackermann.hh`: `AckermannModel`
(`:1260-1507` at sea-mlir 56a6d75; its probe changed at 19a433a, see 3 and 4), and `Ackermannizer` (`:470-941` at sea-mlir 0997b89); the driver is sea-vc
(`tools/sea-vc/sea-vc.cpp:5457-5476` at sea-mlir 0997b89, model checks `:7529-7568` at sea-mlir 56a6d75).

An array constant `A` used only as the array of a `select` is an
uninterpreted function: each distinct read `select(A, i_k)` becomes a fresh
constant `r_k`, and the functional-consistency constraints
`i_k = i_l → r_k = r_l` are conjoined for the pairs no test drops. Reads
are made bottom-up (an index may contain earlier reads, `rewriteDag`), so
the index of read `k` depends only on the constants of reads `j < k`
(`Bottom`).

The model is semantic: `R k` is read `k` (its array and its index as a
function of the scalar model `σ` and the read constants `ν`), `φ σ ν` is the
lowered body. The original query holds at `(σ, α)` iff `φ σ ν` for the read
values `ν` of `α` (`Solution`, unique below `N` and constructible:
`solution_unique`, `exists_solution`). The C++ gives two selects one read
constant when their indices have equal linear forms (`:716-728`); that is
exact: equal linear forms give equal indices
(`SeaM.Boundary.Linear.shared_eq`), and identifying the constants of two
reads whose indices are equal in every model preserves satisfiability
(`merge_lowSat_iff`, `merge_unsat_sound`, `merge_equisat`; without equal
indices it does not: `SeaMTest.Boundary.merge_wrong_unsat`).

Results:
1. `lowered_of_solution` / `unsat_sound`: any set of constraints, the
   lowered query is weaker: **unsat is sound with no premise**, whatever pairs
   the tests dropped (the header's claim, `Ackermann.hh:37-39`).
2. `model_solution`: `AckermannModel` (`build`/`cell`, `:1368-1399`,
   `:1473-1480` at sea-mlir 56a6d75): from a lowered model that is a function on each array
   (`Consistent`), the table `value(i_k) ↦ value(r_k)` with default `d` is an
   array assignment whose read values are `ν`: **sat is sound** when the
   model is consistent.
3. `consistent_of_cover`: a lowered model is consistent if every pair of reads
   of one array is constrained, or never equal in every model of the query
   (`offset/numeral/residue/leaf` pairs: `SeaM.Boundary.Linear` proves those
   tests; the layout values are side conditions of the query), or checked on
   the model (the stride pairs: sea-vc's `strideBroken` probe,
   `tools/sea-vc/sea-vc.cpp:7957-7975` at sea-mlir 56a6d75, reruns without the
   rule when it fails). `equisat` is the case without stride pairs. At
   19a433a sea-vc no longer reruns: it answers sat with a model that breaks a
   promise and leaves the verdict to the replay; only `--reach` reruns. That
   path is not modelled.
4. `consistent_of_firstChecked` / `sat_of_firstChecked`: the probe compares
   each read only with the first read at its index value (`FirstChecked`,
   weaker than `Checked`); with `strideBroken() = 0` that is enough. That is
   the probe at 56a6d75. At 19a433a `strideBroken` counts only pairs whose
   two reads execute in the model; a pair with a read that does not execute
   is counted as `strideIdle` and not checked, so a model with
   `strideIdle() > 0` need not be `FirstChecked`. Not modelled: the execution
   conditions of the reads.

The analysis that keeps an array used other than as a select array
(`analyze`, `:608-654`) is `SeaM.Boundary.AckermannAnalyze`: it shows that a
`Target` query passing it has the shape assumed here (`orig_iff_origSat`).
Not modelled: binders
(nothing is lowered under one), and `AckermannModel`'s evaluation of
memory terms over a lowered array (`readMem`, `asArray`). -/
namespace SeaM.Boundary.Ackermann

/-- A distinct read: its array and its index (as lowered: over earlier reads). -/
structure Read (n : Nat) (S V : Type) where
  arr : Nat
  idx : S → (Nat → V) → BitVec n

variable {n : Nat} {S V : Type}

/-- Reads are made bottom-up: read `k`'s index depends only on reads `j < k`. -/
def Bottom (N : Nat) (R : Nat → Read n S V) : Prop :=
  ∀ k < N, ∀ σ (ν ν' : Nat → V), (∀ j < k, ν j = ν' j) → (R k).idx σ ν = (R k).idx σ ν'

/-- `ν` are the values the reads have under the arrays `α`. -/
def Solution (N : Nat) (R : Nat → Read n S V) (α : Nat → BitVec n → V) (σ : S)
    (ν : Nat → V) : Prop :=
  ∀ k < N, ν k = α (R k).arr ((R k).idx σ ν)

/-- The read values, computed read by read (`rewriteDag`'s order). -/
def solve (R : Nat → Read n S V) (α : Nat → BitVec n → V) (σ : S) (d : V) :
    Nat → (Nat → V)
  | 0 => fun _ => d
  | k + 1 => fun j => if j = k then α (R k).arr ((R k).idx σ (solve R α σ d k)) else
      solve R α σ d k j

theorem solve_stable (R : Nat → Read n S V) (α : Nat → BitVec n → V) (σ : S) (d : V) :
    ∀ m k j, j < k → k ≤ m → solve R α σ d m j = solve R α σ d k j := by
  intro m
  induction m with
  | zero => intro k j hj hk; omega
  | succ m ih =>
      intro k j hj hk
      by_cases hkm : k = m + 1
      · subst hkm; rfl
      · have hne : j ≠ m := by omega
        simp only [solve, hne, ite_false]
        exact ih k j hj (by omega)

/-- The read values of any arrays exist. -/
theorem exists_solution (N : Nat) (R : Nat → Read n S V) (hb : Bottom N R)
    (α : Nat → BitVec n → V) (σ : S) (d : V) : Solution N R α σ (solve R α σ d N) := by
  intro k hk
  rw [solve_stable R α σ d N (k + 1) k (by omega) (by omega)]
  simp only [solve, ite_true]
  rw [hb k hk σ (solve R α σ d k) (solve R α σ d N)
    (fun j hj => (solve_stable R α σ d N k j hj (by omega)).symm)]

/-- ... and they are unique below `N`. -/
theorem solution_unique (N : Nat) (R : Nat → Read n S V) (hb : Bottom N R)
    (α : Nat → BitVec n → V) (σ : S) (ν ν' : Nat → V)
    (h : Solution N R α σ ν) (h' : Solution N R α σ ν') : ∀ k < N, ν k = ν' k := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
      intro hk
      rw [h k hk, h' k hk, hb k hk σ ν ν' (fun j hj => ih j hj (by omega))]

/-- The original query is satisfiable. -/
def OrigSat (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop) : Prop :=
  ∃ σ α ν, Solution N R α σ ν ∧ φ σ ν

/-- The lowered query with the constraints of the pairs in `C`. -/
def Lowered (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C : Nat → Nat → Prop) (σ : S) (ν : Nat → V) : Prop :=
  φ σ ν ∧ ∀ k < N, ∀ l < N, C k l → (R k).arr = (R l).arr →
    (R k).idx σ ν = (R l).idx σ ν → ν k = ν l

def LowSat (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C : Nat → Nat → Prop) : Prop :=
  ∃ σ ν, Lowered N R φ C σ ν

/-- **Every model of the original query is a model of the lowered one**, for
any set of constraints. -/
theorem lowered_of_solution (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C : Nat → Nat → Prop) (α : Nat → BitVec n → V) (σ : S) (ν : Nat → V)
    (hs : Solution N R α σ ν) (hφ : φ σ ν) : Lowered N R φ C σ ν := by
  refine ⟨hφ, fun k hk l hl _ ha hi => ?_⟩
  rw [hs k hk, hs l hl, ha, hi]

/-- **Unsat of the lowered query is sound, whatever pairs were dropped.** -/
theorem unsat_sound (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C : Nat → Nat → Prop) (h : ¬ LowSat N R φ C) : ¬ OrigSat N R φ := by
  rintro ⟨σ, α, ν, hs, hφ⟩
  exact h ⟨σ, ν, lowered_of_solution N R φ C α σ ν hs hφ⟩

/-- The lowered model is a function on every array. -/
def Consistent (N : Nat) (R : Nat → Read n S V) (σ : S) (ν : Nat → V) : Prop :=
  ∀ k < N, ∀ l < N, (R k).arr = (R l).arr → (R k).idx σ ν = (R l).idx σ ν → ν k = ν l

/-- `AckermannModel::build` / `cell`: array `A` at `j` is the value of the first
read of `A` whose index has the value `j`, else the default (`0` in C++). -/
def tableArray (N : Nat) (R : Nat → Read n S V) (σ : S) (ν : Nat → V) (d : V) :
    Nat → BitVec n → V :=
  fun A j => match (List.range N).find? (fun k => (R k).arr == A && (R k).idx σ ν == j) with
    | some k => ν k
    | none => d

/-- **The reconstructed arrays reproduce the read values** of a consistent model. -/
theorem model_solution (N : Nat) (R : Nat → Read n S V) (σ : S) (ν : Nat → V) (d : V)
    (hc : Consistent N R σ ν) : Solution N R (tableArray N R σ ν d) σ ν := by
  intro k hk
  unfold tableArray
  split
  · rename_i k' hf
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [List.mem_range] at hmem
    exact hc k hk k' hmem hp.1.symm hp.2.symm
  · rename_i hf
    have := List.find?_eq_none.mp hf k (List.mem_range.mpr hk)
    simp at this

/-- **A consistent lowered model gives a model of the original query.** -/
theorem sat_of_consistent (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C : Nat → Nat → Prop) (σ : S) (ν : Nat → V) (d : V) (hl : Lowered N R φ C σ ν)
    (hc : Consistent N R σ ν) : OrigSat N R φ :=
  ⟨σ, tableArray N R σ ν d, ν, model_solution N R σ ν d hc, hl.1⟩

/-- Why a pair of reads of one array has no constraint. -/
def Covered (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C D : Nat → Nat → Prop) : Prop :=
  ∀ k < N, ∀ l < N, k ≠ l → (R k).arr = (R l).arr →
    C k l ∨ C l k ∨ (∀ σ ν, φ σ ν → (R k).idx σ ν ≠ (R l).idx σ ν) ∨ D k l ∨ D l k

/-- The model check of the pairs in `D` (`strideBroken() = 0` at sea-mlir 56a6d75). -/
def Checked (N : Nat) (R : Nat → Read n S V) (D : Nat → Nat → Prop) (σ : S)
    (ν : Nat → V) : Prop :=
  ∀ k < N, ∀ l < N, D k l → (R k).idx σ ν = (R l).idx σ ν → ν k = ν l

/-- **Constrained, never-equal or checked pairs make the model consistent.** -/
theorem consistent_of_cover (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C D : Nat → Nat → Prop) (hcov : Covered N R φ C D) (σ : S) (ν : Nat → V)
    (hl : Lowered N R φ C σ ν) (hk : Checked N R D σ ν) : Consistent N R σ ν := by
  intro k hk' l hl' ha hi
  by_cases hkl : k = l
  · subst hkl; rfl
  rcases hcov k hk' l hl' hkl ha with h | h | h | h | h
  · exact hl.2 k hk' l hl' h ha hi
  · exact (hl.2 l hl' k hk' h ha.symm hi.symm).symm
  · exact absurd hi (h σ ν hl.1)
  · exact hk k hk' l hl' h hi
  · exact (hk l hl' k hk' h hi.symm).symm

/-- **sea-vc's sat answer with the stride rule**: a lowered model whose dropped
stride pairs pass the probe is a model of the original query. -/
theorem sat_of_checked (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C D : Nat → Nat → Prop) (hcov : Covered N R φ C D) (σ : S) (ν : Nat → V) (d : V)
    (hl : Lowered N R φ C σ ν) (hk : Checked N R D σ ν) : OrigSat N R φ :=
  sat_of_consistent N R φ C σ ν d hl (consistent_of_cover N R φ C D hcov σ ν hl hk)

/-- **Equisatisfiability** when only exact tests dropped pairs (no stride rule). -/
theorem equisat (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C : Nat → Nat → Prop) (hcov : Covered N R φ C (fun _ _ => False)) (d : V) :
    OrigSat N R φ ↔ LowSat N R φ C := by
  constructor
  · rintro ⟨σ, α, ν, hs, hφ⟩
    exact ⟨σ, ν, lowered_of_solution N R φ C α σ ν hs hφ⟩
  · rintro ⟨σ, ν, hl⟩
    exact sat_of_checked N R φ C _ hcov σ ν d hl (fun _ _ _ _ h _ => h.elim)

/-! ## The C++ probe: each read against the first read at its index

`AckermannModel::build` (`Ackermann.hh:1368-1399` at sea-mlir 56a6d75) walks the reads of one
array in order and compares each read only with the *first* read whose index
has the same value: a mismatch is `strideBroken` if the stride rule dropped
that pair, else `inconsistent` (sea-vc reruns without the rule, resp. exits 2,
`sea-vc.cpp:7536-7546`, `:7558-7566` at sea-mlir 56a6d75). This is weaker
than `Checked` (every dropped pair), and it suffices:
`consistent_of_firstChecked`. At 19a433a the probe compares each read with
the first read at its index value until a read that executes in the model
comes, then with that read; it counts a stride mismatch only when both reads
execute, and sea-vc answers sat instead of rerunning (header, items 3 and 4).
With no mismatch of any kind all reads at an index still agree. -/

/-- Read `j` is the first read of `k`'s array at `k`'s index value, `j < k`. -/
def FirstAt (R : Nat → Read n S V) (σ : S) (ν : Nat → V) (j k : Nat) : Prop :=
  j < k ∧ (R j).arr = (R k).arr ∧ (R j).idx σ ν = (R k).idx σ ν ∧
    ∀ i < j, ¬ ((R i).arr = (R k).arr ∧ (R i).idx σ ν = (R k).idx σ ν)

/-- `strideBroken() = 0` at sea-mlir 56a6d75 (`strideBroken() = strideIdle() = 0` at 19a433a): no read differs from the first read at its index
on a pair in `D`. -/
def FirstChecked (N : Nat) (R : Nat → Read n S V) (D : Nat → Nat → Prop) (σ : S)
    (ν : Nat → V) : Prop :=
  ∀ k < N, ∀ j, FirstAt R σ ν j k → D j k ∨ D k j → ν j = ν k

theorem firstChecked_of_checked (N : Nat) (R : Nat → Read n S V) (D : Nat → Nat → Prop)
    (σ : S) (ν : Nat → V) (h : Checked N R D σ ν) : FirstChecked N R D σ ν := by
  intro k hk j ⟨hjk, _, hi, _⟩ hd
  rcases hd with hd | hd
  · exact h j (by omega) k hk hd hi
  · exact (h k hk j (by omega) hd hi.symm).symm

private theorem exists_least {P : Nat → Prop} :
    ∀ k, P k → ∃ f, f ≤ k ∧ P f ∧ ∀ i < f, ¬ P i := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
      intro hk
      by_cases h : ∃ i < k, P i
      · obtain ⟨i, hi, hp⟩ := h
        obtain ⟨f, hf, hpf, hmin⟩ := ih i hi hp
        exact ⟨f, by omega, hpf, hmin⟩
      · exact ⟨k, Nat.le_refl k, hk, fun i hi hp => h ⟨i, hi, hp⟩⟩

/-- **The first-read probe makes a covered lowered model consistent.** With
both C++ counters zero, every read equals the first read at its index value
(a pair that is constrained or never equal cannot differ there; a dropped
pair is checked), so any two reads at one index value are equal. -/
theorem consistent_of_firstChecked (N : Nat) (R : Nat → Read n S V)
    (φ : S → (Nat → V) → Prop) (C D : Nat → Nat → Prop) (hcov : Covered N R φ C D)
    (σ : S) (ν : Nat → V) (hl : Lowered N R φ C σ ν) (hf : FirstChecked N R D σ ν) :
    Consistent N R σ ν := by
  have first : ∀ k < N, ∀ j, FirstAt R σ ν j k → ν j = ν k := by
    intro k hk j hj
    obtain ⟨hjk, ha, hi, hmin⟩ := hj
    rcases hcov j (by omega) k hk (by omega) ha with h | h | h | h | h
    · exact hl.2 j (by omega) k hk h ha hi
    · exact (hl.2 k hk j (by omega) h ha.symm hi.symm).symm
    · exact absurd hi (h σ ν hl.1)
    · exact hf k hk j ⟨hjk, ha, hi, hmin⟩ (Or.inl h)
    · exact hf k hk j ⟨hjk, ha, hi, hmin⟩ (Or.inr h)
  -- every read equals the least read at its array and index value
  have least : ∀ k < N, ∃ f, f ≤ k ∧ (R f).arr = (R k).arr ∧
      (R f).idx σ ν = (R k).idx σ ν ∧ ν f = ν k ∧
      ∀ i < f, ¬ ((R i).arr = (R k).arr ∧ (R i).idx σ ν = (R k).idx σ ν) := by
    intro k hk
    obtain ⟨f, hfk, ⟨ha, hi⟩, hmin⟩ :=
      exists_least (P := fun i => (R i).arr = (R k).arr ∧ (R i).idx σ ν = (R k).idx σ ν)
        k ⟨rfl, rfl⟩
    refine ⟨f, hfk, ha, hi, ?_, hmin⟩
    by_cases hfe : f = k
    · rw [hfe]
    · exact first k hk f ⟨by omega, ha, hi, hmin⟩
  intro k hk l hl' ha hi
  obtain ⟨f, hfk, hfa, hfi, hfv, hfmin⟩ := least k hk
  obtain ⟨g, hgl, hga, hgi, hgv, hgmin⟩ := least l hl'
  have hfg : f = g := by
    rcases Nat.lt_trichotomy f g with h | h | h
    · exact absurd ⟨hfa.trans ha, hfi.trans hi⟩ (hgmin f h)
    · exact h
    · exact absurd ⟨hga.trans ha.symm, hgi.trans hi.symm⟩ (hfmin g h)
  rw [← hfv, ← hgv, hfg]

/-- **sea-vc's sat answer with the stride rule, as the C++ checks it.** -/
theorem sat_of_firstChecked (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C D : Nat → Nat → Prop) (hcov : Covered N R φ C D) (σ : S) (ν : Nat → V) (d : V)
    (hl : Lowered N R φ C σ ν) (hf : FirstChecked N R D σ ν) : OrigSat N R φ :=
  sat_of_consistent N R φ C σ ν d hl (consistent_of_firstChecked N R φ C D hcov σ ν hl hf)

/-! ## Merging reads (`Ackermann.hh:716-728`)

The C++ gives two selects one read constant when their indices have the same
linear form. In the model the two reads stay distinct and the merged query is
the lowered one with their constants identified (`MergedSat`): a model of
either form is a model of the other with `ν l := ν k`. -/

/-- The lowered query with reads `k` and `l` sharing one constant. -/
def MergedSat (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C : Nat → Nat → Prop) (k l : Nat) : Prop :=
  ∃ σ ν, Lowered N R φ C σ ν ∧ ν k = ν l

/-- **Merging two reads whose indices are equal in every model preserves
`LowSat`** (with the pair constrained, as the unmerged lowering would have
it, or covered by `Covered`). With `SeaM.Boundary.Linear.shared_eq` (equal
linear forms give equal indices) this covers the C++ read sharing. -/
theorem merge_lowSat_iff (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C : Nat → Nat → Prop) (k l : Nat) (hk : k < N) (hl : l < N)
    (ha : (R k).arr = (R l).arr) (hi : ∀ σ ν, (R k).idx σ ν = (R l).idx σ ν) (hC : C k l) :
    MergedSat N R φ C k l ↔ LowSat N R φ C := by
  constructor
  · rintro ⟨σ, ν, h, -⟩; exact ⟨σ, ν, h⟩
  · rintro ⟨σ, ν, h⟩; exact ⟨σ, ν, h, h.2 k hk l hl hC ha (hi σ ν)⟩

/-- **Unsat of the merged query is sound** when the merged indices are equal
in every model; no other premise. -/
theorem merge_unsat_sound (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C : Nat → Nat → Prop) (k l : Nat) (hk : k < N) (hl : l < N)
    (ha : (R k).arr = (R l).arr) (hi : ∀ σ ν, (R k).idx σ ν = (R l).idx σ ν)
    (h : ¬ MergedSat N R φ C k l) : ¬ OrigSat N R φ := by
  rintro ⟨σ, α, ν, hs, hφ⟩
  exact h ⟨σ, ν, lowered_of_solution N R φ C α σ ν hs hφ,
    by rw [hs k hk, hs l hl, ha, hi σ ν]⟩

/-- **Equisatisfiability with merged reads** (no stride drops). -/
theorem merge_equisat (N : Nat) (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (C : Nat → Nat → Prop) (hcov : Covered N R φ C (fun _ _ => False)) (d : V)
    (k l : Nat) (hk : k < N) (hl : l < N)
    (ha : (R k).arr = (R l).arr) (hi : ∀ σ ν, (R k).idx σ ν = (R l).idx σ ν) :
    OrigSat N R φ ↔ MergedSat N R φ C k l := by
  constructor
  · intro ho
    exact Classical.byContradiction fun h => merge_unsat_sound N R φ C k l hk hl ha hi h ho
  · rintro ⟨σ, ν, h, -⟩
    exact (equisat N R φ C hcov d).mpr ⟨σ, ν, h⟩

/-! ## The exact tests discharge `Covered`

An index given by an `Idx` term over the scalar model (`flat`: no read inside;
the nested case is the same with the earlier read constants as atoms). -/

open SeaM.Boundary.Linear in
/-- A pair whose leaf test answers "never equal" under layout values that hold
in every model of the query is never equal in every model of the query. -/
theorem never_of_leaf (R : Nat → Read n S V) (φ : S → (Nat → V) → Prop)
    (env : S → (Nat → V) → IEnv n) (vals : Values n)
    (hvals : ∀ σ ν, φ σ ν → ValuesHold vals (env σ ν)) (cap : Nat) (k l : Nat)
    (ik il : Idx n) (hk : ∀ σ ν, (R k).idx σ ν = ik.eval (env σ ν))
    (hl : ∀ σ ν, (R l).idx σ ν = il.eval (env σ ν))
    (h : neverEqual cap vals ik il = true) :
    ∀ σ ν, φ σ ν → (R k).idx σ ν ≠ (R l).idx σ ν := by
  intro σ ν hφ
  rw [hk, hl]
  exact neverEqual_sound cap vals ik il h _ (hvals σ ν hφ)

end SeaM.Boundary.Ackermann
