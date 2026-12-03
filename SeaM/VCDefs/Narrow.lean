-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.VCDefs.LowBits
import SeaM.Boundary.Ackermann
import SeaM.Boundary.DiffInterval
import SeaM.Boundary.BvRange

/-! # Narrowed read offsets (`--narrow-offsets`)

sea-mlir `docs/design/Ackermann.md`, "Narrowed offsets";
`include/sea/Expr/Ackermann.hh`: `NarrowTable`, `Ackermannizer::lower` (the
narrowed index `i' = base + zext(low_k(o))` and the pair loop),
`narrowIndex`, `splitBase` and `narrowPair`.

A narrowed read has index `i = base + S` at the index width `w` (`S` is the
rest of the flat sum after `splitBase` removes the object constant `base`;
for a 64-bit address space `w = 64`). Its index becomes
`i' = base + zext_w(low_k(S))`, where `2^k ≥ N` for the object size `N` and
`k < w`. `low_k(S)` is `LowBits::of(S, k)`, whose value is `S.setWidth k`
(`BE.lowBits_eval`, B1).

* B2 `index_preserved`: `S.toNat < N ≤ 2^k → i' = i`. `k < w` is not needed
  for the value; the C++ needs it for `zext` to be well formed.
* B3 `narrow_eq_iff`: two narrowed indices of one base compare as their
  `k`-bit offsets, for `k ≤ w`.
* B4 `drop_offset`, `drop_residue`, `drop_leaf`: the three exact drops of
  `narrowPair`, applied to the `k`-bit offsets, show that the two narrowed
  indices differ in every model. The tests are the width-generic ones of
  `SeaM.Boundary.Linear`, instantiated at `k` bits. `drop_interval` and
  `drop_leafDiff` do the same for the difference decider (unsplit and
  leaf-wise), with a certificate and ranges found at `k` bits;
  `drop_leafDiffFeasible` for its leaf split with conditions;
  `drop_leafDiffRepr` for the same with the structural ranges of
  `SeaM.Boundary.Linear.BvRange`, with no range hypothesis. The C++ runs
  the decider on the `k`-bit offsets with no layout values (sea-mlir
  cfe9cc3, `include/sea/Expr/Ackermann.hh:1309-1311`).
* B5 `use_lemma` (the skeleton of the use lemma, over the read model of
  `SeaM.Boundary.Ackermann`), with `use_lemma_lowBits` for the narrowed
  index shape and `use_lemma_sat` for satisfiability. What the VC must supply as hypotheses is listed there.
* B6 `narrow_constraint_iff`: the `k`-bit constraint `t_a = t_b → r_a = r_b`
  is the functional-consistency constraint over `i'`. With it, the
  Ackermann results (`Boundary.Ackermann.equisat`, `model_solution`) apply
  to the reads with indices `i'`.
* B7 `narrow_check_adequate`: `--narrow-check`'s per-run bound `S <u 2^k`
  gives `i' = i` (B1 + B2). -/
namespace SeaM.VCDefs

section Index
variable {w k : Nat}

/-- `zext_w` of a `k`-bit value below `2^k` that came from `S` is `S`. -/
theorem setWidth_setWidth_of_lt (S : BitVec w) (h : S.toNat < 2 ^ k) :
    (S.setWidth k).setWidth w = S := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt S.isLt]

/-- **B2: an in-range offset is preserved.** For `N ≤ 2^k` and an offset
below `N`, `base + zext_w(low_k(S)) = base + S`. -/
theorem index_preserved {N : Nat} (base S : BitVec w) (hN : N ≤ 2 ^ k) (hS : S.toNat < N) :
    base + (S.setWidth k).setWidth w = base + S := by
  rw [setWidth_setWidth_of_lt S (Nat.lt_of_lt_of_le hS hN)]

/-- `zext` from `k ≤ w` bits is injective. -/
theorem setWidth_inj (hk : k ≤ w) {a b : BitVec k} (h : a.setWidth w = b.setWidth w) :
    a = b := by
  have ha : a.toNat < 2 ^ w := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hk)
  have hb : b.toNat < 2 ^ w := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) hk)
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

/-- **B3: exact `k`-bit comparison.** `base + zext a = base + zext b ↔ a = b`
for `k`-bit `a` and `b`, `k ≤ w`. -/
theorem narrow_eq_iff (hk : k ≤ w) (base : BitVec w) (a b : BitVec k) :
    base + a.setWidth w = base + b.setWidth w ↔ a = b := by
  constructor
  · intro h
    exact setWidth_inj hk ((BitVec.add_right_inj base).mp h)
  · intro h; rw [h]

/-- `narrowIndex` for a numeral offset (`Ackermann.hh`, `narrowIndex`):
`base + v` with `v` the numeral's value reduced modulo `2^k`, and `base`
itself for `v = 0`. Both are `base + zext_w(low)`. -/
theorem narrowIndex_num (base : BitVec w) (low : BitVec k) :
    base + BitVec.ofNat w low.toNat = base + low.setWidth w := by
  rw [BitVec.ofNat_toNat]

theorem narrowIndex_zero (base : BitVec w) (low : BitVec k) (h : low.toNat = 0) :
    base = base + low.setWidth w := by
  have : low = 0#k := BitVec.eq_of_toNat_eq (by simp [h])
  subst this; simp

/-- `splitBase` through an ite: `ite(c, base + r₁, base + r₂) = base + ite(c, r₁, r₂)`. -/
theorem splitBase_ite (c : Bool) (base r₁ r₂ : BitVec w) :
    (if c then base + r₁ else base + r₂) = base + (if c then r₁ else r₂) := by
  cases c <;> rfl

/-- **B7: the per-run check is adequate.** `--narrow-check` proves
`S <u 2^k`; with B1 the narrowed index built by `LowBits` is the original
one. -/
theorem narrow_check_adequate (ρ : BEnv) (base : BitVec w) (S : BE w)
    (h : (S.eval ρ).toNat < 2 ^ k) :
    base + ((S.lowBits k).eval ρ).setWidth w = base + S.eval ρ := by
  rw [BE.lowBits_eval]; exact index_preserved base _ (Nat.le_refl _) h

/-- B1 + B2: under the A-INB bound `S < N ≤ 2^k` the narrowed index built by
`LowBits` is the original one. -/
theorem lowBits_index_preserved {N : Nat} (ρ : BEnv) (base : BitVec w) (S : BE w)
    (hN : N ≤ 2 ^ k) (hS : (S.eval ρ).toNat < N) :
    base + ((S.lowBits k).eval ρ).setWidth w = base + S.eval ρ := by
  rw [BE.lowBits_eval]; exact index_preserved base _ hN hS

end Index

/-! ## B4: the exact drops at `k` bits

`narrowPair` reads the two `k`-bit offsets `t_a`, `t_b` as linear forms at
width `k` (`LinearForms` at `k`, `LeafDecider` at `k` without layout
values). Each test shows `t_a ≠ t_b` in every model, so by B3 the narrowed
indices `base + zext t_a` and `base + zext t_b` differ: the pair needs no
constraint. -/

section Drops
open SeaM.Boundary.Linear
variable {w k : Nat}

/-- Two offsets that differ give two narrowed indices that differ. -/
theorem narrow_ne (hk : k ≤ w) (base : BitVec w) {a b : BitVec k} (h : a ≠ b) :
    base + a.setWidth w ≠ base + b.setWidth w :=
  fun e => h ((narrow_eq_iff hk base a b).mp e)

/-- **B4, same linear key with different numerals mod `2^k`**
(`offset-pairs`, `numeral-pairs`). -/
theorem drop_offset (hk : k ≤ w) (base : BitVec w) (ta tb : Idx k) (ρ : IEnv k)
    (hs : (lin (fun _ => none) ta).coef = (lin (fun _ => none) tb).coef)
    (hc : (lin (fun _ => none) ta).c ≠ (lin (fun _ => none) tb).c) :
    base + (ta.eval ρ).setWidth w ≠ base + (tb.eval ρ).setWidth w := by
  have hv : ValuesHold (fun _ => none) ρ := by intro a v h; cases h
  apply narrow_ne hk
  rw [← eval_lin _ ρ hv ta, ← eval_lin _ ρ hv tb]
  exact offset_apart ρ _ _ hs hc

/-- **B4, the residue test** (`residue-pairs`). -/
theorem drop_residue (hk : k ≤ w) (base : BitVec w) (ta tb : Idx k) (ρ : IEnv k)
    (h : apart (lin (fun _ => none) ta) (lin (fun _ => none) tb) = true) :
    base + (ta.eval ρ).setWidth w ≠ base + (tb.eval ρ).setWidth w := by
  have hv : ValuesHold (fun _ => none) ρ := by intro a v h; cases h
  apply narrow_ne hk
  rw [← eval_lin _ ρ hv ta, ← eval_lin _ ρ hv tb]
  exact apart_sound _ _ h ρ

/-- **B4, the leaf test** (`leaf-pairs`; `narrowPair` passes no layout values). -/
theorem drop_leaf (hk : k ≤ w) (base : BitVec w) (cap : Nat) (ta tb : Idx k) (ρ : IEnv k)
    (h : neverEqual cap (fun _ => none) ta tb = true) :
    base + (ta.eval ρ).setWidth w ≠ base + (tb.eval ρ).setWidth w := by
  have hv : ValuesHold (fun _ => none) ρ := by intro a v h; cases h
  exact narrow_ne hk base (neverEqual_sound cap _ ta tb h ρ hv)

/-- **B4, the difference decider** (interval and congruence). The
certificate and the ranges are those of the `k`-bit offsets: a certificate
for the `w`-bit offsets does not carry over, because two offsets that differ
at `w` bits can agree in their low `k` bits (sea-mlir cfe9cc3,
`include/sea/Expr/DiffDecider.hh:46-48`; `testWidth` in
`unittests/DiffDecider/DiffDeciderTest.cpp:306-339`). -/
theorem drop_interval (hk : k ≤ w) (base : BitVec w) (ta tb : Idx k) (rs : Ranges k)
    (ρ : IEnv k) (hr : RangesHold rs ρ)
    (h : DiffApart rs (lin (fun _ => none) ta) (lin (fun _ => none) tb)) :
    base + (ta.eval ρ).setWidth w ≠ base + (tb.eval ρ).setWidth w := by
  have hv : ValuesHold (fun _ => none) ρ := by intro a v h; cases h
  apply narrow_ne hk
  rw [← eval_lin _ ρ hv ta, ← eval_lin _ ρ hv tb]
  exact diffApart_sound rs _ _ h ρ hr

/-- **B4, the leaf-wise difference decider**: the unsplit `k`-bit forms or
every pair of their leaves have a certificate (found at `k` bits, as for
`drop_interval`). -/
theorem drop_leafDiff (hk : k ≤ w) (base : BitVec w) (cap : Nat) (ta tb : Idx k)
    (rs : Ranges k) (ρ : IEnv k) (hr : RangesHold rs ρ)
    (h : NeverBy rs cap (fun _ => none) ta tb) :
    base + (ta.eval ρ).setWidth w ≠ base + (tb.eval ρ).setWidth w := by
  have hv : ValuesHold (fun _ => none) ρ := by intro a v h; cases h
  exact narrow_ne hk base (neverBy_sound rs cap _ ta tb h ρ hv hr)

/-- **B4, the leaf-wise difference decider with conditions**: the unsplit
`k`-bit forms or every feasible pair of their leaves have a certificate
(found at `k` bits, as for `drop_interval`). -/
theorem drop_leafDiffFeasible (hk : k ≤ w) (base : BitVec w) (cap : Nat) (ta tb : Idx k)
    (rs : Ranges k) (ρ : IEnv k) (hr : RangesHold rs ρ)
    (h : NeverByFeasible rs cap (fun _ => none) ta tb) :
    base + (ta.eval ρ).setWidth w ≠ base + (tb.eval ρ).setWidth w := by
  have hv : ValuesHold (fun _ => none) ρ := by intro a v h; cases h
  exact narrow_ne hk base (neverByFeasible_sound rs cap _ ta tb h ρ hv hr)

/-- **B4, the leaf-wise difference decider with its structural ranges**: the
unsplit `k`-bit forms or every feasible pair of their leaves pass the pair
test with the ranges of `BvRange.reprRange` at `k` bits and no layout values.
No range hypothesis. -/
theorem drop_leafDiffRepr (hk : k ≤ w) (base : BitVec w) (cap : Nat) (ta tb : Idx k)
    (ρ : IEnv k) (h : BvRange.NeverByRepr cap (fun _ => none) ta tb) :
    base + (ta.eval ρ).setWidth w ≠ base + (tb.eval ρ).setWidth w := by
  have hv : ValuesHold (fun _ => none) ρ := by intro a v h; cases h
  exact narrow_ne hk base (BvRange.neverByRepr_sound cap _ ta tb h ρ hv)

/-- **B6: the `k`-bit constraint is the constraint over `i'`.** For two
narrowed reads of one base and one `k`, `t_a = t_b → r_a = r_b` (what
`lower` conjoins) holds iff `i'_a = i'_b → r_a = r_b` (functional
consistency over the narrowed indices). -/
theorem narrow_constraint_iff {V : Type} (hk : k ≤ w) (base : BitVec w) (ta tb : BitVec k)
    (ra rb : V) :
    (ta = tb → ra = rb) ↔ (base + ta.setWidth w = base + tb.setWidth w → ra = rb) := by
  rw [narrow_eq_iff hk]

end Drops

/-! ## B5: the use lemma, as a skeleton over the Ackermann read model

`SeaM.Boundary.Ackermann` models the reads of one query: read `k` has an
array and an index that is a function of the scalar model `σ` and of the
values `ν` of the reads (an index may contain reads). `R` are the reads
with the original indices `i`, `R'` the same reads with the narrowed
indices `i'` before reads are shared by linear form; sharing reads whose
narrowed indices are equal in every model is exact
(`SeaM.Boundary.Ackermann.merge_lowSat_iff`). An index that is not narrowed
is unchanged. `φ σ ν` is the
query with the reads replaced by their values.

`use_lemma`: at a model `(σ, α)`, the query over `i` and the query over `i'`
agree, given four facts as hypotheses:
* `harr`: narrowing changes indices only;
* `hdep`: an executing read's narrowed index depends only on the values of
  earlier reads that execute (SSA dominance: a value is used only below its
  definition);
* `huse`: the query depends only on the values of the reads that execute
  (the first half of B5: a read's value is not used where its block guard
  is false);
* `hinb`: an executing read's narrowed index is its index (the second half
  of B5; `use_lemma_lowBits` derives it from the A-INB bound with B1 + B2).

The model does not derive `hdep`, `huse` or the A-INB bound from the VC:
seam-lean has no model of block guards, of `OpSem::memLoad`'s own-read
tagging (`Rules::noteOwnReads`, `noteValueReads`) or of the boundary-read
exclusion. Those are the facts the C++ argues in
`docs/design/Ackermann.md` ("Soundness").

A-INB is read per execution of the original program: for every `σ`, with `ν`
the original read values, each read whose guard `γ` holds (block guard and
the assumes before it) is in bounds. `use_lemma_sat` lifts `use_lemma` to
satisfiability under that reading. -/

section Use
open SeaM.Boundary.Ackermann
variable {n : Nat} {S V : Type}

/-- **B5 (skeleton).** Under the hypotheses above, the narrowed query holds at
`(σ, α)` iff the original query does. -/
theorem use_lemma (N : Nat) (R R' : Nat → Read n S V) (γ : Nat → S → (Nat → V) → Prop)
    (φ : S → (Nat → V) → Prop)
    (harr : ∀ k < N, (R' k).arr = (R k).arr)
    (hdep : ∀ k < N, ∀ σ (ν ν' : Nat → V), (∀ j < k, γ j σ ν → ν j = ν' j) → γ k σ ν →
      (R' k).idx σ ν = (R' k).idx σ ν')
    (huse : ∀ σ (ν ν' : Nat → V), (∀ k < N, γ k σ ν → ν k = ν' k) → (φ σ ν ↔ φ σ ν'))
    (α : Nat → BitVec n → V) (σ : S) (ν ν' : Nat → V)
    (hs : Solution N R α σ ν) (hs' : Solution N R' α σ ν')
    (hinb : ∀ k < N, γ k σ ν → (R' k).idx σ ν = (R k).idx σ ν) :
    φ σ ν ↔ φ σ ν' := by
  have agree : ∀ k < N, γ k σ ν → ν k = ν' k := by
    intro k
    induction k using Nat.strongRecOn with
    | _ k ih =>
        intro hk hg
        rw [hs k hk, hs' k hk, harr k hk,
          ← hdep k hk σ ν ν' (fun j hj hgj => ih j hj (by omega) hgj) hg, hinb k hk hg]
  exact huse σ ν ν' agree

/-- **B5 with B1 + B2.** The same, where each narrowed read's index is
`base + S` and its narrowed index `base + zext(low_k(S))` is built by
`LowBits` from a term `S` (an environment `env σ ν` evaluates the terms),
and A-INB of each executing read gives `S < N_k ≤ 2^{K_k}`. Reads outside
`narrowed` keep their index. -/
theorem use_lemma_lowBits (N : Nat) (R R' : Nat → Read n S V)
    (γ : Nat → S → (Nat → V) → Prop) (φ : S → (Nat → V) → Prop)
    (narrowed : Nat → Prop) (base : Nat → S → (Nat → V) → BitVec n) (off : Nat → BE n)
    (K size : Nat → Nat) (env : S → (Nat → V) → BEnv)
    (harr : ∀ k < N, (R' k).arr = (R k).arr)
    (hplain : ∀ k < N, ¬ narrowed k → (R' k).idx = (R k).idx)
    (hidx : ∀ k < N, narrowed k → ∀ σ ν, (R k).idx σ ν = base k σ ν + (off k).eval (env σ ν))
    (hidx' : ∀ k < N, narrowed k → ∀ σ ν,
      (R' k).idx σ ν = base k σ ν + (((off k).lowBits (K k)).eval (env σ ν)).setWidth n)
    (hK : ∀ k < N, narrowed k → size k ≤ 2 ^ K k)
    (hdep : ∀ k < N, ∀ σ (ν ν' : Nat → V), (∀ j < k, γ j σ ν → ν j = ν' j) → γ k σ ν →
      (R' k).idx σ ν = (R' k).idx σ ν')
    (huse : ∀ σ (ν ν' : Nat → V), (∀ k < N, γ k σ ν → ν k = ν' k) → (φ σ ν ↔ φ σ ν'))
    (α : Nat → BitVec n → V) (σ : S) (ν ν' : Nat → V)
    (hs : Solution N R α σ ν) (hs' : Solution N R' α σ ν')
    (ainb : ∀ k < N, narrowed k → γ k σ ν → ((off k).eval (env σ ν)).toNat < size k) :
    φ σ ν ↔ φ σ ν' := by
  refine use_lemma N R R' γ φ harr hdep huse α σ ν ν' hs hs' ?_
  intro k hk hg
  by_cases hn : narrowed k
  · rw [hidx' k hk hn, hidx k hk hn]
    exact lowBits_index_preserved _ _ _ (hK k hk hn) (ainb k hk hn hg)
  · rw [hplain k hk hn]

/-- **B5 at the level of satisfiability.** If A-INB gives `i' = i` for every
executing read of every execution of the original query (`hinb`), the query
over `i` is satisfiable iff the query over `i'` is. Each direction builds
the read values of the other side (`exists_solution`) and applies
`use_lemma`. -/
theorem use_lemma_sat (N : Nat) (R R' : Nat → Read n S V) (γ : Nat → S → (Nat → V) → Prop)
    (φ : S → (Nat → V) → Prop) (hb : Bottom N R) (hb' : Bottom N R')
    (harr : ∀ k < N, (R' k).arr = (R k).arr)
    (hdep : ∀ k < N, ∀ σ (ν ν' : Nat → V), (∀ j < k, γ j σ ν → ν j = ν' j) → γ k σ ν →
      (R' k).idx σ ν = (R' k).idx σ ν')
    (huse : ∀ σ (ν ν' : Nat → V), (∀ k < N, γ k σ ν → ν k = ν' k) → (φ σ ν ↔ φ σ ν'))
    (hinb : ∀ σ α (ν : Nat → V), Solution N R α σ ν → ∀ k < N, γ k σ ν →
      (R' k).idx σ ν = (R k).idx σ ν) :
    OrigSat N R φ ↔ OrigSat N R' φ := by
  constructor
  · rintro ⟨σ, α, ν, hs, hφ⟩
    have hs' := exists_solution N R' hb' α σ (ν 0)
    exact ⟨σ, α, _, hs',
      (use_lemma N R R' γ φ harr hdep huse α σ ν _ hs hs' (hinb σ α ν hs)).mp hφ⟩
  · rintro ⟨σ, α, ν', hs', hφ⟩
    have hs := exists_solution N R hb α σ (ν' 0)
    exact ⟨σ, α, _, hs,
      (use_lemma N R R' γ φ harr hdep huse α σ _ ν' hs hs' (hinb σ α _ hs)).mpr hφ⟩

end Use

end SeaM.VCDefs
