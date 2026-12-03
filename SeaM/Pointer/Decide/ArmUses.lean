-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Arm
import SeaM.Pointer.Decide.Overlap
import SeaM.Core.PremiseUses

/-! # The ARM decisions, from the ARM inference

The hypothesis "ARM's claim holds for this entry" of `diff_arm_range`,
`Term.row_skip_intervals` and the cross-base `arm.skip` theorems is
discharged by `Arm.alpha_claim` and `Arm.disjoint_sound`: each theorem here
takes only the result the C++ computes on the maps (sea-mlir cfe9cc3,
`include/sea/Expr/SeaMRules.hh`) and the link between the term and its ARM
reading (`ATerm`), stated as an equation of values.

* `arm.range` (`offsetDiff`, `:5738-5751`): `arm_range_diff`, `arm_range_in`,
  `arm_range_out`. No premise.
* the ARM length range of `decideInPair` (`lenRange`, `:5645-5663`):
  `arm_len_range`. No premise.
* `arm.skip` (`armDisjoint`, `:3628-3654`): `Term.row_skip_arm` (no flag,
  no premise), `Term.row_skip_arm_premises` (A-SEP for `usedCrossBase`,
  A-NULL for the size-0 drop).
* `arm.skip` of `decideInPair` (`:5803-5833`): `arm_in_pair_out`.

The premise theorems take, for every ARM provenance of each address
(`prov`), an access of the execution through it (`Covered`). sea-mlir cfe9cc3
refuses a decision that needs a premise when the A-INB condition of an
address leaves one of its ARM provenances out (`armInbGap`, `:2124-2168`,
counted `arm.skip-no-inb`): a node over an absolute base whose index holds a
base has that base as its ARM provenance but no A-INB condition through it.
At 5d4c546 the C++ fired there too. `armInbGap` itself is not modelled. -/
namespace SeaM.Pointer.Arm

open SeaM.Premises

/-- A single-entry map: the term's provenance is that key. -/
theorem prov_of_single {w : Nat} (ρ : Env w) (t : ATerm) {k : Key} {r : Rng}
    (h : (alpha w t).map = .ents [(k, r)]) :
    prov ρ t = k ∧ Rng.Holds w r (t.eval ρ - keyBase ρ k) := by
  have hc := alpha_claim ρ t
  rw [h] at hc
  obtain ⟨r', hr', hx⟩ := hc
  simp only [findE] at hr'
  split at hr'
  · rename_i he; cases hr'; subst he; exact ⟨rfl, hx⟩
  · simp at hr'

/-- **`arm.range`** (`offsetDiff`, `SeaMRules.hh:5740-5751`): `j` and `d` have
one entry each, of one key, both ranges. Then `j - d` is an integer in
`[lj - hd, hj - ld]`, in every environment, with no premise. -/
theorem arm_range_diff {w : Nat} (ρ : Env w) (j d : ATerm) {k : Key} {lj hj ld hd : Int}
    (hmj : (alpha w j).map = .ents [(k, .rng lj hj)])
    (hmd : (alpha w d).map = .ents [(k, .rng ld hd)]) :
    ∃ o, j.eval ρ - d.eval ρ = BitVec.ofInt w o ∧ lj - hd ≤ o ∧ o ≤ hj - ld := by
  obtain ⟨_, oj, h1, h2, ej⟩ := prov_of_single ρ j hmj
  obtain ⟨_, od, h3, h4, ed⟩ := prov_of_single ρ d hmd
  have hj' : j.eval ρ = keyBase ρ k + BitVec.ofInt w oj := by
    rw [← ej, keyBase_sub]
  have hd' : d.eval ρ = keyBase ρ k + BitVec.ofInt w od := by
    rw [← ed, keyBase_sub]
  exact ⟨oj - od, (diff_arm_range _ _ _ oj od lj hj ld hd hj' hd' ⟨h1, h2⟩ ⟨h3, h4⟩).1,
    by omega, by omega⟩

/-- `arm.range` decided In by the circular test. -/
theorem arm_range_in {w : Nat} (ρ : Env w) (j d : ATerm) {k : Key} {lj hj ld hd nlo nhi : Int}
    (len : BitVec w)
    (hmj : (alpha w j).map = .ents [(k, .rng lj hj)])
    (hmd : (alpha w d).map = .ents [(k, .rng ld hd)])
    (hlen : nlo ≤ (len.toNat : Int) ∧ (len.toNat : Int) ≤ nhi)
    (hc : circular (lj - hd) (hj - ld) nlo nhi w = 1) : inRange (d.eval ρ) len (j.eval ρ) := by
  obtain ⟨o, he, h1, h2⟩ := arm_range_diff ρ j d hmj hmd
  exact circular_in _ _ len he ⟨h1, h2⟩ hlen hc

/-- `arm.range` decided Out by the circular test. -/
theorem arm_range_out {w : Nat} (ρ : Env w) (j d : ATerm) {k : Key} {lj hj ld hd nlo nhi : Int}
    (len : BitVec w)
    (hmj : (alpha w j).map = .ents [(k, .rng lj hj)])
    (hmd : (alpha w d).map = .ents [(k, .rng ld hd)])
    (hlen : nlo ≤ (len.toNat : Int) ∧ (len.toNat : Int) ≤ nhi)
    (hc : circular (lj - hd) (hj - ld) nlo nhi w = 2) : ¬ inRange (d.eval ρ) len (j.eval ρ) := by
  obtain ⟨o, he, h1, h2⟩ := arm_range_diff ρ j d hmj hmd
  exact circular_out _ _ len he ⟨h1, h2⟩ hlen hc

/-- **The ARM length range** (`lenRange`, `SeaMRules.hh:5653-5662`): a length
whose map is one absolute range with a non-negative lower bound is, as an
unsigned number, in that range. Uses the invariant (`hi ≤ 2^(w-1) - 1`). -/
theorem arm_len_range {w : Nat} (ρ : Env w) (t : ATerm) {lo hi : Int}
    (hm : (alpha w t).map = .ents [(none, .rng lo hi)]) (hlo : 0 ≤ lo) :
    lo ≤ ((t.eval ρ).toNat : Int) ∧ ((t.eval ρ).toNat : Int) ≤ hi := by
  obtain ⟨_, o, h1, h2, e⟩ := prov_of_single ρ t hm
  have hg := alpha_good w t
  rw [hm] at hg
  have hwf := (hg _ (List.mem_singleton_self _)).1
  simp only [Rng.WF, smax] at hwf
  simp only [keyBase] at e
  have hv : t.eval ρ = BitVec.ofInt w o := by rw [← e]; simp
  have hp : (2 : Int) ^ (w - 1) ≤ 2 ^ w := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le w 1)
    have h1 : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by simp
    have h2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
    omega
  rw [hv, BitVec.toNat_ofInt]
  have h2w : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
  rw [h2w, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- **`arm.skip`, no premise** (`armDisjoint` with `usedCrossBase` and
`usedSize0` unset: `PremNone`). The ROW step skips the store. `σ` reads the
environment of the ARM terms off the program's; the two equations are the
link between the addresses and their ARM terms. -/
theorem Term.row_skip_arm {n : Nat} (hn : 0 < n) {cross : Bool} {nz : Nat → Bool}
    (σ : Environment n → Env n) (s t : ATerm)
    (hd : AMap.disjoint n cross nz (alpha n s).map (alpha n t).map = (true, false, false))
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) :
    Term.ObsEquiv (fun ρ => (p.eval ρ).addr = s.eval (σ ρ) ∧ (q.eval ρ).addr = t.eval (σ ρ))
      (.select (.store m p v) q) (.select m q) := by
  intro ρ ⟨hp, hq⟩
  apply Term.row_skip m p q v ρ
  rw [hp, hq]; exact disjoint_ne hn (σ ρ) s t hd

/-- **`arm.skip` with its premises** (`armDisjoint`, `SeaMRules.hh:3628-3654`; refused by `armInbGap`):
A-SEP when `usedCrossBase` is set, A-NULL when the size-0 drop was used, each
provenance being the ARM provenance of the term (`prov`). `nz` is the C++
"object of nonzero size" test; `hnz` ties it to the registry. The store is a
write through `s`'s provenance and the read is through `t`'s. -/
theorem Term.row_skip_arm_premises {n : Nat} (hn : 0 < n) {cross : Bool} {nz : Nat → Bool}
    (R : Registry n) (hnz : ∀ k, nz k = false → (R k).size = 0)
    (S : Environment n → AccessSet n) (σ : Environment n → Env n) (s t : ATerm) {u z : Bool}
    (hd : AMap.disjoint n cross nz (alpha n s).map (alpha n t).map = (true, u, z))
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) :
    Term.ObsEquiv (fun ρ => (p.eval ρ).addr = s.eval (σ ρ) ∧ (q.eval ρ).addr = t.eval (σ ρ) ∧
        (u = true → ASep (S ρ)) ∧ (z = true → ANull R (S ρ)) ∧
        (∀ a, prov (σ ρ) s = some a → Covered (S ρ) a (some .write) (p.eval ρ).addr 1) ∧
        (∀ b, prov (σ ρ) t = some b → Covered (S ρ) b none (q.eval ρ).addr 1))
      (.select (.store m p v) q) (.select m q) := by
  intro ρ ⟨hp, hq, hsep, hnull, hcp, hcq⟩
  apply Term.row_skip m p q v ρ
  rcases disjoint_sound hn (σ ρ) s t hd with h | ⟨hz, h | h⟩ | ⟨hu, a, b, ha, hb, hab⟩
  · rw [hp, hq]; exact h
  · obtain ⟨a, ha, h0⟩ := h
    exact (ANull.not_covered (hnull hz) (hcp a ha) (hnz a h0) (by decide)).elim
  · obtain ⟨b, hb, h0⟩ := h
    exact (ANull.not_covered (hnull hz) (hcq b hb) (hnz b h0) (by decide)).elim
  · exact ASep.ne_of_covered (hsep hu) (hcp a ha) (hcq b hb) hab

/-- **`arm.skip` of `decideInPair`** (`SeaMRules.hh:5803-5833`, A-SEP; refused by `armInbGap`): the
read `j` has no view, its map is not top and has no absolute entry, and every
key is an object other than `d`'s (`od`, of nonzero size; a size-0 key is
another object too). Then the read is out of the range written through `od`. -/
theorem arm_in_pair_out {w : Nat} (ρ : Env w) (j : ATerm) {es : List Ent} {od : Nat}
    (hm : (alpha w j).map = .ents es) (hk : ∀ e ∈ es, ∃ k, e.1 = some k ∧ k ≠ od)
    {S : AccessSet w} (hsep : ASep S) {d len : BitVec w} {kj : Option AccessKind}
    (hd : Covered S od (some .write) d len.toNat)
    (hj : ∀ a, prov ρ j = some a → Covered S a kj (j.eval ρ) 1) :
    ¬ inRange d len (j.eval ρ) := by
  have hc := alpha_claim ρ j
  rw [hm] at hc
  obtain ⟨r, hr, _⟩ := hc
  obtain ⟨k, hk1, hk2⟩ := hk _ (findE_mem hr)
  simp only at hk1
  exact range_out_of_ASep hsep hd (hj k hk1) (Ne.symm hk2)

end SeaM.Pointer.Arm
