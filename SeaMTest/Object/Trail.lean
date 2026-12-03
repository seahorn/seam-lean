-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Object.Trail
import SeaMTest.Object.PathNotTaken
import SeaMTest.Object.Straddle

/-! Controls for `SeaM.Object.Trail`, on the layout of
`SeaMTest.Object.PathNotTaken` (n = 8; `a` on 16..19, `b` on 20..23, so
`b = a + 4`).

* **Positive.** The step `T → select(m0, b)` (`row_skip_O`: the store is
  through `a`, the read through `b`) is not a flat equation (in `ρ0` the read
  of `b` hits the store at `a + 4`), but it is a trail step, and under the ite
  `G = ite(i < 4, T, select(m0, b))` the trail is sound: wherever `G` agrees,
  the end of the trail agrees and has `G`'s value.
* **Negative.** With `p = a + 4` (address 20, provenance `a`), the steps
  `select(store(m0, from_bits(to_bits(p)), 7), b)` → (flat,
  `Term.load_resolve`) `select(store(m0, p, 7), b)` → (object, `row_skip_O`)
  `select(m0, b)` are each valid in their own semantics, and the start agrees
  in `ρ0`, yet the start reads `7` and the end `0`. So tagging each step with
  its semantics and asking `Agree` of the start alone is unsound. The trail
  rejects it (`N_not_trail`): the gaining `load-resolve` step needs `InObject p`, which fails
  (`p` leaves `a`), and in `ρ0` that step is not a simulation (the middle term
  does not agree).
* **A gaining step on one path.** In `Hsrc = ite(i < 4, select(m0,
  from_bits(to_bits(a + i))), select(m0, b))` the then-branch resolves to
  `select(m0, a + i)`. Its premise `InObject (a + i)` holds where `i < 4` and
  fails in `ρ0` (`i = 4`), where the step is not a simulation. The trail
  goes through with `iteP` (`H_trail`), whose then-branch premise includes
  `i < 4`, under a premise that only places `a` at 16 (`Lay`; executions
  are not tied to the registry, so some premise on the base is needed).
* **A wide trail.** The straddle of `SeaMTest.Object.Straddle`: under its
  guard, `T2 → wselect2(m0, b)` is a `wideSkipO` step (`G2_trail`), though
  not a flat equation.
* **Why `ProvLe`.** `from_bits(to_bits(a)) → a` keeps `Agree` and the
  observed address in `ρ0`, but gains a provenance; under the node `· + 4`
  read in `m0` the start agrees and the end does not (`np_index_breaks`). -/
namespace SeaMTest.Object
open SeaM SeaM.Pointer SeaM.Pointer.View SeaM.Pointer.Object SeaM.Premises

/-- `m0`. -/
abbrev m0 : Term 8 .memory := .var .memory 0

/-- `obj.b`. -/
abbrev pb : Term 8 .ptr := .var .ptr 1

/-! ### Positive: a skip under the path not taken -/

/-- The read of `b` in `m0`. -/
def Tskip : Term 8 (.bv 8) := .select m0 pb

/-- `G` with `T` rewritten to `Tskip`. -/
def Gskip : Term 8 (.bv 8) := .ite (.ult (.var (.bv 8) 1) (.bv 4)) Tskip Tskip

/-- `T → select(m0, b)` is not a flat equation: in `ρ0` (`i = 4`) `T` reads `7`
and `select(m0, b)` reads `0`. -/
theorem T_skip_not_flat : ¬ ∀ ρ, T.eval ρ = Tskip.eval ρ := by
  intro h
  have := h ρ0
  rw [T_flat] at this
  revert this; decide

/-- `T → select(m0, b)` is a simulation in every execution (`row_skip_O`). -/
theorem T_skip_sim (ρ : Environment 8) : Sim B0 R0 ρ T Tskip :=
  sim_row_skip_O owns0 ρ m0 aPlusI pb (.bv 7) 0 1 (by simp [aPlusI, provO, B0])
    (by simp [provO, B0]) (by decide)

/-- `G → Gskip` is a trail: the skip under the ite. -/
theorem G_trail : Trail B0 R0 (fun _ => True) G Gskip :=
  .ite (.refl _)
    (.rowSkipO m0 aPlusI pb (.bv 7) 0 1 (by simp [aPlusI, provO, B0]) (by simp [provO, B0])
      (by decide))
    (.refl _)

/-- The trail is sound: wherever `G` agrees, `Gskip` agrees and has `G`'s value. -/
theorem G_trail_sound (ρ : Environment 8) (h : Agree B0 R0 ρ G) :
    Agree B0 R0 ρ Gskip ∧ G.eval ρ = Gskip.eval ρ :=
  trail_sound owns0 G_trail ρ trivial h

/-- In `ρ0` (where `G` agrees) both are `0`. -/
example : G.eval ρ0 = Gskip.eval ρ0 := (G_trail_sound ρ0 G_agree).2
example : Gskip.eval ρ0 = 0 := by decide

/-! ### Negative: a step that gains a provenance -/

/-- `a + 4` read back from its bits: address 20, no provenance. -/
def a4bits : Term 8 .ptr := .fromBits (.toBits a4)

/-- The start: a store through the resolved-from bits, then the read of `b`. -/
def Nsrc : Term 8 (.bv 8) := .select (.store m0 a4bits (.bv 7)) pb

/-- After `ptr.load-resolve`: the store is through `a + 4`. -/
def Nmid : Term 8 (.bv 8) := .select (.store m0 a4 (.bv 7)) pb

/-- After `row_skip_O`: the read of `b` in `m0`. -/
def Ndst : Term 8 (.bv 8) := .select m0 pb

/-- The first step is a flat equation (`Term.load_resolve` under the store and
the read). -/
theorem N_step1_flat : Term.ObsEquiv (fun _ => True) Nsrc Nmid :=
  Term.ObsEquiv.select_congr
    (Term.ObsEquiv.store_congr (.refl _ _) (Term.load_resolve a4) (.refl _ _)) (.refl _ _)

/-- The second step is an equality of the object semantics, for every owner
map and every O model (`row_skip_O`: `a + 4` has provenance `a`, `b` has `b`). -/
theorem N_step2_O (own : Address 8 → Key) (ρ : EnvO 8) :
    evalO B0 own ρ Nmid = evalO B0 own ρ Ndst :=
  row_skip_O B0 own ρ m0 a4 pb (.bv 7) 0 1 (by simp [a4, provO, B0]) (by simp [provO, B0])
    (by decide)

/-- The start agrees in `ρ0`: the store through the bits has no provenance and
imposes nothing, and the read of `b` is in `b`. -/
theorem Nsrc_agree : Agree B0 R0 ρ0 Nsrc := by
  simp only [Nsrc, a4bits, a4, Agree, AgreeIdx, true_and]
  refine ⟨?_, ?_⟩
  · intro k hk
    simp [provAt, sel, provO] at hk
  · intro w hw
    simp [provAt, sel, provO, B0] at hw
    subst hw
    simp only [R0, Obj.contains, distance]
    decide

/-- The start reads `7`, the end `0`. -/
theorem N_values : Nsrc.eval ρ0 = 7 ∧ Ndst.eval ρ0 = 0 := by decide

/-- **Tags and `Agree` of the start alone are unsound.** Each step is valid in
its own semantics (flat, then object), the start agrees in `ρ0`, and the
start and the end differ in `ρ0`. -/
theorem tags_agree_unsound :
    Term.ObsEquiv (fun _ => True) Nsrc Nmid ∧
      (∀ own ρO, evalO B0 own ρO Nmid = evalO B0 own ρO Ndst) ∧
      Agree B0 R0 ρ0 Nsrc ∧ Nsrc.eval ρ0 ≠ Ndst.eval ρ0 := by
  refine ⟨N_step1_flat, N_step2_O, Nsrc_agree, ?_⟩
  rw [N_values.1, N_values.2]; decide

/-- The same, as the failure of the soundness claim. -/
theorem tags_agree_not_sound : ¬ ∀ ρ, Agree B0 R0 ρ Nsrc → Nsrc.eval ρ = Ndst.eval ρ := by
  intro h
  have := h ρ0 Nsrc_agree
  rw [N_values.1, N_values.2] at this
  revert this; decide

/-- The premise of the gaining `load-resolve` step (`Trail.loadGainStore`,
`sim_loadGain_store`) fails: `a + 4` is not in object `a`. -/
theorem N_gain_premise_fails : ¬ InObject B0 R0 ρ0 a4 := a4_not_inObject

/-- The middle term does not agree in `ρ0`: its store is through `a + 4`. -/
theorem Nmid_not_agree : ¬ Agree B0 R0 ρ0 Nmid := by
  simp only [Nmid, Agree]
  intro h
  exact a4_not_inObject h.1.2.2.2

/-- In `ρ0` the gaining step is not a simulation, at the store or at the
read. -/
theorem N_gain_not_sim : ¬ Sim B0 R0 ρ0 (.store m0 a4bits (.bv 7)) (.store m0 a4 (.bv 7)) ∧
    ¬ Sim B0 R0 ρ0 Nsrc Nmid := by
  have hst : Agree B0 R0 ρ0 (.store m0 a4bits (.bv 7)) := by
    have := Nsrc_agree
    simp only [Nsrc, Agree] at this ⊢
    exact this.1
  refine ⟨fun h => ?_, fun h => Nmid_not_agree (h Nsrc_agree).1⟩
  have := (h hst).1
  simp only [Agree] at this
  exact a4_not_inObject this.2.2.2

/-- And the whole step from the start to the end is not a simulation in `ρ0`. -/
theorem N_not_sim : ¬ Sim B0 R0 ρ0 Nsrc Ndst := by
  intro h
  have := (h Nsrc_agree).2.1
  simp only [observe] at this
  rw [N_values.1, N_values.2] at this
  revert this; decide

/-- The trail rejects the start-to-end step: no trail under the trivial premise. -/
theorem N_not_trail : ¬ Trail B0 R0 (fun _ => True) Nsrc Ndst :=
  fun h => N_not_sim (h.sim owns0 ρ0 trivial)

/-! ### A gaining step on one path (`iteP`) -/

/-- `i < 4`. -/
abbrev cI : Term 8 .bool := .ult (.var (.bv 8) 1) (.bv 4)

/-- `a + i` read back from its bits: no provenance. -/
def aIbits : Term 8 .ptr := .fromBits (.toBits aPlusI)

/-- The read at the bits of `a + i` when `i < 4`, the read of `b` otherwise. -/
def Hsrc : Term 8 (.bv 8) := .ite cI (.select m0 aIbits) (.select m0 pb)

/-- After the gaining `load-resolve` in the then-branch. -/
def Hdst : Term 8 (.bv 8) := .ite cI (.select m0 aPlusI) (.select m0 pb)

/-- The layout premise: `obj.a` is at 16 (the registry places `a` there).
Executions are not tied to the registry, so some premise on the base is
needed for any `InObject`; this one says nothing about `i`. -/
def Lay (ρ : Environment 8) : Prop := (ρ .ptr 0).addr = 16

theorem Lay_ρ0 : Lay ρ0 := by unfold Lay; decide

/-- On the then-path, `a + i` is in `a`. -/
theorem aPlusI_inObject_then (ρ : Environment 8) (hl : Lay ρ) (hc : cI.eval ρ = true) :
    InObject B0 R0 ρ aPlusI := by
  intro k hk
  simp [aPlusI, provAt, sel, provO, B0] at hk
  subst hk
  simp only [Lay] at hl
  simp only [Term.eval] at hc
  simp only [aPlusI, Term.eval, Indices.eval, Value.addr_add, hl, R0, Obj.contains, distance]
  have key : ∀ i : BitVec 8, decide (i.toNat < (4 : BitVec 8).toNat) = true →
      (16 + (i * BitVec.ofInt 8 1 + 0 + BitVec.ofInt 8 0 + BitVec.ofInt 8 0) - 16).toNat < 4 := by
    decide
  exact key _ hc

/-- Off the then-path the premise fails: in `ρ0` (`i = 4`, the layout holds)
`a + i` is `b`'s first byte. So the plain `ite` congruence, which asks the
premise of the gaining step in every execution of the layout, does not give
the trail. -/
theorem aPlusI_inObject_fails : ¬ ∀ ρ, Lay ρ → InObject B0 R0 ρ aPlusI := by
  intro h
  have := h ρ0 Lay_ρ0 0 (by simp [aPlusI, provAt, sel, provO, B0])
  revert this
  simp only [R0, Obj.contains, distance]
  decide

/-- In `ρ0` the gaining step is not a simulation: its start agrees (the read
has no provenance) and its end does not (`a + 4` leaves `a`). -/
theorem H_gain_not_sim_ρ0 : ¬ Sim B0 R0 ρ0 (.select m0 aIbits) (.select m0 aPlusI) := by
  intro h
  have hs : Agree B0 R0 ρ0 (.select m0 aIbits) := by
    simp only [aIbits, aPlusI, Agree, AgreeIdx, true_and]
    intro k hk
    simp [provAt, sel, provO] at hk
  have := (h hs).1
  simp only [Agree] at this
  have h2 := this.2.2 0 (by simp [aPlusI, provAt, sel, provO, B0])
  revert h2
  simp only [R0, Obj.contains, distance]
  decide

/-- So the plain `ite` constructor, which asks the then-branch trail under
`Lay`, cannot give `H_trail`. -/
theorem H_then_not_trail : ¬ Trail B0 R0 Lay (.select m0 aIbits) (.select m0 aPlusI) :=
  fun h => H_gain_not_sim_ρ0 (h.sim owns0 ρ0 Lay_ρ0)

/-- **The path-sensitive trail.** The gaining step in the then-branch has its
`InObject` premise only where `i < 4`; `iteP` asks it there, under the
layout premise alone. -/
theorem H_trail : Trail B0 R0 Lay Hsrc Hdst :=
  .iteP (.refl _) (.loadGainSelect m0 aPlusI (fun ρ hp => aPlusI_inObject_then ρ hp.1 hp.2))
    (.refl _)

/-- `Hsrc` agrees in `ρ0`: the else-branch reads `b`, in `b`. -/
theorem Hsrc_agree : Agree B0 R0 ρ0 Hsrc := by
  have hc : cI.eval ρ0 = false := by decide
  simp only [Hsrc, Agree, hc, Bool.false_eq_true, ↓reduceIte, true_and]
  intro w hw
  simp [provAt, sel, provO, B0] at hw
  subst hw
  simp only [R0, Obj.contains, distance]
  decide

/-- The trail is sound in `ρ0`. -/
example : Agree B0 R0 ρ0 Hdst ∧ Hsrc.eval ρ0 = Hdst.eval ρ0 :=
  trail_sound owns0 H_trail ρ0 Lay_ρ0 Hsrc_agree

/-! ### A wide trail: the straddle under its guard (`wideSkipO`) -/

/-- `G2` with `T2` rewritten by `wide_skip_O`. -/
def G2skip : Term 8 (.bv (8 * W2.bytes)) :=
  .ite (.ult (.var (.bv 8) 1) (.bv 4)) (.wselect W2 m0 pb 1) (.wselect W2 m0 pb 1)

/-- `T2 → wselect2(m0, b)` is not a flat equation: in `ρ0` the two read
`0x0007` and `0`. -/
theorem T2_skip_not_flat : ¬ ∀ ρ, T2.eval ρ = (Term.wselect W2 m0 pb 1).eval ρ := by
  intro h
  have := h ρ0
  rw [T2_flat] at this
  revert this; decide

/-- `G2 → G2skip` is a trail: `wide_skip_O` under the ite, with no premise. -/
theorem G2_trail : Trail B0 R0 (fun _ => True) G2 G2skip :=
  .ite (.refl _)
    (.wideSkipO W2 W2 m0 aI1 pb v2 1 1 0 1 (by simp [aI1, provO, B0]) (by simp [provO, B0])
      (by decide))
    (.refl _)

/-- The trail is sound: wherever `G2` agrees, `G2skip` agrees and has `G2`'s
value. -/
theorem G2_trail_sound (ρ : Environment 8) (h : Agree B0 R0 ρ G2) :
    Agree B0 R0 ρ G2skip ∧ G2.eval ρ = G2skip.eval ρ :=
  trail_sound owns0 G2_trail ρ trivial h

example : G2.eval ρ0 = G2skip.eval ρ0 := (G2_trail_sound ρ0 G2_agree).2

/-! ### Why `Sim` asks `ProvLe`: the node congruence -/

/-- `Sim` without `ProvLe`. -/
def SimNoProv (B : Bases) (R : Registry 8) (ρ : Environment 8) {s : PTy} (x y : Term 8 s) : Prop :=
  Agree B R ρ x → Agree B R ρ y ∧ observe s (x.eval ρ) = observe s (y.eval ρ)

/-- `obj.a`. -/
abbrev pa : Term 8 .ptr := .var .ptr 0

/-- `from_bits(to_bits(a))` to `a` keeps `Agree` and the observed address in
`ρ0`. -/
theorem np_holds : SimNoProv B0 R0 ρ0 (.fromBits (.toBits pa)) pa :=
  fun _ => ⟨trivial, by decide⟩

/-- It gains a provenance, so it is not a `Sim`. -/
theorem np_not_provLe : ¬ ProvLe B0 ρ0 (.fromBits (.toBits pa)) pa := by
  simp [ProvLe, provAt, sel, provO, B0]

/-- Under the node `· + 4` read in `m0`, the step breaks: the start agrees
(the read has no provenance), the end reads `a + 4`, outside `a`. So
`SimNoProv` is not closed under a read through a node: `index` passes the
gained provenance on to the access. -/
theorem np_index_breaks :
    ¬ SimNoProv B0 R0 ρ0 (.select m0 (.index (.fromBits (.toBits pa)) .nil 4 0 .plain))
      (.select m0 (.index pa .nil 4 0 .plain)) := by
  intro h
  have hs : Agree B0 R0 ρ0 (.select m0 (.index (.fromBits (.toBits pa)) .nil 4 0 .plain)) := by
    simp only [Agree, AgreeIdx, true_and]
    intro k hk
    simp [provAt, sel, provO] at hk
  have := (h hs).1
  simp only [Agree] at this
  exact a4_not_inObject this.2.2

end SeaMTest.Object
