-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Object.Rules
import SeaM.Object.AgreeAccess
import SeaM.Pointer.Congruence
import SeaM.Pointer.Exact

/-! # Rewrite trails mixing flat and object-semantics steps

`bridge` relates the two semantics of one term where it agrees (`Agree`).
A rewrite trail uses steps valid in the flat semantics (`Term.ObsEquiv`) and
steps valid in the object semantics (`row_O`, `row_skip_O`, the rules of
`SeaM.Object.Rules`). This file gives the invariant that lets them compose:
a step `x → y` is a *simulation* in a flat execution `ρ` (`Sim`) when
`Agree` of `x` gives `Agree` of `y`, the two observe the same (`observe`, as
`Term.ObsEquiv`), and `y` gains no provenance (`ProvLe`). `Sim` is reflexive,
transitive and a congruence for every term constructor; an object-semantics
equality that keeps `Agree` is a `Sim` (`sim_of_O`, through `bridge` at both
ends), and so is a flat equation that keeps `Agree` and gains no provenance
(`sim_of_F`).

* **Why `ProvLe`.** `Agree` of an access at `a` asks that the access
  footprint lie in the object of `a`'s provenance (`InObject`, `InObjectOn`).
  Replacing `a` by `a'` with the same address keeps this when `a'` has no
  provenance or `a`'s (`inObject_of_provLe`, `inObjectOn_of_provLe`). A step
  that gives a pointer a provenance it did not have is not a congruence:
  under a node (`index`) the access is at another address, which nothing
  places in the object (control `np_index_breaks` in the tests). So
  `ptr.load-resolve` (`from_bits(to_bits(p))` to `p`, which gives `p`'s
  provenance back) is a `Sim` only as the address of a byte access or a cell
  compare operand, with `InObject p` as a premise (`sim_loadGain_select`,
  `sim_loadGain_store`, `sim_loadGain_overlap`, `sim_loadGain_overlap₂`);
  the other direction (`p` to `from_bits(to_bits(p))`, losing the
  provenance) is a `Sim` at pointer sort with no premise (`sim_loadLose`).
* **Congruences.** One per constructor (`Sim.ite_congr`, …,
  `Sim.wstore_congr`); store-map entries and node indices through `SimEnt`
  and `SimIdx` (the same offsets or strides, each value simulated). The ite
  congruence holds on paths (`Sim.ite_congr_path`): a branch needs to be
  simulated only where the execution takes it. The `and` / `or` / `=>`
  congruences have no path form in general: `Agree` reaches the second
  argument alone when it decides the value, also where the first argument is
  not known to agree, so a step on the second argument must be valid there
  too. When the first argument agrees in every execution of the premise (a
  block guard: `AccessFree` in `SeaM.Object.Guarded`), the path form is
  sound for `=>` and `and` (`Sim.boolImpl_congr_path`,
  `Sim.boolAnd_congr_path`): the second argument needs to be simulated only
  where the first is true. A guarded conjunct `g => e` of a verification
  condition is rewritten this way (`Trail.implP`).
* **Rules.** Object semantics: `row_O`, `row_skip_O`, and the 17
  cross-object rules on wide, range and store-map accesses (`sim_wide_skip_O`,
  …, `sim_wstore_store_commute_O`; a skip drops a write and its footprint, a
  commute permutes two writes). Flat: `Term.row_hit` (premise: the two
  addresses are equal), `row.ite` (a read over a memory ite),
  `ptr.load-resolve` in both directions.
* **Representatives of the rule classes** (section below): size-0
  pruning at an access, the store-map stride skip, `ite.same`, the
  cross-object decision, the ite push, erasure and numeral cancellation of
  the cell compare.
* **`Trail`.** The closure of these rule steps under the congruences,
  reflexivity and transitivity, with a premise `P` on the flat executions
  (the premises of `rowHit` and of the gaining `load-resolve` steps are read
  under `P`). `Trail` is mutual with `TrailEnt` and `TrailIdx`, which rewrite
  inside store-map entries and node indices. The premise is fixed along the
  trail except at `iteP`, which rewrites each branch under `P` and the
  condition's value on that branch's path, and at `implP` / `andP`, which
  rewrite the second argument under `P` and the first argument true (the
  first argument agreeing wherever `P` holds). `trail_sound`: on a layout whose
  owner map owns the registered objects, a trail from `t` to `u` keeps
  `Agree` and the observed value in every execution satisfying `P` where `t`
  agrees. `trail_unsat`: on a disjoint layout, if `u` is false in every
  execution satisfying `P`, no execution satisfying `P` where `t` agrees
  makes `t` true.

Not covered here. `trail_sound` takes `Agree` of the trail's start as a
premise; `SeaM.Object.Guarded` derives it for a block-guard verification
condition of the byte core from its access records. A gaining
`load-resolve` under a node or an ite (where it changes the provenance of
the enclosing pointer), or as the pointer of a wide access, a range
operation or a store-map (where its side condition would be needed on the
whole footprint), is not a trail step. -/
namespace SeaM.Pointer.Object
open SeaM.Pointer.View SeaM.Premises

variable {n : Nat}

/-! ## `provAt` through the constructors -/

theorem provAt_ite (B : Bases) (ρ : Environment n) (c : Term n .bool) (t e : Term n .ptr) :
    provAt B ρ (.ite c t e) = if c.eval ρ then provAt B ρ t else provAt B ρ e := by
  simp only [provAt, sel]
  split <;> rfl

theorem provAt_index (B : Bases) (ρ : Environment n) (b : Term n .ptr) (xs : Indices n)
    (c k : Int) (f : IndexFlag) : provAt B ρ (.index b xs c k f) = provAt B ρ b := by
  simp only [provAt, sel, provO]

theorem provAt_fromBits (B : Bases) (ρ : Environment n) (v : Term n (.bv n)) :
    provAt B ρ (.fromBits v) = none := by
  simp only [provAt, sel, provO]

theorem provAt_fromInt (B : Bases) (ρ : Environment n) (v : Term n (.bv n)) :
    provAt B ρ (.fromInt v) = none := by
  simp only [provAt, sel, provO]

/-! ## The simulation -/

/-- `y` has no provenance `x` lacks, in the flat execution `ρ`: at pointer
sort, `y`'s provenance is none or `x`'s; at the other sorts, no condition. -/
def ProvLe (B : Bases) (ρ : Environment n) : {s : PTy} → Term n s → Term n s → Prop
  | .ptr, x, y => provAt B ρ y = none ∨ provAt B ρ y = provAt B ρ x
  | .bool, _, _ => True
  | .bv _, _, _ => True
  | .memory, _, _ => True

/-- **The simulation** of `x` by `y` in the flat execution `ρ`: where `x`
agrees, `y` agrees, they observe the same (`observe`, as `Term.ObsEquiv`),
and `y` has no provenance `x` lacks. -/
def Sim (B : Bases) (R : Registry n) (ρ : Environment n) {s : PTy} (x y : Term n s) : Prop :=
  Agree B R ρ x → Agree B R ρ y ∧ observe s (x.eval ρ) = observe s (y.eval ρ) ∧ ProvLe B ρ x y

theorem ProvLe.refl (B : Bases) (ρ : Environment n) {s : PTy} (x : Term n s) : ProvLe B ρ x x := by
  cases s <;> simp [ProvLe]

theorem ProvLe.trans {B : Bases} {ρ : Environment n} {s : PTy} {x y z : Term n s}
    (h1 : ProvLe B ρ x y) (h2 : ProvLe B ρ y z) : ProvLe B ρ x z := by
  cases s
  case ptr =>
    simp only [ProvLe] at h1 h2 ⊢
    rcases h2 with h2 | h2
    · exact Or.inl h2
    · rw [h2]; exact h1
  all_goals trivial

theorem Sim.refl (B : Bases) (R : Registry n) (ρ : Environment n) {s : PTy} (x : Term n s) :
    Sim B R ρ x x :=
  fun h => ⟨h, rfl, ProvLe.refl B ρ x⟩

theorem Sim.trans {B : Bases} {R : Registry n} {ρ : Environment n} {s : PTy} {x y z : Term n s}
    (h1 : Sim B R ρ x y) (h2 : Sim B R ρ y z) : Sim B R ρ x z := by
  intro hx
  obtain ⟨hy, e1, p1⟩ := h1 hx
  obtain ⟨hz, e2, p2⟩ := h2 hy
  exact ⟨hz, e1.trans e2, p1.trans p2⟩

/-- An access at `a` that lies in its object still does at `a'` when `a'` has
the same address and no provenance `a` lacks. -/
theorem inObject_of_provLe {B : Bases} {R : Registry n} {ρ : Environment n} {a a' : Term n .ptr}
    (h : InObject B R ρ a) (hp : ProvLe B ρ a a') (ha : (a.eval ρ).addr = (a'.eval ρ).addr) :
    InObject B R ρ a' := by
  intro k hk
  simp only [ProvLe] at hp
  rcases hp with hp | hp
  · rw [hp] at hk; cases hk
  · rw [hp] at hk; rw [← ha]; exact h k hk

/-- **Footprint transfer.** An access whose footprint `F` lies in the object
of `a`'s provenance still does at `a'` with a footprint `F' ⊆ F`, when `a'`
has no provenance `a` lacks. (For an access at the same address with the
same length, `F'` is `F`.) -/
theorem inObjectOn_of_provLe {B : Bases} {R : Registry n} {ρ : Environment n} {a a' : Term n .ptr}
    {F F' : Address n → Prop} (h : InObjectOn B R ρ a F) (hp : ProvLe B ρ a a')
    (hF : ∀ X, F' X → F X) : InObjectOn B R ρ a' F' := by
  intro k hk X hX
  simp only [ProvLe] at hp
  rcases hp with hp | hp
  · rw [hp] at hk; cases hk
  · rw [hp] at hk; exact h k hk X (hF X hX)

/-- The observed values of a `Sim` as a flat equation at the one execution. -/
theorem Sim.obs {B : Bases} {R : Registry n} {ρ : Environment n} {s : PTy} {x y : Term n s}
    (h : Sim B R ρ x y) (hx : Agree B R ρ x) : Term.ObsEquiv (· = ρ) x y := by
  intro ρ' hρ; subst hρ; exact (h hx).2.1

/-- The simulation on the entries of a store-map: the same offsets, and each
value simulated. -/
def SimEnt (B : Bases) (R : Registry n) (ρ : Environment n) : Entries n → Entries n → Prop
  | .nil, .nil => True
  | .cons off v es, .cons off' v' es' => off = off' ∧ Sim B R ρ v v' ∧ SimEnt B R ρ es es'
  | _, _ => False

/-- The simulation on the indices of a node: the same strides, and each index
simulated. -/
def SimIdx (B : Bases) (R : Registry n) (ρ : Environment n) : Indices n → Indices n → Prop
  | .nil, .nil => True
  | .cons x st xs, .cons x' st' xs' => st = st' ∧ Sim B R ρ x x' ∧ SimIdx B R ρ xs xs'
  | _, _ => False

theorem SimEnt.refl (B : Bases) (R : Registry n) (ρ : Environment n) :
    ∀ es : Entries n, SimEnt B R ρ es es
  | .nil => trivial
  | .cons _ v es => ⟨rfl, Sim.refl B R ρ v, SimEnt.refl B R ρ es⟩

theorem SimIdx.refl (B : Bases) (R : Registry n) (ρ : Environment n) :
    ∀ xs : Indices n, SimIdx B R ρ xs xs
  | .nil => trivial
  | .cons x _ xs => ⟨rfl, Sim.refl B R ρ x, SimIdx.refl B R ρ xs⟩

/-- Simulated entries have the same entry offsets. -/
theorem SimEnt.entHit {B : Bases} {R : Registry n} {ρ : Environment n} :
    ∀ {es es' : Entries n}, SimEnt B R ρ es es' → ∀ k, EntHit es' k → EntHit es k
  | .nil, .nil, _, _, h => h
  | .cons _ _ es, .cons _ _ es', h, k, hk => by
      simp only [SimEnt] at h
      obtain ⟨ho, -, hes⟩ := h
      simp only [EntHit] at hk ⊢
      rcases hk with hk | hk
      · exact Or.inl (ho ▸ hk)
      · exact Or.inr (SimEnt.entHit hes k hk)
  | .nil, .cons _ _ _, h, _, _ => h.elim
  | .cons _ _ _, .nil, h, _, _ => h.elim

/-- Where the entries agree, simulated entries agree and look up the same. -/
theorem SimEnt.agree {B : Bases} {R : Registry n} {ρ : Environment n} :
    ∀ {es es' : Entries n}, SimEnt B R ρ es es' → AgreeEnt B R ρ es →
      AgreeEnt B R ρ es' ∧ ∀ k, es.lookup ρ k = es'.lookup ρ k
  | .nil, .nil, _, _ => ⟨trivial, fun _ => rfl⟩
  | .cons _ v es, .cons _ v' es', h, ha => by
      simp only [SimEnt] at h
      simp only [AgreeEnt] at ha
      obtain ⟨ho, hv, hes⟩ := h
      obtain ⟨hva', hve, -⟩ := hv ha.1
      obtain ⟨hesa', hese⟩ := SimEnt.agree hes ha.2
      simp only [observe] at hve
      refine ⟨⟨hva', hesa'⟩, fun k => ?_⟩
      simp only [Entries.lookup, ho, hve, hese]
  | .nil, .cons _ _ _, h, _ => h.elim
  | .cons _ _ _, .nil, h, _ => h.elim

/-- Where the indices agree, simulated indices agree and evaluate the same. -/
theorem SimIdx.agree {B : Bases} {R : Registry n} {ρ : Environment n} :
    ∀ {xs xs' : Indices n}, SimIdx B R ρ xs xs' → AgreeIdx B R ρ xs →
      AgreeIdx B R ρ xs' ∧ xs.eval ρ = xs'.eval ρ
  | .nil, .nil, _, _ => ⟨trivial, rfl⟩
  | .cons x _ xs, .cons x' _ xs', h, ha => by
      simp only [SimIdx] at h
      simp only [AgreeIdx] at ha
      obtain ⟨hs, hx, hxs⟩ := h
      obtain ⟨hxa', hxe, -⟩ := hx ha.1
      obtain ⟨hxsa', hxse⟩ := SimIdx.agree hxs ha.2
      simp only [observe] at hxe
      exact ⟨⟨hxa', hxsa'⟩, by simp only [Indices.eval, hs, hxe, hxse]⟩
  | .nil, .cons _ _ _, h, _ => h.elim
  | .cons _ _ _, .nil, h, _ => h.elim

/-! ## Congruences -/

section congr
variable {B : Bases} {R : Registry n} {ρ : Environment n}

/-- **The ite congruence on paths.** A branch needs to be simulated only
where the execution takes it. -/
theorem Sim.ite_congr_path {s : PTy} {c c' : Term n .bool} {t t' e e' : Term n s}
    (hc : Sim B R ρ c c') (ht : c.eval ρ = true → Sim B R ρ t t')
    (he : c.eval ρ = false → Sim B R ρ e e') :
    Sim B R ρ (.ite c t e) (.ite c' t' e') := by
  intro h
  simp only [Agree] at h
  obtain ⟨hca, hb⟩ := h
  obtain ⟨hca', hce, -⟩ := hc hca
  simp only [observe] at hce
  cases hcv : c.eval ρ
  · simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hb
    obtain ⟨hb', hv, hp⟩ := he hcv hb
    have hcv' : c'.eval ρ = false := hce ▸ hcv
    refine ⟨?_, ?_, ?_⟩
    · simp only [Agree, hcv', Bool.false_eq_true, ↓reduceIte]; exact ⟨hca', hb'⟩
    · simp only [Term.eval, hcv, hcv', Bool.false_eq_true, ↓reduceIte]; exact hv
    · cases s
      case ptr =>
        simp only [ProvLe, provAt_ite, hcv, hcv', Bool.false_eq_true, ↓reduceIte] at hp ⊢
        exact hp
      all_goals trivial
  · simp only [hcv, ↓reduceIte] at hb
    obtain ⟨hb', hv, hp⟩ := ht hcv hb
    have hcv' : c'.eval ρ = true := hce ▸ hcv
    refine ⟨?_, ?_, ?_⟩
    · simp only [Agree, hcv', ↓reduceIte]; exact ⟨hca', hb'⟩
    · simp only [Term.eval, hcv, hcv', ↓reduceIte]; exact hv
    · cases s
      case ptr =>
        simp only [ProvLe, provAt_ite, hcv, hcv', ↓reduceIte] at hp ⊢
        exact hp
      all_goals trivial

theorem Sim.ite_congr {s : PTy} {c c' : Term n .bool} {t t' e e' : Term n s}
    (hc : Sim B R ρ c c') (ht : Sim B R ρ t t') (he : Sim B R ρ e e') :
    Sim B R ρ (.ite c t e) (.ite c' t' e') :=
  Sim.ite_congr_path hc (fun _ => ht) (fun _ => he)

theorem Sim.select_congr {m m' : Term n .memory} {a a' : Term n .ptr}
    (hm : Sim B R ρ m m') (ha : Sim B R ρ a a') : Sim B R ρ (.select m a) (.select m' a') := by
  intro h
  simp only [Agree] at h
  obtain ⟨hma, haa, hin⟩ := h
  obtain ⟨hma', hme, -⟩ := hm hma
  obtain ⟨haa', hae, hap⟩ := ha haa
  simp only [observe] at hme hae
  exact ⟨⟨hma', haa', inObject_of_provLe hin hap hae⟩,
    by simp only [observe, Term.eval, hme, hae], trivial⟩

theorem Sim.store_congr {m m' : Term n .memory} {a a' : Term n .ptr} {v v' : Term n (.bv 8)}
    (hm : Sim B R ρ m m') (ha : Sim B R ρ a a') (hv : Sim B R ρ v v') :
    Sim B R ρ (.store m a v) (.store m' a' v') := by
  intro h
  simp only [Agree] at h
  obtain ⟨hma, haa, hva, hin⟩ := h
  obtain ⟨hma', hme, -⟩ := hm hma
  obtain ⟨haa', hae, hap⟩ := ha haa
  obtain ⟨hva', hve, -⟩ := hv hva
  simp only [observe] at hme hae hve
  exact ⟨⟨hma', haa', hva', inObject_of_provLe hin hap hae⟩,
    by simp only [observe, Term.eval, hme, hae, hve], trivial⟩

theorem Sim.unitOverlap_congr {p p' q q' : Term n .ptr}
    (hp : Sim B R ρ p p') (hq : Sim B R ρ q q') :
    Sim B R ρ (.unitOverlap p q) (.unitOverlap p' q') := by
  intro h
  simp only [Agree] at h
  obtain ⟨hpa, hqa, hinp, hinq⟩ := h
  obtain ⟨hpa', hpe, hpp⟩ := hp hpa
  obtain ⟨hqa', hqe, hqp⟩ := hq hqa
  simp only [observe] at hpe hqe
  exact ⟨⟨hpa', hqa', inObject_of_provLe hinp hpp hpe, inObject_of_provLe hinq hqp hqe⟩,
    by simp only [observe, Term.eval, Pointer.ptrEq, hpe, hqe], trivial⟩

/-- A node over the base (the indices are kept). -/
theorem Sim.index_congr {b b' : Term n .ptr} (xs : Indices n) (c k : Int) (f : IndexFlag)
    (hb : Sim B R ρ b b') : Sim B R ρ (.index b xs c k f) (.index b' xs c k f) := by
  intro h
  simp only [Agree] at h
  obtain ⟨hba, hxs⟩ := h
  obtain ⟨hba', hbe, hbp⟩ := hb hba
  simp only [observe] at hbe
  refine ⟨⟨hba', hxs⟩, by simp only [observe, Term.eval, Value.addr_add, hbe], ?_⟩
  simp only [ProvLe, provAt_index] at hbp ⊢
  exact hbp

theorem Sim.fromBits_congr {v v' : Term n (.bv n)} (hv : Sim B R ρ v v') :
    Sim B R ρ (.fromBits v) (.fromBits v') := by
  intro h
  simp only [Agree] at h
  obtain ⟨hva', hve, -⟩ := hv h
  simp only [observe] at hve
  exact ⟨hva', by simp only [observe, Term.eval, addr_fromRaw, hve],
    Or.inl (provAt_fromBits B ρ v')⟩

theorem Sim.toBits_congr {p p' : Term n .ptr} (hp : Sim B R ρ p p') :
    Sim B R ρ (.toBits p) (.toBits p') := by
  intro h
  simp only [Agree] at h
  obtain ⟨hpa', hpe, -⟩ := hp h
  simp only [observe] at hpe
  exact ⟨hpa', by simp only [observe, Term.eval, hpe], trivial⟩

theorem Sim.eq_congr {bits : Nat} {a a' b b' : Term n (.bv bits)}
    (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') : Sim B R ρ (.eq a b) (.eq a' b') := by
  intro h
  simp only [Agree] at h
  obtain ⟨haa', hae, -⟩ := ha h.1
  obtain ⟨hba', hbe, -⟩ := hb h.2
  simp only [observe] at hae hbe
  exact ⟨⟨haa', hba'⟩, by simp only [observe, Term.eval, hae, hbe], trivial⟩

theorem Sim.boolNot_congr {a a' : Term n .bool} (ha : Sim B R ρ a a') :
    Sim B R ρ (.boolNot a) (.boolNot a') := by
  intro h
  simp only [Agree] at h
  obtain ⟨haa', hae, -⟩ := ha h
  simp only [observe] at hae
  exact ⟨haa', by simp only [observe, Term.eval, hae], trivial⟩

/-- `and` with its short-circuit: an argument that decides the value is
reached alone. -/
theorem Sim.boolAnd_congr {a a' b b' : Term n .bool}
    (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') : Sim B R ρ (.boolAnd a b) (.boolAnd a' b') := by
  intro h
  simp only [Agree] at h
  refine ⟨?_, ?_, trivial⟩ <;> rcases h with ⟨haa, hba⟩ | ⟨haa, hav⟩ | ⟨hba, hbv⟩
  · exact Or.inl ⟨(ha haa).1, (hb hba).1⟩
  · exact Or.inr (Or.inl ⟨(ha haa).1, (show a.eval ρ = a'.eval ρ from (ha haa).2.1) ▸ hav⟩)
  · exact Or.inr (Or.inr ⟨(hb hba).1, (show b.eval ρ = b'.eval ρ from (hb hba).2.1) ▸ hbv⟩)
  · have e1 := (ha haa).2.1; have e2 := (hb hba).2.1
    simp only [observe] at e1 e2
    simp only [observe, Term.eval, e1, e2]
  · have e1 := (ha haa).2.1
    simp only [observe] at e1
    simp only [observe, Term.eval, ← e1, hav, Bool.false_and]
  · have e2 := (hb hba).2.1
    simp only [observe] at e2
    simp only [observe, Term.eval, ← e2, hbv, Bool.and_false]

/-- `or` with its short-circuit. -/
theorem Sim.boolOr_congr {a a' b b' : Term n .bool}
    (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') : Sim B R ρ (.boolOr a b) (.boolOr a' b') := by
  intro h
  simp only [Agree] at h
  refine ⟨?_, ?_, trivial⟩ <;> rcases h with ⟨haa, hba⟩ | ⟨haa, hav⟩ | ⟨hba, hbv⟩
  · exact Or.inl ⟨(ha haa).1, (hb hba).1⟩
  · exact Or.inr (Or.inl ⟨(ha haa).1, (show a.eval ρ = a'.eval ρ from (ha haa).2.1) ▸ hav⟩)
  · exact Or.inr (Or.inr ⟨(hb hba).1, (show b.eval ρ = b'.eval ρ from (hb hba).2.1) ▸ hbv⟩)
  · have e1 := (ha haa).2.1; have e2 := (hb hba).2.1
    simp only [observe] at e1 e2
    simp only [observe, Term.eval, e1, e2]
  · have e1 := (ha haa).2.1
    simp only [observe] at e1
    simp only [observe, Term.eval, ← e1, hav, Bool.true_or]
  · have e2 := (hb hba).2.1
    simp only [observe] at e2
    simp only [observe, Term.eval, ← e2, hbv, Bool.or_true]

/-- **`=>` on its path.** When the antecedent `a` agrees, the consequent needs
to be simulated only where `a` is true: where `a` is false both sides are
true and agree through `a`. Without `Agree a` this fails: `Agree (a => b)`
may hold through `b` alone (`b` true), and a step on `b` valid only where
`a` is true may break it where `a` is false. -/
theorem Sim.boolImpl_congr_path {a b b' : Term n .bool} (ha : Agree B R ρ a)
    (hb : a.eval ρ = true → Sim B R ρ b b') : Sim B R ρ (.boolImpl a b) (.boolImpl a b') := by
  intro h
  cases hav : a.eval ρ
  · refine ⟨Or.inr (Or.inl ⟨ha, hav⟩), ?_, trivial⟩
    simp only [observe, Term.eval, hav, Bool.not_false, Bool.true_or]
  · have hba : Agree B R ρ b := by
      simp only [Agree] at h
      rcases h with ⟨-, hba⟩ | ⟨-, hf⟩ | ⟨hba, -⟩
      · exact hba
      · rw [hav] at hf; cases hf
      · exact hba
    obtain ⟨hba', hbe, -⟩ := hb hav hba
    simp only [observe] at hbe
    exact ⟨Or.inl ⟨ha, hba'⟩, by simp only [observe, Term.eval, hbe], trivial⟩

/-- **`and` on its path.** When the first conjunct `a` agrees, the second
needs to be simulated only where `a` is true. -/
theorem Sim.boolAnd_congr_path {a b b' : Term n .bool} (ha : Agree B R ρ a)
    (hb : a.eval ρ = true → Sim B R ρ b b') : Sim B R ρ (.boolAnd a b) (.boolAnd a b') := by
  intro h
  cases hav : a.eval ρ
  · refine ⟨Or.inr (Or.inl ⟨ha, hav⟩), ?_, trivial⟩
    simp only [observe, Term.eval, hav, Bool.false_and]
  · have hba : Agree B R ρ b := by
      simp only [Agree] at h
      rcases h with ⟨-, hba⟩ | ⟨-, hf⟩ | ⟨hba, -⟩
      · exact hba
      · rw [hav] at hf; cases hf
      · exact hba
    obtain ⟨hba', hbe, -⟩ := hb hav hba
    simp only [observe] at hbe
    exact ⟨Or.inl ⟨ha, hba'⟩, by simp only [observe, Term.eval, hbe], trivial⟩

/-- `=>` with its short-circuit. -/
theorem Sim.boolImpl_congr {a a' b b' : Term n .bool}
    (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.boolImpl a b) (.boolImpl a' b') := by
  intro h
  simp only [Agree] at h
  refine ⟨?_, ?_, trivial⟩ <;> rcases h with ⟨haa, hba⟩ | ⟨haa, hav⟩ | ⟨hba, hbv⟩
  · exact Or.inl ⟨(ha haa).1, (hb hba).1⟩
  · exact Or.inr (Or.inl ⟨(ha haa).1, (show a.eval ρ = a'.eval ρ from (ha haa).2.1) ▸ hav⟩)
  · exact Or.inr (Or.inr ⟨(hb hba).1, (show b.eval ρ = b'.eval ρ from (hb hba).2.1) ▸ hbv⟩)
  · have e1 := (ha haa).2.1; have e2 := (hb hba).2.1
    simp only [observe] at e1 e2
    simp only [observe, Term.eval, e1, e2]
  · have e1 := (ha haa).2.1
    simp only [observe] at e1
    simp only [observe, Term.eval, ← e1, hav, Bool.not_false, Bool.true_or]
  · have e2 := (hb hba).2.1
    simp only [observe] at e2
    simp only [observe, Term.eval, ← e2, hbv, Bool.or_true]

/-! ### Scalar, Boolean and address operators

Every operator here reaches all its arguments (`Agree` is the conjunction of
theirs), its value is a function of their observed values (a pointer
argument through its address), and its sort is not the pointer sort, or (for
`fromInt`) its result has no provenance. -/

/-- The congruence of a two-argument operator of this kind. -/
local macro "sim_congr2" ha:term:max hb:term:max : tactic => `(tactic| (
  intro h
  simp only [Agree] at h
  obtain ⟨haa', hae, -⟩ := $ha h.1
  obtain ⟨hba', hbe, -⟩ := $hb h.2
  simp only [observe] at hae hbe
  exact ⟨⟨haa', hba'⟩, by simp only [observe, Term.eval, Pointer.ptrEq, hae, hbe], trivial⟩))

/-- The congruence of a one-argument operator of this kind. -/
local macro "sim_congr1" ha:term:max : tactic => `(tactic| (
  intro h
  simp only [Agree] at h
  obtain ⟨haa', hae, -⟩ := $ha h
  simp only [observe] at hae
  exact ⟨haa', by simp only [observe, Term.eval, hae], trivial⟩))

section scalar
variable {bits : Nat} {a a' b b' : Term n (.bv bits)}

theorem Sim.ult_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.ult a b) (.ult a' b') := by sim_congr2 ha hb
theorem Sim.add_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.add a b) (.add a' b') := by sim_congr2 ha hb
theorem Sim.sub_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.sub a b) (.sub a' b') := by sim_congr2 ha hb
theorem Sim.mul_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.mul a b) (.mul a' b') := by sim_congr2 ha hb
theorem Sim.udiv_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.udiv a b) (.udiv a' b') := by sim_congr2 ha hb
theorem Sim.sdiv_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.sdiv a b) (.sdiv a' b') := by sim_congr2 ha hb
theorem Sim.urem_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.urem a b) (.urem a' b') := by sim_congr2 ha hb
theorem Sim.srem_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.srem a b) (.srem a' b') := by sim_congr2 ha hb
theorem Sim.bvAnd_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.bvAnd a b) (.bvAnd a' b') := by sim_congr2 ha hb
theorem Sim.bvOr_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.bvOr a b) (.bvOr a' b') := by sim_congr2 ha hb
theorem Sim.bvXor_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.bvXor a b) (.bvXor a' b') := by sim_congr2 ha hb
theorem Sim.shl_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.shl a b) (.shl a' b') := by sim_congr2 ha hb
theorem Sim.lshr_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.lshr a b) (.lshr a' b') := by sim_congr2 ha hb
theorem Sim.ashr_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.ashr a b) (.ashr a' b') := by sim_congr2 ha hb
theorem Sim.ne_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.ne a b) (.ne a' b') := by sim_congr2 ha hb
theorem Sim.ule_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.ule a b) (.ule a' b') := by sim_congr2 ha hb
theorem Sim.ugt_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.ugt a b) (.ugt a' b') := by sim_congr2 ha hb
theorem Sim.uge_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.uge a b) (.uge a' b') := by sim_congr2 ha hb
theorem Sim.slt_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.slt a b) (.slt a' b') := by sim_congr2 ha hb
theorem Sim.sle_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.sle a b) (.sle a' b') := by sim_congr2 ha hb
theorem Sim.sgt_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.sgt a b) (.sgt a' b') := by sim_congr2 ha hb
theorem Sim.sge_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.sge a b) (.sge a' b') := by sim_congr2 ha hb
theorem Sim.umulNoOverflow_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.umulNoOverflow a b) (.umulNoOverflow a' b') := by sim_congr2 ha hb
theorem Sim.smulNoOverflow_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.smulNoOverflow a b) (.smulNoOverflow a' b') := by sim_congr2 ha hb
theorem Sim.smulNoUnderflow_congr (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.smulNoUnderflow a b) (.smulNoUnderflow a' b') := by sim_congr2 ha hb
theorem Sim.sext_congr (k : Nat) (ha : Sim B R ρ a a') :
    Sim B R ρ (.sext k a) (.sext k a') := by sim_congr1 ha
theorem Sim.zext_congr (k : Nat) (ha : Sim B R ρ a a') :
    Sim B R ρ (.zext k a) (.zext k a') := by sim_congr1 ha
theorem Sim.extract_congr (start len : Nat) (ha : Sim B R ρ a a') :
    Sim B R ρ (.extract start len a) (.extract start len a') := by sim_congr1 ha
theorem Sim.cast_congr {bits' : Nat} (h : bits = bits') (ha : Sim B R ρ a a') :
    Sim B R ρ (.cast h a) (.cast h a') := by sim_congr1 ha

end scalar

theorem Sim.concat_congr {hi lo : Nat} {a a' : Term n (.bv hi)} {b b' : Term n (.bv lo)}
    (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') : Sim B R ρ (.concat a b) (.concat a' b') := by
  sim_congr2 ha hb

theorem Sim.boolEq_congr {a a' b b' : Term n .bool} (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.boolEq a b) (.boolEq a' b') := by sim_congr2 ha hb
theorem Sim.boolNe_congr {a a' b b' : Term n .bool} (ha : Sim B R ρ a a') (hb : Sim B R ρ b b') :
    Sim B R ρ (.boolNe a b) (.boolNe a' b') := by sim_congr2 ha hb

theorem Sim.ptrEq_congr {p p' q q' : Term n .ptr} (hp : Sim B R ρ p p') (hq : Sim B R ρ q q') :
    Sim B R ρ (.ptrEq p q) (.ptrEq p' q') := by sim_congr2 hp hq
theorem Sim.diff_congr {p p' q q' : Term n .ptr} (hp : Sim B R ρ p p') (hq : Sim B R ρ q q') :
    Sim B R ρ (.diff p q) (.diff p' q') := by sim_congr2 hp hq
theorem Sim.addr_congr {p p' : Term n .ptr} (hp : Sim B R ρ p p') :
    Sim B R ρ (.addr p) (.addr p') := by sim_congr1 hp
theorem Sim.toInt_congr {p p' : Term n .ptr} (hp : Sim B R ρ p p') :
    Sim B R ρ (.toInt p) (.toInt p') := by sim_congr1 hp

theorem Sim.fromInt_congr {v v' : Term n (.bv n)} (hv : Sim B R ρ v v') :
    Sim B R ρ (.fromInt v) (.fromInt v') := by
  intro h
  simp only [Agree] at h
  obtain ⟨hva', hve, -⟩ := hv h
  simp only [observe] at hve
  exact ⟨hva', by simp only [observe, Term.eval, addr_fromRaw, hve],
    Or.inl (provAt_fromInt B ρ v')⟩

theorem Sim.constMem_congr {v v' : Term n (.bv 8)} (hv : Sim B R ρ v v') :
    Sim B R ρ (.constMem v) (.constMem v') := by sim_congr1 hv

/-! ### Nodes and offsets over their indices -/

/-- A node over its indices (the base is kept; with `Sim.index_congr` and
`Sim.trans`, a node over both). -/
theorem Sim.indexIdx_congr (b : Term n .ptr) {xs xs' : Indices n} (c k : Int) (f : IndexFlag)
    (hxs : SimIdx B R ρ xs xs') : Sim B R ρ (.index b xs c k f) (.index b xs' c k f) := by
  intro h
  simp only [Agree] at h
  obtain ⟨hba, hxa⟩ := h
  obtain ⟨hxa', hxe⟩ := hxs.agree hxa
  refine ⟨⟨hba, hxa'⟩, by simp only [observe, Term.eval, hxe], ?_⟩
  simp only [ProvLe, provAt_index, or_true]

theorem Sim.offset_congr {xs xs' : Indices n} (c k : Int) (hxs : SimIdx B R ρ xs xs') :
    Sim B R ρ (.offset xs c k) (.offset xs' c k) := by
  intro h
  simp only [Agree] at h
  obtain ⟨hxa', hxe⟩ := hxs.agree h
  exact ⟨hxa', by simp only [observe, Term.eval, hxe], trivial⟩

/-! ### Wide accesses, range operations and store-maps

The footprint of the access moves with the address and the length; the
footprint transfer (`inObjectOn_of_provLe`) keeps it in the object. -/

theorem Sim.wselect_congr (w : Width n) {m m' : Term n .memory} {a a' : Term n .ptr} (al : Nat)
    (hm : Sim B R ρ m m') (ha : Sim B R ρ a a') :
    Sim B R ρ (.wselect w m a al) (.wselect w m' a' al) := by
  intro h
  simp only [Agree] at h
  obtain ⟨hma, haa, hin⟩ := h
  obtain ⟨hma', hme, -⟩ := hm hma
  obtain ⟨haa', hae, hap⟩ := ha haa
  simp only [observe] at hme hae
  exact ⟨⟨hma', haa', inObjectOn_of_provLe hin hap (fun X hX => by rwa [hae])⟩,
    by simp only [observe, Term.eval, hme, hae], trivial⟩

theorem Sim.wstore_congr (w : Width n) {m m' : Term n .memory} {a a' : Term n .ptr}
    {v v' : Term n (.bv (8 * w.bytes))} (al : Nat)
    (hm : Sim B R ρ m m') (ha : Sim B R ρ a a') (hv : Sim B R ρ v v') :
    Sim B R ρ (.wstore w m a v al) (.wstore w m' a' v' al) := by
  intro h
  simp only [Agree] at h
  obtain ⟨hma, haa, hva, hin⟩ := h
  obtain ⟨hma', hme, -⟩ := hm hma
  obtain ⟨haa', hae, hap⟩ := ha haa
  obtain ⟨hva', hve, -⟩ := hv hva
  simp only [observe] at hme hae hve
  exact ⟨⟨hma', haa', hva', inObjectOn_of_provLe hin hap (fun X hX => by rwa [hae])⟩,
    by simp only [observe, Term.eval, hme, hae, hve], trivial⟩

theorem Sim.mset_congr {m m' : Term n .memory} {d d' : Term n .ptr} {l l' : Term n (.bv n)}
    {v v' : Term n (.bv 8)} (hm : Sim B R ρ m m') (hd : Sim B R ρ d d') (hl : Sim B R ρ l l')
    (hv : Sim B R ρ v v') : Sim B R ρ (.mset m d l v) (.mset m' d' l' v') := by
  intro h
  simp only [Agree] at h
  obtain ⟨hma, hda, hla, hva, hin⟩ := h
  obtain ⟨hma', hme, -⟩ := hm hma
  obtain ⟨hda', hde, hdp⟩ := hd hda
  obtain ⟨hla', hle, -⟩ := hl hla
  obtain ⟨hva', hve, -⟩ := hv hva
  simp only [observe] at hme hde hle hve
  exact ⟨⟨hma', hda', hla', hva', inObjectOn_of_provLe hin hdp (fun X hX => by rwa [hde, hle])⟩,
    by simp only [observe, Term.eval, hme, hde, hle, hve], trivial⟩

theorem Sim.mcopy_congr {md md' ms ms' : Term n .memory} {d d' src src' : Term n .ptr}
    {l l' : Term n (.bv n)} (hmd : Sim B R ρ md md') (hms : Sim B R ρ ms ms')
    (hd : Sim B R ρ d d') (hsrc : Sim B R ρ src src') (hl : Sim B R ρ l l') :
    Sim B R ρ (.mcopy md ms d src l) (.mcopy md' ms' d' src' l') := by
  intro h
  simp only [Agree] at h
  obtain ⟨hmda, hmsa, hda, hsa, hla, hind, hins⟩ := h
  obtain ⟨hmda', hmde, -⟩ := hmd hmda
  obtain ⟨hmsa', hmse, -⟩ := hms hmsa
  obtain ⟨hda', hde, hdp⟩ := hd hda
  obtain ⟨hsa', hse, hsp⟩ := hsrc hsa
  obtain ⟨hla', hle, -⟩ := hl hla
  simp only [observe] at hmde hmse hde hse hle
  exact ⟨⟨hmda', hmsa', hda', hsa', hla',
      inObjectOn_of_provLe hind hdp (fun X hX => by rwa [hde, hle]),
      inObjectOn_of_provLe hins hsp (fun X hX => by rwa [hse, hle])⟩,
    by simp only [observe, Term.eval, hmde, hmse, hde, hse, hle], trivial⟩

theorem Sim.mhavoc_congr {m m' hv hv' : Term n .memory} {d d' : Term n .ptr}
    {l l' : Term n (.bv n)} (hm : Sim B R ρ m m') (hh : Sim B R ρ hv hv') (hd : Sim B R ρ d d')
    (hl : Sim B R ρ l l') : Sim B R ρ (.mhavoc m hv d l) (.mhavoc m' hv' d' l') := by
  intro h
  simp only [Agree] at h
  obtain ⟨hma, hha, hda, hla, hin⟩ := h
  obtain ⟨hma', hme, -⟩ := hm hma
  obtain ⟨hha', hhe, -⟩ := hh hha
  obtain ⟨hda', hde, hdp⟩ := hd hda
  obtain ⟨hla', hle, -⟩ := hl hla
  simp only [observe] at hme hhe hde hle
  exact ⟨⟨hma', hha', hda', hla', inObjectOn_of_provLe hin hdp (fun X hX => by rwa [hde, hle])⟩,
    by simp only [observe, Term.eval, hme, hhe, hde, hle], trivial⟩

theorem Sim.mfill_congr {m m' : Term n .memory} {d d' : Term n .ptr} (data : List Byte)
    (hm : Sim B R ρ m m') (hd : Sim B R ρ d d') :
    Sim B R ρ (.mfill m d data) (.mfill m' d' data) := by
  intro h
  simp only [Agree] at h
  obtain ⟨hma, hda, hin⟩ := h
  obtain ⟨hma', hme, -⟩ := hm hma
  obtain ⟨hda', hde, hdp⟩ := hd hda
  simp only [observe] at hme hde
  exact ⟨⟨hma', hda', inObjectOn_of_provLe hin hdp (fun X hX => by rwa [hde])⟩,
    by simp only [observe, Term.eval, hme, hde], trivial⟩

theorem Sim.smap_congr {m m' : Term n .memory} {b b' : Term n .ptr} {es es' : Entries n}
    (hm : Sim B R ρ m m') (hb : Sim B R ρ b b') (hes : SimEnt B R ρ es es') :
    Sim B R ρ (.smap m b es) (.smap m' b' es') := by
  intro h
  simp only [Agree] at h
  obtain ⟨hma, hba, hea, hin⟩ := h
  obtain ⟨hma', hme, -⟩ := hm hma
  obtain ⟨hba', hbe, hbp⟩ := hb hba
  obtain ⟨hea', hee⟩ := hes.agree hea
  simp only [observe] at hme hbe
  refine ⟨⟨hma', hba', hea', inObjectOn_of_provLe hin hbp (fun X hX => ?_)⟩, ?_, trivial⟩
  · simp only [entFp] at hX ⊢
    rw [hbe]
    exact hes.entHit _ hX
  · simp only [observe, Term.eval, hme, hbe, hee]

end congr

/-! ## Entry lemmas -/

/-- **An object-semantics step is a simulation.** On a layout whose owner
map owns the registered objects, if `x` and `y` have the same object value in
the O model `ρ` induces (where `x` agrees) and `Agree` of `x` gives `Agree`
of `y`, then `y` simulates `x` in `ρ`: the observed values are equal by
`bridge` at both ends, and so are the provenances (`PtrProv`). -/
theorem sim_of_O {B : Bases} {R : Registry n} {own : Address n → Key} (hown : OwnsViews B R own)
    {ρ : Environment n} {s : PTy} {x y : Term n s}
    (hO : Agree B R ρ x → evalO B own (EnvO.lift ρ) x = evalO B own (EnvO.lift ρ) y)
    (hA : Agree B R ρ x → Agree B R ρ y) : Sim B R ρ x y := by
  intro hx
  have hy := hA hx
  obtain ⟨ex, px⟩ := bridge_aux hown (EnvO.lift ρ) (fun _ => rfl) x hx
  obtain ⟨ey, py⟩ := bridge_aux hown (EnvO.lift ρ) (fun _ => rfl) y hy
  replace ex : projO own s (evalO B own (EnvO.lift ρ) x) = x.eval ρ := ex
  replace ey : projO own s (evalO B own (EnvO.lift ρ) y) = y.eval ρ := ey
  have hxy := hO hx
  refine ⟨hy, ?_, ?_⟩
  · have : x.eval ρ = y.eval ρ := by
      rw [← ex, ← ey, hxy]
    rw [this]
  · cases s
    case ptr =>
      simp only [PtrProv] at px py
      replace px : (evalO B own (EnvO.lift ρ) x).2 = provAt B ρ x := px
      replace py : (evalO B own (EnvO.lift ρ) y).2 = provAt B ρ y := py
      simp only [ProvLe]
      refine Or.inr ?_
      rw [← py, ← px, hxy]
    all_goals trivial

/-- **A flat step is a simulation** where it holds (`Term.ObsEquiv` under a
premise `P` that holds at `ρ`), keeps `Agree` and gains no provenance. -/
theorem sim_of_F {B : Bases} {R : Registry n} {P : Environment n → Prop} {ρ : Environment n}
    {s : PTy} {x y : Term n s} (hF : Term.ObsEquiv P x y) (hP : P ρ)
    (hA : Agree B R ρ x → Agree B R ρ y) (hL : Agree B R ρ x → ProvLe B ρ x y) :
    Sim B R ρ x y :=
  fun hx => ⟨hA hx, hF ρ hP, hL hx⟩

/-! ## Rules as simulations -/

section rules
variable {B : Bases} {R : Registry n} {own : Address n → Key}

/-- `row_O` (ROW with the cell compare) as a simulation. -/
theorem sim_row_O (hown : OwnsViews B R own) (ρ : Environment n) (m : Term n .memory)
    (p q : Term n .ptr) (v : Term n (.bv 8)) :
    Sim B R ρ (.select (.store m p v) q) (.ite (.unitOverlap p q) v (.select m q)) := by
  refine sim_of_O hown (fun _ => row_O B own _ m p q v) ?_
  intro h
  simp only [Agree] at h ⊢
  obtain ⟨⟨hm, hp, hv, hinp⟩, hq, hinq⟩ := h
  refine ⟨⟨hp, hq, hinp, hinq⟩, ?_⟩
  split
  · exact hv
  · exact ⟨hm, hq, hinq⟩

/-- `row_skip_O` (a read skips a store on another object) as a simulation. -/
theorem sim_row_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (m : Term n .memory)
    (p q : Term n .ptr) (v : Term n (.bv 8)) (kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    Sim B R ρ (.select (.store m p v) q) (.select m q) := by
  refine sim_of_O hown (fun _ => row_skip_O B own _ m p q v kp kq hp hq hpq) ?_
  intro h
  simp only [Agree] at h ⊢
  exact ⟨h.1.1, h.2.1, h.2.2⟩

/-- `Term.row_hit` as a simulation, where the two addresses are equal. -/
theorem sim_row_hit (ρ : Environment n) (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv 8)) (hpq : (p.eval ρ).addr = (q.eval ρ).addr) :
    Sim B R ρ (.select (.store m p v) q) v := by
  refine sim_of_F (Term.row_hit m p q v) hpq ?_ (fun _ => trivial)
  intro h
  simp only [Agree] at h
  exact h.1.2.2.1

/-- `row.ite` (a read over a memory ite reads the branch on its path) as a
simulation. -/
theorem sim_row_ite (ρ : Environment n) (c : Term n .bool) (m₁ m₂ : Term n .memory)
    (q : Term n .ptr) :
    Sim B R ρ (.select (.ite c m₁ m₂) q) (.ite c (.select m₁ q) (.select m₂ q)) := by
  have hF : Term.ObsEquiv (fun _ => True) (.select (.ite c m₁ m₂) q)
      (.ite c (.select m₁ q) (.select m₂ q)) := by
    intro ρ _
    cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]
  refine sim_of_F hF trivial ?_ (fun _ => trivial)
  intro h
  simp only [Agree] at h ⊢
  obtain ⟨⟨hc, hb⟩, hq, hin⟩ := h
  refine ⟨hc, ?_⟩
  split
  · rename_i hcv; simp only [hcv, ↓reduceIte] at hb; exact ⟨hb, hq, hin⟩
  · rename_i hcv; simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hb; exact ⟨hb, hq, hin⟩

/-- `wide.ite` (a wide read over a memory ite reads the branch on its path;
`SeaM.RangeDerivation.wide_ite`) as a simulation. -/
theorem sim_wide_ite (ρ : Environment n) (r : Width n) (c : Term n .bool)
    (m₁ m₂ : Term n .memory) (q : Term n .ptr) (al : Nat) :
    Sim B R ρ (.wselect r (.ite c m₁ m₂) q al)
      (.ite c (.wselect r m₁ q al) (.wselect r m₂ q al)) := by
  have hF : Term.ObsEquiv (fun _ => True) (.wselect r (.ite c m₁ m₂) q al)
      (.ite c (.wselect r m₁ q al) (.wselect r m₂ q al)) := by
    intro ρ _
    cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]
  refine sim_of_F hF trivial ?_ (fun _ => trivial)
  intro h
  simp only [Agree] at h ⊢
  obtain ⟨⟨hc, hb⟩, hq, hin⟩ := h
  refine ⟨hc, ?_⟩
  split
  · rename_i hcv; simp only [hcv, ↓reduceIte] at hb; exact ⟨hb, hq, hin⟩
  · rename_i hcv; simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hb; exact ⟨hb, hq, hin⟩

/-- `ptr.load-resolve` backwards, losing the provenance (`p` to
`from_bits(to_bits(p))`): a simulation with no premise. -/
theorem sim_loadLose (ρ : Environment n) (p : Term n .ptr) :
    Sim B R ρ p (.fromBits (.toBits p)) :=
  sim_of_F (Term.load_resolve p).symm trivial (fun h => by simpa only [Agree] using h)
    (fun _ => Or.inl (provAt_fromBits B ρ _))

/-- `ptr.load-resolve` forwards (`from_bits(to_bits(p))` to `p`, gaining
`p`'s provenance), as the address of a read: a simulation where `p` lies in
the object of its provenance. -/
theorem sim_loadGain_select (hown : OwnsViews B R own) (ρ : Environment n) (m : Term n .memory)
    (p : Term n .ptr) (hin : InObject B R ρ p) :
    Sim B R ρ (.select m (.fromBits (.toBits p))) (.select m p) := by
  refine sim_of_O hown (fun h => ?_) (fun h => ?_)
  · simp only [Agree] at h
    exact select_loadResolve_of_inObject hown (EnvO.lift ρ) (fun _ => rfl) m p h.2.1 hin
  · simp only [Agree] at h ⊢
    exact ⟨h.1, h.2.1, hin⟩

/-- `ptr.load-resolve` forwards as the address of a store. -/
theorem sim_loadGain_store (hown : OwnsViews B R own) (ρ : Environment n) (m : Term n .memory)
    (p : Term n .ptr) (v : Term n (.bv 8)) (hin : InObject B R ρ p) :
    Sim B R ρ (.store m (.fromBits (.toBits p)) v) (.store m p v) := by
  refine sim_of_O hown (fun h => ?_) (fun h => ?_)
  · simp only [Agree] at h
    exact store_loadResolve_of_inObject hown (EnvO.lift ρ) (fun _ => rfl) m p v h.2.1 hin
  · simp only [Agree] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, hin⟩

/-- `ptr.load-resolve` forwards as the first operand of the cell compare. -/
theorem sim_loadGain_overlap (hown : OwnsViews B R own) (ρ : Environment n) (p q : Term n .ptr)
    (hin : InObject B R ρ p) :
    Sim B R ρ (.unitOverlap (.fromBits (.toBits p)) q) (.unitOverlap p q) := by
  refine sim_of_O hown (fun h => ?_) (fun h => ?_)
  · simp only [Agree] at h
    exact (unitOverlap_loadResolve_O B own (EnvO.lift ρ) p q
      (loadResolve_cell_of_inObject hown (EnvO.lift ρ) (fun _ => rfl) p h.1 hin)).1
  · simp only [Agree] at h ⊢
    exact ⟨h.1, h.2.1, hin, h.2.2.2⟩

/-- `ptr.load-resolve` forwards as the second operand of the cell compare. -/
theorem sim_loadGain_overlap₂ (hown : OwnsViews B R own) (ρ : Environment n) (p q : Term n .ptr)
    (hin : InObject B R ρ p) :
    Sim B R ρ (.unitOverlap q (.fromBits (.toBits p))) (.unitOverlap q p) := by
  refine sim_of_O hown (fun h => ?_) (fun h => ?_)
  · simp only [Agree] at h
    exact (unitOverlap_loadResolve_O B own (EnvO.lift ρ) p q
      (loadResolve_cell_of_inObject hown (EnvO.lift ρ) (fun _ => rfl) p h.2.1 hin)).2
  · simp only [Agree] at h ⊢
    exact ⟨h.1, h.2.1, h.2.2.1, hin⟩

end rules

/-! ## The cross-object rules on wide, range and store-map accesses

Each rule of `SeaM.Object.Rules` is a simulation (`sim_of_O`): its sides are
equal in the object semantics, and `Agree` of the left side gives `Agree` of
the right side (a skip drops the write and its footprint; a commute permutes
the two writes, each with its own footprint, which does not move). -/

section objrules
variable {B : Bases} {R : Registry n} {own : Address n → Key}

/-- `wide_skip_O` (`wide.skip` across objects) as a simulation. -/
theorem sim_wide_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (w r : Width n)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv (8 * w.bytes))) (wal ral kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    Sim B R ρ (.wselect r (.wstore w m p v wal) q ral) (.wselect r m q ral) :=
  sim_of_O hown (fun _ => wide_skip_O B own _ w r m p q v wal ral kp kq hp hq hpq)
    (fun h => by simp only [Agree] at h ⊢; exact ⟨h.1.1, h.2⟩)

/-- `select_wstore_skip_O` (a byte read skips a wide store through another
object) as a simulation. -/
theorem sim_select_wstore_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (w : Width n)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv (8 * w.bytes))) (wal kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    Sim B R ρ (.select (.wstore w m p v wal) q) (.select m q) :=
  sim_of_O hown (fun _ => select_wstore_skip_O B own _ w m p q v wal kp kq hp hq hpq)
    (fun h => by simp only [Agree] at h ⊢; exact ⟨h.1.1, h.2⟩)

/-- `wselect_store_skip_O` (a wide read skips a byte store through another
object) as a simulation. -/
theorem sim_wselect_store_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (r : Width n)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) (ral kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    Sim B R ρ (.wselect r (.store m p v) q ral) (.wselect r m q ral) :=
  sim_of_O hown (fun _ => wselect_store_skip_O B own _ r m p q v ral kp kq hp hq hpq)
    (fun h => by simp only [Agree] at h ⊢; exact ⟨h.1.1, h.2⟩)

/-- `smap_skip_O` (`row.smap-skip` across objects) as a simulation. -/
theorem sim_smap_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (m : Term n .memory)
    (b q : Term n .ptr) (es : Entries n) (kb kq : Nat)
    (hb : provO B b = some kb) (hq : provO B q = some kq) (hbq : kb ≠ kq) :
    Sim B R ρ (.select (.smap m b es) q) (.select m q) :=
  sim_of_O hown (fun _ => smap_skip_O B own _ m b q es kb kq hb hq hbq)
    (fun h => by simp only [Agree] at h ⊢; exact ⟨h.1.1, h.2⟩)

/-- `wselect_smap_skip_O` (`wide.smap-skip` across objects) as a simulation. -/
theorem sim_wselect_smap_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (r : Width n)
    (m : Term n .memory) (b q : Term n .ptr) (es : Entries n) (ral kb kq : Nat)
    (hb : provO B b = some kb) (hq : provO B q = some kq) (hbq : kb ≠ kq) :
    Sim B R ρ (.wselect r (.smap m b es) q ral) (.wselect r m q ral) :=
  sim_of_O hown (fun _ => wselect_smap_skip_O B own _ r m b q es ral kb kq hb hq hbq)
    (fun h => by simp only [Agree] at h ⊢; exact ⟨h.1.1, h.2⟩)

/-- `mfill_skip_O` (`row.mfill-skip-disjoint` across objects) as a
simulation. -/
theorem sim_mfill_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (m : Term n .memory)
    (d q : Term n .ptr) (data : List Byte) (kd kq : Nat)
    (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    Sim B R ρ (.select (.mfill m d data) q) (.select m q) :=
  sim_of_O hown (fun _ => mfill_skip_O B own _ m d q data kd kq hd hq hdq)
    (fun h => by simp only [Agree] at h ⊢; exact ⟨h.1.1, h.2⟩)

/-- `wselect_mfill_skip_O` (`wide.mfill-skip-disjoint` across objects) as a
simulation. -/
theorem sim_wselect_mfill_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (r : Width n)
    (m : Term n .memory) (d q : Term n .ptr) (data : List Byte) (ral kd kq : Nat)
    (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    Sim B R ρ (.wselect r (.mfill m d data) q ral) (.wselect r m q ral) :=
  sim_of_O hown (fun _ => wselect_mfill_skip_O B own _ r m d q data ral kd kq hd hq hdq)
    (fun h => by simp only [Agree] at h ⊢; exact ⟨h.1.1, h.2⟩)

/-- `mset_skip_O` (`row.mset-skip` across objects) as a simulation. -/
theorem sim_mset_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (m : Term n .memory)
    (d q : Term n .ptr) (l : Term n (.bv n)) (v : Term n (.bv 8)) (kd kq : Nat)
    (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    Sim B R ρ (.select (.mset m d l v) q) (.select m q) :=
  sim_of_O hown (fun _ => mset_skip_O B own _ m d q l v kd kq hd hq hdq)
    (fun h => by simp only [Agree] at h ⊢; exact ⟨h.1.1, h.2⟩)

/-- `mcopy_skip_O` (`row.mcopy-skip` across objects) as a simulation. -/
theorem sim_mcopy_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (md ms : Term n .memory)
    (d src q : Term n .ptr) (l : Term n (.bv n)) (kd kq : Nat)
    (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    Sim B R ρ (.select (.mcopy md ms d src l) q) (.select md q) :=
  sim_of_O hown (fun _ => mcopy_skip_O B own _ md ms d src q l kd kq hd hq hdq)
    (fun h => by simp only [Agree] at h ⊢; exact ⟨h.1.1, h.2⟩)

/-- `mhavoc_skip_O` (`row.mhavoc-skip` across objects) as a simulation. -/
theorem sim_mhavoc_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (m h : Term n .memory)
    (d q : Term n .ptr) (l : Term n (.bv n)) (kd kq : Nat)
    (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    Sim B R ρ (.select (.mhavoc m h d l) q) (.select m q) :=
  sim_of_O hown (fun _ => mhavoc_skip_O B own _ m h d q l kd kq hd hq hdq)
    (fun h => by simp only [Agree] at h ⊢; exact ⟨h.1.1, h.2⟩)

/-- `wselect_mset_skip_O` (`wide.memop-skip` across objects, a set) as a
simulation. -/
theorem sim_wselect_mset_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (r : Width n)
    (m : Term n .memory) (d q : Term n .ptr) (l : Term n (.bv n)) (v : Term n (.bv 8))
    (ral kd kq : Nat) (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    Sim B R ρ (.wselect r (.mset m d l v) q ral) (.wselect r m q ral) :=
  sim_of_O hown (fun _ => wselect_mset_skip_O B own _ r m d q l v ral kd kq hd hq hdq)
    (fun h => by simp only [Agree] at h ⊢; exact ⟨h.1.1, h.2⟩)

/-- `wselect_mcopy_skip_O` (`wide.memop-skip` across objects, a copy) as a
simulation. -/
theorem sim_wselect_mcopy_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (r : Width n)
    (md ms : Term n .memory) (d src q : Term n .ptr) (l : Term n (.bv n)) (ral kd kq : Nat)
    (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    Sim B R ρ (.wselect r (.mcopy md ms d src l) q ral) (.wselect r md q ral) :=
  sim_of_O hown (fun _ => wselect_mcopy_skip_O B own _ r md ms d src q l ral kd kq hd hq hdq)
    (fun h => by simp only [Agree] at h ⊢; exact ⟨h.1.1, h.2⟩)

/-- `wselect_mhavoc_skip_O` (`wide.memop-skip` across objects, a havoc) as a
simulation. -/
theorem sim_wselect_mhavoc_skip_O (hown : OwnsViews B R own) (ρ : Environment n) (r : Width n)
    (m h : Term n .memory) (d q : Term n .ptr) (l : Term n (.bv n)) (ral kd kq : Nat)
    (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
    Sim B R ρ (.wselect r (.mhavoc m h d l) q ral) (.wselect r m q ral) :=
  sim_of_O hown (fun _ => wselect_mhavoc_skip_O B own _ r m h d q l ral kd kq hd hq hdq)
    (fun h => by simp only [Agree] at h ⊢; exact ⟨h.1.1, h.2⟩)

/-- `wow_commute_O` (`wow.commute` across objects) as a simulation. -/
theorem sim_wow_commute_O (hown : OwnsViews B R own) (ρ : Environment n) (m : Term n .memory)
    (p q : Term n .ptr) (v w : Term n (.bv 8)) (kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    Sim B R ρ (.store (.store m q w) p v) (.store (.store m p v) q w) :=
  sim_of_O hown (fun _ => wow_commute_O B own _ m p q v w kp kq hp hq hpq) (fun h => by
    simp only [Agree] at h ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
    exact ⟨⟨h1, h5, h6, h7⟩, h2, h3, h4⟩)

/-- `smap_commute_O` (`smap.commute` across objects: a store moves below a
store-map) as a simulation. -/
theorem sim_smap_commute_O (hown : OwnsViews B R own) (ρ : Environment n) (m : Term n .memory)
    (b p : Term n .ptr) (es : Entries n) (v : Term n (.bv 8)) (kb kp : Nat)
    (hb : provO B b = some kb) (hp : provO B p = some kp) (hbp : kb ≠ kp) :
    Sim B R ρ (.store (.smap m b es) p v) (.smap (.store m p v) b es) :=
  sim_of_O hown (fun _ => smap_commute_O B own _ m b p es v kb kp hb hp hbp) (fun h => by
    simp only [Agree] at h ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
    exact ⟨⟨h1, h5, h6, h7⟩, h2, h3, h4⟩)

/-- `wstore_commute_O` (two wide stores through two objects) as a
simulation. -/
theorem sim_wstore_commute_O (hown : OwnsViews B R own) (ρ : Environment n) (w r : Width n)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv (8 * w.bytes)))
    (u : Term n (.bv (8 * r.bytes))) (wal ral kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    Sim B R ρ (.wstore w (.wstore r m q u ral) p v wal) (.wstore r (.wstore w m p v wal) q u ral) :=
  sim_of_O hown (fun _ => wstore_commute_O B own _ w r m p q v u wal ral kp kq hp hq hpq)
    (fun h => by
      simp only [Agree] at h ⊢
      obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
      exact ⟨⟨h1, h5, h6, h7⟩, h2, h3, h4⟩)

/-- `wstore_store_commute_O` (a wide store and a byte store through two
objects) as a simulation. -/
theorem sim_wstore_store_commute_O (hown : OwnsViews B R own) (ρ : Environment n) (w : Width n)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv (8 * w.bytes))) (u : Term n (.bv 8))
    (wal kp kq : Nat) (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    Sim B R ρ (.wstore w (.store m q u) p v wal) (.store (.wstore w m p v wal) q u) :=
  sim_of_O hown (fun _ => wstore_store_commute_O B own _ w m p q v u wal kp kq hp hq hpq)
    (fun h => by
      simp only [Agree] at h ⊢
      obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7⟩ := h
      exact ⟨⟨h1, h5, h6, h7⟩, h2, h3, h4⟩)

end objrules

/-! ## Representatives of the rule classes

One rule of each class the O pipeline needs, as a simulation, with the
premise it needs and no more. The C++ sites are at sea-mlir a8ea692,
`include/sea/Expr/SeaMRules.hh`. At sea-mlir 15538fc the object decisions
read the object view (`Rules::view`, :1438-1440: the value view only when
its base is the metadata provenance `Rules::prov`, :1316-1401, the shape of
`provO`), and `ite.same` is guarded (:5469-5481); the notes "15538fc" below
say what that changes, and the notes "59f16cb" what sea-mlir 59f16cb adds.

* **Size-0 pruning** (`addr.prune-size0`, `pruneAccess` :6189-6202,
  `pruneSize0` :1816-1850). Dropping the ite leaves of an access address
  whose provenance is an object of size 0 is a simulation at a byte read
  or store with no execution premise (`sim_prune_select`,
  `sim_prune_store`): `Agree` of the access puts its address in the object
  of its provenance, and a size-0 object contains no address, so the path
  never selects a dropped leaf (`prune_none_not_inObject`, `prune_at`). The
  dead-leaf test must read the provenance (`DeadSound`); the C++ reads the
  view (:1829), which can name an object the provenance does not. 15538fc:
  `pruneSize0` (:1990-2026) reads the object view, whose base is the
  provenance.
* **The stride skip** (`row.smap-abort-stride`, `strideApartEntry`
  :996-1041, fired at :5583-5587). A read at a promised node over a
  store-map's base skips an entry the gcd test excludes
  (`sim_smap_stride_skip`). Premises: P3 of the node (`IndexPromise`), the
  layout of the base, the exact entry address, the gcd, and for `K ≠ 0`
  the C++ K window, which includes that the object fits below `2^n`
  (the guard `kLo > 0` refuses otherwise). For `K ≠ 0`, `Agree` of the
  store-map gives what the flat theorem `index_ne_entry_in_object` asks as
  `o < size`: the entry lies in the object (`entry_lt_size`). P3 is not
  implied by `Agree` (control in `SeaMTest.Object.Representatives`).
* **`ite.same`** (:5147-5153, `sameAddr` :674-700). Keeping one branch of
  an ite whose branches have one value is a simulation when, on the path
  that selected the dropped branch, the kept branch agrees and has no
  provenance the dropped one lacks (`sim_ite_same_then`,
  `sim_ite_same_else`; at a bit-vector sort there is no provenance
  condition, `sim_ite_same_then_bv`, `sim_ite_same_else_bv`).
  `provLe_of_guard` gives two syntactic forms of the provenance guard: the
  kept branch has no provenance on any leaf (`provFree`), or both branches
  have one provenance. `agree_of_access_sub` (`SeaM.Object.AgreeAccess`)
  gives the `Agree` side condition from syntax: every access of the kept
  branch is one of the dropped branch, whose accesses are not under an ite
  or a short-circuit. The C++ keeps a branch with no
  provenance test (`samePromise` :5098-5102); the control shows a step
  that loses `ProvLe` and `Agree`. 15538fc: the rule fires only for one
  canonical form and with the accesses of the kept branch made unguarded by
  the other (:5469-5481, `sameAccesses` :5385-5432), which gives all three
  side conditions (`sim_ite_same_then_canon`, `SeaM.Object.IteSameCanon`).
  59f16cb: for two different branches the rule also needs one metadata
  provenance (`prov(t) == prov(e)`, :5513-5517), which refuses `canonSum`'s
  plain sum against a node at the top level and whose `provO` image on a
  `Term` follows from the canonical form (`provO_eq_of_canon`). 2563aae: it
  also needs one form without `canonSum`'s equation (`canonKeepSums`,
  :5559-5564), which refuses the pair nested under an ite with an `Unknown`
  leaf; on a `Term` that form is `Term.canon` (`provLe_of_canon`); that
  canonKeepSums is Term.canon on the Term image is read from the C++, not
  proved.
* **Numeral cancellation in a cell compare**
  (`ptr.overlap.cancel-num`, :4246, comment :4186-4196). Cancelling a
  common numeral from the operands of `unitOverlap` keeps the flat value
  but moves the operands, which `Agree` must place in their objects. It is
  a simulation when the cancelled operands are in their objects
  (`sim_overlap_cancel`). After erasure (`unitOverlap` read as `ptrEq`,
  `sim_overlap_erase`) the cancellation needs no premise
  (`sim_ptrEq_cancel`).
* **A cross-object decision in the compare tree** (`ptr.overlap.decided`
  with `cmp.diff-base`, :3531, :4209). A cell compare whose operands have
  provenances on two different objects is false (`sim_overlap_diff_base`),
  also as a leaf of the compare tree that ROW builds over an ite
  (`sim_overlap_ite_left`, `sim_overlap_ite_right`, the push of
  `ptr.overlap.ite-push`). The decision's bases must be the provenances
  of the operands; the C++ decides by the view (`viewSum` :1420-1468),
  which can name a base where the provenance is none. 15538fc: the
  decision needs each view base to be the operand's provenance (`provAgrees`
  :1412-1423, at :3742), the hypotheses of `sim_overlap_diff_base`. -/

section reps
variable {B : Bases} {R : Registry n}

/-- An access through an ite lies in its object exactly when the access
through the branch the execution selects does. -/
theorem inObject_ite {ρ : Environment n} (c : Term n .bool) (t e : Term n .ptr) :
    InObject B R ρ (.ite c t e) ↔ if c.eval ρ then InObject B R ρ t else InObject B R ρ e := by
  cases hc : c.eval ρ <;> simp [InObject, provAt_ite, Term.eval, hc]

/-! ### Size-0 pruning -/

/-- No access through a pointer with the provenance of a size-0 object lies
in its object. -/
theorem not_inObject_size0 {ρ : Environment n} {p : Term n .ptr} {k : Nat}
    (hp : provO B p = some k) (h0 : (R k).size = 0) : ¬ InObject B R ρ p := by
  intro h
  have := h k (provAt_of_provO B ρ p k hp)
  simp [Obj.contains, h0] at this

/-- The dead-leaf test of `Prune.prune` drops only leaves whose provenance
is an object of size 0. -/
def DeadSound (B : Bases) (R : Registry n) (dead : Term n .ptr → Bool) : Prop :=
  ∀ p, dead p = true → ∃ k, provO B p = some k ∧ (R k).size = 0

/-- When every leaf is dropped, no access through the address lies in its
object. -/
theorem prune_none_not_inObject {ρ : Environment n} {dead : Term n .ptr → Bool}
    (hd : DeadSound B R dead) :
    ∀ (a : Term n .ptr), Prune.prune dead a = none → ¬ InObject B R ρ a
  | .ite c t e, h, hin => by
      simp only [Prune.prune] at h
      rcases ht : Prune.prune dead t with _ | t' <;> rcases he : Prune.prune dead e with _ | e' <;>
        simp only [ht, he, reduceCtorEq] at h
      rw [inObject_ite] at hin
      cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hin
      · exact prune_none_not_inObject hd e he hin
      · exact prune_none_not_inObject hd t ht hin
  | .var _ _, h, hin | .fromInt _, h, hin | .fromBits _, h, hin | .index _ _ _ _ _, h, hin => by
      simp only [Prune.prune] at h
      split at h
      · rename_i hdp; obtain ⟨k, hk, h0⟩ := hd _ hdp; exact not_inObject_size0 hk h0 hin
      · cases h

/-- **The pruned address on the path.** Where the access through `a`
agrees and lies in its object, the pruned address `a'` agrees, has `a`'s
address and has `a`'s provenance: the path never selects a dropped leaf. -/
theorem prune_at {ρ : Environment n} {dead : Term n .ptr → Bool} (hd : DeadSound B R dead) :
    ∀ (a a' : Term n .ptr), Prune.prune dead a = some a' → Agree B R ρ a → InObject B R ρ a →
      Agree B R ρ a' ∧ (a'.eval ρ).addr = (a.eval ρ).addr ∧ provAt B ρ a' = provAt B ρ a
  | .ite c t e, a', h, ha, hin => by
      simp only [Prune.prune] at h
      simp only [Agree] at ha
      obtain ⟨hca, hb⟩ := ha
      rw [inObject_ite] at hin
      cases hc : c.eval ρ
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hb hin
        rcases ht : Prune.prune dead t with _ | t' <;>
          rcases he : Prune.prune dead e with _ | e' <;>
          simp only [ht, he, reduceCtorEq, Option.some.injEq] at h
        · subst h
          obtain ⟨h1, h2, h3⟩ := prune_at hd e e' he hb hin
          exact ⟨h1, by simp [Term.eval, hc, h2], by simp [provAt_ite, hc, h3]⟩
        · exact (prune_none_not_inObject hd e he hin).elim
        · subst h
          obtain ⟨h1, h2, h3⟩ := prune_at hd e e' he hb hin
          refine ⟨?_, by simp [Term.eval, hc, h2], by simp [provAt_ite, hc, h3]⟩
          simp only [Agree, hc, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hca, h1⟩
      · simp only [hc, ↓reduceIte] at hb hin
        rcases ht : Prune.prune dead t with _ | t' <;>
          rcases he : Prune.prune dead e with _ | e' <;>
          simp only [ht, he, reduceCtorEq, Option.some.injEq] at h
        · exact (prune_none_not_inObject hd t ht hin).elim
        · subst h
          obtain ⟨h1, h2, h3⟩ := prune_at hd t t' ht hb hin
          exact ⟨h1, by simp [Term.eval, hc, h2], by simp [provAt_ite, hc, h3]⟩
        · subst h
          obtain ⟨h1, h2, h3⟩ := prune_at hd t t' ht hb hin
          refine ⟨?_, by simp [Term.eval, hc, h2], by simp [provAt_ite, hc, h3]⟩
          simp only [Agree, hc, ↓reduceIte]
          exact ⟨hca, h1⟩
  | .var _ _, a', h, ha, _ | .fromInt _, a', h, ha, _ | .fromBits _, a', h, ha, _
  | .index _ _ _ _ _, a', h, ha, _ => by
      simp only [Prune.prune] at h
      split at h
      · cases h
      · cases h; exact ⟨ha, rfl, rfl⟩

/-- **`addr.prune-size0` at a read** is a simulation with no premise. -/
theorem sim_prune_select (ρ : Environment n) {dead : Term n .ptr → Bool}
    (hd : DeadSound B R dead) (m : Term n .memory) (a a' : Term n .ptr)
    (h : Prune.prune dead a = some a') :
    Sim B R ρ (.select m a) (.select m a') := by
  intro hx
  simp only [Agree] at hx
  obtain ⟨hm, ha, hin⟩ := hx
  obtain ⟨ha', he, hp⟩ := prune_at hd a a' h ha hin
  refine ⟨⟨hm, ha', inObject_of_provLe hin (Or.inr hp) he.symm⟩, ?_, trivial⟩
  simp only [observe, Term.eval, he]

/-- **`addr.prune-size0` at a store** is a simulation with no premise. -/
theorem sim_prune_store (ρ : Environment n) {dead : Term n .ptr → Bool}
    (hd : DeadSound B R dead) (m : Term n .memory) (a a' : Term n .ptr) (v : Term n (.bv 8))
    (h : Prune.prune dead a = some a') :
    Sim B R ρ (.store m a v) (.store m a' v) := by
  intro hx
  simp only [Agree] at hx
  obtain ⟨hm, ha, hv, hin⟩ := hx
  obtain ⟨ha', he, hp⟩ := prune_at hd a a' h ha hin
  refine ⟨⟨hm, ha', hv, inObject_of_provLe hin (Or.inr hp) he.symm⟩, ?_, trivial⟩
  simp only [observe, Term.eval, he]

/-! ### The stride skip -/

/-- An entry of a store-map at a layout base, with an exact entry address,
that lies in the base's object has its offset below the object's size. -/
theorem entry_lt_size {ρ : Environment n} {b : Term n .ptr} {kb : Nat}
    (hb : provO B b = some kb) (hlay : (b.eval ρ).addr = (R kb).base)
    {o : Int} (he : 0 ≤ o ∧ ((b.eval ρ).addr.toNat : Int) + o < (2^n : Nat))
    (v : Term n (.bv 8)) (tail : Entries n)
    (hin : InObjectOn B R ρ b (entFp (.cons o v tail) (b.eval ρ).addr)) :
    o < (R kb).size := by
  have hs : ((b.eval ρ).addr + BitVec.ofInt n o) - (b.eval ρ).addr = BitVec.ofInt n o := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have h := hin kb (provAt_of_provO B ρ b kb hb) ((b.eval ρ).addr + BitVec.ofInt n o)
    (by simp only [entFp, EntHit, hs, true_or])
  simp only [Obj.contains, distance, ← hlay, hs] at h
  have ho : (BitVec.ofInt n o).toNat = o.toNat := by
    rw [BitVec.toNat_ofInt]
    have : o < ((2^n : Nat) : Int) := by omega
    rw [Int.emod_eq_of_lt he.1 (by simpa using this)]
  omega

/-- **`row.smap-abort-stride`** (reason `cmp.stride`) as a simulation. A
byte read at the promised node `b + Σ xs + c + K` skips the newest entry
`o` of a store-map over `b` when the gcd `g` of the index sum does not
divide `o - c - K`. Premises: `b` has provenance `kb` and is placed at its
object's base (LAYOUT), P3 of the node (`IndexPromise`), the entry
address `b + o` is exact, `g` divides the index sum, and for `K ≠ 0` the C++
K window `b + size - 2^n ≤ K ≤ b` with the object fitting below `2^n`
(`strideApartEntry` refuses when `kLo > 0`, :1009, :1036). The flat rule
asks integer A-NOWRAP of the read for `K ≠ 0` (`index_ne_entry_cpp`);
here `Agree` replaces it: it puts the entry in the object, so `o < size`,
and with the window the flat `index_ne_entry_in_object` applies. -/
theorem sim_smap_stride_skip (ρ : Environment n) (m : Term n .memory) (b : Term n .ptr)
    (xs : Indices n) (c k o g : Int) (f : IndexFlag) (v : Term n (.bv 8)) (tail : Entries n)
    (kb : Nat) (hb : provO B b = some kb) (hlay : (b.eval ρ).addr = (R kb).base)
    (hp : IndexPromise b xs c f ρ)
    (he : 0 ≤ o ∧ ((b.eval ρ).addr.toNat : Int) + o < (2^n : Nat))
    (hk : k ≠ 0 → (R kb).fits ∧
      ((R kb).base.toNat : Int) + (R kb).size - ((2^n : Nat) : Int) ≤ k ∧
        k ≤ (R kb).base.toNat)
    (hg : g ∣ xs.integerSum f ρ) (hd : ¬ g ∣ o-c-k) :
    Sim B R ρ (.select (.smap m b (.cons o v tail)) (.index b xs c k f))
      (.select (.smap m b tail) (.index b xs c k f)) := by
  intro hx
  simp only [Agree, AgreeEnt] at hx
  obtain ⟨⟨hm, hba, ⟨-, hes⟩, hin⟩, hq, hqin⟩ := hx
  refine ⟨⟨⟨hm, hba, hes, fun k' hk' X hX => hin k' hk' X (Or.inr hX)⟩, hq, hqin⟩, ?_, trivial⟩
  by_cases hk0 : k = 0
  · exact Term.smap_stride_skip_cpp m b xs c k o g f v tail he.1 hd ρ
      ⟨hp, he.2, fun h => (h hk0).elim, hg⟩
  · obtain ⟨hf, hwin⟩ := hk hk0
    have ho := entry_lt_size hb hlay he v tail hin
    exact Term.smap_stride_skip_entry_in_object (R kb) hf m b xs c k o g f v tail ⟨he.1, ho⟩ hd ρ
      ⟨hp, hlay, hwin, hg⟩

/-! ### `ite.same` -/

/-- **`ite.same` keeping the then-branch.** On the path that selects the
else-branch, the then-branch must observe the same, agree, and have no
provenance the else-branch lacks (at pointer sort: `provAt` of the kept
branch is none or the dropped branch's). -/
theorem sim_ite_same_then (ρ : Environment n) {s : PTy} (c : Term n .bool) (t e : Term n s)
    (hv : c.eval ρ = false → observe s (e.eval ρ) = observe s (t.eval ρ))
    (hA : c.eval ρ = false → Agree B R ρ e → Agree B R ρ t)
    (hp : c.eval ρ = false → ProvLe B ρ e t) :
    Sim B R ρ (.ite c t e) t := by
  intro hx
  simp only [Agree] at hx
  obtain ⟨-, hb⟩ := hx
  cases hc : c.eval ρ
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hb
    refine ⟨hA hc hb, ?_, ?_⟩
    · simp only [Term.eval, hc, Bool.false_eq_true, ↓reduceIte]; exact hv hc
    · cases s
      case ptr =>
        have := hp hc
        simp only [ProvLe, provAt_ite, hc, Bool.false_eq_true, ↓reduceIte] at this ⊢
        exact this
      all_goals trivial
  · simp only [hc, ↓reduceIte] at hb
    refine ⟨hb, by simp only [Term.eval, hc, ↓reduceIte], ?_⟩
    cases s
    case ptr => simp [ProvLe, provAt_ite, hc]
    all_goals trivial

/-- **`ite.same` keeping the else-branch**, symmetric to `sim_ite_same_then`. -/
theorem sim_ite_same_else (ρ : Environment n) {s : PTy} (c : Term n .bool) (t e : Term n s)
    (hv : c.eval ρ = true → observe s (t.eval ρ) = observe s (e.eval ρ))
    (hA : c.eval ρ = true → Agree B R ρ t → Agree B R ρ e)
    (hp : c.eval ρ = true → ProvLe B ρ t e) :
    Sim B R ρ (.ite c t e) e := by
  intro hx
  simp only [Agree] at hx
  obtain ⟨-, hb⟩ := hx
  cases hc : c.eval ρ
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hb
    refine ⟨hb, by simp only [Term.eval, hc, Bool.false_eq_true, ↓reduceIte], ?_⟩
    cases s
    case ptr => simp [ProvLe, provAt_ite, hc]
    all_goals trivial
  · simp only [hc, ↓reduceIte] at hb
    refine ⟨hA hc hb, ?_, ?_⟩
    · simp only [Term.eval, hc, ↓reduceIte]; exact hv hc
    · cases s
      case ptr =>
        have := hp hc
        simp only [ProvLe, provAt_ite, hc, ↓reduceIte] at this ⊢
        exact this
      all_goals trivial

/-- **`ite.same` at a bit-vector sort** (for example the bytes
`extract(to_bits(p))` of a pointer): no provenance guard, since `ProvLe`
asks nothing at a bit-vector sort. The kept branch must still have the
dropped branch's value and agree on the dropped branch's path. A pointer
rebuilt from the kept bytes has no provenance; giving it one is a gaining
`load-resolve`, with its own premise (`Trail.loadGainSelect`). -/
theorem sim_ite_same_then_bv (ρ : Environment n) {bits : Nat} (c : Term n .bool)
    (t e : Term n (.bv bits)) (hv : c.eval ρ = false → e.eval ρ = t.eval ρ)
    (hA : c.eval ρ = false → Agree B R ρ e → Agree B R ρ t) :
    Sim B R ρ (.ite c t e) t :=
  sim_ite_same_then ρ c t e hv hA (fun _ => trivial)

/-- **`ite.same` keeping the else-branch at a bit-vector sort**, symmetric to
`sim_ite_same_then_bv`. -/
theorem sim_ite_same_else_bv (ρ : Environment n) {bits : Nat} (c : Term n .bool)
    (t e : Term n (.bv bits)) (hv : c.eval ρ = true → t.eval ρ = e.eval ρ)
    (hA : c.eval ρ = true → Agree B R ρ t → Agree B R ρ e) :
    Sim B R ρ (.ite c t e) e :=
  sim_ite_same_else ρ c t e hv hA (fun _ => trivial)

/-- A pointer term none of whose leaves has a provenance. -/
def provFree (B : Bases) : Term n .ptr → Bool
  | .var _ name => (B name).isNone
  | .ite _ t e => provFree B t && provFree B e
  | .index b _ _ _ _ => provFree B b
  | .fromInt _ => true
  | .fromBits _ => true

theorem provAt_of_provFree (B : Bases) (ρ : Environment n) :
    ∀ (p : Term n .ptr), provFree B p = true → provAt B ρ p = none
  | .var _ name, h => by
      simp only [provFree, Option.isNone_iff_eq_none] at h
      simp [provAt, sel, provO, h]
  | .ite c t e, h => by
      simp only [provFree, Bool.and_eq_true] at h
      rw [provAt_ite]
      split
      · exact provAt_of_provFree B ρ t h.1
      · exact provAt_of_provFree B ρ e h.2
  | .index b _ _ _ _, h => by
      rw [provAt_index]; exact provAt_of_provFree B ρ b (by simpa [provFree] using h)
  | .fromInt _, _ => provAt_fromInt B ρ _
  | .fromBits _, _ => provAt_fromBits B ρ _

/-- **The `ite.same` guard from syntax.** The kept branch `y` gains no
provenance over the dropped branch `x` in any execution when `y` has no
provenance on any leaf, or both have one provenance. -/
theorem provLe_of_guard (ρ : Environment n) (x y : Term n .ptr)
    (h : provFree B y = true ∨ ∃ k, provO B y = some k ∧ provO B x = some k) :
    ProvLe B ρ x y := by
  rcases h with h | ⟨k, hy, hx⟩
  · exact Or.inl (provAt_of_provFree B ρ y h)
  · exact Or.inr (by rw [provAt_of_provO B ρ y k hy, provAt_of_provO B ρ x k hx])

/-! ### The cell compare: cross-object decisions, the ite push, cancellation -/

/-- **`cmp.diff-base` on a cell compare** (`ptr.overlap.decided`): operands
with provenances on two different objects use two different cells. An
equality of the object semantics, so a simulation with no premise. The
bases `kp`, `kq` of the decision are the provenances of the operands. -/
theorem sim_overlap_diff_base {own : Address n → Key} (hown : OwnsViews B R own)
    (ρ : Environment n) (p q : Term n .ptr) (kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    Sim B R ρ (.unitOverlap p q) (.bool false) := by
  refine sim_of_O hown (fun _ => ?_) (fun _ => trivial)
  have kp' : keyO own (evalO B own (EnvO.lift ρ) p) = some kp := by
    simp [keyO, evalO_prov_of_provO B own _ p kp hp]
  have kq' : keyO own (evalO B own (EnvO.lift ρ) q) = some kq := by
    simp [keyO, evalO_prov_of_provO B own _ q kq hq]
  simp only [evalO, kp', kq']
  simp [hpq]

/-- `ptr.overlap.ite-push` on the first operand: the compare tree over an
ite. -/
theorem sim_overlap_ite_left (ρ : Environment n) (c : Term n .bool) (p₁ p₂ q : Term n .ptr) :
    Sim B R ρ (.unitOverlap (.ite c p₁ p₂) q)
      (.ite c (.unitOverlap p₁ q) (.unitOverlap p₂ q)) := by
  intro hx
  simp only [Agree] at hx
  obtain ⟨⟨hc, hb⟩, hq, hin, hinq⟩ := hx
  rw [inObject_ite] at hin
  cases hcv : c.eval ρ
  · simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hb hin
    refine ⟨by
        simp only [Agree, hcv, Bool.false_eq_true, ↓reduceIte]; exact ⟨hc, hb, hq, hin, hinq⟩,
      by simp [observe, Term.eval, hcv], trivial⟩
  · simp only [hcv, ↓reduceIte] at hb hin
    refine ⟨by simp only [Agree, hcv, ↓reduceIte]; exact ⟨hc, hb, hq, hin, hinq⟩,
      by simp [observe, Term.eval, hcv], trivial⟩

/-- `ptr.overlap.ite-push` on the second operand. -/
theorem sim_overlap_ite_right (ρ : Environment n) (c : Term n .bool) (p q₁ q₂ : Term n .ptr) :
    Sim B R ρ (.unitOverlap p (.ite c q₁ q₂))
      (.ite c (.unitOverlap p q₁) (.unitOverlap p q₂)) := by
  intro hx
  simp only [Agree] at hx
  obtain ⟨hp, ⟨hc, hb⟩, hinp, hin⟩ := hx
  rw [inObject_ite] at hin
  cases hcv : c.eval ρ
  · simp only [hcv, Bool.false_eq_true, ↓reduceIte] at hb hin
    refine ⟨by
        simp only [Agree, hcv, Bool.false_eq_true, ↓reduceIte]; exact ⟨hc, hp, hb, hinp, hin⟩,
      by simp [observe, Term.eval, hcv], trivial⟩
  · simp only [hcv, ↓reduceIte] at hb hin
    refine ⟨by simp only [Agree, hcv, ↓reduceIte]; exact ⟨hc, hp, hb, hinp, hin⟩,
      by simp [observe, Term.eval, hcv], trivial⟩

/-- **Erasure of the cell compare** to the address compare: a simulation
with no premise (where the compare agrees, its operands are in their
objects, and the flat semantics reads both as address equality). -/
theorem sim_overlap_erase (ρ : Environment n) (p q : Term n .ptr) :
    Sim B R ρ (.unitOverlap p q) (.ptrEq p q) := by
  intro hx
  simp only [Agree] at hx
  exact ⟨⟨hx.1, hx.2.1⟩, rfl, trivial⟩

/-- Changing the numerals of two nodes by one integer `t` translates both
addresses by `t`. -/
theorem cancel_translate (ρ : Environment n) (b b' : Term n .ptr) (xs ys : Indices n)
    (c k c' k' d l d' l' : Int) (f f' g g' : IndexFlag)
    (hcan : (c + k) - (c' + k') = (d + l) - (d' + l')) :
    ∃ t : Address n,
      ((Term.index b xs c k f).eval ρ).addr = ((Term.index b xs c' k' f').eval ρ).addr + t ∧
      ((Term.index b' ys d l g).eval ρ).addr = ((Term.index b' ys d' l' g').eval ρ).addr + t :=
  ⟨_, Term.index_numeral_split b xs c k c' k' f f' ρ,
    hcan ▸ Term.index_numeral_split b' ys d l d' l' g g' ρ⟩

/-- **`ptr.eq.cancel-num`** (a program compare, or a cell compare after
erasure): cancelling a common numeral from two nodes is a simulation with
no premise. -/
theorem sim_ptrEq_cancel (ρ : Environment n) (b b' : Term n .ptr) (xs ys : Indices n)
    (c k c' k' d l d' l' : Int) (f f' g g' : IndexFlag)
    (hcan : (c + k) - (c' + k') = (d + l) - (d' + l')) :
    Sim B R ρ (.ptrEq (.index b xs c k f) (.index b' ys d l g))
      (.ptrEq (.index b xs c' k' f') (.index b' ys d' l' g')) := by
  intro hx
  simp only [Agree] at hx ⊢
  exact ⟨hx, Term.ptrEq_cancel_num _ _ _ _ ρ (cancel_translate ρ b b' xs ys c k c' k' d l d' l'
    f f' g g' hcan), trivial⟩

/-- **`ptr.overlap.cancel-num`, guarded.** Cancelling a common numeral from
the two node operands of a cell compare is a simulation where the
cancelled operands lie in their objects. Without that premise it is not
(`SeaMTest.Object.Representatives`): the cell compare of the cancelled
operands can differ, and the result does not agree. -/
theorem sim_overlap_cancel (ρ : Environment n) (b b' : Term n .ptr) (xs ys : Indices n)
    (c k c' k' d l d' l' : Int) (f f' g g' : IndexFlag)
    (hcan : (c + k) - (c' + k') = (d + l) - (d' + l'))
    (hin : InObject B R ρ (.index b xs c' k' f') ∧ InObject B R ρ (.index b' ys d' l' g')) :
    Sim B R ρ (.unitOverlap (.index b xs c k f) (.index b' ys d l g))
      (.unitOverlap (.index b xs c' k' f') (.index b' ys d' l' g')) := by
  intro hx
  simp only [Agree] at hx
  obtain ⟨hp, hq, -, -⟩ := hx
  refine ⟨?_, Term.unitOverlap_cancel_num _ _ _ _ ρ (cancel_translate ρ b b' xs ys c k c' k' d l
    d' l' f f' g g' hcan), trivial⟩
  simp only [Agree] at hp hq ⊢
  exact ⟨hp, hq, hin.1, hin.2⟩

end reps

/-! ## Trails -/

mutual
/-- **A rewrite trail** from `x` to `y` under the premise `P` on flat
executions: rule steps of either semantics, closed under the congruences of
every constructor, reflexivity and transitivity. The premises of `rowHit` and
of the gaining `load-resolve` steps hold in every execution satisfying `P`. -/
inductive Trail (B : Bases) (R : Registry n) :
    (Environment n → Prop) → {s : PTy} → Term n s → Term n s → Prop where
  | refl {P : Environment n → Prop} {s : PTy} (x : Term n s) : Trail B R P x x
  | trans {P : Environment n → Prop} {s : PTy} {x y z : Term n s} :
      Trail B R P x y → Trail B R P y z → Trail B R P x z
  /-- `row_O` (object semantics). -/
  | rowO {P : Environment n → Prop} (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) :
      Trail B R P (.select (.store m p v) q) (.ite (.unitOverlap p q) v (.select m q))
  /-- `row_skip_O` (object semantics). -/
  | rowSkipO {P : Environment n → Prop} (m : Term n .memory) (p q : Term n .ptr)
      (v : Term n (.bv 8)) (kp kq : Nat)
      (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
      Trail B R P (.select (.store m p v) q) (.select m q)
  /-- `Term.row_hit` (flat). -/
  | rowHit {P : Environment n → Prop} (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8))
      (h : ∀ ρ, P ρ → (p.eval ρ).addr = (q.eval ρ).addr) :
      Trail B R P (.select (.store m p v) q) v
  /-- `row.ite` (flat). -/
  | rowIte {P : Environment n → Prop} (c : Term n .bool) (m₁ m₂ : Term n .memory) (q : Term n .ptr) :
      Trail B R P (.select (.ite c m₁ m₂) q) (.ite c (.select m₁ q) (.select m₂ q))
  /-- `wide.ite` (flat; `SeaM.RangeDerivation.wide_ite`). -/
  | wideIte {P : Environment n → Prop} (r : Width n) (c : Term n .bool) (m₁ m₂ : Term n .memory)
      (q : Term n .ptr) (al : Nat) :
      Trail B R P (.wselect r (.ite c m₁ m₂) q al)
        (.ite c (.wselect r m₁ q al) (.wselect r m₂ q al))
  /-- `ptr.load-resolve` backwards (flat). -/
  | loadLose {P : Environment n → Prop} (p : Term n .ptr) : Trail B R P p (.fromBits (.toBits p))
  /-- `ptr.load-resolve` forwards at a read address. -/
  | loadGainSelect {P : Environment n → Prop} (m : Term n .memory) (p : Term n .ptr)
      (h : ∀ ρ, P ρ → InObject B R ρ p) :
      Trail B R P (.select m (.fromBits (.toBits p))) (.select m p)
  /-- `ptr.load-resolve` forwards at a store address. -/
  | loadGainStore {P : Environment n → Prop} (m : Term n .memory) (p : Term n .ptr)
      (v : Term n (.bv 8)) (h : ∀ ρ, P ρ → InObject B R ρ p) :
      Trail B R P (.store m (.fromBits (.toBits p)) v) (.store m p v)
  /-- `ptr.load-resolve` forwards at the first cell compare operand. -/
  | loadGainOverlap {P : Environment n → Prop} (p q : Term n .ptr)
      (h : ∀ ρ, P ρ → InObject B R ρ p) :
      Trail B R P (.unitOverlap (.fromBits (.toBits p)) q) (.unitOverlap p q)
  /-- `ptr.load-resolve` forwards at the second cell compare operand. -/
  | loadGainOverlap₂ {P : Environment n → Prop} (p q : Term n .ptr)
      (h : ∀ ρ, P ρ → InObject B R ρ p) :
      Trail B R P (.unitOverlap q (.fromBits (.toBits p))) (.unitOverlap q p)
  | ite {P : Environment n → Prop} {s : PTy} {c c' : Term n .bool} {t t' e e' : Term n s} :
      Trail B R P c c' → Trail B R P t t' → Trail B R P e e' →
      Trail B R P (.ite c t e) (.ite c' t' e')
  /-- **An ite rewritten on its paths.** Each branch is rewritten under the
  premise and the condition's value on that branch's path, so a step premise
  (`rowHit`'s address equality, a gaining step's `InObject`) needs to hold
  only where the branch is taken. -/
  | iteP {P : Environment n → Prop} {s : PTy} {c c' : Term n .bool} {t t' e e' : Term n s} :
      Trail B R P c c' → Trail B R (fun ρ => P ρ ∧ c.eval ρ = true) t t' →
      Trail B R (fun ρ => P ρ ∧ c.eval ρ = false) e e' →
      Trail B R P (.ite c t e) (.ite c' t' e')
  | select {P : Environment n → Prop} {m m' : Term n .memory} {a a' : Term n .ptr} :
      Trail B R P m m' → Trail B R P a a' → Trail B R P (.select m a) (.select m' a')
  | store {P : Environment n → Prop} {m m' : Term n .memory} {a a' : Term n .ptr}
      {v v' : Term n (.bv 8)} :
      Trail B R P m m' → Trail B R P a a' → Trail B R P v v' →
      Trail B R P (.store m a v) (.store m' a' v')
  | unitOverlap {P : Environment n → Prop} {p p' q q' : Term n .ptr} :
      Trail B R P p p' → Trail B R P q q' → Trail B R P (.unitOverlap p q) (.unitOverlap p' q')
  | index {P : Environment n → Prop} {b b' : Term n .ptr} (xs : Indices n) (c k : Int)
      (f : IndexFlag) :
      Trail B R P b b' → Trail B R P (.index b xs c k f) (.index b' xs c k f)
  | fromBits {P : Environment n → Prop} {v v' : Term n (.bv n)} :
      Trail B R P v v' → Trail B R P (.fromBits v) (.fromBits v')
  | toBits {P : Environment n → Prop} {p p' : Term n .ptr} :
      Trail B R P p p' → Trail B R P (.toBits p) (.toBits p')
  | eq {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.eq a b) (.eq a' b')
  | boolNot {P : Environment n → Prop} {a a' : Term n .bool} :
      Trail B R P a a' → Trail B R P (.boolNot a) (.boolNot a')
  | boolAnd {P : Environment n → Prop} {a a' b b' : Term n .bool} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.boolAnd a b) (.boolAnd a' b')
  | boolOr {P : Environment n → Prop} {a a' b b' : Term n .bool} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.boolOr a b) (.boolOr a' b')
  | boolImpl {P : Environment n → Prop} {a a' b b' : Term n .bool} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.boolImpl a b) (.boolImpl a' b')
  /-- **`=>` rewritten on its path.** The consequent is rewritten under the
  premise and the antecedent true, so a step premise needs to hold only where
  the antecedent (a block guard) holds. The antecedent must agree wherever the
  premise holds. -/
  | implP {P : Environment n → Prop} {a b b' : Term n .bool} :
      (∀ ρ, P ρ → Agree B R ρ a) → Trail B R (fun ρ => P ρ ∧ a.eval ρ = true) b b' →
      Trail B R P (.boolImpl a b) (.boolImpl a b')
  /-- **`and` rewritten on its path**: the second conjunct under the first
  true; the first must agree wherever the premise holds. -/
  | andP {P : Environment n → Prop} {a b b' : Term n .bool} :
      (∀ ρ, P ρ → Agree B R ρ a) → Trail B R (fun ρ => P ρ ∧ a.eval ρ = true) b b' →
      Trail B R P (.boolAnd a b) (.boolAnd a b')
  -- Congruences of the scalar, Boolean and address operators.
  | ult {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.ult a b) (.ult a' b')
  | add {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.add a b) (.add a' b')
  | sub {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.sub a b) (.sub a' b')
  | mul {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.mul a b) (.mul a' b')
  | udiv {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.udiv a b) (.udiv a' b')
  | sdiv {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.sdiv a b) (.sdiv a' b')
  | urem {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.urem a b) (.urem a' b')
  | srem {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.srem a b) (.srem a' b')
  | bvAnd {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.bvAnd a b) (.bvAnd a' b')
  | bvOr {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.bvOr a b) (.bvOr a' b')
  | bvXor {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.bvXor a b) (.bvXor a' b')
  | shl {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.shl a b) (.shl a' b')
  | lshr {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.lshr a b) (.lshr a' b')
  | ashr {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.ashr a b) (.ashr a' b')
  | sext {P : Environment n → Prop} {bits : Nat} (k : Nat) {a a' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P (.sext k a) (.sext k a')
  | zext {P : Environment n → Prop} {bits : Nat} (k : Nat) {a a' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P (.zext k a) (.zext k a')
  | ne {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.ne a b) (.ne a' b')
  | ule {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.ule a b) (.ule a' b')
  | ugt {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.ugt a b) (.ugt a' b')
  | uge {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.uge a b) (.uge a' b')
  | slt {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.slt a b) (.slt a' b')
  | sle {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.sle a b) (.sle a' b')
  | sgt {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.sgt a b) (.sgt a' b')
  | sge {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.sge a b) (.sge a' b')
  | umulNoOverflow {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' →
      Trail B R P (.umulNoOverflow a b) (.umulNoOverflow a' b')
  | smulNoOverflow {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' →
      Trail B R P (.smulNoOverflow a b) (.smulNoOverflow a' b')
  | smulNoUnderflow {P : Environment n → Prop} {bits : Nat} {a a' b b' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P b b' →
      Trail B R P (.smulNoUnderflow a b) (.smulNoUnderflow a' b')
  | boolEq {P : Environment n → Prop} {a a' b b' : Term n .bool} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.boolEq a b) (.boolEq a' b')
  | boolNe {P : Environment n → Prop} {a a' b b' : Term n .bool} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.boolNe a b) (.boolNe a' b')
  | extract {P : Environment n → Prop} {bits : Nat} (start len : Nat) {a a' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P (.extract start len a) (.extract start len a')
  | concat {P : Environment n → Prop} {hi lo : Nat} {a a' : Term n (.bv hi)}
      {b b' : Term n (.bv lo)} :
      Trail B R P a a' → Trail B R P b b' → Trail B R P (.concat a b) (.concat a' b')
  | cast {P : Environment n → Prop} {bits bits' : Nat} (h : bits = bits')
      {a a' : Term n (.bv bits)} :
      Trail B R P a a' → Trail B R P (.cast h a) (.cast h a')
  | addr {P : Environment n → Prop} {p p' : Term n .ptr} :
      Trail B R P p p' → Trail B R P (.addr p) (.addr p')
  | toInt {P : Environment n → Prop} {p p' : Term n .ptr} :
      Trail B R P p p' → Trail B R P (.toInt p) (.toInt p')
  | fromInt {P : Environment n → Prop} {v v' : Term n (.bv n)} :
      Trail B R P v v' → Trail B R P (.fromInt v) (.fromInt v')
  | ptrEq {P : Environment n → Prop} {p p' q q' : Term n .ptr} :
      Trail B R P p p' → Trail B R P q q' → Trail B R P (.ptrEq p q) (.ptrEq p' q')
  | diff {P : Environment n → Prop} {p p' q q' : Term n .ptr} :
      Trail B R P p p' → Trail B R P q q' → Trail B R P (.diff p q) (.diff p' q')
  /-- A node over its indices (with `index` and `trans`, over both). -/
  | indexIdx {P : Environment n → Prop} (b : Term n .ptr) {xs xs' : Indices n} (c k : Int)
      (f : IndexFlag) :
      TrailIdx B R P xs xs' → Trail B R P (.index b xs c k f) (.index b xs' c k f)
  | offset {P : Environment n → Prop} {xs xs' : Indices n} (c k : Int) :
      TrailIdx B R P xs xs' → Trail B R P (.offset xs c k) (.offset xs' c k)
  | constMem {P : Environment n → Prop} {v v' : Term n (.bv 8)} :
      Trail B R P v v' → Trail B R P (.constMem v) (.constMem v')
  -- Congruences of the wide accesses, range operations and store-maps.
  | mset {P : Environment n → Prop} {m m' : Term n .memory} {d d' : Term n .ptr}
      {l l' : Term n (.bv n)} {v v' : Term n (.bv 8)} :
      Trail B R P m m' → Trail B R P d d' → Trail B R P l l' → Trail B R P v v' →
      Trail B R P (.mset m d l v) (.mset m' d' l' v')
  | mcopy {P : Environment n → Prop} {md md' ms ms' : Term n .memory} {d d' src src' : Term n .ptr}
      {l l' : Term n (.bv n)} :
      Trail B R P md md' → Trail B R P ms ms' → Trail B R P d d' → Trail B R P src src' →
      Trail B R P l l' → Trail B R P (.mcopy md ms d src l) (.mcopy md' ms' d' src' l')
  | mhavoc {P : Environment n → Prop} {m m' h h' : Term n .memory} {d d' : Term n .ptr}
      {l l' : Term n (.bv n)} :
      Trail B R P m m' → Trail B R P h h' → Trail B R P d d' → Trail B R P l l' →
      Trail B R P (.mhavoc m h d l) (.mhavoc m' h' d' l')
  | mfill {P : Environment n → Prop} {m m' : Term n .memory} {d d' : Term n .ptr}
      (data : List Byte) :
      Trail B R P m m' → Trail B R P d d' → Trail B R P (.mfill m d data) (.mfill m' d' data)
  | smap {P : Environment n → Prop} {m m' : Term n .memory} {b b' : Term n .ptr}
      {es es' : Entries n} :
      Trail B R P m m' → Trail B R P b b' → TrailEnt B R P es es' →
      Trail B R P (.smap m b es) (.smap m' b' es')
  | wselect {P : Environment n → Prop} (w : Width n) {m m' : Term n .memory} {a a' : Term n .ptr}
      (al : Nat) :
      Trail B R P m m' → Trail B R P a a' → Trail B R P (.wselect w m a al) (.wselect w m' a' al)
  | wstore {P : Environment n → Prop} (w : Width n) {m m' : Term n .memory} {a a' : Term n .ptr}
      {v v' : Term n (.bv (8 * w.bytes))} (al : Nat) :
      Trail B R P m m' → Trail B R P a a' → Trail B R P v v' →
      Trail B R P (.wstore w m a v al) (.wstore w m' a' v' al)
  -- The cross-object rules of `SeaM.Object.Rules` (object semantics).
  /-- `wide_skip_O` (`wide.skip` across objects). -/
  | wideSkipO {P : Environment n → Prop} (w r : Width n) (m : Term n .memory) (p q : Term n .ptr)
      (v : Term n (.bv (8 * w.bytes))) (wal ral kp kq : Nat)
      (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
      Trail B R P (.wselect r (.wstore w m p v wal) q ral) (.wselect r m q ral)
  /-- `select_wstore_skip_O` (a byte read skips a wide store, across objects). -/
  | selectWstoreSkipO {P : Environment n → Prop} (w : Width n) (m : Term n .memory)
      (p q : Term n .ptr) (v : Term n (.bv (8 * w.bytes))) (wal kp kq : Nat)
      (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
      Trail B R P (.select (.wstore w m p v wal) q) (.select m q)
  /-- `wselect_store_skip_O` (a wide read skips a byte store, across objects). -/
  | wselectStoreSkipO {P : Environment n → Prop} (r : Width n) (m : Term n .memory)
      (p q : Term n .ptr) (v : Term n (.bv 8)) (ral kp kq : Nat)
      (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
      Trail B R P (.wselect r (.store m p v) q ral) (.wselect r m q ral)
  /-- `smap_skip_O` (`row.smap-skip` across objects). -/
  | smapSkipO {P : Environment n → Prop} (m : Term n .memory) (b q : Term n .ptr) (es : Entries n)
      (kb kq : Nat) (hb : provO B b = some kb) (hq : provO B q = some kq) (hbq : kb ≠ kq) :
      Trail B R P (.select (.smap m b es) q) (.select m q)
  /-- `wselect_smap_skip_O` (`wide.smap-skip` across objects). -/
  | wselectSmapSkipO {P : Environment n → Prop} (r : Width n) (m : Term n .memory)
      (b q : Term n .ptr) (es : Entries n) (ral kb kq : Nat)
      (hb : provO B b = some kb) (hq : provO B q = some kq) (hbq : kb ≠ kq) :
      Trail B R P (.wselect r (.smap m b es) q ral) (.wselect r m q ral)
  /-- `mfill_skip_O` (`row.mfill-skip-disjoint` across objects). -/
  | mfillSkipO {P : Environment n → Prop} (m : Term n .memory) (d q : Term n .ptr)
      (data : List Byte) (kd kq : Nat)
      (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
      Trail B R P (.select (.mfill m d data) q) (.select m q)
  /-- `wselect_mfill_skip_O` (`wide.mfill-skip-disjoint` across objects). -/
  | wselectMfillSkipO {P : Environment n → Prop} (r : Width n) (m : Term n .memory)
      (d q : Term n .ptr) (data : List Byte) (ral kd kq : Nat)
      (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
      Trail B R P (.wselect r (.mfill m d data) q ral) (.wselect r m q ral)
  /-- `mset_skip_O` (`row.mset-skip` across objects). -/
  | msetSkipO {P : Environment n → Prop} (m : Term n .memory) (d q : Term n .ptr)
      (l : Term n (.bv n)) (v : Term n (.bv 8)) (kd kq : Nat)
      (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
      Trail B R P (.select (.mset m d l v) q) (.select m q)
  /-- `mcopy_skip_O` (`row.mcopy-skip` across objects). -/
  | mcopySkipO {P : Environment n → Prop} (md ms : Term n .memory) (d src q : Term n .ptr)
      (l : Term n (.bv n)) (kd kq : Nat)
      (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
      Trail B R P (.select (.mcopy md ms d src l) q) (.select md q)
  /-- `mhavoc_skip_O` (`row.mhavoc-skip` across objects). -/
  | mhavocSkipO {P : Environment n → Prop} (m h : Term n .memory) (d q : Term n .ptr)
      (l : Term n (.bv n)) (kd kq : Nat)
      (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
      Trail B R P (.select (.mhavoc m h d l) q) (.select m q)
  /-- `wselect_mset_skip_O` (`wide.memop-skip` across objects, a set). -/
  | wselectMsetSkipO {P : Environment n → Prop} (r : Width n) (m : Term n .memory)
      (d q : Term n .ptr) (l : Term n (.bv n)) (v : Term n (.bv 8)) (ral kd kq : Nat)
      (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
      Trail B R P (.wselect r (.mset m d l v) q ral) (.wselect r m q ral)
  /-- `wselect_mcopy_skip_O` (`wide.memop-skip` across objects, a copy). -/
  | wselectMcopySkipO {P : Environment n → Prop} (r : Width n) (md ms : Term n .memory)
      (d src q : Term n .ptr) (l : Term n (.bv n)) (ral kd kq : Nat)
      (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
      Trail B R P (.wselect r (.mcopy md ms d src l) q ral) (.wselect r md q ral)
  /-- `wselect_mhavoc_skip_O` (`wide.memop-skip` across objects, a havoc). -/
  | wselectMhavocSkipO {P : Environment n → Prop} (r : Width n) (m h : Term n .memory)
      (d q : Term n .ptr) (l : Term n (.bv n)) (ral kd kq : Nat)
      (hd : provO B d = some kd) (hq : provO B q = some kq) (hdq : kd ≠ kq) :
      Trail B R P (.wselect r (.mhavoc m h d l) q ral) (.wselect r m q ral)
  /-- `wow_commute_O` (`wow.commute` across objects). -/
  | wowCommuteO {P : Environment n → Prop} (m : Term n .memory) (p q : Term n .ptr)
      (v w : Term n (.bv 8)) (kp kq : Nat)
      (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
      Trail B R P (.store (.store m q w) p v) (.store (.store m p v) q w)
  /-- `smap_commute_O` (`smap.commute` across objects). -/
  | smapCommuteO {P : Environment n → Prop} (m : Term n .memory) (b p : Term n .ptr)
      (es : Entries n) (v : Term n (.bv 8)) (kb kp : Nat)
      (hb : provO B b = some kb) (hp : provO B p = some kp) (hbp : kb ≠ kp) :
      Trail B R P (.store (.smap m b es) p v) (.smap (.store m p v) b es)
  /-- `wstore_commute_O` (two wide stores, across objects). -/
  | wstoreCommuteO {P : Environment n → Prop} (w r : Width n) (m : Term n .memory)
      (p q : Term n .ptr) (v : Term n (.bv (8 * w.bytes))) (u : Term n (.bv (8 * r.bytes)))
      (wal ral kp kq : Nat) (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
      Trail B R P (.wstore w (.wstore r m q u ral) p v wal)
        (.wstore r (.wstore w m p v wal) q u ral)
  /-- `wstore_store_commute_O` (a wide store and a byte store, across objects). -/
  | wstoreStoreCommuteO {P : Environment n → Prop} (w : Width n) (m : Term n .memory)
      (p q : Term n .ptr) (v : Term n (.bv (8 * w.bytes))) (u : Term n (.bv 8)) (wal kp kq : Nat)
      (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
      Trail B R P (.wstore w (.store m q u) p v wal) (.store (.wstore w m p v wal) q u)
  /-- `addr.prune-size0` at a read (`sim_prune_select`). -/
  | pruneSelect {P : Environment n → Prop} (dead : Term n .ptr → Bool) (hd : DeadSound B R dead)
      (m : Term n .memory) (a a' : Term n .ptr) (h : Prune.prune dead a = some a') :
      Trail B R P (.select m a) (.select m a')
  /-- `addr.prune-size0` at a store (`sim_prune_store`). -/
  | pruneStore {P : Environment n → Prop} (dead : Term n .ptr → Bool) (hd : DeadSound B R dead)
      (m : Term n .memory) (a a' : Term n .ptr) (v : Term n (.bv 8))
      (h : Prune.prune dead a = some a') :
      Trail B R P (.store m a v) (.store m a' v)
  /-- `row.smap-abort-stride` (`sim_smap_stride_skip`): LAYOUT, P3 and the
  gcd in every execution of the premise; the entry bound and the K window
  from the registry. -/
  | smapStrideSkip {P : Environment n → Prop} (m : Term n .memory) (b : Term n .ptr)
      (xs : Indices n) (c k o g : Int) (f : IndexFlag) (v : Term n (.bv 8)) (tail : Entries n)
      (kb : Nat) (hb : provO B b = some kb)
      (he : 0 ≤ o ∧ ((R kb).base.toNat : Int) + o < (2^n : Nat))
      (hk : k ≠ 0 → (R kb).fits ∧
        ((R kb).base.toNat : Int) + (R kb).size - ((2^n : Nat) : Int) ≤ k ∧
          k ≤ (R kb).base.toNat)
      (hd : ¬ g ∣ o-c-k)
      (h : ∀ ρ, P ρ → (b.eval ρ).addr = (R kb).base ∧ IndexPromise b xs c f ρ ∧
        g ∣ xs.integerSum f ρ) :
      Trail B R P (.select (.smap m b (.cons o v tail)) (.index b xs c k f))
        (.select (.smap m b tail) (.index b xs c k f))
  /-- `ite.same` keeping the then-branch (`sim_ite_same_then`). -/
  | iteSameThen {P : Environment n → Prop} {s : PTy} (c : Term n .bool) (t e : Term n s)
      (h : ∀ ρ, P ρ → c.eval ρ = false →
        observe s (e.eval ρ) = observe s (t.eval ρ) ∧ (Agree B R ρ e → Agree B R ρ t) ∧
          ProvLe B ρ e t) :
      Trail B R P (.ite c t e) t
  /-- `ite.same` keeping the else-branch (`sim_ite_same_else`). -/
  | iteSameElse {P : Environment n → Prop} {s : PTy} (c : Term n .bool) (t e : Term n s)
      (h : ∀ ρ, P ρ → c.eval ρ = true →
        observe s (t.eval ρ) = observe s (e.eval ρ) ∧ (Agree B R ρ t → Agree B R ρ e) ∧
          ProvLe B ρ t e) :
      Trail B R P (.ite c t e) e
  /-- `cmp.diff-base` on a cell compare (`sim_overlap_diff_base`). -/
  | overlapDiffBase {P : Environment n → Prop} (p q : Term n .ptr) (kp kq : Nat)
      (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
      Trail B R P (.unitOverlap p q) (.bool false)
  /-- `ptr.overlap.ite-push` on the first operand. -/
  | overlapIteLeft {P : Environment n → Prop} (c : Term n .bool) (p₁ p₂ q : Term n .ptr) :
      Trail B R P (.unitOverlap (.ite c p₁ p₂) q) (.ite c (.unitOverlap p₁ q) (.unitOverlap p₂ q))
  /-- `ptr.overlap.ite-push` on the second operand. -/
  | overlapIteRight {P : Environment n → Prop} (c : Term n .bool) (p q₁ q₂ : Term n .ptr) :
      Trail B R P (.unitOverlap p (.ite c q₁ q₂)) (.ite c (.unitOverlap p q₁) (.unitOverlap p q₂))
  /-- Erasure of the cell compare to the address compare. -/
  | overlapErase {P : Environment n → Prop} (p q : Term n .ptr) :
      Trail B R P (.unitOverlap p q) (.ptrEq p q)
  /-- `ptr.eq.cancel-num` on two nodes (`sim_ptrEq_cancel`). -/
  | ptrEqCancel {P : Environment n → Prop} (b b' : Term n .ptr) (xs ys : Indices n)
      (c k c' k' d l d' l' : Int) (f f' g g' : IndexFlag)
      (hcan : (c + k) - (c' + k') = (d + l) - (d' + l')) :
      Trail B R P (.ptrEq (.index b xs c k f) (.index b' ys d l g))
        (.ptrEq (.index b xs c' k' f') (.index b' ys d' l' g'))
  /-- `ptr.overlap.cancel-num` on two nodes, with the cancelled operands in
  their objects (`sim_overlap_cancel`). -/
  | overlapCancel {P : Environment n → Prop} (b b' : Term n .ptr) (xs ys : Indices n)
      (c k c' k' d l d' l' : Int) (f f' g g' : IndexFlag)
      (hcan : (c + k) - (c' + k') = (d + l) - (d' + l'))
      (hin : ∀ ρ, P ρ → InObject B R ρ (.index b xs c' k' f') ∧
        InObject B R ρ (.index b' ys d' l' g')) :
      Trail B R P (.unitOverlap (.index b xs c k f) (.index b' ys d l g))
        (.unitOverlap (.index b xs c' k' f') (.index b' ys d' l' g'))
/-- A trail on the entries of a store-map: the same offsets, a trail on each
value. -/
inductive TrailEnt (B : Bases) (R : Registry n) :
    (Environment n → Prop) → Entries n → Entries n → Prop where
  | nil {P : Environment n → Prop} : TrailEnt B R P .nil .nil
  | cons {P : Environment n → Prop} (off : Int) {v v' : Term n (.bv 8)} {es es' : Entries n} :
      Trail B R P v v' → TrailEnt B R P es es' → TrailEnt B R P (.cons off v es) (.cons off v' es')
/-- A trail on the indices of a node: the same strides, a trail on each
index. -/
inductive TrailIdx (B : Bases) (R : Registry n) :
    (Environment n → Prop) → Indices n → Indices n → Prop where
  | nil {P : Environment n → Prop} : TrailIdx B R P .nil .nil
  | cons {P : Environment n → Prop} {x x' : Term n (.bv n)} (stride : Int) {xs xs' : Indices n} :
      Trail B R P x x' → TrailIdx B R P xs xs' →
      TrailIdx B R P (.cons x stride xs) (.cons x' stride xs')
end

mutual
/-- Every step of a trail is a simulation in every execution satisfying its
premise, on a layout whose owner map owns the registered objects. -/
theorem Trail.sim {B : Bases} {R : Registry n} {P : Environment n → Prop}
    {own : Address n → Key} (hown : OwnsViews B R own) {s : PTy} {t u : Term n s}
    (h : Trail B R P t u) : ∀ ρ, P ρ → Sim B R ρ t u :=
  match h with
  | .refl x => fun ρ _ => Sim.refl B R ρ x
  | .trans h1 h2 => fun ρ hp => (h1.sim hown ρ hp).trans (h2.sim hown ρ hp)
  | .rowO m p q v => fun ρ _ => sim_row_O hown ρ m p q v
  | .rowSkipO m p q v kp kq hp hq hpq => fun ρ _ => sim_row_skip_O hown ρ m p q v kp kq hp hq hpq
  | .rowHit m p q v h => fun ρ hp => sim_row_hit ρ m p q v (h ρ hp)
  | .rowIte c m₁ m₂ q => fun ρ _ => sim_row_ite ρ c m₁ m₂ q
  | .wideIte r c m₁ m₂ q al => fun ρ _ => sim_wide_ite ρ r c m₁ m₂ q al
  | .loadLose p => fun ρ _ => sim_loadLose ρ p
  | .loadGainSelect m p h => fun ρ hp => sim_loadGain_select hown ρ m p (h ρ hp)
  | .loadGainStore m p v h => fun ρ hp => sim_loadGain_store hown ρ m p v (h ρ hp)
  | .loadGainOverlap p q h => fun ρ hp => sim_loadGain_overlap hown ρ p q (h ρ hp)
  | .ite hc ht he => fun ρ hp =>
      Sim.ite_congr (hc.sim hown ρ hp) (ht.sim hown ρ hp) (he.sim hown ρ hp)
  | .loadGainOverlap₂ p q h => fun ρ hp => sim_loadGain_overlap₂ hown ρ p q (h ρ hp)
  | .iteP hc ht he => fun ρ hp =>
      Sim.ite_congr_path (hc.sim hown ρ hp) (fun hcv => ht.sim hown ρ ⟨hp, hcv⟩)
        (fun hcv => he.sim hown ρ ⟨hp, hcv⟩)
  | .select hm ha => fun ρ hp => Sim.select_congr (hm.sim hown ρ hp) (ha.sim hown ρ hp)
  | .store hm ha hv => fun ρ hp =>
      Sim.store_congr (hm.sim hown ρ hp) (ha.sim hown ρ hp) (hv.sim hown ρ hp)
  | .unitOverlap h1 h2 => fun ρ hp => Sim.unitOverlap_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .index xs c k f hb => fun ρ hp => Sim.index_congr xs c k f (hb.sim hown ρ hp)
  | .fromBits h1 => fun ρ hp => Sim.fromBits_congr (h1.sim hown ρ hp)
  | .toBits h1 => fun ρ hp => Sim.toBits_congr (h1.sim hown ρ hp)
  | .eq h1 h2 => fun ρ hp => Sim.eq_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .boolNot h1 => fun ρ hp => Sim.boolNot_congr (h1.sim hown ρ hp)
  | .boolAnd h1 h2 => fun ρ hp => Sim.boolAnd_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .boolOr h1 h2 => fun ρ hp => Sim.boolOr_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .boolImpl h1 h2 => fun ρ hp => Sim.boolImpl_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .implP ha hb => fun ρ hp =>
      Sim.boolImpl_congr_path (ha ρ hp) (fun hav => hb.sim hown ρ ⟨hp, hav⟩)
  | .andP ha hb => fun ρ hp =>
      Sim.boolAnd_congr_path (ha ρ hp) (fun hav => hb.sim hown ρ ⟨hp, hav⟩)
  | .ult h1 h2 => fun ρ hp => Sim.ult_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .add h1 h2 => fun ρ hp => Sim.add_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .sub h1 h2 => fun ρ hp => Sim.sub_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .mul h1 h2 => fun ρ hp => Sim.mul_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .udiv h1 h2 => fun ρ hp => Sim.udiv_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .sdiv h1 h2 => fun ρ hp => Sim.sdiv_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .urem h1 h2 => fun ρ hp => Sim.urem_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .srem h1 h2 => fun ρ hp => Sim.srem_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .bvAnd h1 h2 => fun ρ hp => Sim.bvAnd_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .bvOr h1 h2 => fun ρ hp => Sim.bvOr_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .bvXor h1 h2 => fun ρ hp => Sim.bvXor_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .shl h1 h2 => fun ρ hp => Sim.shl_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .lshr h1 h2 => fun ρ hp => Sim.lshr_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .ashr h1 h2 => fun ρ hp => Sim.ashr_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .sext k h1 => fun ρ hp => Sim.sext_congr k (h1.sim hown ρ hp)
  | .zext k h1 => fun ρ hp => Sim.zext_congr k (h1.sim hown ρ hp)
  | .ne h1 h2 => fun ρ hp => Sim.ne_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .ule h1 h2 => fun ρ hp => Sim.ule_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .ugt h1 h2 => fun ρ hp => Sim.ugt_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .uge h1 h2 => fun ρ hp => Sim.uge_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .slt h1 h2 => fun ρ hp => Sim.slt_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .sle h1 h2 => fun ρ hp => Sim.sle_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .sgt h1 h2 => fun ρ hp => Sim.sgt_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .sge h1 h2 => fun ρ hp => Sim.sge_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .umulNoOverflow h1 h2 => fun ρ hp =>
      Sim.umulNoOverflow_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .smulNoOverflow h1 h2 => fun ρ hp =>
      Sim.smulNoOverflow_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .smulNoUnderflow h1 h2 => fun ρ hp =>
      Sim.smulNoUnderflow_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .boolEq h1 h2 => fun ρ hp => Sim.boolEq_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .boolNe h1 h2 => fun ρ hp => Sim.boolNe_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .extract start len h1 => fun ρ hp => Sim.extract_congr start len (h1.sim hown ρ hp)
  | .concat h1 h2 => fun ρ hp => Sim.concat_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .cast e h1 => fun ρ hp => Sim.cast_congr e (h1.sim hown ρ hp)
  | .addr h1 => fun ρ hp => Sim.addr_congr (h1.sim hown ρ hp)
  | .toInt h1 => fun ρ hp => Sim.toInt_congr (h1.sim hown ρ hp)
  | .fromInt h1 => fun ρ hp => Sim.fromInt_congr (h1.sim hown ρ hp)
  | .ptrEq h1 h2 => fun ρ hp => Sim.ptrEq_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .diff h1 h2 => fun ρ hp => Sim.diff_congr (h1.sim hown ρ hp) (h2.sim hown ρ hp)
  | .indexIdx b c k f hxs => fun ρ hp => Sim.indexIdx_congr b c k f (hxs.sim hown ρ hp)
  | .offset c k hxs => fun ρ hp => Sim.offset_congr c k (hxs.sim hown ρ hp)
  | .constMem h1 => fun ρ hp => Sim.constMem_congr (h1.sim hown ρ hp)
  | .mset hm hd hl hv => fun ρ hp =>
      Sim.mset_congr (hm.sim hown ρ hp) (hd.sim hown ρ hp) (hl.sim hown ρ hp) (hv.sim hown ρ hp)
  | .mcopy hmd hms hd hs hl => fun ρ hp =>
      Sim.mcopy_congr (hmd.sim hown ρ hp) (hms.sim hown ρ hp) (hd.sim hown ρ hp)
        (hs.sim hown ρ hp) (hl.sim hown ρ hp)
  | .mhavoc hm hh hd hl => fun ρ hp =>
      Sim.mhavoc_congr (hm.sim hown ρ hp) (hh.sim hown ρ hp) (hd.sim hown ρ hp) (hl.sim hown ρ hp)
  | .mfill data hm hd => fun ρ hp => Sim.mfill_congr data (hm.sim hown ρ hp) (hd.sim hown ρ hp)
  | .smap hm hb hes => fun ρ hp =>
      Sim.smap_congr (hm.sim hown ρ hp) (hb.sim hown ρ hp) (hes.sim hown ρ hp)
  | .wselect w al hm ha => fun ρ hp => Sim.wselect_congr w al (hm.sim hown ρ hp) (ha.sim hown ρ hp)
  | .wstore w al hm ha hv => fun ρ hp =>
      Sim.wstore_congr w al (hm.sim hown ρ hp) (ha.sim hown ρ hp) (hv.sim hown ρ hp)
  | .wideSkipO w r m p q v wal ral kp kq hp hq hpq => fun ρ _ =>
      sim_wide_skip_O hown ρ w r m p q v wal ral kp kq hp hq hpq
  | .selectWstoreSkipO w m p q v wal kp kq hp hq hpq => fun ρ _ =>
      sim_select_wstore_skip_O hown ρ w m p q v wal kp kq hp hq hpq
  | .wselectStoreSkipO r m p q v ral kp kq hp hq hpq => fun ρ _ =>
      sim_wselect_store_skip_O hown ρ r m p q v ral kp kq hp hq hpq
  | .smapSkipO m b q es kb kq hb hq hbq => fun ρ _ =>
      sim_smap_skip_O hown ρ m b q es kb kq hb hq hbq
  | .wselectSmapSkipO r m b q es ral kb kq hb hq hbq => fun ρ _ =>
      sim_wselect_smap_skip_O hown ρ r m b q es ral kb kq hb hq hbq
  | .mfillSkipO m d q data kd kq hd hq hdq => fun ρ _ =>
      sim_mfill_skip_O hown ρ m d q data kd kq hd hq hdq
  | .wselectMfillSkipO r m d q data ral kd kq hd hq hdq => fun ρ _ =>
      sim_wselect_mfill_skip_O hown ρ r m d q data ral kd kq hd hq hdq
  | .msetSkipO m d q l v kd kq hd hq hdq => fun ρ _ =>
      sim_mset_skip_O hown ρ m d q l v kd kq hd hq hdq
  | .mcopySkipO md ms d src q l kd kq hd hq hdq => fun ρ _ =>
      sim_mcopy_skip_O hown ρ md ms d src q l kd kq hd hq hdq
  | .mhavocSkipO m h d q l kd kq hd hq hdq => fun ρ _ =>
      sim_mhavoc_skip_O hown ρ m h d q l kd kq hd hq hdq
  | .wselectMsetSkipO r m d q l v ral kd kq hd hq hdq => fun ρ _ =>
      sim_wselect_mset_skip_O hown ρ r m d q l v ral kd kq hd hq hdq
  | .wselectMcopySkipO r md ms d src q l ral kd kq hd hq hdq => fun ρ _ =>
      sim_wselect_mcopy_skip_O hown ρ r md ms d src q l ral kd kq hd hq hdq
  | .wselectMhavocSkipO r m h d q l ral kd kq hd hq hdq => fun ρ _ =>
      sim_wselect_mhavoc_skip_O hown ρ r m h d q l ral kd kq hd hq hdq
  | .wowCommuteO m p q v w kp kq hp hq hpq => fun ρ _ =>
      sim_wow_commute_O hown ρ m p q v w kp kq hp hq hpq
  | .smapCommuteO m b p es v kb kp hb hp hbp => fun ρ _ =>
      sim_smap_commute_O hown ρ m b p es v kb kp hb hp hbp
  | .wstoreCommuteO w r m p q v u wal ral kp kq hp hq hpq => fun ρ _ =>
      sim_wstore_commute_O hown ρ w r m p q v u wal ral kp kq hp hq hpq
  | .wstoreStoreCommuteO w m p q v u wal kp kq hp hq hpq => fun ρ _ =>
      sim_wstore_store_commute_O hown ρ w m p q v u wal kp kq hp hq hpq
  | .pruneSelect _ hd m a a' h => fun ρ _ => sim_prune_select ρ hd m a a' h
  | .pruneStore _ hd m a a' v h => fun ρ _ => sim_prune_store ρ hd m a a' v h
  | .smapStrideSkip m b xs c k o g f v tail kb hb he hk hd h => fun ρ hp =>
      let ⟨hlay, h3, hg⟩ := h ρ hp
      sim_smap_stride_skip ρ m b xs c k o g f v tail kb hb hlay h3 ⟨he.1, hlay ▸ he.2⟩ hk hg hd
  | .iteSameThen c t e h => fun ρ hp =>
      sim_ite_same_then ρ c t e (fun hc => (h ρ hp hc).1) (fun hc => (h ρ hp hc).2.1)
        (fun hc => (h ρ hp hc).2.2)
  | .iteSameElse c t e h => fun ρ hp =>
      sim_ite_same_else ρ c t e (fun hc => (h ρ hp hc).1) (fun hc => (h ρ hp hc).2.1)
        (fun hc => (h ρ hp hc).2.2)
  | .overlapDiffBase p q kp kq hp hq hpq => fun ρ _ =>
      sim_overlap_diff_base hown ρ p q kp kq hp hq hpq
  | .overlapIteLeft c p₁ p₂ q => fun ρ _ => sim_overlap_ite_left ρ c p₁ p₂ q
  | .overlapIteRight c p q₁ q₂ => fun ρ _ => sim_overlap_ite_right ρ c p q₁ q₂
  | .overlapErase p q => fun ρ _ => sim_overlap_erase ρ p q
  | .ptrEqCancel b b' xs ys c k c' k' d l d' l' f f' g g' hcan => fun ρ _ =>
      sim_ptrEq_cancel ρ b b' xs ys c k c' k' d l d' l' f f' g g' hcan
  | .overlapCancel b b' xs ys c k c' k' d l d' l' f f' g g' hcan hin => fun ρ hp =>
      sim_overlap_cancel ρ b b' xs ys c k c' k' d l d' l' f f' g g' hcan (hin ρ hp)
termination_by structural h

/-- Every step of a trail on entries is a simulation on entries. -/
theorem TrailEnt.sim {B : Bases} {R : Registry n} {P : Environment n → Prop}
    {own : Address n → Key} (hown : OwnsViews B R own) {es es' : Entries n}
    (h : TrailEnt B R P es es') : ∀ ρ, P ρ → SimEnt B R ρ es es' :=
  match h with
  | .nil => fun _ _ => trivial
  | .cons _ hv hes => fun ρ hp => ⟨rfl, hv.sim hown ρ hp, hes.sim hown ρ hp⟩
termination_by structural h

/-- Every step of a trail on indices is a simulation on indices. -/
theorem TrailIdx.sim {B : Bases} {R : Registry n} {P : Environment n → Prop}
    {own : Address n → Key} (hown : OwnsViews B R own) {xs xs' : Indices n}
    (h : TrailIdx B R P xs xs') : ∀ ρ, P ρ → SimIdx B R ρ xs xs' :=
  match h with
  | .nil => fun _ _ => trivial
  | .cons _ hx hxs => fun ρ hp => ⟨rfl, hx.sim hown ρ hp, hxs.sim hown ρ hp⟩
termination_by structural h
end

/-- **Trail soundness.** On a layout whose owner map owns the registered
objects, a trail from `t` to `u` under `P` keeps `Agree` and the observed
value in every flat execution satisfying `P` where `t` agrees. -/
theorem trail_sound {B : Bases} {R : Registry n} {P : Environment n → Prop}
    {own : Address n → Key} (hown : OwnsViews B R own) {s : PTy} {t u : Term n s}
    (h : Trail B R P t u) (ρ : Environment n) (hp : P ρ) (ht : Agree B R ρ t) :
    Agree B R ρ u ∧ observe s (t.eval ρ) = observe s (u.eval ρ) :=
  let r := h.sim hown ρ hp ht
  ⟨r.1, r.2.1⟩

/-- **The unsat corollary.** On a disjoint layout, if the end `u` of a trail
from the query `t` is false in every execution satisfying `P`, then no
execution satisfying `P` where `t` agrees makes `t` true. -/
theorem trail_unsat {B : Bases} {R : Registry n} {P : Environment n → Prop}
    (hdis : LayoutDisjoint B R) {t u : Term n .bool} (h : Trail B R P t u)
    (hu : ∀ ρ, P ρ → u.eval ρ = false) :
    ¬ ∃ ρ, P ρ ∧ Agree B R ρ t ∧ t.eval ρ = true := by
  rintro ⟨ρ, hp, ht, htv⟩
  have e := (trail_sound (canonicalOwner_owns hdis) h ρ hp ht).2
  simp only [observe] at e
  rw [htv, hu ρ hp] at e
  cases e

end SeaM.Pointer.Object
