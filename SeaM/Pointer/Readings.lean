-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.ViewRewrites
import SeaM.Pointer.LeafSplit

/-! # Faithful readings: rewrites that keep the program's accesses

The program premises A-SEP, A-NULL and A-NOWRAP are global facts about the
accesses of the program's executions, and no rewrite changes them. A rule
that consumes a premise reads its accesses off the *rewritten* term, though:
the provenance of an access is the view base of its selected leaf, and its
integer offset is that view's integer reading (`SeaM.Pointer.View.accesses`).
The premise speaks about such an access only if the access is one the program
makes. This file states that requirement and proves it for the rewrites that
produce terms a consumer later reads.

* `Access.CellsIn x a`: `x` touches only cells of `a`, through the same
  provenance and with the same kind. `Access.Within x a` adds that the
  integer span of `x` lies inside that of `a`.
* `SetCellsIn T S`, `SetWithin T S`: every access of `T` lies in one of `S`.
  A-SEP, A-NULL and `Covered` transfer from `S` to `T` along `SetCellsIn`
  (`ASep.of_cellsIn`, `ANull.of_cellsIn`, `Covered.of_cellsIn`); A-NOWRAP
  needs `SetWithin` (`ANoWrap.of_within`).
* `ReadingPreserving B P t u`: in every environment satisfying `P`, the
  accesses of `u` lie within those of `t` (`SetWithin`). `ProvPreserving`
  is the same with `SetCellsIn`: provenances and cells are kept, integer
  offsets may change.
* `ProvReading B P t u`, `IntReading B P t u` for addresses: `u` has the
  address of `t`, and whenever the selected leaf of `u` has a view, so does
  that of `t`, with the same provenance (and, for `IntReading`, the same
  integer offset). At an access position, `IntReading` makes the accesses
  equal (`IntReading.accessAt`) and `ProvReading` keeps their cells
  (`ProvReading.accessAt`).

A rewrite chain `t₀ → … → tₖ` whose steps are each `ReadingPreserving` gives
`SetWithin (accesses tₖ) (accesses t₀)` (`ReadingPreserving.trans`). A
consumer that reads its redex in `tₖ` then gets the program's premise for the
accesses it reads (`row_skip_faithful`, `smap_stride_skip_faithful`).

A rewrite changes a reading in one of three ways.
* *Kept*: the step is `ReadingPreserving`, with `IntReading` at the address.
* *Lost*: the step keeps the provenance (`ProvReading`), but the integer
  offset changes by a multiple of `2^n`. This is harmless unless an integer
  consumer (R-STRIDE, the Ackermann stride) reads the changed node, and
  `ptrindex.absorb-k` is the one rewrite after which one does
  (`SeaM.Pointer.ReadingsExamples.absorbK_not_intReading`).
* *Created*: the rewritten term has a view where the program's syntax has
  none (`not_provReading_of_creates`). The access is then missing from the
  program's syntactic access set, and no premise of that set speaks about it:
  an offset pushed into an ite of two objects, a cancelled base mention, `p - k` read as
  `p + (-k)`, a resolved load (`SeaM.Pointer.ReadingsExamples`).

`validation/closure/theorem-map.json` records, for each consuming rule, the
readings it rests on and the transfer theorems, and for each producing
rewrite, the readings it keeps, loses or creates (the `reading` field). -/
namespace SeaM.Pointer.Readings
open SeaM.Premises SeaM.Pointer.View SeaM.Pointer.ViewRewrites

/-! ## Accesses within accesses -/

/-- `x` touches only cells of `a`, through the same provenance and with the
same kind. -/
def Access.CellsIn {n : Nat} (x a : Access n) : Prop :=
  x.prov = a.prov ∧ x.kind = a.kind ∧ ∀ y, x.cell y → a.cell y

/-- `x` is part of `a`: its cells are cells of `a`, and its integer span
`[x.off, x.off + x.width)` lies inside that of `a`. -/
def Access.Within {n : Nat} (x a : Access n) : Prop :=
  Access.CellsIn x a ∧ a.off ≤ x.off ∧ x.off + x.width ≤ a.off + a.width

/-- Every access of `T` touches only cells of an access of `S`, through the
same provenance and with the same kind. -/
def SetCellsIn {n : Nat} (T S : AccessSet n) : Prop :=
  ∀ x, T x → ∃ a, S a ∧ Access.CellsIn x a

/-- Every access of `T` is part of an access of `S`. -/
def SetWithin {n : Nat} (T S : AccessSet n) : Prop :=
  ∀ x, T x → ∃ a, S a ∧ Access.Within x a

theorem Access.CellsIn.refl {n : Nat} (x : Access n) : Access.CellsIn x x :=
  ⟨rfl, rfl, fun _ h => h⟩

theorem Access.Within.refl {n : Nat} (x : Access n) : Access.Within x x :=
  ⟨Access.CellsIn.refl x, Int.le_refl _, Int.le_refl _⟩

theorem Access.CellsIn.trans {n : Nat} {x a b : Access n} (h₁ : Access.CellsIn x a)
    (h₂ : Access.CellsIn a b) : Access.CellsIn x b :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, fun y hy => h₂.2.2 y (h₁.2.2 y hy)⟩

theorem Access.Within.trans {n : Nat} {x a b : Access n} (h₁ : Access.Within x a)
    (h₂ : Access.Within a b) : Access.Within x b :=
  ⟨h₁.1.trans h₂.1, by have := h₁.2; have := h₂.2; omega,
    by have := h₁.2; have := h₂.2; omega⟩

theorem SetWithin.cellsIn {n : Nat} {T S : AccessSet n} (h : SetWithin T S) :
    SetCellsIn T S := fun x hx => (h x hx).imp fun _ ⟨ha, hw⟩ => ⟨ha, hw.1⟩

theorem SetWithin.refl {n : Nat} (S : AccessSet n) : SetWithin S S :=
  fun x hx => ⟨x, hx, Access.Within.refl x⟩

theorem SetWithin.trans {n : Nat} {U T S : AccessSet n} (h₁ : SetWithin U T)
    (h₂ : SetWithin T S) : SetWithin U S := fun x hx =>
  let ⟨a, ha, hxa⟩ := h₁ x hx
  let ⟨b, hb, hab⟩ := h₂ a ha
  ⟨b, hb, hxa.trans hab⟩

theorem SetCellsIn.trans {n : Nat} {U T S : AccessSet n} (h₁ : SetCellsIn U T)
    (h₂ : SetCellsIn T S) : SetCellsIn U S := fun x hx =>
  let ⟨a, ha, hxa⟩ := h₁ x hx
  let ⟨b, hb, hab⟩ := h₂ a ha
  ⟨b, hb, hxa.trans hab⟩

/-- A subset is within. -/
theorem SetWithin.of_subset {n : Nat} {T S : AccessSet n} (h : ∀ x, T x → S x) :
    SetWithin T S := fun x hx => ⟨x, h x hx, Access.Within.refl x⟩

/-- Byte `j` of an access is part of it. -/
theorem Access.byte_within {n : Nat} (a : Access n) {j : Nat} (hj : j < a.width) :
    Access.Within (a.byte j) a := by
  refine ⟨⟨rfl, rfl, ?_⟩, by simp only [Access.byte]; omega, by simp only [Access.byte]; omega⟩
  rintro y ⟨i, hi, rfl⟩
  have : i = 0 := by simp [Access.byte] at hi; omega
  subst this
  exact ⟨j, hj, by simp [Access.byte, offset]⟩

/-! ## The premises transfer -/

/-- **A-SEP transfers** to accesses that keep the cells and provenances of
accesses of a separated set. -/
theorem _root_.SeaM.Premises.ASep.of_cellsIn {n : Nat} {S T : AccessSet n} (h : ASep S) (hT : SetCellsIn T S) :
    ASep T := by
  intro x y hx hy hne hk c hcx hcy
  obtain ⟨a, ha, hpa, hka, hca⟩ := hT x hx
  obtain ⟨b, hb, hpb, hkb, hcb⟩ := hT y hy
  exact h a b ha hb (by rw [← hpa, ← hpb]; exact hne) (by rw [← hka, ← hkb]; exact hk) c
    (hca c hcx) (hcb c hcy)

/-- **A-NULL transfers** along `SetCellsIn`: an access of positive width has a
cell, so the access it lies in has positive width too. -/
theorem _root_.SeaM.Premises.ANull.of_cellsIn {n : Nat} {R : Registry n} {S T : AccessSet n} (h : ANull R S)
    (hT : SetCellsIn T S) : ANull R T := by
  intro x hx hs
  obtain ⟨a, ha, hp, -, hc⟩ := hT x hx
  have h0 := h a ha (hp ▸ hs)
  apply Classical.byContradiction
  intro hw
  obtain ⟨k, hk, -⟩ := hc x.addr ⟨0, by omega, by simp [offset]⟩
  omega

/-- **A-NOWRAP transfers** along `SetWithin`: the integer span of each access
lies inside the span of a no-wrap access through the same provenance. -/
theorem _root_.SeaM.Premises.ANoWrap.of_within {n : Nat} {R : Registry n} {S T : AccessSet n} (h : ANoWrap R S)
    (hT : SetWithin T S) : ANoWrap R T := by
  intro x hx hw
  obtain ⟨a, ha, ⟨hp, -, -⟩, hlo, hhi⟩ := hT x hx
  have hna := h a ha (by omega)
  unfold NoWrap at *
  rw [hp]
  omega

/-- **`Covered` transfers** along `SetCellsIn`. -/
theorem _root_.SeaM.Premises.Covered.of_cellsIn {n : Nat} {S T : AccessSet n} {p : Nat} {k : Option AccessKind}
    {x : Address n} {w : Nat} (h : Covered T p k x w) (hT : SetCellsIn T S) :
    Covered S p k x w := by
  obtain ⟨a, ha, hp, hk, hc⟩ := h
  obtain ⟨b, hb, hpb, hkb, hcb⟩ := hT a ha
  refine ⟨b, hb, hpb ▸ hp, ?_, fun y hy => hcb y (hc y hy)⟩
  rw [← hkb]; exact hk

/-! ## Readings of terms -/

/-- **The rewritten term reads within the original.** In every environment
satisfying `P`, every access of `u` built from syntax is part of an access of
`t`: same provenance, same kind, its cells and its integer span inside. -/
def ReadingPreserving {n : Nat} (B : Bases) (P : Environment n → Prop) {s : PTy}
    (t u : Term n s) : Prop :=
  ∀ ρ, P ρ → SetWithin (accesses B ρ u) (accesses B ρ t)

/-- The rewritten term keeps provenances and cells; its integer offsets may
change. A-SEP and A-NULL transfer; A-NOWRAP does not. -/
def ProvPreserving {n : Nat} (B : Bases) (P : Environment n → Prop) {s : PTy}
    (t u : Term n s) : Prop :=
  ∀ ρ, P ρ → SetCellsIn (accesses B ρ u) (accesses B ρ t)

theorem ReadingPreserving.prov {n : Nat} {B : Bases} {P : Environment n → Prop} {s : PTy}
    {t u : Term n s} (h : ReadingPreserving B P t u) : ProvPreserving B P t u :=
  fun ρ hρ => (h ρ hρ).cellsIn

theorem ReadingPreserving.refl {n : Nat} (B : Bases) (P : Environment n → Prop) {s : PTy}
    (t : Term n s) : ReadingPreserving B P t t := fun _ _ => SetWithin.refl _

theorem ReadingPreserving.trans {n : Nat} {B : Bases} {P : Environment n → Prop} {s : PTy}
    {t u w : Term n s} (h₁ : ReadingPreserving B P t u) (h₂ : ReadingPreserving B P u w) :
    ReadingPreserving B P t w := fun ρ hρ => (h₂ ρ hρ).trans (h₁ ρ hρ)

theorem ProvPreserving.trans {n : Nat} {B : Bases} {P : Environment n → Prop} {s : PTy}
    {t u w : Term n s} (h₁ : ProvPreserving B P t u) (h₂ : ProvPreserving B P u w) :
    ProvPreserving B P t w := fun ρ hρ => (h₂ ρ hρ).trans (h₁ ρ hρ)

/-- A rewrite whose result makes a subset of the original's accesses (a ROW
skip drops the skipped write, an ite fold drops the dead branch). -/
theorem ReadingPreserving.of_subset {n : Nat} {B : Bases} {P : Environment n → Prop}
    {s : PTy} {t u : Term n s} (h : ∀ ρ, P ρ → ∀ x, accesses B ρ u x → accesses B ρ t x) :
    ReadingPreserving B P t u := fun ρ hρ => SetWithin.of_subset (h ρ hρ)

/-- **The provenance reading of an address.** `u` has the address of `t`, and
when the selected leaf of `u` has a view, the selected leaf of `t` has one
with the same provenance. -/
def ProvReading {n : Nat} (B : Bases) (P : Environment n → Prop) (t u : Term n .ptr) : Prop :=
  ∀ ρ, P ρ → (u.eval ρ).addr = (t.eval ρ).addr ∧
    ∀ v', view B (sel u ρ) = some v' → ∃ v, view B (sel t ρ) = some v ∧ v'.prov = v.prov

/-- **The integer reading of an address.** As `ProvReading`, and the two views
have the same integer offset. -/
def IntReading {n : Nat} (B : Bases) (P : Environment n → Prop) (t u : Term n .ptr) : Prop :=
  ∀ ρ, P ρ → (u.eval ρ).addr = (t.eval ρ).addr ∧
    ∀ v', view B (sel u ρ) = some v' →
      ∃ v, view B (sel t ρ) = some v ∧ v'.prov = v.prov ∧ v'.int ρ = v.int ρ

theorem IntReading.prov {n : Nat} {B : Bases} {P : Environment n → Prop} {t u : Term n .ptr}
    (h : IntReading B P t u) : ProvReading B P t u := fun ρ hρ =>
  ⟨(h ρ hρ).1, fun v' hv' => (((h ρ hρ).2 v' hv').imp fun _ ⟨hv, hp, _⟩ => ⟨hv, hp⟩)⟩

theorem IntReading.trans {n : Nat} {B : Bases} {P : Environment n → Prop}
    {t u w : Term n .ptr} (h₁ : IntReading B P t u) (h₂ : IntReading B P u w) :
    IntReading B P t w := fun ρ hρ =>
  ⟨((h₂ ρ hρ).1.trans (h₁ ρ hρ).1), fun v'' hv'' =>
    let ⟨v', hv', hp', hi'⟩ := (h₂ ρ hρ).2 v'' hv''
    let ⟨v, hv, hp, hi⟩ := (h₁ ρ hρ).2 v' hv'
    ⟨v, hv, hp'.trans hp, hi'.trans hi⟩⟩

theorem ProvReading.trans {n : Nat} {B : Bases} {P : Environment n → Prop}
    {t u w : Term n .ptr} (h₁ : ProvReading B P t u) (h₂ : ProvReading B P u w) :
    ProvReading B P t w := fun ρ hρ =>
  ⟨((h₂ ρ hρ).1.trans (h₁ ρ hρ).1), fun v'' hv'' =>
    let ⟨v', hv', hp'⟩ := (h₂ ρ hρ).2 v'' hv''
    let ⟨v, hv, hp⟩ := (h₁ ρ hρ).2 v' hv'
    ⟨v, hv, hp'.trans hp⟩⟩

/-- Two addresses whose selected leaves are equal in every environment read
alike (ite folds, the pull of a node into an ite). -/
theorem IntReading.of_sel {n : Nat} {B : Bases} {P : Environment n → Prop}
    {t u : Term n .ptr} (h : ∀ ρ, P ρ → sel u ρ = sel t ρ) : IntReading B P t u :=
  fun ρ hρ => ⟨by rw [← sel_addr ρ u, ← sel_addr ρ t, h ρ hρ],
    fun v' hv' => ⟨v', by rw [← h ρ hρ]; exact hv', rfl, rfl⟩⟩

/-- **A created reading.** When the rewritten address has a view on a path
where the original has none, no provenance reading of the original covers it:
the access is not one the program's syntax makes. -/
theorem not_provReading_of_creates {n : Nat} {B : Bases} {P : Environment n → Prop}
    {t u : Term n .ptr} {ρ : Environment n} (hρ : P ρ) (ht : view B (sel t ρ) = none)
    (hu : (view B (sel u ρ)).isSome) : ¬ ProvReading B P t u := by
  intro h
  obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp hu
  obtain ⟨v, hv, -⟩ := (h ρ hρ).2 v' hv'
  rw [ht] at hv
  cases hv

/-- At an access position, an address with the integer reading of `t` makes
an access of `t`. -/
theorem IntReading.accessAt {n : Nat} {B : Bases} {P : Environment n → Prop}
    {t u : Term n .ptr} (h : IntReading B P t u) {ρ : Environment n} (hρ : P ρ) {w : Nat}
    {k : AccessKind} {x : Access n} (hx : accessAt B u w k ρ x) : accessAt B t w k ρ x := by
  obtain ⟨v', hv', rfl⟩ := hx
  obtain ⟨ha, hr⟩ := h ρ hρ
  obtain ⟨v, hv, hp, hi⟩ := hr v' hv'
  exact ⟨v, hv, by rw [ha, hp, hi]⟩

/-- At an access position, an address with the provenance reading of `t`
makes an access with the cells of an access of `t`. -/
theorem ProvReading.accessAt {n : Nat} {B : Bases} {P : Environment n → Prop}
    {t u : Term n .ptr} (h : ProvReading B P t u) {ρ : Environment n} (hρ : P ρ) {w : Nat}
    {k : AccessKind} {x : Access n} (hx : accessAt B u w k ρ x) :
    ∃ a, accessAt B t w k ρ a ∧ Access.CellsIn x a := by
  obtain ⟨v', hv', rfl⟩ := hx
  obtain ⟨ha, hr⟩ := h ρ hρ
  obtain ⟨v, hv, hp⟩ := hr v' hv'
  exact ⟨_, ⟨v, hv, rfl⟩, hp, rfl, fun y hy => by simpa [Access.cell, ha] using hy⟩

/-! ## Congruence at the access positions

An address rewrite inside a load or a store keeps the accesses when it keeps
the address's reading (`IntReading`) and the accesses of the address term
itself (its nested loads). With `ProvReading` only, provenances and cells are
kept. -/

section Congruence
variable {n : Nat} {B : Bases} {P : Environment n → Prop}

theorem ReadingPreserving.select (m : Term n .memory) {t u : Term n .ptr}
    (hr : IntReading B P t u) (ha : ReadingPreserving B P t u) :
    ReadingPreserving B P (.select m t) (.select m u) := by
  intro ρ hρ x hx
  rcases hx with hx | hx | hx
  · exact ⟨x, Or.inl (hr.accessAt hρ hx), Access.Within.refl x⟩
  · exact ⟨x, Or.inr (Or.inl hx), Access.Within.refl x⟩
  · obtain ⟨a, h, hw⟩ := ha ρ hρ x hx
    exact ⟨a, Or.inr (Or.inr h), hw⟩

theorem ProvPreserving.select (m : Term n .memory) {t u : Term n .ptr}
    (hr : ProvReading B P t u) (ha : ProvPreserving B P t u) :
    ProvPreserving B P (.select m t) (.select m u) := by
  intro ρ hρ x hx
  rcases hx with hx | hx | hx
  · obtain ⟨a, h, hc⟩ := hr.accessAt hρ hx
    exact ⟨a, Or.inl h, hc⟩
  · exact ⟨x, Or.inr (Or.inl hx), Access.CellsIn.refl x⟩
  · obtain ⟨a, h, hw⟩ := ha ρ hρ x hx
    exact ⟨a, Or.inr (Or.inr h), hw⟩

theorem ReadingPreserving.store (m : Term n .memory) (v : Term n (.bv 8)) {t u : Term n .ptr}
    (hr : IntReading B P t u) (ha : ReadingPreserving B P t u) :
    ReadingPreserving B P (.store m t v) (.store m u v) := by
  intro ρ hρ x hx
  rcases hx with hx | hx | hx | hx
  · exact ⟨x, Or.inl (hr.accessAt hρ hx), Access.Within.refl x⟩
  · exact ⟨x, Or.inr (Or.inl hx), Access.Within.refl x⟩
  · obtain ⟨a, h, hw⟩ := ha ρ hρ x hx
    exact ⟨a, Or.inr (Or.inr (Or.inl h)), hw⟩
  · exact ⟨x, Or.inr (Or.inr (Or.inr hx)), Access.Within.refl x⟩

theorem ProvPreserving.store (m : Term n .memory) (v : Term n (.bv 8)) {t u : Term n .ptr}
    (hr : ProvReading B P t u) (ha : ProvPreserving B P t u) :
    ProvPreserving B P (.store m t v) (.store m u v) := by
  intro ρ hρ x hx
  rcases hx with hx | hx | hx | hx
  · obtain ⟨a, h, hc⟩ := hr.accessAt hρ hx
    exact ⟨a, Or.inl h, hc⟩
  · exact ⟨x, Or.inr (Or.inl hx), Access.CellsIn.refl x⟩
  · obtain ⟨a, h, hw⟩ := ha ρ hρ x hx
    exact ⟨a, Or.inr (Or.inr (Or.inl h)), hw⟩
  · exact ⟨x, Or.inr (Or.inr (Or.inr hx)), Access.CellsIn.refl x⟩

theorem ReadingPreserving.wselect (w : Width n) (m : Term n .memory) (al : Nat)
    {t u : Term n .ptr} (hr : IntReading B P t u) (ha : ReadingPreserving B P t u) :
    ReadingPreserving B P (.wselect w m t al) (.wselect w m u al) := by
  intro ρ hρ x hx
  rcases hx with hx | hx | hx
  · exact ⟨x, Or.inl (hr.accessAt hρ hx), Access.Within.refl x⟩
  · exact ⟨x, Or.inr (Or.inl hx), Access.Within.refl x⟩
  · obtain ⟨a, h, hw⟩ := ha ρ hρ x hx
    exact ⟨a, Or.inr (Or.inr h), hw⟩

theorem ProvPreserving.wselect (w : Width n) (m : Term n .memory) (al : Nat)
    {t u : Term n .ptr} (hr : ProvReading B P t u) (ha : ProvPreserving B P t u) :
    ProvPreserving B P (.wselect w m t al) (.wselect w m u al) := by
  intro ρ hρ x hx
  rcases hx with hx | hx | hx
  · obtain ⟨a, h, hc⟩ := hr.accessAt hρ hx
    exact ⟨a, Or.inl h, hc⟩
  · exact ⟨x, Or.inr (Or.inl hx), Access.CellsIn.refl x⟩
  · obtain ⟨a, h, hw⟩ := ha ρ hρ x hx
    exact ⟨a, Or.inr (Or.inr h), hw⟩

theorem ReadingPreserving.wstore (w : Width n) (m : Term n .memory)
    (v : Term n (.bv (8 * w.bytes))) (al : Nat) {t u : Term n .ptr}
    (hr : IntReading B P t u) (ha : ReadingPreserving B P t u) :
    ReadingPreserving B P (.wstore w m t v al) (.wstore w m u v al) := by
  intro ρ hρ x hx
  rcases hx with hx | hx | hx | hx
  · exact ⟨x, Or.inl (hr.accessAt hρ hx), Access.Within.refl x⟩
  · exact ⟨x, Or.inr (Or.inl hx), Access.Within.refl x⟩
  · obtain ⟨a, h, hw⟩ := ha ρ hρ x hx
    exact ⟨a, Or.inr (Or.inr (Or.inl h)), hw⟩
  · exact ⟨x, Or.inr (Or.inr (Or.inr hx)), Access.Within.refl x⟩

theorem ProvPreserving.wstore (w : Width n) (m : Term n .memory)
    (v : Term n (.bv (8 * w.bytes))) (al : Nat) {t u : Term n .ptr}
    (hr : ProvReading B P t u) (ha : ProvPreserving B P t u) :
    ProvPreserving B P (.wstore w m t v al) (.wstore w m u v al) := by
  intro ρ hρ x hx
  rcases hx with hx | hx | hx | hx
  · obtain ⟨a, h, hc⟩ := hr.accessAt hρ hx
    exact ⟨a, Or.inl h, hc⟩
  · exact ⟨x, Or.inr (Or.inl hx), Access.CellsIn.refl x⟩
  · obtain ⟨a, h, hw⟩ := ha ρ hρ x hx
    exact ⟨a, Or.inr (Or.inr (Or.inl h)), hw⟩
  · exact ⟨x, Or.inr (Or.inr (Or.inr hx)), Access.CellsIn.refl x⟩

/-- A rewrite of the memory operand of a load keeps the load's own access. -/
theorem ReadingPreserving.select_mem {m m' : Term n .memory} (a : Term n .ptr)
    (hm : ReadingPreserving B P m m') :
    ReadingPreserving B P (.select m a) (.select m' a) := by
  intro ρ hρ x hx
  rcases hx with hx | hx | hx
  · exact ⟨x, Or.inl hx, Access.Within.refl x⟩
  · obtain ⟨a, h, hw⟩ := hm ρ hρ x hx
    exact ⟨a, Or.inr (Or.inl h), hw⟩
  · exact ⟨x, Or.inr (Or.inr hx), Access.Within.refl x⟩

/-- A node over a rewritten base keeps the base's reading. -/
theorem IntReading.index {t u : Term n .ptr} (h : IntReading B P t u) (xs : Indices n)
    (c k : Int) (f : IndexFlag) : IntReading B P (.index t xs c k f) (.index u xs c k f) := by
  intro ρ hρ
  obtain ⟨ha, hr⟩ := h ρ hρ
  refine ⟨by simp [Term.eval, Value.addr_add, ha], fun v' hv' => ?_⟩
  simp only [sel, view, Option.map_eq_some_iff] at hv' ⊢
  obtain ⟨w', hw', rfl⟩ := hv'
  obtain ⟨w, hw, hp, hi⟩ := hr w' hw'
  exact ⟨_, ⟨w, hw, rfl⟩, hp, by simp [PView.addNode, hi]⟩

theorem ProvReading.index {t u : Term n .ptr} (h : ProvReading B P t u) (xs : Indices n)
    (c k : Int) (f : IndexFlag) : ProvReading B P (.index t xs c k f) (.index u xs c k f) := by
  intro ρ hρ
  obtain ⟨ha, hr⟩ := h ρ hρ
  refine ⟨by simp [Term.eval, Value.addr_add, ha], fun v' hv' => ?_⟩
  simp only [sel, view, Option.map_eq_some_iff] at hv' ⊢
  obtain ⟨w', hw', rfl⟩ := hv'
  obtain ⟨w, hw, hp⟩ := hr w' hw'
  exact ⟨_, ⟨w, hw, rfl⟩, hp⟩

theorem ReadingPreserving.index {t u : Term n .ptr} (h : ReadingPreserving B P t u)
    (xs : Indices n) (c k : Int) (f : IndexFlag) :
    ReadingPreserving B P (.index t xs c k f) (.index u xs c k f) := by
  intro ρ hρ x hx
  rcases hx with hx | hx
  · obtain ⟨a, h, hw⟩ := h ρ hρ x hx
    exact ⟨a, Or.inl h, hw⟩
  · exact ⟨x, Or.inr hx, Access.Within.refl x⟩

end Congruence

/-! ## Ite folds (`ite.same`, `ite.true`, `ite.false`, `ite.neg-cond`)

An ite fold keeps the branch every environment selects, so it keeps every
access and, at an address, the selected leaf. The promise a branch carries
under its guard is a separate question (`SeaMTest.Pointer.Index.IteSame`). -/

section Ite
variable {n : Nat} {B : Bases} {P : Environment n → Prop}

theorem ite_same_reading {s : PTy} (c : Term n .bool) (t : Term n s) :
    ReadingPreserving B P (.ite c t t) t :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses]; cases c.eval ρ <;> simp [hx]

theorem ite_true_reading {s : PTy} (t e : Term n s) :
    ReadingPreserving B P (.ite (.bool true) t e) t :=
  ReadingPreserving.of_subset fun ρ _ x hx => by simp [accesses, Term.eval, hx]

theorem ite_false_reading {s : PTy} (t e : Term n s) :
    ReadingPreserving B P (.ite (.bool false) t e) e :=
  ReadingPreserving.of_subset fun ρ _ x hx => by simp [accesses, Term.eval, hx]

/-- Swapping the branches under a negated condition (`ite.neg-cond`): the new
condition makes no access the old one does not make. -/
theorem ite_swap_reading {s : PTy} (c c' : Term n .bool) (t e : Term n s)
    (hc : ∀ ρ, P ρ → c'.eval ρ = !c.eval ρ)
    (ha : ∀ ρ, P ρ → ∀ x, accesses B ρ c' x → accesses B ρ c x) :
    ReadingPreserving B P (.ite c t e) (.ite c' e t) :=
  ReadingPreserving.of_subset fun ρ hρ x hx => by
    simp only [accesses, hc ρ hρ] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (ha ρ hρ x hx)
    · cases h : c.eval ρ <;> simp_all

theorem ite_same_int (c : Term n .bool) (t : Term n .ptr) :
    IntReading B P (.ite c t t) t :=
  IntReading.of_sel fun ρ _ => by cases c.eval ρ <;> simp [sel, *]

theorem ite_true_int (t e : Term n .ptr) : IntReading B P (.ite (.bool true) t e) t :=
  IntReading.of_sel fun ρ _ => by simp [sel, Term.eval]

theorem ite_false_int (t e : Term n .ptr) : IntReading B P (.ite (.bool false) t e) e :=
  IntReading.of_sel fun ρ _ => by simp [sel, Term.eval]

theorem ite_swap_int (c c' : Term n .bool) (t e : Term n .ptr)
    (hc : ∀ ρ, P ρ → c'.eval ρ = !c.eval ρ) : IntReading B P (.ite c t e) (.ite c' e t) :=
  IntReading.of_sel fun ρ hρ => by
    simp only [sel, hc ρ hρ]; cases c.eval ρ <;> simp

/-- `ite.bool`: `ite(c, true, false)` is `c`. -/
theorem ite_bool_reading (c : Term n .bool) :
    ReadingPreserving B P (.ite c (.bool true) (.bool false)) c :=
  ReadingPreserving.of_subset fun _ _ _ hx => Or.inl hx

end Ite

/-! ## Read splits at ite addresses (`row.leaf-split`, `row.leaf-split-node`,
`wide.ite-split`)

The read at `ite c a b` is, on the path `c`, the read at `a`: the split reads
the same leaf with the same view. -/

section LeafSplit
variable {n : Nat} {B : Bases} {P : Environment n → Prop}

theorem select_ite_reading (m : Term n .memory) (c : Term n .bool) (a b : Term n .ptr) :
    ReadingPreserving B P (.select m (.ite c a b)) (.ite c (.select m a) (.select m b)) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses, accessAt, sel] at hx ⊢
    cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, Term.eval] at hx ⊢ <;>
      rcases hx with hx | hx | hx | hx <;> simp_all

theorem wselect_ite_reading (w : Width n) (m : Term n .memory) (c : Term n .bool)
    (a b : Term n .ptr) (al : Nat) :
    ReadingPreserving B P (.wselect w m (.ite c a b) al)
      (.ite c (.wselect w m a al) (.wselect w m b al)) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses, accessAt, sel] at hx ⊢
    cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte, Term.eval] at hx ⊢ <;>
      rcases hx with hx | hx | hx | hx <;> simp_all

theorem select_node_ite_reading (m : Term n .memory) (cnd : Term n .bool) (b1 b2 : Term n .ptr)
    (xs : Indices n) (c k : Int) (f : IndexFlag) :
    ReadingPreserving B P (.select m (.index (.ite cnd b1 b2) xs c k f))
      (.ite cnd (.select m (.index b1 xs c k f)) (.select m (.index b2 xs c k f))) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses, accessAt, sel] at hx ⊢
    cases hc : cnd.eval ρ <;>
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Term.eval] at hx ⊢ <;>
      rcases hx with hx | hx | hx | hx | hx <;> simp_all

end LeafSplit

/-! ## Node rewrites (`ptrindex.*`) -/

section Nodes
variable {n : Nat} {B : Bases}

theorem accessesIdx_append (ρ : Environment n) (xs ys : Indices n) (x : Access n) :
    accessesIdx B ρ (IndexNormalization.Indices.append xs ys) x ↔
      accessesIdx B ρ xs x ∨ accessesIdx B ρ ys x := by
  cases xs with
  | nil => simp [IndexNormalization.Indices.append, accessesIdx]
  | cons v s xs =>
    simp [IndexNormalization.Indices.append, accessesIdx, accessesIdx_append ρ xs ys x, or_assoc]
termination_by xs

/-- **A node rewrite over the same base keeps the provenance.** Any change of
the indices, `c`, `K` or the flag that keeps the address keeps the view base:
the view of a node is its base's view plus the node's offset. -/
theorem node_prov (b : Term n .ptr) (xs xs' : Indices n) (c c' k k' : Int) (f f' : IndexFlag)
    {P : Environment n → Prop}
    (ha : ∀ ρ, P ρ → ((Term.index b xs' c' k' f').eval ρ).addr =
      ((Term.index b xs c k f).eval ρ).addr) :
    ProvReading B P (.index b xs c k f) (.index b xs' c' k' f') := by
  intro ρ hρ
  refine ⟨ha ρ hρ, fun v' hv' => ?_⟩
  simp only [sel, view, Option.map_eq_some_iff] at hv' ⊢
  obtain ⟨w, hw, rfl⟩ := hv'
  exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩

/-- A node rewrite over the same base keeps the integer offset iff the node's
integer offset (`Σ x·s + c + K`, indices read with the flag) is unchanged. -/
theorem node_int (b : Term n .ptr) (xs xs' : Indices n) (c c' k k' : Int) (f f' : IndexFlag)
    {P : Environment n → Prop}
    (ha : ∀ ρ, P ρ → ((Term.index b xs' c' k' f').eval ρ).addr =
      ((Term.index b xs c k f).eval ρ).addr)
    (hi : ∀ ρ, P ρ → xs'.integerSum f' ρ + c' + k' = xs.integerSum f ρ + c + k) :
    IntReading B P (.index b xs c k f) (.index b xs' c' k' f') := by
  intro ρ hρ
  refine ⟨ha ρ hρ, fun v' hv' => ?_⟩
  simp only [sel, view, Option.map_eq_some_iff] at hv' ⊢
  obtain ⟨w, hw, rfl⟩ := hv'
  exact ⟨_, ⟨w, hw, rfl⟩, rfl, by simp only [PView.addNode]; rw [hi ρ hρ]⟩

/-- `ptrindex.fold` keeping a flag that fits (the C++ fold of a promised
node): the numeral `v`, read with the flag's reading, goes into `c`. Integer
offset and accesses kept exactly. -/
theorem fold_reading (b : Term n .ptr) (pre post : Indices n) (v : BitVec n) (s c k : Int)
    (f : IndexFlag) {P : Environment n → Prop} :
    IntReading B P (.index b (IndexNormalization.Indices.append pre (.cons (.bv v) s post)) c k f)
        (.index b (IndexNormalization.Indices.append pre post) (c + s * indexInteger f v) k f) ∧
      ReadingPreserving B P
        (.index b (IndexNormalization.Indices.append pre (.cons (.bv v) s post)) c k f)
        (.index b (IndexNormalization.Indices.append pre post) (c + s * indexInteger f v) k f) := by
  refine ⟨node_int b _ _ c _ k k f f (fun ρ _ => ?_) (fun ρ _ => ?_), ?_⟩
  · have := IndexNormalization.index_fold b pre post v (indexInteger f v) s c k f f
      (indexInteger_bits f v) ρ trivial
    simpa [observe] using this.symm
  · simp only [IndexNormalization.Indices.integerSum_append, Indices.integerSum, Term.eval]
    rw [Int.mul_comm s]
    omega
  · refine ReadingPreserving.of_subset fun ρ _ x hx => ?_
    simp only [accesses, accessesIdx_append, accessesIdx] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inr hx))

/-- `ptrindex.fold` to an unflagged node, `ptrindex.fold-dropped-flags`, and
the `mod 2^n` reduction of `c`: the provenance is kept (`node_prov`); the
integer offset changes by a multiple of `2^n`, on a node no integer consumer
reads. -/
theorem constMod_prov (b : Term n .ptr) (xs : Indices n) (c k : Int) (f : IndexFlag)
    {P : Environment n → Prop} :
    ProvReading B P (.index b xs c k f) (.index b xs (c % (2 ^ n : Nat)) k f) :=
  node_prov b xs xs c _ k k f f fun ρ _ => by
    have := IndexNormalization.index_constant_mod b xs c k f ρ trivial
    simpa [observe] using this.symm

/-- `ptrindex.pull-ite` (base an ite): the node pushed into the branches
selects the same leaf (`pullIte_sel`) and makes the same accesses. -/
theorem pullIte_reading (g : Term n .bool) (p q : Term n .ptr) (xs : Indices n) (c k : Int)
    (f : IndexFlag) {P : Environment n → Prop} :
    IntReading B P (.index (.ite g p q) xs c k f) (.ite g (.index p xs c k f) (.index q xs c k f)) ∧
      ReadingPreserving B P (.index (.ite g p q) xs c k f)
        (.ite g (.index p xs c k f) (.index q xs c k f)) := by
  refine ⟨IntReading.of_sel fun ρ _ => (pullIte_sel ρ g p q xs c k f).symm, ?_⟩
  refine ReadingPreserving.of_subset fun ρ _ x hx => ?_
  simp only [accesses] at hx ⊢
  cases hg : g.eval ρ <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;>
    exact or_assoc.mpr hx

/-- `ptrindex.pull-ite-index` (a stride-1 index an ite): the node is pushed
into the branches of its index. The view's integer reading reads the index
by its value, which is the selected branch's: exact. -/
theorem pullIteIndex_reading (b : Term n .ptr) (g : Term n .bool) (x y : Term n (.bv n))
    (xs : Indices n) (c k : Int) (f : IndexFlag) {P : Environment n → Prop} :
    IntReading B P (.index b (.cons (.ite g x y) 1 xs) c k f)
        (.ite g (.index b (.cons x 1 xs) c k f) (.index b (.cons y 1 xs) c k f)) ∧
      ReadingPreserving B P (.index b (.cons (.ite g x y) 1 xs) c k f)
        (.ite g (.index b (.cons x 1 xs) c k f) (.index b (.cons y 1 xs) c k f)) := by
  constructor
  · intro ρ _
    cases hg : g.eval ρ
    all_goals
      refine ⟨by simp [Term.eval, Indices.eval, hg], fun v' hv' => ?_⟩
      simp only [sel, hg, Bool.false_eq_true, ↓reduceIte, view, Option.map_eq_some_iff] at hv' ⊢
      obtain ⟨w, hw, rfl⟩ := hv'
      exact ⟨_, ⟨w, hw, rfl⟩, rfl, by simp [PView.addNode, Indices.integerSum, Term.eval, hg]⟩
  · refine ReadingPreserving.of_subset fun ρ _ a ha => ?_
    simp only [accesses, accessesIdx] at ha ⊢
    cases hg : g.eval ρ <;> simp only [hg, Bool.false_eq_true, ↓reduceIte] at ha ⊢ <;>
      rcases ha with ha | ha | ha | ha <;> simp [ha]

/-- `ptrindex.merge` and `ptrindex.base-num` (pointer form): the node over a
node is one node over the inner base. The provenance is kept; the integer
offset is kept iff the stored `c` and `K` sum to the unreduced ones
(`merge_int_iff`). The accesses of the address term are kept. -/
theorem merge_reading (b : Term n .ptr) (xs ys : Indices n) (c1 k1 c2 k2 c k : Int)
    (f1 f2 g : IndexFlag) {P : Environment n → Prop}
    (ha : ∀ ρ, P ρ → ((Term.index b (IndexNormalization.Indices.append xs ys) c k g).eval ρ).addr =
      ((Term.index (.index b xs c1 k1 f1) ys c2 k2 f2).eval ρ).addr) :
    ProvReading B P (.index (.index b xs c1 k1 f1) ys c2 k2 f2)
        (.index b (IndexNormalization.Indices.append xs ys) c k g) ∧
      ReadingPreserving B P (.index (.index b xs c1 k1 f1) ys c2 k2 f2)
        (.index b (IndexNormalization.Indices.append xs ys) c k g) := by
  constructor
  · intro ρ hρ
    refine ⟨ha ρ hρ, fun v' hv' => ?_⟩
    simp only [sel, view, Option.map_map, Option.map_eq_some_iff] at hv' ⊢
    obtain ⟨w, hw, rfl⟩ := hv'
    exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  · refine ReadingPreserving.of_subset fun ρ _ x hx => ?_
    simp only [accesses, accessesIdx_append] at hx ⊢
    exact or_assoc.mpr hx

/-- `ptrindex.cancel-neg`: dropping the pairs `(x, s)` and `(0 - x, s)`
(`IndexNormalization.index_cancel_neg`) keeps the provenance (`node_prov`) and
removes accesses only. The integer offset changes by `x * s - x * s` read as
integers, a multiple of `2^n` (the C++ fires on unflagged nodes only, which no
integer consumer reads). -/
theorem cancelNeg_reading (b : Term n .ptr) (pre mid post : Indices n) (x : Term n (.bv n))
    (s c k : Int) (f g : IndexFlag) {P : Environment n → Prop} :
    ProvReading B P
        (.index b (IndexNormalization.Indices.append pre
          (.cons x s (IndexNormalization.Indices.append mid (.cons (.sub (.bv 0) x) s post)))) c k f)
        (.index b (IndexNormalization.Indices.append pre
          (IndexNormalization.Indices.append mid post)) c k g) ∧
      ReadingPreserving B P
        (.index b (IndexNormalization.Indices.append pre
          (.cons x s (IndexNormalization.Indices.append mid (.cons (.sub (.bv 0) x) s post)))) c k f)
        (.index b (IndexNormalization.Indices.append pre
          (IndexNormalization.Indices.append mid post)) c k g) := by
  refine ⟨node_prov b _ _ c c k k f g fun ρ _ => ?_, ?_⟩
  · have := IndexNormalization.index_cancel_neg b pre mid post x s c k f g ρ trivial
    simpa [observe] using this.symm
  · refine ReadingPreserving.of_subset fun ρ _ a ha => ?_
    simp only [accesses, accessesIdx_append, accessesIdx] at ha ⊢
    rcases ha with h | h | h | h <;> simp [h]

/-- `ptrindex.cancel-neg` with `(0 - x, s)` before `(x, s)`, as `cancelNeg_reading`. -/
theorem cancelNeg_rev_reading (b : Term n .ptr) (pre mid post : Indices n) (x : Term n (.bv n))
    (s c k : Int) (f g : IndexFlag) {P : Environment n → Prop} :
    ProvReading B P
        (.index b (IndexNormalization.Indices.append pre
          (.cons (.sub (.bv 0) x) s (IndexNormalization.Indices.append mid (.cons x s post)))) c k f)
        (.index b (IndexNormalization.Indices.append pre
          (IndexNormalization.Indices.append mid post)) c k g) ∧
      ReadingPreserving B P
        (.index b (IndexNormalization.Indices.append pre
          (.cons (.sub (.bv 0) x) s (IndexNormalization.Indices.append mid (.cons x s post)))) c k f)
        (.index b (IndexNormalization.Indices.append pre
          (IndexNormalization.Indices.append mid post)) c k g) := by
  refine ⟨node_prov b _ _ c c k k f g fun ρ _ => ?_, ?_⟩
  · have := IndexNormalization.index_cancel_neg_rev b pre mid post x s c k f g ρ trivial
    simpa [observe] using this.symm
  · refine ReadingPreserving.of_subset fun ρ _ a ha => ?_
    simp only [accesses, accessesIdx_append, accessesIdx] at ha ⊢
    rcases ha with h | h | h | h <;> simp [h]

/-- `ptrindex.absorb-k` (C++ fires it on a promised inner node): provenance
and accesses kept; the integer offset only when `signed((c + K₀) mod 2^n) = c + K₀` (`absorbK_int_iff`,
`absorbK_not_intReading`). -/
theorem absorbK_reading (b : Term n .ptr) (xs : Indices n) (c' k' c k : Int) (f : IndexFlag)
    {P : Environment n → Prop} :
    ProvReading B P (.index (.index b xs c' k' f) .nil c k .plain)
        (.index b xs c' (k' + (BitVec.ofInt n (c + k)).toInt) f) ∧
      ReadingPreserving B P (.index (.index b xs c' k' f) .nil c k .plain)
        (.index b xs c' (k' + (BitVec.ofInt n (c + k)).toInt) f) := by
  constructor
  · intro ρ _
    refine ⟨?_, fun v' hv' => ?_⟩
    · simp only [Term.eval, Value.addr_add, Indices.eval, BitVec.ofInt_add, BitVec.ofInt_toInt,
        BitVec.add_assoc]
      ac_rfl
    · simp only [sel, view, Option.map_map, Option.map_eq_some_iff] at hv' ⊢
      obtain ⟨w, hw, rfl⟩ := hv'
      exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  · refine ReadingPreserving.of_subset fun ρ _ x hx => ?_
    simp only [accesses, accessesIdx] at hx ⊢
    exact Or.inl hx

/-- `ptrindex.trivial`: an unflagged node with no index and `c + K = 0 mod 2^n`
is its base. The provenance is kept; the integer offset changes by `c + K`,
a multiple of `2^n`, unless `c + K = 0`. -/
theorem trivial_reading (b : Term n .ptr) (c k : Int) (f : IndexFlag)
    (h : BitVec.ofInt n (c + k) = 0) {P : Environment n → Prop} :
    ProvReading B P (.index b .nil c k f) b ∧ ReadingPreserving B P (.index b .nil c k f) b ∧
      (c + k = 0 → IntReading B P (.index b .nil c k f) b) := by
  have haddr : ∀ ρ, (b.eval ρ).addr = ((Term.index b .nil c k f).eval ρ).addr := fun ρ => by
    rw [IndexNormalization.index_trivial b c k f h ρ]
  have hint : c + k = 0 → IntReading B P (.index b .nil c k f) b := by
    intro h0 ρ _
    refine ⟨haddr ρ, fun v' hv' => ⟨v'.addNode .nil c k f, by simp [sel, view, hv'], rfl, ?_⟩⟩
    simp [PView.addNode, Indices.integerSum]; omega
  refine ⟨fun ρ _ => ⟨haddr ρ, fun v' hv' =>
    ⟨v'.addNode .nil c k f, by simp [sel, view, hv'], rfl⟩⟩, ?_, hint⟩
  exact ReadingPreserving.of_subset fun ρ _ x hx => Or.inl hx

/-- `ptrindex.base-num`, flat-sum form: the numeral summand of the base goes
into `c`. The provenance is kept: the view of `r + v` is `r`'s view plus a
summand. -/
theorem baseNum_reading (r : Term n (.bv n)) (v : BitVec n) (xs : Indices n) (c k : Int)
    (f g : IndexFlag) {P : Environment n → Prop} :
    ProvReading B P (.index (.fromBits (.add r (.bv v))) xs c k f)
        (.index (.fromBits r) xs (c + v.toNat) k g) ∧
      ReadingPreserving B P (.index (.fromBits (.add r (.bv v))) xs c k f)
        (.index (.fromBits r) xs (c + v.toNat) k g) := by
  constructor
  · intro ρ _
    refine ⟨?_, fun v' hv' => ?_⟩
    · have := IndexNormalization.index_base_num r v xs c k f g ρ trivial
      simpa [observe] using this.symm
    · simp only [sel, view, Option.map_eq_some_iff] at hv' ⊢
      obtain ⟨w, hw, rfl⟩ := hv'
      refine ⟨_, ⟨w.addRight (.cast rfl (.bv v)), ?_, rfl⟩, rfl⟩
      simp [hw, mentionsBase]
  · refine ReadingPreserving.of_subset fun ρ _ x hx => ?_
    simp only [accesses] at hx ⊢
    rcases hx with hx | hx
    · exact Or.inl (Or.inl hx)
    · exact Or.inr hx

end Nodes

/-! ## `addressPlus` against the program's `addr.add`

`op::ptr::addressPlus` (`withByteOffset`, the byte address of a wide access,
the offset pushed into an ite) builds the address the program writes as
`addr.add(a, o)` (`progAdd`). When `a` has a view, the two read alike in
provenance; in integer offset only on a promised node or an ite of them. When
`a` is an ite whose leaves view different objects (or one leaf none), the
program's syntax has no view (a view of an ite needs one base for both
branches) and `addressPlus` creates one per leaf. -/

section AddressPlus
variable {n : Nat} {B : Bases}

theorem view_index_some {b : Term n .ptr} {xs : Indices n} {c k : Int} {f : IndexFlag}
    {v : PView n} (h : view B (Term.index b xs c k f) = some v) :
    ∃ w, view B b = some w ∧ v = w.addNode xs c k f := by
  simp only [view, Option.map_eq_some_iff] at h
  obtain ⟨w, hw, rfl⟩ := h
  exact ⟨w, hw, rfl⟩

/-- **`addressPlus` on a promised node keeps the program's reading** of
`addr.add(a, o)`: provenance and integer offset. -/
theorem addressPlus_flagged_reading (b : Term n .ptr) (xs : Indices n) (c k : Int)
    (f : IndexFlag) (hf : flagged f = true) (o : BitVec n)
    (hv : (view B (Term.index b xs c k f)).isSome) {P : Environment n → Prop} :
    IntReading B P (progAdd (.index b xs c k f) o) (addressPlus (.index b xs c k f) o) := by
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hv
  obtain ⟨w, hw, rfl⟩ := view_index_some hva
  intro ρ _
  refine ⟨?_, fun v' hv' => ?_⟩
  · rw [addressPlus_addr]; simp [progAdd, Term.eval]
  · have hap : addressPlus (.index b xs c k f) o = .index b xs c (k + o.toInt) f := by
      simp [addressPlus, withByteOffset, hf]
    rw [hap] at hv'
    obtain ⟨u, hu, hp, -, hi⟩ := view_sel B ρ b w hw
    simp only [sel, view, hu, Option.map_some, Option.some.injEq] at hv'
    subst hv'
    have hsp : sel (progAdd (.index b xs c k f) o) ρ = progAdd (.index b xs c k f) o := by
      simp [progAdd, sel]
    refine ⟨(w.addNode xs c k f).addRight (.cast rfl (.bv o)),
      by rw [hsp]; exact progAdd_view B _ o _ hva, by simp [PView.addNode, PView.addRight, hp], ?_⟩
    simp [PView.addNode, PView.addRight, Term.eval, hi]; omega

/-- `addressPlus` on a term with a view that is not a promised node keeps
the provenance of the program's `addr.add(a, o)`; the integer offset is
stored mod `2^n` (`addressPlus_plain_int_iff`, `addressPlus_other_int_iff`). -/
theorem addressPlus_prov (a : Term n .ptr) (o : BitVec n) (hv : (view B a).isSome)
    {P : Environment n → Prop} : ProvReading B P (progAdd a o) (addressPlus a o) := by
  obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp hv
  intro ρ _
  refine ⟨by rw [addressPlus_addr]; simp [progAdd, Term.eval], fun v' hv' => ?_⟩
  have hsp : sel (progAdd a o) ρ = progAdd a o := by simp [progAdd, sel]
  refine ⟨_, by rw [hsp]; exact progAdd_view B a o va hva, ?_⟩
  obtain ⟨u, hu, hpu⟩ := view_sel_prov (ρ := ρ) hva
  unfold addressPlus at hv'
  split at hv'
  · rename_i r hr
    obtain ⟨v'', hv'', hp, -⟩ := withByteOffset_int B _ ρ a r hr u hu
    rw [hv''] at hv'
    cases hv'
    simpa [PView.addRight, hpu] using hp
  · split at hv'
    · rename_i b xs c K _
      obtain ⟨w, hw, rfl⟩ := view_index_some hva
      obtain ⟨u', hu', hpu'⟩ := view_sel_prov (ρ := ρ) hw
      simp only [sel, view, hu', Option.map_some, Option.some.injEq] at hv'
      subst hv'
      simpa [PView.addNode, PView.addRight] using hpu'
    · simp only [sel, view, hu, Option.map_some, Option.some.injEq] at hv'
      subst hv'
      simpa [PView.addNode, PView.addRight] using hpu

end AddressPlus

/-! ## Flat sums (`add.normalize`, `sub.*`)

A view reads a flat sum through its one summand that mentions a base; the
other summands are read by value. Commuting two summands keeps the reading;
re-associating keeps the provenance but reads the scalar summands grouped
differently, so the integer offset may change by `2^n`
(`SeaM.Pointer.ViewRewritesExamples.flat_fold_control`). A cancellation that
removes a base mention creates a view (`not_provReading_of_creates`). -/

section Sums
variable {n : Nat} {B : Bases}

/-- A term with a view mentions a base. -/
theorem mentionsBase_of_view :
    ∀ {s : PTy} (t : Term n s) (v : PView n), view B t = some v → mentionsBase B t = true
  | _, .var s name, v, h => by
      cases s <;> simp only [view, reduceCtorEq] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨k, hk, -⟩ := h
      simp [mentionsBase, hk]
  | _, .index b xs c k f, v, h => by
      simp only [view, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, -⟩ := h
      simp [mentionsBase, mentionsBase_of_view b w hw]
  | _, .fromInt v', v, h => by
      simp only [view] at h; simp [mentionsBase, mentionsBase_of_view v' v h]
  | _, .fromBits v', v, h => by
      simp only [view] at h; simp [mentionsBase, mentionsBase_of_view v' v h]
  | _, .addr p, v, h => by
      simp only [view] at h; simp [mentionsBase, mentionsBase_of_view p v h]
  | _, .toInt p, v, h => by
      simp only [view] at h; simp [mentionsBase, mentionsBase_of_view p v h]
  | _, .toBits p, v, h => by
      simp only [view] at h; simp [mentionsBase, mentionsBase_of_view p v h]
  | _, @Term.add _ bits a b, v, h => by
      simp only [view] at h
      split at h
      · cases hva : view B a <;> cases hvb : view B b <;> simp only [hva, hvb] at h
        · cases h
        · rename_i vb
          simp [mentionsBase, mentionsBase_of_view b vb hvb]
        · rename_i va
          simp [mentionsBase, mentionsBase_of_view a va hva]
        · cases h
      · cases h
  | _, .bool _, v, h => by simp [view] at h
  | _, .bv _, v, h => by simp [view] at h
  | _, @Term.ite _ s c t e, v, h => by
      have iht := fun w hw => mentionsBase_of_view t w hw
      cases s
      case ptr =>
        simp only [view] at h
        cases ht : view B t <;> cases he : view B e <;> simp only [ht, he, reduceCtorEq] at h
        simp [mentionsBase, iht _ ht]
      all_goals simp [view] at h
  | _, .eq _ _, v, h => by simp [view] at h
  | _, .ult _ _, v, h => by simp [view] at h
  | _, .sub _ _, v, h => by simp [view] at h
  | _, .mul _ _, v, h => by simp [view] at h
  | _, .extract _ _ _, v, h => by simp [view] at h
  | _, .concat _ _, v, h => by simp [view] at h
  | _, .cast _ _, v, h => by simp [view] at h
  | _, .ptrEq _ _, v, h => by simp [view] at h
  | _, .unitOverlap _ _, v, h => by simp [view] at h
  | _, .diff _ _, v, h => by simp [view] at h
  | _, .offset _ _ _, v, h => by simp [view] at h
  | _, .constMem _, v, h => by simp [view] at h
  | _, .select _ _, v, h => by simp [view] at h
  | _, .store _ _ _, v, h => by simp [view] at h
  | _, .mset _ _ _ _, v, h => by simp [view] at h
  | _, .mcopy _ _ _ _ _, v, h => by simp [view] at h
  | _, .mhavoc _ _ _ _, v, h => by simp [view] at h
  | _, .smap _ _ _, v, h => by simp [view] at h
  | _, .wselect _ _ _ _, v, h => by simp [view] at h
  | _, .wstore _ _ _ _ _, v, h => by simp [view] at h
termination_by structural _ t => t

theorem view_none_of_not_mentions {s : PTy} {t : Term n s} (h : mentionsBase B t = false) :
    view B t = none := by
  cases hv : view B t with
  | none => rfl
  | some v => rw [mentionsBase_of_view t v hv] at h; cases h

theorem view_fromInt (v : Term n (.bv n)) : view B (Term.fromInt v) = view B v := by
  simp only [view]

/-- The view of a sum, unfolded at the pointer width. -/
theorem view_add (x y : Term n (.bv n)) :
    view B (Term.add x y) = match view B x, view B y with
      | some v, none => if mentionsBase B y then none else some (v.addRight (.cast rfl y))
      | none, some v => if mentionsBase B x then none else some (PView.addLeft (.cast rfl x) v)
      | _, _ => none := by
  simp only [view]
  rfl

/-- Commuting the two summands of a flat pointer sum keeps its reading. -/
theorem add_comm_reading (x y : Term n (.bv n)) {P : Environment n → Prop} :
    IntReading B P (.fromInt (.add x y)) (.fromInt (.add y x)) := by
  intro ρ _
  refine ⟨by simp [Term.eval, BitVec.add_comm], fun v' hv' => ?_⟩
  have hs : ∀ t : Term n (.bv n), sel (.fromInt t) ρ = .fromInt t := fun _ => by simp [sel]
  rw [hs, view_fromInt, view_add] at hv'
  rw [hs, view_fromInt, view_add]
  cases hx : view B x <;> cases hy : view B y <;> simp only [hx, hy] at hv' ⊢
  · cases hv'
  · rename_i vy
    split at hv'
    · cases hv'
    · cases hv'
      rename_i hm
      simp only [hm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
      simp [PView.addRight, PView.addLeft, Term.eval, Int.add_comm]
  · rename_i vx
    split at hv'
    · cases hv'
    · cases hv'
      rename_i hm
      simp only [hm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, exists_eq_left']
      simp [PView.addRight, PView.addLeft, Term.eval, Int.add_comm]
  · cases hv'

/-- Re-associating a flat pointer sum keeps the provenance. -/
theorem add_assoc_prov (x y z : Term n (.bv n)) {P : Environment n → Prop} :
    ProvReading B P (.fromInt (.add (.add x y) z)) (.fromInt (.add x (.add y z))) := by
  intro ρ _
  refine ⟨by simp [Term.eval, BitVec.add_assoc], fun v' hv' => ?_⟩
  have hs : ∀ t : Term n (.bv n), sel (.fromInt t) ρ = .fromInt t := fun _ => by simp [sel]
  rw [hs, view_fromInt, view_add] at hv'
  rw [hs, view_fromInt, view_add, view_add x y]
  have hyz := view_add (B := B) y z
  cases hx : view B x <;> simp only [hx] at hv' ⊢
  · -- the base is in `y + z`
    cases hvyz : view B (Term.add y z) <;> simp only [hvyz] at hv'
    · cases hv'
    rename_i w
    split at hv'
    · cases hv'
    rename_i hmx
    cases hv'
    rw [hyz] at hvyz
    cases hy : view B y <;> cases hz : view B z <;> simp only [hy, hz] at hvyz
    · cases hvyz
    · rename_i vz
      split at hvyz
      · cases hvyz
      rename_i hmy
      cases hvyz
      simp [hmx, hmy, mentionsBase, PView.addLeft]
    · rename_i vy
      split at hvyz
      · cases hvyz
      rename_i hmz
      cases hvyz
      simp [hmx, hmz, PView.addLeft, PView.addRight]
    · cases hvyz
  · -- the base is `x`
    rename_i vx
    cases hvyz : view B (Term.add y z) <;> simp only [hvyz] at hv'
    · split at hv'
      · cases hv'
      rename_i hm
      cases hv'
      simp only [mentionsBase, Bool.not_eq_true, Bool.or_eq_false_iff] at hm
      have hy := view_none_of_not_mentions (B := B) hm.1
      have hz := view_none_of_not_mentions (B := B) hm.2
      simp [hy, hz, hm.1, hm.2, PView.addRight]
    · cases hv'

end Sums

/-! ## ROW results and store maps

A ROW decision returns the written value, the read below the write, or a
splice of the two: the result reads only accesses the original reads. A
store-map entry is the write of the store it replaces. -/

section Row
variable {n : Nat} {B : Bases} {P : Environment n → Prop}

/-- `row.store-skip`: the read below a skipped write. -/
theorem row_skip_reading (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) :
    ReadingPreserving B P (.select (.store m p v) q) (.select m q) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inr (Or.inl hx)))
    · exact Or.inr (Or.inr hx)

/-- `row.store-hit`: the written value. -/
theorem row_hit_reading (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) :
    ReadingPreserving B P (.select (.store m p v) q) v :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses]
    exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hx))))

/-- The accesses of `repeatByte v k` are those of `v` (none for `k = 0`). -/
theorem accesses_repeatByte (ρ : Environment n) (v : Term n (.bv 8)) :
    ∀ k x, accesses B ρ (Term.repeatByte v k) x → accesses B ρ v x
  | 0, _, hx => by simp [Term.repeatByte, accesses] at hx
  | k + 1, x, hx => by
    simp only [Term.repeatByte, accesses] at hx
    rcases hx with hx | hx
    · exact hx
    · exact accesses_repeatByte ρ v k x hx

/-- `row.const-array`: the read of a constant memory is its value; the value's accesses
are the memory's. -/
theorem const_read_reading (v : Term n (.bv 8)) (a : Term n .ptr) :
    ReadingPreserving B P (.select (.constMem v) a) v :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses]
    exact Or.inr (Or.inl hx)

/-- `wide.const-array`: the wide read of a constant memory is its value repeated. -/
theorem wide_const_read_reading (w : Width n) (v : Term n (.bv 8)) (a : Term n .ptr) (al : Nat) :
    ReadingPreserving B P (.wselect w (.constMem v) a al) (Term.repeatByte v w.bytes) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses]
    exact Or.inr (Or.inl (accesses_repeatByte ρ v _ x hx))

/-- `row.mset-skip` (and the mcopy and mhavoc forms): the read below a
skipped range write. -/
theorem mset_skip_reading (m : Term n .memory) (d q : Term n .ptr) (l : Term n (.bv n))
    (v : Term n (.bv 8)) :
    ReadingPreserving B P (.select (.mset m d l v) q) (.select m q) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inr (Or.inl hx)))
    · exact Or.inr (Or.inr hx)

/-- `row.smap-skip`, `row.smap-abort-skip`, R-STRIDE: the read below a skipped
store-map entry. -/
theorem smap_skip_reading (m : Term n .memory) (b q : Term n .ptr) (o : Int)
    (v : Term n (.bv 8)) (tail : Entries n) :
    ReadingPreserving B P (.select (.smap m b (.cons o v tail)) q) (.select (.smap m b tail) q) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses, accessesEnt] at hx ⊢
    rcases hx with hx | (hx | hx | hx) | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inl hx))
    · exact Or.inr (Or.inl (Or.inr (Or.inl hx)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hx)))))
    · exact Or.inr (Or.inr hx)

/-- `wide.skip`: the wide read below a skipped wide write. -/
theorem wide_skip_reading (r w : Width n) (m : Term n .memory) (a b : Term n .ptr)
    (v : Term n (.bv (8 * w.bytes))) (al ral : Nat) :
    ReadingPreserving B P (.wselect r (.wstore w m a v al) b ral) (.wselect r m b ral) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inr (Or.inl hx)))
    · exact Or.inr (Or.inr hx)

/-- `wide.splice` (and `wide.sub`, `wide.hit`, which keep a part of it): the
read below with the written value in place. -/
theorem wide_splice_reading (r w : Width n) (m : Term n .memory) (a b : Term n .ptr)
    (v : Term n (.bv (8 * w.bytes))) (al ral k : Nat) (h : k + w.bytes ≤ r.bytes) :
    ReadingPreserving B P (.wselect r (.wstore w m a v al) b ral)
      (Term.splice (.wselect r m b ral) v k h) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [Term.splice, accesses] at hx ⊢
    rcases hx with (hx | hx | hx) | hx | (hx | hx | hx)
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inr (Or.inl hx)))
    · exact Or.inr (Or.inr hx)
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hx))))
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inr (Or.inl hx)))
    · exact Or.inr (Or.inr hx)

/-- The entry `k ↦ v` of a store map over `b` makes the write of the store at
the node `b + k` it replaces: same provenance, address and integer offset. -/
theorem entryAt_accessAt (b : Term n .ptr) (k : Int) (f : IndexFlag) (ρ : Environment n)
    (x : Access n) (hx : entryAt B b k ρ x) :
    accessAt B (.index b .nil k 0 f) 1 .write ρ x := by
  obtain ⟨v, hv, rfl⟩ := hx
  refine ⟨v.addNode .nil k 0 f, by simp [sel, view, hv], ?_⟩
  simp [Term.eval, Value.addr_add, Indices.eval, PView.addNode, Indices.integerSum]

/-- `smap.new`, `smap.insert`: a store at `b + k` becomes the entry `k ↦ v`
of a store map over `b`. -/
theorem smap_insert_reading (m : Term n .memory) (b : Term n .ptr) (k : Int) (f : IndexFlag)
    (v : Term n (.bv 8)) (es : Entries n) :
    ReadingPreserving B P (.store (.smap m b es) (.index b .nil k 0 f) v)
      (.smap m b (.cons k v es)) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses, accessesEnt, accessesIdx] at hx ⊢
    rcases hx with hx | hx | hx | hx | hx
    · exact Or.inr (Or.inl (Or.inl hx))
    · exact Or.inr (Or.inr (Or.inl (Or.inl hx)))
    · exact Or.inl (entryAt_accessAt b k f ρ x hx)
    · exact Or.inr (Or.inr (Or.inr hx))
    · exact Or.inr (Or.inl (Or.inr (Or.inr hx)))

/-- `row.mset-hit`: the set value. -/
theorem mset_hit_reading (m : Term n .memory) (d q : Term n .ptr) (l : Term n (.bv n))
    (v : Term n (.bv 8)) : ReadingPreserving B P (.select (.mset m d l v) q) v :=
  ReadingPreserving.of_subset fun _ _ _ hx => Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr hx)))))

/-- `row.mhavoc-hit`: the read of the havoc memory. -/
theorem mhavoc_hit_reading (m h : Term n .memory) (d q : Term n .ptr) (l : Term n (.bv n)) :
    ReadingPreserving B P (.select (.mhavoc m h d l) q) (.select h q) :=
  ReadingPreserving.of_subset fun _ _ x hx => by
    simp only [accesses] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hx))))
    · exact Or.inr (Or.inr hx)

/-- `row.mhavoc-skip`: the read below a skipped havoc. -/
theorem mhavoc_skip_reading (m h : Term n .memory) (d q : Term n .ptr) (l : Term n (.bv n)) :
    ReadingPreserving B P (.select (.mhavoc m h d l) q) (.select m q) :=
  ReadingPreserving.of_subset fun _ _ x hx => by
    simp only [accesses] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inr (Or.inl hx)))
    · exact Or.inr (Or.inr hx)

/-- `row.mfill-hit`: a data byte, a numeral, which makes no access. -/
theorem mfill_hit_reading (m : Term n .memory) (d q : Term n .ptr) (data : List Byte) (b : Byte) :
    ReadingPreserving B P (.select (.mfill m d data) q) (.bv b) :=
  ReadingPreserving.of_subset fun _ _ _ hx => hx.elim

/-- `row.mfill-skip`, `row.mfill-skip-disjoint`: the read below a skipped fill. -/
theorem mfill_skip_reading (m : Term n .memory) (d q : Term n .ptr) (data : List Byte) :
    ReadingPreserving B P (.select (.mfill m d data) q) (.select m q) :=
  ReadingPreserving.of_subset fun _ _ x hx => by
    simp only [accesses] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inr (Or.inl hx)))
    · exact Or.inr (Or.inr hx)

/-- `wide.mfill-hit`: a numeral. -/
theorem wselect_mfill_hit_reading (r : Width n) (m : Term n .memory) (d q : Term n .ptr)
    (data : List Byte) (al : Nat) (v : BitVec (8 * r.bytes)) :
    ReadingPreserving B P (.wselect r (.mfill m d data) q al) (.bv v) :=
  ReadingPreserving.of_subset fun _ _ _ hx => hx.elim

/-- `wide.mfill-skip`, `wide.mfill-skip-disjoint`: the wide read below a skipped fill. -/
theorem wselect_mfill_skip_reading (r : Width n) (m : Term n .memory) (d q : Term n .ptr)
    (data : List Byte) (al : Nat) :
    ReadingPreserving B P (.wselect r (.mfill m d data) q al) (.wselect r m q al) :=
  ReadingPreserving.of_subset fun _ _ x hx => by
    simp only [accesses] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inr (Or.inl hx)))
    · exact Or.inr (Or.inr hx)

/-- `mem.fill-replicate`: the mset writes the fill's range (`k < 2^n`, so the numeral
length is `k`), through the same destination. -/
theorem mfill_replicate_reading (m : Term n .memory) (d : Term n .ptr) (k : Nat) (v : Byte)
    (hk : k < 2 ^ n) :
    ReadingPreserving B P (.mfill m d (List.replicate k v))
      (.mset m d (.bv (BitVec.ofNat n k)) (.bv v)) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses, Term.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
      List.length_replicate] at hx ⊢
    rcases hx with hx | hx | hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
    · exact hx.elim
    · exact hx.elim

/-- `row.mcopy-skip`: the read below a skipped copy. -/
theorem mcopy_skip_reading (md ms : Term n .memory) (d s q : Term n .ptr) (l : Term n (.bv n)) :
    ReadingPreserving B P (.select (.mcopy md ms d s l) q) (.select md q) :=
  ReadingPreserving.of_subset fun _ _ x hx => by
    simp only [accesses] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hx))))
    · exact Or.inr (Or.inr hx)

/-- `row.ite`: a read over a conditional memory reads each branch on its
path, at the same address. -/
theorem select_mem_ite_reading (c : Term n .bool) (m₁ m₂ : Term n .memory) (q : Term n .ptr) :
    ReadingPreserving B P (.select (.ite c m₁ m₂) q) (.ite c (.select m₁ q) (.select m₂ q)) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses] at hx ⊢
    cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;>
      rcases hx with hx | hx | hx | hx
    all_goals first
      | exact Or.inl hx
      | exact Or.inr (Or.inl (Or.inl hx))
      | exact Or.inr (Or.inl (Or.inr hx))
      | exact Or.inr (Or.inr hx)

/-- `row.smap-hit`, `row.smap-abort-hit`: the entry value. -/
theorem smap_hit_reading (m : Term n .memory) (b q : Term n .ptr) (o : Int)
    (v : Term n (.bv 8)) (tail : Entries n) :
    ReadingPreserving B P (.select (.smap m b (.cons o v tail)) q) v :=
  ReadingPreserving.of_subset fun _ _ x hx => by
    simp only [accesses, accessesEnt]
    exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hx)))))

/-- `row.smap-miss`: the read below a store map with no matching entry. -/
theorem smap_miss_reading (m : Term n .memory) (b q : Term n .ptr) (es : Entries n) :
    ReadingPreserving B P (.select (.smap m b es) q) (.select m q) :=
  ReadingPreserving.of_subset fun _ _ x hx => by
    simp only [accesses] at hx ⊢
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr (Or.inl (Or.inl hx))
    · exact Or.inr (Or.inr hx)

/-- `smap.noop`: a store the map already holds is dropped. -/
theorem smap_noop_reading (m : Term n .memory) (b a : Term n .ptr) (v : Term n (.bv 8))
    (es : Entries n) :
    ReadingPreserving B P (.store (.smap m b es) a v) (.smap m b es) :=
  ReadingPreserving.of_subset fun _ _ _ hx => Or.inr (Or.inl hx)

/-- The store at the node `b + k` makes the write of the entry `k ↦ v`. -/
theorem accessAt_entryAt (b : Term n .ptr) (k : Int) (f : IndexFlag) (ρ : Environment n)
    (x : Access n) (hx : accessAt B (.index b .nil k 0 f) 1 .write ρ x) : entryAt B b k ρ x := by
  obtain ⟨v', hv', rfl⟩ := hx
  simp only [sel, view, Option.map_eq_some_iff] at hv'
  obtain ⟨v, hv, rfl⟩ := hv'
  refine ⟨v, hv, ?_⟩
  simp [Term.eval, Value.addr_add, Indices.eval, PView.addNode, Indices.integerSum]

/-- `smap.expanded`: an entry `k ↦ v` becomes the store at the node `b + k`. -/
theorem smap_expand_reading (m : Term n .memory) (b : Term n .ptr) (k : Int) (f : IndexFlag)
    (v : Term n (.bv 8)) (es : Entries n) :
    ReadingPreserving B P (.smap m b (.cons k v es))
      (.store (.smap m b es) (.index b .nil k 0 f) v) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses, accessesEnt, accessesIdx] at hx ⊢
    rcases hx with hx | (hx | hx | hx) | (hx | hx) | hx
    · exact Or.inr (Or.inr (Or.inl (accessAt_entryAt b k f ρ x hx)))
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr (Or.inr (Or.inr hx)))
    · exact Or.inr (Or.inl hx)
    · cases hx
    · exact Or.inr (Or.inr (Or.inr (Or.inl hx)))

end Row


/-! ## Bytes of a wide access (`wide.split-read`, `wide.expand-write`,
`wide.expanded`)

A wide access split into bytes reads byte `j` at the node `a + j`. That
access is byte `j` of the wide access: same provenance, cells inside, integer
offset `off + j` (`Access.byte_within`). -/

/-- **A byte of a wide access is part of it.** -/
theorem byte_accessAt_within {n : Nat} {B : Bases} (a : Term n .ptr) (f : IndexFlag)
    {w j : Nat} (hj : j < w) {k : AccessKind} {ρ : Environment n} {x : Access n}
    (hx : accessAt B (.index a .nil j 0 f) 1 k ρ x) :
    ∃ y, accessAt B a w k ρ y ∧ Access.Within x y := by
  obtain ⟨v', hv', rfl⟩ := hx
  simp only [sel, view, Option.map_eq_some_iff] at hv'
  obtain ⟨v, hv, rfl⟩ := hv'
  refine ⟨⟨v.prov, (a.eval ρ).addr, w, k, v.int ρ⟩, ⟨v, hv, rfl⟩, ?_⟩
  have := Access.byte_within (⟨v.prov, (a.eval ρ).addr, w, k, v.int ρ⟩ : Access n) (j := j) hj
  have heq : (⟨(v.addNode .nil j 0 f).prov, ((Term.index a .nil j 0 f).eval ρ).addr, 1, k,
      (v.addNode .nil j 0 f).int ρ⟩ : Access n) =
      Access.byte ⟨v.prov, (a.eval ρ).addr, w, k, v.int ρ⟩ j := by
    simp [Access.byte, PView.addNode, Term.eval, Value.addr_add, Indices.eval,
      Indices.integerSum]
  rw [heq]
  exact this

/-- `row.mcopy-hit`: a read inside the copied range reads byte `j` of the
source range, a part of the copy's source read. -/
theorem mcopy_hit_reading {n : Nat} {B : Bases} (md ms : Term n .memory) (d s q : Term n .ptr)
    (l : Term n (.bv n)) (j : Nat) (f : IndexFlag) :
    ReadingPreserving B (fun ρ => j < (l.eval ρ).toNat) (.select (.mcopy md ms d s l) q)
      (.select ms (.index s .nil j 0 f)) := by
  intro ρ hj x hx
  simp only [accesses, accessesIdx] at hx
  rcases hx with hx | hx | hx | hx
  · obtain ⟨y, hy, hw⟩ := byte_accessAt_within s f hj hx
    exact ⟨y, Or.inr (Or.inl (Or.inr (Or.inl hy))), hw⟩
  · exact ⟨x, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hx))))), Access.Within.refl x⟩
  · exact ⟨x, Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))),
      Access.Within.refl x⟩
  · cases hx

/-! ## Pruned addresses (`addr.prune-size0`)

Pruning drops the dead leaves of an ite address. On a path that selects a
live leaf, the pruned address selects the same leaf, and it evaluates only
conditions the original evaluates. On a path that selects a dead leaf, the
original access has positive width through a size-0 object, which A-NULL
excludes: the guard `live` holds in every execution the premise allows. -/

section Prune
variable {n : Nat} {B : Bases}

theorem prune_none_dead (dead : Term n .ptr → Bool) :
    ∀ (a : Term n .ptr), Prune.prune dead a = none → ∀ ρ, dead (Prune.leafAt a ρ) = true
  | .ite c t e, h, ρ => by
      simp only [Prune.prune] at h
      rcases ht : Prune.prune dead t with _ | t' <;> rcases he : Prune.prune dead e with _ | e' <;>
        simp only [ht, he, reduceCtorEq] at h
      cases hc : c.eval ρ <;> simp only [Prune.leafAt, hc, Bool.false_eq_true, ↓reduceIte]
      · exact prune_none_dead dead e he ρ
      · exact prune_none_dead dead t ht ρ
  | .var _ name, h, ρ => by
      simp only [Prune.prune] at h; simp only [Prune.leafAt]
      by_cases hd : dead (.var .ptr name) <;> simp_all
  | .fromInt v, h, ρ => by
      simp only [Prune.prune] at h; simp only [Prune.leafAt]
      by_cases hd : dead (.fromInt v) <;> simp_all
  | .fromBits v, h, ρ => by
      simp only [Prune.prune] at h; simp only [Prune.leafAt]
      by_cases hd : dead (.fromBits v) <;> simp_all
  | .index b xs c k f, h, ρ => by
      simp only [Prune.prune] at h; simp only [Prune.leafAt]
      by_cases hd : dead (.index b xs c k f) <;> simp_all

/-- On a live path, the pruned address selects the original's leaf and
makes a subset of its accesses. -/
theorem prune_live (dead : Term n .ptr → Bool) :
    ∀ (a a' : Term n .ptr), Prune.prune dead a = some a' → ∀ ρ,
      dead (Prune.leafAt a ρ) = false →
      Prune.leafAt a' ρ = Prune.leafAt a ρ ∧ ∀ x, accesses B ρ a' x → accesses B ρ a x
  | .ite c t e, a', h, ρ, hl => by
      simp only [Prune.prune] at h
      cases hc : c.eval ρ
      · simp only [Prune.leafAt, hc, Bool.false_eq_true, ↓reduceIte] at hl
        rcases ht : Prune.prune dead t with _ | t' <;> rcases he : Prune.prune dead e with _ | e'
        · simp only [ht, he, reduceCtorEq] at h
        · simp only [ht, he, Option.some.injEq] at h
          subst h
          obtain ⟨h1, h2⟩ := prune_live dead e e' he ρ hl
          refine ⟨by simp [Prune.leafAt, hc, h1], fun x hx => ?_⟩
          simp only [accesses, hc, Bool.false_eq_true, ↓reduceIte]
          exact Or.inr (h2 x hx)
        · have := prune_none_dead dead e he ρ
          rw [this] at hl; cases hl
        · simp only [ht, he, Option.some.injEq] at h
          subst h
          obtain ⟨h1, h2⟩ := prune_live dead e e' he ρ hl
          refine ⟨by simp [Prune.leafAt, hc, h1], fun x hx => ?_⟩
          simp only [accesses, hc, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (h2 x hx)
      · simp only [Prune.leafAt, hc, ↓reduceIte] at hl
        rcases ht : Prune.prune dead t with _ | t' <;> rcases he : Prune.prune dead e with _ | e'
        · simp only [ht, he, reduceCtorEq] at h
        · have := prune_none_dead dead t ht ρ
          rw [this] at hl; cases hl
        · simp only [ht, he, Option.some.injEq] at h
          subst h
          obtain ⟨h1, h2⟩ := prune_live dead t t' ht ρ hl
          refine ⟨by simp [Prune.leafAt, hc, h1], fun x hx => ?_⟩
          simp only [accesses, hc, ↓reduceIte]
          exact Or.inr (h2 x hx)
        · simp only [ht, he, Option.some.injEq] at h
          subst h
          obtain ⟨h1, h2⟩ := prune_live dead t t' ht ρ hl
          refine ⟨by simp [Prune.leafAt, hc, h1], fun x hx => ?_⟩
          simp only [accesses, hc, ↓reduceIte] at hx ⊢
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr (h2 x hx)
  | .var _ name, a', h, ρ, hl => by
      simp only [Prune.prune] at h; simp only [Prune.leafAt] at hl
      simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨rfl, fun _ hx => hx⟩
  | .fromInt v, a', h, ρ, hl => by
      simp only [Prune.prune] at h; simp only [Prune.leafAt] at hl
      simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨rfl, fun _ hx => hx⟩
  | .fromBits v, a', h, ρ, hl => by
      simp only [Prune.prune] at h; simp only [Prune.leafAt] at hl
      simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨rfl, fun _ hx => hx⟩
  | .index b xs c k f, a', h, ρ, hl => by
      simp only [Prune.prune] at h; simp only [Prune.leafAt] at hl
      simp only [hl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨rfl, fun _ hx => hx⟩

/-- **`addr.prune-size0` keeps the reading on live paths**: same leaf, so
the same provenance and integer offset, and no new access. -/
theorem prune_reading (dead : Term n .ptr → Bool) (a a' : Term n .ptr)
    (h : Prune.prune dead a = some a') :
    IntReading B (fun ρ => dead (Prune.leafAt a ρ) = false) a a' ∧
      ReadingPreserving B (fun ρ => dead (Prune.leafAt a ρ) = false) a a' := by
  refine ⟨IntReading.of_sel fun ρ hl => ?_, fun ρ hl =>
    SetWithin.of_subset (prune_live dead a a' h ρ hl).2⟩
  rw [← sel_leafAt ρ a', (prune_live (B := B) dead a a' h ρ hl).1, sel_leafAt]

end Prune

/-! ## Consumers on the rewritten term

A consumer reads its redex in the rewritten term. Its premise is the
program's; what it needs is that the accesses it reads are within the
program's accesses. -/

/-- **`row.store-skip` under A-SEP on a rewritten term.** The program's
access set `S₀` satisfies A-SEP; the accesses of the rewritten read keep the
cells and provenances of program accesses. -/
theorem row_skip_faithful {n : Nat} (B : Bases) (S₀ : Environment n → AccessSet n)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) :
    Term.ObsEquiv
      (fun ρ => ASep (S₀ ρ) ∧ SetCellsIn (accesses B ρ (.select (.store m p v) q)) (S₀ ρ) ∧
        ∃ vp vq, view B (sel p ρ) = some vp ∧ view B (sel q ρ) = some vq ∧
          vp.prov ≠ vq.prov)
      (.select (.store m p v) q) (.select m q) :=
  (row_skip_view B (fun ρ => accesses B ρ (.select (.store m p v) q)) m p q v).weaken
    fun _ ⟨hsep, hT, hv⟩ => ⟨hsep.of_cellsIn hT, fun _ hx => hx, hv⟩

/-- **R-STRIDE under the program's integer A-NOWRAP on a rewritten term.**
The accesses of the rewritten read must be *within* the program's accesses:
`SetCellsIn` does not suffice, because R-STRIDE reads the integer offset
(`absorbK_not_intReading`). -/
theorem smap_stride_skip_faithful {n : Nat} (B : Bases) (R : Registry n)
    (S₀ : Environment n → AccessSet n) (name p : Nat) (hp : B name = some p)
    (m : Term n .memory) (xs : Indices n) (c k o g : Int) (f : IndexFlag)
    (v : Term n (.bv 8)) (tail : Entries n) (ho : 0 ≤ o) (hd : ¬ g ∣ o-c-k) :
    Term.ObsEquiv (fun ρ =>
      Placed B R ρ ∧ ANoWrap R (S₀ ρ) ∧
      SetWithin (accesses B ρ (.select (.smap m (.var .ptr name) (.cons o v tail))
        (.index (.var .ptr name) xs c k f))) (S₀ ρ) ∧
      IndexPromise (.var .ptr name) xs c f ρ ∧
      (((Term.var .ptr name : Term n .ptr).eval ρ).addr.toNat : Int) + o < (2^n : Nat) ∧
      g ∣ xs.integerSum f ρ)
      (.select (.smap m (.var .ptr name) (.cons o v tail)) (.index (.var .ptr name) xs c k f))
      (.select (.smap m (.var .ptr name) tail) (.index (.var .ptr name) xs c k f)) :=
  (smap_stride_skip_view B R (fun ρ => accesses B ρ
      (.select (.smap m (.var .ptr name) (.cons o v tail)) (.index (.var .ptr name) xs c k f)))
      name p hp m xs c k o g f v tail ho hd).weaken
    fun _ ⟨hB, hnw, hT, hpr, he, hg⟩ => ⟨hB, hnw.of_within hT, fun _ hx => hx, hpr, he, hg⟩

end SeaM.Pointer.Readings
