-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.View
import SeaM.Pointer.Decide.Congruent

/-! # The layout facts of the query: `Placed` and `ValuesHold`

Two hypotheses say that a model places the registered objects:

* `View.Placed B R ρ`: every registered base name points at its object's base;
* `Boundary.Linear.ValuesHold vals ι`: every atom with a known value (the
  `layoutValues` the C++ hands to Ackermann and InitialWords,
  `tools/sea-vc/sea-vc.cpp:7830-7842` at sea-mlir 59f16cb) has that value.

Both follow from the query itself. With `--seam`, each `sea.segment` is the
object `PTR_SEGMENT(obj.<name>, base)`, registered with the base registry
(`lib/VC/OpSem.cpp:822-867` at sea-mlir cfe9cc3). No side condition states
its address: the solver boundary conjoins `obj.<name> = base` over the
object's twin for every registered object (`SeaOpSem::withLayoutFacts`,
`:420-435`, the equations from `layoutConjuncts`, `:406-411`; called at
`tools/sea-vc/sea-vc.cpp:7984` at sea-mlir 59f16cb, after a split part's condition, `:7373`).
`Term` has no segment: the importers erase a segment to its twin, so the
layout fact below is that equation. The facts are unconditional: true on
every path. So every model of the query satisfies them, and with them
`Placed` (`placed_of_models`) and `ValuesHold` (`valuesHold_of_models`).

The query is modelled as the list of its conjuncts (`Models`); the lemmas need
only that the layout facts are among them.

Remaining C++ obligation: every query handed to a solver or to a decider
that uses these facts keeps them. At 59f16cb the boundary adds them to each
query, a split part included; `--vc-fold-top-eqs` then substitutes the
definitions `obj.<name> = base` away after the Ackermann lowering, which
this file does not model. -/
namespace SeaM.Pointer.View

open SeaM.Premises SeaM.Boundary.Linear

/-- The layout fact of one object: C++ `ADDR(PTR_SEGMENT(obj, base)) = base`, erased to
`obj = base` over the twin at the boundary (`OpSem.cpp:406-411` at sea-mlir cfe9cc3). -/
def layoutFact {n : Nat} (name : Nat) (base : Address n) : Term n .bool :=
  .eq (.addr (.var .ptr name)) (.bv base)

/-- The layout facts of the registered names among `names`, one per name. -/
def layoutFacts {n : Nat} (B : Bases) (R : Registry n) (names : List Nat) :
    List (Term n .bool) :=
  names.filterMap fun name => (B name).map fun k => layoutFact name (R k).base

/-- `ρ` is a model of the query whose conjuncts are `q`. -/
def Models {n : Nat} (ρ : Environment n) (q : List (Term n .bool)) : Prop :=
  ∀ φ ∈ q, φ.eval ρ = true

/-- A model of a layout fact places the object. -/
theorem layoutFact_holds {n : Nat} {ρ : Environment n} {name : Nat} {base : Address n}
    (h : (layoutFact name base).eval ρ = true) : (ρ .ptr name).addr = base := by
  simpa [layoutFact, Term.eval] using h

/-- **`Placed` from the query**: a model of a query that conjoins the layout
facts of every registered name places every registered base. -/
theorem placed_of_models {n : Nat} {B : Bases} {R : Registry n} {names : List Nat}
    {q : List (Term n .bool)} {ρ : Environment n}
    (hnames : ∀ name k, B name = some k → name ∈ names)
    (hsub : ∀ φ ∈ layoutFacts B R names, φ ∈ q) (hq : Models ρ q) : Placed B R ρ := by
  intro name k hk
  have hmem : layoutFact name (R k).base ∈ layoutFacts B R names :=
    List.mem_filterMap.mpr ⟨name, hnames name k hk, by simp [hk]⟩
  exact layoutFact_holds (hq _ (hsub _ hmem))

/-- The known values come from the layout (C++ `layoutValues`): each is the
base of a registered object, keyed by the name of that object's base
constant. The C++ also keys the erased twin `obj.<name>` at `bv(w)`; in
`Term` the twin is the same atom. -/
def LayoutValues {n : Nat} (nm : Names n) (B : Bases) (R : Registry n) (vals : Values n) :
    Prop :=
  ∀ a v, vals a = some v →
    ∃ name k, B name = some k ∧ nm.atom ⟨.ptr, .var .ptr name⟩ = a ∧ (R k).base = v

/-- **`ValuesHold` from the query**: a model of a query that conjoins the
layout facts gives every known atom its layout value, in the environment of
the linear forms (`Names.env`). -/
theorem valuesHold_of_models {n : Nat} {nm : Names n} {B : Bases} {R : Registry n}
    {vals : Values n} {names : List Nat} {q : List (Term n .bool)} {ρ : Environment n}
    (hn : nm.Sound) (hv : LayoutValues nm B R vals)
    (hnames : ∀ name k, B name = some k → name ∈ names)
    (hsub : ∀ φ ∈ layoutFacts B R names, φ ∈ q) (hq : Models ρ q) :
    ValuesHold vals (nm.env ρ) := by
  intro a v h
  obtain ⟨name, k, hB, rfl, rfl⟩ := hv a v h
  rw [Names.env_atom hn]
  exact placed_of_models hnames hsub hq name k hB

end SeaM.Pointer.View
