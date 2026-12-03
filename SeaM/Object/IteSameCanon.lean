-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Object.Trail
import SeaM.Pointer.Decide.Canon

/-! # `ite.same` under the canonical-form and access guard

At sea-mlir 15538fc `ite.same` keeps a branch `t` of `ite(c, t, e)` only when
`t == e`, or `canon(t) == canon(e)` and the kept branch makes no access the
other one does not make unguarded (`Rules::sameAccesses`,
`include/sea/Expr/SeaMRules.hh:5385-5432`, used at :5469-5481); it no longer
fires on the erased forms of `sameAddr` alone. This file checks that guard
against the object-semantics step `sim_ite_same_then` (`SeaM.Object.Trail`):
its three side conditions follow from the guard.

* The value: `canon` preserves every observation (`Term.canon_obs`).
* The provenance: `canon` keeps the ite structure and the leaves of a
  pointer term and replaces a node by one over the same innermost pointer
  operand (`canonNode`, `canonStart`), so the provenance of the selected leaf
  is kept in every execution (`provAt_canon`). Branches with one canonical
  form have one provenance (`provLe_of_canon`): the kept branch gains none.
  This was the Lean side of the C++ claim at 15538fc that equal canonical
  forms are equal values with the same provenance (`Rules::canon`,
  SeaMRules.hh:750-760). At 59f16cb the C++ withdraws it: equal canonical
  forms are equal values, "not equal provenances" (:756-762), because
  `canonSum` equates a plain sum (Unknown) with a node; `ite.same` checks
  `prov(t) == prov(e)` instead.
* `Agree`: every access term of the kept branch is one of the other's, whose
  accesses are under no ite or short-circuit (`agree_of_access_sub`, the C++
  `sameAccesses`).

At sea-mlir 59f16cb the rule also requires, for `t != e`, one metadata
provenance (`prov(t) == prov(e)`, SeaMRules.hh:5513-5517, else the ite stays:
ite.same-prov-refused). On a `Term` its `provO` image follows from the
canonical-form guard (`provO_eq_of_canon`); the C++ `Prov` is finer. It
refuses the step `canonSum` adds for a top-level pair, a plain `bvadd` of one
pointer and integers equated with the node it equals (prov `Unknown` against
`Obj b`), which does not fire on a `Term` (see the header of
`SeaM.Pointer.Decide.Canon`). It does not see such a pair nested under an ite
with an `Unknown` leaf (prov of that ite is `Unknown` on both sides).

At sea-mlir 2563aae the rule also requires, for `t != e`, one form under
`canonKeepSums` (SeaMRules.hh:786-843, checked at :5559-5564, else
ite.same-prov-nested-refused): `canon` with every sum that `canonSum` turns
into a node kept a sum (`bvadd(node, 0)`, `Unknown` as the original), so a
sum and a node at one address stay apart at every position. On the `Term`
image, with the plain sums as sum leaves, that is `Term.canon`, and
`provLe_of_canon` is its per-leaf consequence: the kept branch's selected leaf
has no provenance the other's lacks, in every execution. The nested pair is
refused, and the reading 59f16cb rested on there is not needed. That
`canonKeepSums` is `Term.canon` on the `Term` image is read from the C++, not
proved. Not modelled: the promise condition `samePromise`, which is
`ite_same_samePromise`'s. -/
namespace SeaM.Pointer.Object
open SeaM.Pointer.View SeaM.Premises

variable {n : Nat}

/-- `canonStart` keeps the innermost pointer operand's static provenance. -/
theorem provO_canonStart (B : Bases) (b : Term n .ptr) (c k : Int) :
    provO B (canonStart b c k).1 = provO B b := by
  cases b <;> simp [canonStart, provO]

/-- `canonNode` has the static provenance of its base. -/
theorem provO_canonNode (B : Bases) (key : Term n (.bv n) → Nat) (b : Term n .ptr)
    (xs : Indices n) (c k : Int) :
    provO B (canonNode key b xs c k) = provO B b := by
  unfold canonNode
  dsimp only
  split
  · exact provO_canonStart B b c k
  · simp only [provO]; exact provO_canonStart B b c k

/-- **`canon` keeps the static provenance** (`provO`, the shape of the C++
`Rules::prov`) of a pointer term. -/
theorem provO_canon (B : Bases) (key : Term n (.bv n) → Nat) :
    ∀ p : Term n .ptr, provO B (p.canon key) = provO B p
  | .var _ _ => by simp [Term.canon]
  | .ite c t e => by
      simp only [Term.canon, provO, provO_canon B key t, provO_canon B key e]
  | .index b xs c k f => by
      simp only [Term.canon]
      rw [provO_canonNode, provO_canon B key b]
      simp only [provO]
  | .fromInt _ => by simp [Term.canon, provO]
  | .fromBits _ => by simp [Term.canon, provO]

/-- **One canonical form, one static provenance**: on a `Term`, the `provO`
image of the C++ check `prov(t) == prov(e)` of `ite.same` (sea-mlir 59f16cb)
follows from the canonical-form guard. The C++ `Prov` refines `provO` (its
`NoObj`, `Mixed` and `Unknown` are all `none` here), so the check can refuse
where `provO` agrees, never fire where it differs; it bites on a top-level
plain pointer-sorted `bvadd`, which `canonSum` equates with a node and which
is no `Term`. -/
theorem provO_eq_of_canon (B : Bases) (key : Term n (.bv n) → Nat) {t e : Term n .ptr}
    (h : t.canon key = e.canon key) : provO B t = provO B e := by
  rw [← provO_canon B key t, h, provO_canon B key e]

/-- `canon` keeps the value of a Boolean term. -/
theorem canon_eval_bool (key : Term n (.bv n) → Nat) (ρ : Environment n) (c : Term n .bool) :
    (c.canon key).eval ρ = c.eval ρ := by
  simpa [observe] using Term.canon_obs key c ρ trivial

/-- `canonStart` keeps the innermost pointer operand's provenance. -/
theorem provAt_canonStart (B : Bases) (ρ : Environment n) (b : Term n .ptr) (c k : Int) :
    provAt B ρ (canonStart b c k).1 = provAt B ρ b := by
  cases b <;> simp [canonStart, provAt_index]

/-- `canonNode` has the provenance of its base. -/
theorem provAt_canonNode (B : Bases) (ρ : Environment n) (key : Term n (.bv n) → Nat)
    (b : Term n .ptr) (xs : Indices n) (c k : Int) :
    provAt B ρ (canonNode key b xs c k) = provAt B ρ b := by
  unfold canonNode
  dsimp only
  split
  · exact provAt_canonStart B ρ b c k
  · rw [provAt_index]; exact provAt_canonStart B ρ b c k

/-- **`canon` keeps the provenance** of a pointer term in every execution:
the provenance of the selected leaf (`provAt`) of `canon p` is that of `p`. -/
theorem provAt_canon (B : Bases) (ρ : Environment n) (key : Term n (.bv n) → Nat) :
    ∀ p : Term n .ptr, provAt B ρ (p.canon key) = provAt B ρ p
  | .var _ _ => by simp [Term.canon]
  | .ite c t e => by
      simp only [Term.canon]
      rw [provAt_ite, provAt_ite, canon_eval_bool key ρ c, provAt_canon B ρ key t,
        provAt_canon B ρ key e]
  | .index b xs c k f => by
      simp only [Term.canon]
      rw [provAt_canonNode, provAt_canon B ρ key b, provAt_index]
  | .fromInt _ => by simp [Term.canon, provAt_fromInt]
  | .fromBits _ => by simp [Term.canon, provAt_fromBits]

/-- **One canonical form, one provenance**: if `x` and `y` have one canonical
form, `y` has no provenance `x` lacks, in every execution. The per-leaf
condition of `ite.same`: at sea-mlir 2563aae the C++ checks it as one
`canonKeepSums` form (SeaMRules.hh:5559-5564), `Term.canon` on the `Term`
image (read from the C++, not proved). -/
theorem provLe_of_canon (B : Bases) (ρ : Environment n) (key : Term n (.bv n) → Nat)
    {s : PTy} {x y : Term n s} (h : x.canon key = y.canon key) : ProvLe B ρ x y := by
  cases s
  case ptr =>
    refine Or.inr ?_
    rw [← provAt_canon B ρ key y, ← h, provAt_canon B ρ key x]
  all_goals trivial

/-- One canonical form, one observation. -/
theorem observe_of_canon (key : Term n (.bv n) → Nat) (ρ : Environment n) {s : PTy}
    {x y : Term n s} (h : x.canon key = y.canon key) :
    observe s (x.eval ρ) = observe s (y.eval ρ) := by
  rw [← Term.canon_obs key x ρ trivial, ← Term.canon_obs key y ρ trivial, h]

/-- **`ite.same` keeping the then-branch, under the C++ guard of sea-mlir
15538fc**: the branches have one canonical form, every access term of the
kept branch is one of the dropped branch's, and the dropped branch's accesses
are under no ite or short-circuit. Then the step is a simulation in every
execution. -/
theorem sim_ite_same_then_canon {B : Bases} {R : Registry n} (key : Term n (.bv n) → Nat)
    (ρ : Environment n) {s : PTy} (c : Term n .bool) (t e : Term n s)
    (hcanon : t.canon key = e.canon key) (hu : AccessesUnguarded e)
    (hsub : ∀ x ∈ accessTerms t, x ∈ accessTerms e) :
    Sim B R ρ (.ite c t e) t :=
  sim_ite_same_then ρ c t e (fun _ => observe_of_canon key ρ hcanon.symm)
    (fun _ he => agree_of_access_sub B R ρ hu hsub he)
    (fun _ => provLe_of_canon B ρ key hcanon.symm)

/-- **`ite.same` keeping the else-branch, under the C++ guard**, symmetric to
`sim_ite_same_then_canon`. -/
theorem sim_ite_same_else_canon {B : Bases} {R : Registry n} (key : Term n (.bv n) → Nat)
    (ρ : Environment n) {s : PTy} (c : Term n .bool) (t e : Term n s)
    (hcanon : t.canon key = e.canon key) (hu : AccessesUnguarded t)
    (hsub : ∀ x ∈ accessTerms e, x ∈ accessTerms t) :
    Sim B R ρ (.ite c t e) e :=
  sim_ite_same_else ρ c t e (fun _ => observe_of_canon key ρ hcanon)
    (fun _ ht => agree_of_access_sub B R ρ hu hsub ht)
    (fun _ => provLe_of_canon B ρ key hcanon)

end SeaM.Pointer.Object
