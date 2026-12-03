-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Congruence
import SeaM.MemOps.Bounds

/-! Pruning conditional addresses under the original access premise.
A removed positive-width access branch is impossible; a removed range branch
requires length zero. The leaf recognizer and its premise remain external.
This is a logical pruning relation, not a proof of the C++ DAG walker. -/
namespace SeaM.Pointer.Prune
/-- A positive-width access cannot be in bounds of an object of size 0
(production inBoundsLeaf: size < units gives `false`). -/
theorem Obj.not_inBounds_size_zero {n : Nat} (o : Obj n) (hs : o.size = 0)
    (a : Address n) (units : Nat) (hu : 0 < units) : ¬ o.inBounds a units := by
  unfold Obj.inBounds; omega

theorem not_rangeCond_size_zero {n : Nat} (base a : Address n) (units : Nat)
    (hu : 0 < units) : ¬ rangeCond base a 0 units := by
  unfold rangeCond; omega

/-- The symbolic-length range leaf at a size-0 object is exactly `len = 0`
(production rangeInBounds: `n = 0` for size 0). -/
theorem prodRangeLeaf_size_zero {n : Nat} (o : Obj n) (hs : o.size = 0)
    (d len : Address n) : prodRangeLeaf o d len ↔ len = 0 := by
  unfold prodRangeLeaf
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h
    · rw [hs] at h
      exact BitVec.eq_of_toNat_eq (by simpa using h)
  · intro h; exact Or.inl h

/-- pruneSize0 over the syntactic ite spine: `dead` recognizes a leaf in a
size-0 object (a registry lookup, external). `none`: every leaf dead. -/
def prune {n : Nat} (dead : Term n .ptr → Bool) : Term n .ptr → Option (Term n .ptr)
  | .ite c t e =>
      match prune dead t, prune dead e with
      | none, none => none
      | none, some e' => some e'
      | some t', none => some t'
      | some t', some e' => some (.ite c t' e')
  | p => if dead p then none else some p

/-- Guarded aggregation of a per-leaf premise over the ite spine (production
inBoundsTree / rangeInBounds): a dead leaf contributes `deadP` (False for a
positive-width access, `len = 0` for a range), a live leaf its own condition. -/
def aggregate {n : Nat} (dead : Term n .ptr → Bool) (deadP : Environment n → Prop)
    (leafP : Term n .ptr → Environment n → Prop) : Term n .ptr → Environment n → Prop
  | .ite c t e, ρ => if c.eval ρ then aggregate dead deadP leafP t ρ
      else aggregate dead deadP leafP e ρ
  | p, ρ => if dead p then deadP ρ else leafP p ρ

/-- If every branch is removed, the original guarded premise implies the
dead-leaf premise. -/
theorem prune_none {n : Nat} (dead : Term n .ptr → Bool) (deadP : Environment n → Prop)
    (leafP : Term n .ptr → Environment n → Prop) :
    ∀ (a : Term n .ptr), prune dead a = none →
      ∀ ρ, aggregate dead deadP leafP a ρ → deadP ρ
  | .ite c t e, h, ρ, hp => by
      simp only [prune] at h
      simp only [aggregate] at hp
      rcases ht : prune dead t with _ | t' <;> rcases he : prune dead e with _ | e' <;>
        simp only [ht, he, reduceCtorEq] at h
      cases hc : c.eval ρ
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp
        exact prune_none dead deadP leafP e he ρ hp
      · simp only [hc, ↓reduceIte] at hp
        exact prune_none dead deadP leafP t ht ρ hp
  | .var _ name, h, ρ, hp => by
      simp only [prune] at h; simp only [aggregate] at hp
      by_cases hd : dead (.var .ptr name) <;> simp_all
  | .fromInt v, h, ρ, hp => by
      simp only [prune] at h; simp only [aggregate] at hp
      by_cases hd : dead (.fromInt v) <;> simp_all
  | .fromBits v, h, ρ, hp => by
      simp only [prune] at h; simp only [aggregate] at hp
      by_cases hd : dead (.fromBits v) <;> simp_all
  | .index b xs c k f, h, ρ, hp => by
      simp only [prune] at h; simp only [aggregate] at hp
      by_cases hd : dead (.index b xs c k f) <;> simp_all

/-- Under the aggregated premise, either the dead premise holds or the pruned
address has the original's address. -/
theorem prune_dichotomy {n : Nat} (dead : Term n .ptr → Bool) (deadP : Environment n → Prop)
    (leafP : Term n .ptr → Environment n → Prop) :
    ∀ (a a' : Term n .ptr), prune dead a = some a' →
      ∀ ρ, aggregate dead deadP leafP a ρ → deadP ρ ∨ (a.eval ρ).addr = (a'.eval ρ).addr
  | .ite c t e, a', h, ρ, hp => by
      simp only [prune] at h
      simp only [aggregate] at hp
      cases hc : c.eval ρ
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hp
        rcases ht : prune dead t with _ | t' <;> rcases he : prune dead e with _ | e'
        · simp only [ht, he, reduceCtorEq] at h
        · simp only [ht, he, Option.some.injEq] at h
          subst h
          rcases prune_dichotomy dead deadP leafP e _ he ρ hp with h0 | h0
          · exact Or.inl h0
          · right; simp [Term.eval, hc, h0]
        · exact Or.inl (prune_none dead deadP leafP e he ρ hp)
        · simp only [ht, he, Option.some.injEq] at h
          subst h
          rcases prune_dichotomy dead deadP leafP e _ he ρ hp with h0 | h0
          · exact Or.inl h0
          · right; simp [Term.eval, hc, h0]
      · simp only [hc, ↓reduceIte] at hp
        rcases ht : prune dead t with _ | t' <;> rcases he : prune dead e with _ | e'
        · simp only [ht, he, reduceCtorEq] at h
        · exact Or.inl (prune_none dead deadP leafP t ht ρ hp)
        · simp only [ht, he, Option.some.injEq] at h
          subst h
          rcases prune_dichotomy dead deadP leafP t _ ht ρ hp with h0 | h0
          · exact Or.inl h0
          · right; simp [Term.eval, hc, h0]
        · simp only [ht, he, Option.some.injEq] at h
          subst h
          rcases prune_dichotomy dead deadP leafP t _ ht ρ hp with h0 | h0
          · exact Or.inl h0
          · right; simp [Term.eval, hc, h0]
  | .var _ name, a', h, ρ, hp => by
      simp only [prune] at h; simp only [aggregate] at hp
      by_cases hd : dead (.var .ptr name) <;> simp_all
  | .fromInt v, a', h, ρ, hp => by
      simp only [prune] at h; simp only [aggregate] at hp
      by_cases hd : dead (.fromInt v) <;> simp_all
  | .fromBits v, a', h, ρ, hp => by
      simp only [prune] at h; simp only [aggregate] at hp
      by_cases hd : dead (.fromBits v) <;> simp_all
  | .index b xs c k f, a', h, ρ, hp => by
      simp only [prune] at h; simp only [aggregate] at hp
      by_cases hd : dead (.index b xs c k f) <;> simp_all

/-- addr.prune-size0 at an access: the pruned address equals the original under
the access's guarded A-INB (dead leaves contribute False). -/
theorem prune_address {n : Nat} (dead : Term n .ptr → Bool)
    (leafP : Term n .ptr → Environment n → Prop) (a a' : Term n .ptr)
    (h : prune dead a = some a') :
    Term.ObsEquiv (aggregate dead (fun _ => False) leafP a) a a' := by
  intro ρ hp
  rcases prune_dichotomy dead (fun _ => False) leafP a a' h ρ hp with h0 | h0
  · exact h0.elim
  · simpa [observe] using h0

theorem select_prune {n : Nat} (dead : Term n .ptr → Bool)
    (leafP : Term n .ptr → Environment n → Prop) (m : Term n .memory) (a a' : Term n .ptr)
    (h : prune dead a = some a') :
    Term.ObsEquiv (aggregate dead (fun _ => False) leafP a) (.select m a) (.select m a') :=
  Term.ObsEquiv.select_congr (Term.ObsEquiv.refl _ m) (prune_address dead leafP a a' h)

theorem store_prune {n : Nat} (dead : Term n .ptr → Bool)
    (leafP : Term n .ptr → Environment n → Prop) (m : Term n .memory) (a a' : Term n .ptr)
    (v : Term n (.bv 8)) (h : prune dead a = some a') :
    Term.ObsEquiv (aggregate dead (fun _ => False) leafP a) (.store m a v) (.store m a' v) :=
  Term.ObsEquiv.store_congr (Term.ObsEquiv.refl _ m) (prune_address dead leafP a a' h)
    (Term.ObsEquiv.refl _ v)

/-- The access premise in production shape: a size-0 leaf's inBounds is False. -/
theorem aggregate_access_leaf {n : Nat} (o : Obj n) (hs : o.size = 0) (units : Nat)
    (hu : 0 < units) (p : Term n .ptr) (ρ : Environment n) :
    ¬ o.inBounds (p.eval ρ).addr units :=
  Obj.not_inBounds_size_zero o hs _ units hu

/-- addr.prune-size0-range (mset): an operation-level equivalence. The premise is
the range's guarded A-INB with `len = 0` at dead leaves; `len = 0` alone (the
production premise when n is the numeral 0) also suffices. -/
theorem mset_prune {n : Nat} (dead : Term n .ptr → Bool)
    (leafP : Term n .ptr → Environment n → Prop) (m : Term n .memory) (d d' : Term n .ptr)
    (len : Term n (.bv n)) (v : Term n (.bv 8)) (h : prune dead d = some d') :
    Term.ObsEquiv (fun ρ => len.eval ρ = 0 ∨
        aggregate dead (fun ρ => len.eval ρ = 0) leafP d ρ)
      (.mset m d len v) (.mset m d' len v) := by
  intro ρ hp
  have key : len.eval ρ = 0 ∨ (d.eval ρ).addr = (d'.eval ρ).addr := by
    rcases hp with h0 | hp
    · exact Or.inl h0
    · exact prune_dichotomy dead _ leafP d d' h ρ hp
  rcases key with h0 | h0
  · simp only [observe, Term.eval, h0]; funext a; simp [rangeSet, inRange]
  · simp [observe, Term.eval, h0]

theorem mhavoc_prune {n : Nat} (dead : Term n .ptr → Bool)
    (leafP : Term n .ptr → Environment n → Prop) (m hv : Term n .memory) (d d' : Term n .ptr)
    (len : Term n (.bv n)) (h : prune dead d = some d') :
    Term.ObsEquiv (fun ρ => len.eval ρ = 0 ∨
        aggregate dead (fun ρ => len.eval ρ = 0) leafP d ρ)
      (.mhavoc m hv d len) (.mhavoc m hv d' len) := by
  intro ρ hp
  have key : len.eval ρ = 0 ∨ (d.eval ρ).addr = (d'.eval ρ).addr := by
    rcases hp with h0 | hp
    · exact Or.inl h0
    · exact prune_dichotomy dead _ leafP d d' h ρ hp
  rcases key with h0 | h0
  · simp only [observe, Term.eval, h0]; funext a; simp [rangeHavoc, inRange]
  · simp [observe, Term.eval, h0]

/-- addr.prune-size0-range for an mfill (`memOp`, `include/sea/Expr/SeaMRules.hh:6230-6271` at
sea-mlir cfe9cc3): a dead leaf of the destination contributes an empty fill, which the op
verifier excludes (`0 < n`), so the premise holds only where the destination is a live
leaf. -/
theorem mfill_prune {n : Nat} (dead : Term n .ptr → Bool)
    (leafP : Term n .ptr → Environment n → Prop) (m : Term n .memory) (d d' : Term n .ptr)
    (data : List Byte) (h : prune dead d = some d') :
    Term.ObsEquiv (fun ρ => data = [] ∨ aggregate dead (fun _ => data = []) leafP d ρ)
      (.mfill m d data) (.mfill m d' data) := by
  intro ρ hp
  have key : data = [] ∨ (d.eval ρ).addr = (d'.eval ρ).addr := by
    rcases hp with h0 | hp
    · exact Or.inl h0
    · exact prune_dichotomy dead _ leafP d d' h ρ hp
  rcases key with h0 | h0
  · subst h0; simp [observe, Term.eval]
  · simp [observe, Term.eval, h0]

/-- mcopy: destination and source pruned under their own range premises. -/
theorem mcopy_prune {n : Nat} (dead : Term n .ptr → Bool)
    (leafP leafQ : Term n .ptr → Environment n → Prop) (md ms : Term n .memory)
    (d d' s s' : Term n .ptr) (len : Term n (.bv n))
    (hd : prune dead d = some d') (hs : prune dead s = some s') :
    Term.ObsEquiv (fun ρ => len.eval ρ = 0 ∨
        (aggregate dead (fun ρ => len.eval ρ = 0) leafP d ρ ∧
         aggregate dead (fun ρ => len.eval ρ = 0) leafQ s ρ))
      (.mcopy md ms d s len) (.mcopy md ms d' s' len) := by
  intro ρ hp
  rcases hp with h0 | ⟨hpd, hps⟩
  · simp only [observe, Term.eval, h0]; funext a; simp [rangeCopy, inRange]
  · rcases prune_dichotomy dead _ leafP d d' hd ρ hpd with h0 | hd'
    · simp only [observe, Term.eval, h0]; funext a; simp [rangeCopy, inRange]
    rcases prune_dichotomy dead _ leafQ s s' hs ρ hps with h0 | hs'
    · simp only [observe, Term.eval, h0]; funext a; simp [rangeCopy, inRange]
    simp [observe, Term.eval, hd', hs']

/-- addr.prune-size0-noop: every leaf of a range dead, A-INB gives `len = 0`, the
operation is its incoming memory. -/
theorem mset_noop {n : Nat} (dead : Term n .ptr → Bool)
    (leafP : Term n .ptr → Environment n → Prop) (m : Term n .memory) (d : Term n .ptr)
    (len : Term n (.bv n)) (v : Term n (.bv 8)) (h : prune dead d = none) :
    Term.ObsEquiv (aggregate dead (fun ρ => len.eval ρ = 0) leafP d) (.mset m d len v) m := by
  intro ρ hp
  have h0 := prune_none dead _ leafP d h ρ hp
  simp only [observe, Term.eval, h0]; funext a; simp [rangeSet, inRange]

theorem mcopy_noop_dst {n : Nat} (dead : Term n .ptr → Bool)
    (leafP : Term n .ptr → Environment n → Prop) (md ms : Term n .memory) (d s : Term n .ptr)
    (len : Term n (.bv n)) (h : prune dead d = none) :
    Term.ObsEquiv (aggregate dead (fun ρ => len.eval ρ = 0) leafP d) (.mcopy md ms d s len) md := by
  intro ρ hp
  have h0 := prune_none dead _ leafP d h ρ hp
  simp only [observe, Term.eval, h0]; funext a; simp [rangeCopy, inRange]

theorem mhavoc_noop {n : Nat} (dead : Term n .ptr → Bool)
    (leafP : Term n .ptr → Environment n → Prop) (m hv : Term n .memory) (d : Term n .ptr)
    (len : Term n (.bv n)) (h : prune dead d = none) :
    Term.ObsEquiv (aggregate dead (fun ρ => len.eval ρ = 0) leafP d) (.mhavoc m hv d len) m := by
  intro ρ hp
  have h0 := prune_none dead _ leafP d h ρ hp
  simp only [observe, Term.eval, h0]; funext a; simp [rangeHavoc, inRange]

/-- Every leaf of an access address dead: the access premise is unsatisfiable
(the static-fallback "definite violation"; production does not rewrite). -/
theorem access_all_dead {n : Nat} (dead : Term n .ptr → Bool)
    (leafP : Term n .ptr → Environment n → Prop) (a : Term n .ptr)
    (h : prune dead a = none) (ρ : Environment n) :
    ¬ aggregate dead (fun _ => False) leafP a ρ :=
  fun hp => prune_none dead _ leafP a h ρ hp




theorem mcopy_noop_src {n : Nat} (dead : Term n .ptr → Bool)
    (leafQ : Term n .ptr → Environment n → Prop) (md ms : Term n .memory) (d s : Term n .ptr)
    (len : Term n (.bv n)) (h : prune dead s = none) :
    Term.ObsEquiv (aggregate dead (fun ρ => len.eval ρ = 0) leafQ s) (.mcopy md ms d s len) md := by
  intro ρ hp
  have h0 := prune_none dead _ leafQ s h ρ hp
  simp only [observe, Term.eval, h0]; funext a; simp [rangeCopy, inRange]

end SeaM.Pointer.Prune
