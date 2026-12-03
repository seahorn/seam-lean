-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.PremiseUses
import SeaM.Pointer.Rules
import SeaM.Pointer.Prune
import SeaM.Pointer.Companion.Wide
import SeaM.Pointer.Decide.Overlap

/-! # Pointer-layer rules under the C++ premises A-SEP and A-NULL

The C++ rewriter (sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh`) records
A-SEP for a cross-object decision (`cmp.diff-base`, `arm.skip`) and A-NULL for
an access through an object of size `0` (`cmp.size0-vacuous`,
`addr.prune-size0*`). The older theorems of `SeaM.Pointer.Rules` and
`SeaM.Pointer.Prune` assume A-INB (`rangeCond` with `RegistryDisjoint`). The
theorems here assume the recorded premise over the access set `S ρ` of the
execution that `ρ` describes, and `Covered` for the participating accesses:
the write by a write, the other access with any kind.

`Covered` ("the accesses are executed with these provenances") is the
remaining external obligation. The provenances (`pw`, `pr`, `prov`) are the
registry indices of the syntactic view bases; tying them to syntax is not
done here. -/
namespace SeaM.Pointer
open SeaM.Premises

/-! ## A-SEP: ROW and W-SKIP across objects -/

/-- `row.store-skip` with `cmp.diff-base` (SeaMRules.hh:3527-3534) under
A-SEP: the store is covered by a write through `pw`, the read through `pr`. -/
theorem Term.row_skip_sep {n : Nat} (S : Environment n → AccessSet n) (pw pr : Nat)
    (hpq : pw ≠ pr) (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) :
    Term.ObsEquiv
      (fun ρ => ASep (S ρ) ∧ Covered (S ρ) pw (some .write) (p.eval ρ).addr 1 ∧
        Covered (S ρ) pr none (q.eval ρ).addr 1)
      (.select (.store m p v) q) (.select m q) := by
  intro ρ h
  exact Term.row_skip m p q v ρ (h.1.ne_of_covered h.2.1 h.2.2 hpq)

/-- `wide.skip` (`wideRelation` cross-object Skip, SeaMRules.hh:2318-2323)
under A-SEP, with the whole spans of the writer and the reader. -/
theorem Term.wide_skip_sep {n : Nat} (S : Environment n → AccessSet n) (pw pr : Nat)
    (hpq : pw ≠ pr) (w r : Width n) (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv (8*w.bytes))) (wal ral : Nat) :
    Term.ObsEquiv
      (fun ρ => ASep (S ρ) ∧ Covered (S ρ) pw (some .write) (p.eval ρ).addr w.bytes ∧
        Covered (S ρ) pr none (q.eval ρ).addr r.bytes)
      (.wselect r (.wstore w m p v wal) q ral) (.wselect r m q ral) := by
  intro ρ h
  exact read_write_separate (m.eval ρ) (p.eval ρ).addr (q.eval ρ).addr (v.eval ρ)
    (h.1.separate h.2.1 h.2.2 hpq)

/-- The A-INB theorem `Term.wide_skip_objects` as a corollary of
`Term.wide_skip_sep`: the two accesses form the access set `pairSet`, and
A-INB with `RegistryDisjoint` gives A-SEP by `ASep_of_AInb`. -/
theorem Term.wide_skip_objects_via_sep {n : Nat} (A B : Obj n) (hreg : RegistryDisjoint A B)
    (w r : Width n) (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv (8*w.bytes))) (wal ral : Nat) :
    Term.ObsEquiv
      (fun ρ => rangeCond A.base (p.eval ρ).addr A.size w.bytes ∧
                rangeCond B.base (q.eval ρ).addr B.size r.bytes)
      (.wselect r (.wstore w m p v wal) q ral) (.wselect r m q ral) := by
  let S : Environment n → AccessSet n :=
    fun ρ => pairSet (p.eval ρ).addr (q.eval ρ).addr w.bytes r.bytes
  apply (Term.wide_skip_sep S 0 1 Nat.zero_ne_one w r m p q v wal ral).weaken
  intro ρ h
  have hinb : AInb (pairRegistry A B) (S ρ) := by
    rintro x (rfl | rfl)
    · exact h.1
    · exact h.2
  have hdis : UsedDisjoint (pairRegistry A B) (S ρ) := by
    rintro x y (rfl | rfl) (rfl | rfl) hne
    · exact absurd rfl hne
    · exact hreg
    · exact hreg.symm
    · exact absurd rfl hne
  exact ⟨ASep_of_AInb hinb hdis, Covered.self (S := S ρ) (Or.inl rfl),
    (Covered.self (S := S ρ) (Or.inr rfl)).any⟩

/-- The A-INB theorem `Term.row_skip_objects` as a corollary of
`Term.row_skip_sep`, in the same way. -/
theorem Term.row_skip_objects_via_sep {n : Nat} (A B : Obj n) (hreg : RegistryDisjoint A B)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) :
    Term.ObsEquiv
      (fun ρ => rangeCond A.base (p.eval ρ).addr A.size 1 ∧
                rangeCond B.base (q.eval ρ).addr B.size 1)
      (.select (.store m p v) q) (.select m q) := by
  let S : Environment n → AccessSet n :=
    fun ρ => pairSet (p.eval ρ).addr (q.eval ρ).addr 1 1
  apply (Term.row_skip_sep S 0 1 Nat.zero_ne_one m p q v).weaken
  intro ρ h
  have hinb : AInb (pairRegistry A B) (S ρ) := by
    rintro x (rfl | rfl)
    · exact h.1
    · exact h.2
  have hdis : UsedDisjoint (pairRegistry A B) (S ρ) := by
    rintro x y (rfl | rfl) (rfl | rfl) hne
    · exact absurd rfl hne
    · exact hreg
    · exact hreg.symm
    · exact absurd rfl hne
  exact ⟨ASep_of_AInb hinb hdis, Covered.self (S := S ρ) (Or.inl rfl),
    (Covered.self (S := S ρ) (Or.inr rfl)).any⟩

/-! ## A-SEP and A-NULL leaves of a ROW compare tree

When the write or the read address is an ite, the C++ builds the compare over
the leaf pairs (`rowCompareEq`, `buildEq`, SeaMRules.hh:5470-5503) and puts
`false` at a leaf pair decided apart. The leaf's accesses are executed only
on the path that selects it, so the leaf premise is guarded by the path
(`Term.ObsEquiv.ite_then`, `ite_else`). -/

/-- An ite branch may be rewritten under a premise that holds only when the
branch is taken. -/
theorem Term.ObsEquiv.ite_then {n : Nat} {s : PTy} {P : Environment n → Prop}
    (c : Term n .bool) {t t' : Term n s} (e : Term n s) (h : Term.ObsEquiv P t t') :
    Term.ObsEquiv (fun ρ => c.eval ρ = true → P ρ) (.ite c t e) (.ite c t' e) := by
  intro ρ hp
  by_cases hc : c.eval ρ = true
  · simp only [Term.eval, hc, ↓reduceIte]
    exact h ρ (hp hc)
  · simp [Term.eval, hc]

theorem Term.ObsEquiv.ite_else {n : Nat} {s : PTy} {P : Environment n → Prop}
    (c : Term n .bool) (t : Term n s) {e e' : Term n s} (h : Term.ObsEquiv P e e') :
    Term.ObsEquiv (fun ρ => c.eval ρ = false → P ρ) (.ite c t e) (.ite c t e') := by
  intro ρ hp
  by_cases hc : c.eval ρ = false
  · simp only [Term.eval, hc, Bool.false_eq_true, ↓reduceIte]
    exact h ρ (hp hc)
  · have ht : c.eval ρ = true := by cases h : c.eval ρ <;> simp_all
    simp [Term.eval, ht]

-- ITE-EQ (no premise): `Term.unitOverlap_ite_left/right` live in
-- SeaM/Pointer/Decide/Overlap.lean.
/-- A leaf pair decided apart by `cmp.diff-base` or `arm.skip` with A-SEP. -/
theorem Term.unitOverlap_false_sep {n : Nat} (S : Environment n → AccessSet n) (pw pr : Nat)
    (hpq : pw ≠ pr) (p q : Term n .ptr) :
    Term.ObsEquiv
      (fun ρ => ASep (S ρ) ∧ Covered (S ρ) pw (some .write) (p.eval ρ).addr 1 ∧
        Covered (S ρ) pr none (q.eval ρ).addr 1)
      (.unitOverlap p q) (.bool false) := by
  intro ρ h
  have hne := h.1.ne_of_covered h.2.1 h.2.2 hpq
  simp [observe, Term.eval, Pointer.ptrEq, hne]

/-- `row.store` with a compare tree whose then-leaf is decided apart by A-SEP:
the write address is `ite c p₁ p₂`, the pair `(p₁, q)` is through different
provenances. The leaf premise is required only on the path `c`. -/
theorem Term.row_tree_sep {n : Nat} (S : Environment n → AccessSet n) (pw pr : Nat)
    (hpq : pw ≠ pr) (m : Term n .memory) (c : Term n .bool) (p₁ p₂ q : Term n .ptr)
    (v : Term n (.bv 8)) :
    Term.ObsEquiv
      (fun ρ => c.eval ρ = true → ASep (S ρ) ∧
        Covered (S ρ) pw (some .write) (p₁.eval ρ).addr 1 ∧
        Covered (S ρ) pr none (q.eval ρ).addr 1)
      (.select (.store m (.ite c p₁ p₂) v) q)
      (.ite (.ite c (.bool false) (.unitOverlap p₂ q)) v (.select m q)) := by
  have hrow := Term.row m (.ite c p₁ p₂) q v
  have htree : Term.ObsEquiv _ (.unitOverlap (.ite c p₁ p₂) q)
      (.ite c (.bool false) (.unitOverlap p₂ q)) :=
    (Term.unitOverlap_ite_left c p₁ p₂ q).trans
      (Term.ObsEquiv.ite_then c _ (Term.unitOverlap_false_sep S pw pr hpq p₁ q))
  have hite := Term.ObsEquiv.ite_congr htree (Term.ObsEquiv.refl _ v)
    (Term.ObsEquiv.refl _ (.select m q))
  exact (hrow.trans hite).weaken fun ρ h => ⟨trivial, trivial, h⟩

/-- A-NULL makes any equation vacuous once some access of positive width is
covered through a provenance of size `0` (`cmp.size0-vacuous` with A-NULL,
SeaMRules.hh:3550-3557, :5786-5793). -/
theorem Term.ObsEquiv.vacuous_null {n : Nat} {s : PTy} (R : Registry n)
    (S : Environment n → AccessSet n) (pz : Nat) (hz : (R pz).size = 0)
    (k : Option AccessKind) (x : Environment n → Address n) (w : Nat) (hw : 0 < w)
    (a b : Term n s) :
    Term.ObsEquiv (fun ρ => ANull R (S ρ) ∧ Covered (S ρ) pz k (x ρ) w) a b := by
  intro ρ h
  exact (h.1.not_covered h.2 hz hw).elim

/-- `cmp.size0-vacuous` in `decideInPair`, read side (`vj && size0(vj->base)`,
sea-mlir cfe9cc3 `include/sea/Expr/SeaMRules.hh:5783-5793`): under A-NULL a
read span `[j, j + span)` of positive width covered through an object of size
`0` meets no range `[d, d + len)`: Out, whatever `d` and `len` (vacuously: no
such read is executed). The range side is `range_out_of_ANull`. -/
theorem range_out_of_ANull_read {n : Nat} {R : Registry n} {S : AccessSet n}
    (hnull : ANull R S) {pj : Nat} {k : Option AccessKind} {d len j : Address n}
    {span : Nat} (hj : Covered S pj k j span) (h0 : (R pj).size = 0) (hspan : 0 < span) :
    ∀ t < span, ¬ inRange d len (offset j t) :=
  (hnull.not_covered hj h0 hspan).elim

/-- `row.store-skip` with `cmp.size0-vacuous` under A-NULL: the store or the
read is covered through a provenance of size `0`. -/
theorem Term.row_skip_null {n : Nat} (R : Registry n) (S : Environment n → AccessSet n)
    (pz : Nat) (hz : (R pz).size = 0) (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv 8)) :
    Term.ObsEquiv
      (fun ρ => ANull R (S ρ) ∧ (Covered (S ρ) pz none (p.eval ρ).addr 1 ∨
        Covered (S ρ) pz none (q.eval ρ).addr 1))
      (.select (.store m p v) q) (.select m q) := by
  intro ρ ⟨hn, hc⟩
  rcases hc with hc | hc
  · exact (hn.not_covered hc hz (by decide)).elim
  · exact (hn.not_covered hc hz (by decide)).elim

/-! ## A-NULL: `addr.prune-size0`, `-noop`, `-range` -/

namespace Prune

/-- The leaf of the ite spine of `a` that `ρ` selects. -/
def leafAt {n : Nat} : Term n .ptr → Environment n → Term n .ptr
  | .ite c t e, ρ => if c.eval ρ then leafAt t ρ else leafAt e ρ
  | p, _ => p

/-- The aggregated premise with a trivial live-leaf premise holds when the
selected leaf, if dead, gives the dead premise. -/
theorem aggregate_of_leafAt {n : Nat} (dead : Term n .ptr → Bool)
    (deadP : Environment n → Prop) :
    ∀ (a : Term n .ptr) (ρ : Environment n), (dead (leafAt a ρ) = true → deadP ρ) →
      aggregate dead deadP (fun _ _ => True) a ρ
  | .ite c t e, ρ, h => by
      simp only [leafAt] at h
      simp only [aggregate]
      cases hc : c.eval ρ
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact aggregate_of_leafAt dead deadP e ρ h
      · simp only [hc, ↓reduceIte] at h ⊢
        exact aggregate_of_leafAt dead deadP t ρ h
  | .var _ name, ρ, h => by
      simp only [leafAt] at h; simp only [aggregate]
      split <;> simp_all
  | .fromInt v, ρ, h => by
      simp only [leafAt] at h; simp only [aggregate]
      split <;> simp_all
  | .fromBits v, ρ, h => by
      simp only [leafAt] at h; simp only [aggregate]
      split <;> simp_all
  | .index b xs c k f, ρ, h => by
      simp only [leafAt] at h; simp only [aggregate]
      split <;> simp_all

/-- An access of positive width covered through its selected leaf's
provenance: a dead (size-0) selected leaf contradicts A-NULL. -/
theorem access_aggregate_null {n : Nat} (dead : Term n .ptr → Bool) (R : Registry n)
    (prov : Term n .ptr → Nat) (hdead : ∀ p, dead p = true → (R (prov p)).size = 0)
    (S : AccessSet n) (a : Term n .ptr) (ρ : Environment n) (k : Option AccessKind)
    (w : Nat) (hw : 0 < w) (hn : ANull R S)
    (hc : Covered S (prov (leafAt a ρ)) k (a.eval ρ).addr w) :
    aggregate dead (fun _ => False) (fun _ _ => True) a ρ :=
  aggregate_of_leafAt dead _ a ρ (fun hd => hn.not_covered hc (hdead _ hd) hw)

/-- A range covered through its selected leaf's provenance: a dead selected
leaf forces length `0` by A-NULL. -/
theorem range_aggregate_null {n : Nat} (dead : Term n .ptr → Bool) (R : Registry n)
    (prov : Term n .ptr → Nat) (hdead : ∀ p, dead p = true → (R (prov p)).size = 0)
    (S : AccessSet n) (d : Term n .ptr) (len : Term n (.bv n)) (ρ : Environment n)
    (k : Option AccessKind) (hn : ANull R S)
    (hc : Covered S (prov (leafAt d ρ)) k (d.eval ρ).addr (len.eval ρ).toNat) :
    aggregate dead (fun ρ => len.eval ρ = 0) (fun _ _ => True) d ρ :=
  aggregate_of_leafAt dead _ d ρ (fun hd =>
    BitVec.eq_of_toNat_eq (by simpa using hn.covered_width_zero hc (hdead _ hd)))

/-- `addr.prune-size0` at a read (SeaMRules.hh:6189-6202) under A-NULL. `dead`
recognizes a leaf whose provenance `prov` has size `0` (`hdead`); the read is
covered through its selected leaf's provenance. -/
theorem select_prune_null {n : Nat} (dead : Term n .ptr → Bool) (R : Registry n)
    (prov : Term n .ptr → Nat) (hdead : ∀ p, dead p = true → (R (prov p)).size = 0)
    (S : Environment n → AccessSet n) (m : Term n .memory) (a a' : Term n .ptr)
    (h : prune dead a = some a') :
    Term.ObsEquiv
      (fun ρ => ANull R (S ρ) ∧ Covered (S ρ) (prov (leafAt a ρ)) none (a.eval ρ).addr 1)
      (.select m a) (.select m a') :=
  (select_prune dead (fun _ _ => True) m a a' h).weaken fun ρ hp =>
    access_aggregate_null dead R prov hdead (S ρ) a ρ none 1 (by decide) hp.1 hp.2

/-- `addr.prune-size0` at a store under A-NULL. -/
theorem store_prune_null {n : Nat} (dead : Term n .ptr → Bool) (R : Registry n)
    (prov : Term n .ptr → Nat) (hdead : ∀ p, dead p = true → (R (prov p)).size = 0)
    (S : Environment n → AccessSet n) (m : Term n .memory) (a a' : Term n .ptr)
    (v : Term n (.bv 8)) (h : prune dead a = some a') :
    Term.ObsEquiv
      (fun ρ => ANull R (S ρ) ∧
        Covered (S ρ) (prov (leafAt a ρ)) (some .write) (a.eval ρ).addr 1)
      (.store m a v) (.store m a' v) :=
  (store_prune dead (fun _ _ => True) m a a' v h).weaken fun ρ hp =>
    access_aggregate_null dead R prov hdead (S ρ) a ρ _ 1 (by decide) hp.1 hp.2

/-- An access whose every leaf is dead contradicts A-NULL (the C++ does not
rewrite it; sea-vc reports a definite violation). -/
theorem access_all_dead_null {n : Nat} (dead : Term n .ptr → Bool) (R : Registry n)
    (prov : Term n .ptr → Nat) (hdead : ∀ p, dead p = true → (R (prov p)).size = 0)
    (S : AccessSet n) (a : Term n .ptr) (h : prune dead a = none) (ρ : Environment n)
    (k : Option AccessKind) (w : Nat) (hw : 0 < w) (hn : ANull R S)
    (hc : Covered S (prov (leafAt a ρ)) k (a.eval ρ).addr w) : False :=
  access_all_dead dead (fun _ _ => True) a h ρ
    (access_aggregate_null dead R prov hdead S a ρ k w hw hn hc)

/-- `addr.prune-size0-range` for mset (`memOp`, SeaMRules.hh:6222-6271) under A-NULL:
the range is covered through its selected leaf's provenance. -/
theorem mset_prune_null {n : Nat} (dead : Term n .ptr → Bool) (R : Registry n)
    (prov : Term n .ptr → Nat) (hdead : ∀ p, dead p = true → (R (prov p)).size = 0)
    (S : Environment n → AccessSet n) (m : Term n .memory) (d d' : Term n .ptr)
    (len : Term n (.bv n)) (v : Term n (.bv 8)) (h : prune dead d = some d') :
    Term.ObsEquiv
      (fun ρ => ANull R (S ρ) ∧
        Covered (S ρ) (prov (leafAt d ρ)) (some .write) (d.eval ρ).addr (len.eval ρ).toNat)
      (.mset m d len v) (.mset m d' len v) :=
  (mset_prune dead (fun _ _ => True) m d d' len v h).weaken fun ρ hp =>
    Or.inr (range_aggregate_null dead R prov hdead (S ρ) d len ρ _ hp.1 hp.2)

theorem mhavoc_prune_null {n : Nat} (dead : Term n .ptr → Bool) (R : Registry n)
    (prov : Term n .ptr → Nat) (hdead : ∀ p, dead p = true → (R (prov p)).size = 0)
    (S : Environment n → AccessSet n) (m hv : Term n .memory) (d d' : Term n .ptr)
    (len : Term n (.bv n)) (h : prune dead d = some d') :
    Term.ObsEquiv
      (fun ρ => ANull R (S ρ) ∧
        Covered (S ρ) (prov (leafAt d ρ)) (some .write) (d.eval ρ).addr (len.eval ρ).toNat)
      (.mhavoc m hv d len) (.mhavoc m hv d' len) :=
  (mhavoc_prune dead (fun _ _ => True) m hv d d' len h).weaken fun ρ hp =>
    Or.inr (range_aggregate_null dead R prov hdead (S ρ) d len ρ _ hp.1 hp.2)

/-- `addr.prune-size0-range` for an mfill under A-NULL: the fill's range is covered
through its selected leaf's provenance. -/
theorem mfill_prune_null {n : Nat} (dead : Term n .ptr → Bool) (R : Registry n)
    (prov : Term n .ptr → Nat) (hdead : ∀ p, dead p = true → (R (prov p)).size = 0)
    (S : Environment n → AccessSet n) (m : Term n .memory) (d d' : Term n .ptr)
    (data : List Byte) (h : prune dead d = some d') :
    Term.ObsEquiv
      (fun ρ => ANull R (S ρ) ∧
        Covered (S ρ) (prov (leafAt d ρ)) (some .write) (d.eval ρ).addr data.length)
      (.mfill m d data) (.mfill m d' data) :=
  (mfill_prune dead (fun _ _ => True) m d d' data h).weaken fun ρ hp =>
    Or.inr (aggregate_of_leafAt dead _ d ρ (fun hd =>
      List.eq_nil_of_length_eq_zero (hp.1.covered_width_zero hp.2 (hdead _ hd))))

/-- mcopy: the destination range is covered by a write, the source range by
a read, each through its own selected leaf's provenance. -/
theorem mcopy_prune_null {n : Nat} (dead : Term n .ptr → Bool) (R : Registry n)
    (prov : Term n .ptr → Nat) (hdead : ∀ p, dead p = true → (R (prov p)).size = 0)
    (S : Environment n → AccessSet n) (md ms : Term n .memory)
    (d d' s s' : Term n .ptr) (len : Term n (.bv n))
    (hd : prune dead d = some d') (hs : prune dead s = some s') :
    Term.ObsEquiv
      (fun ρ => ANull R (S ρ) ∧
        Covered (S ρ) (prov (leafAt d ρ)) (some .write) (d.eval ρ).addr (len.eval ρ).toNat ∧
        Covered (S ρ) (prov (leafAt s ρ)) (some .read) (s.eval ρ).addr (len.eval ρ).toNat)
      (.mcopy md ms d s len) (.mcopy md ms d' s' len) :=
  (mcopy_prune dead (fun _ _ => True) (fun _ _ => True) md ms d d' s s' len hd hs).weaken
    fun ρ hp => Or.inr
      ⟨range_aggregate_null dead R prov hdead (S ρ) d len ρ _ hp.1 hp.2.1,
       range_aggregate_null dead R prov hdead (S ρ) s len ρ _ hp.1 hp.2.2⟩

/-- `addr.prune-size0-noop` for mset: every leaf dead, A-NULL gives length
`0`. -/
theorem mset_noop_null {n : Nat} (dead : Term n .ptr → Bool) (R : Registry n)
    (prov : Term n .ptr → Nat) (hdead : ∀ p, dead p = true → (R (prov p)).size = 0)
    (S : Environment n → AccessSet n) (m : Term n .memory) (d : Term n .ptr)
    (len : Term n (.bv n)) (v : Term n (.bv 8)) (h : prune dead d = none) :
    Term.ObsEquiv
      (fun ρ => ANull R (S ρ) ∧
        Covered (S ρ) (prov (leafAt d ρ)) (some .write) (d.eval ρ).addr (len.eval ρ).toNat)
      (.mset m d len v) m :=
  (mset_noop dead (fun _ _ => True) m d len v h).weaken fun ρ hp =>
    range_aggregate_null dead R prov hdead (S ρ) d len ρ _ hp.1 hp.2

theorem mhavoc_noop_null {n : Nat} (dead : Term n .ptr → Bool) (R : Registry n)
    (prov : Term n .ptr → Nat) (hdead : ∀ p, dead p = true → (R (prov p)).size = 0)
    (S : Environment n → AccessSet n) (m hv : Term n .memory) (d : Term n .ptr)
    (len : Term n (.bv n)) (h : prune dead d = none) :
    Term.ObsEquiv
      (fun ρ => ANull R (S ρ) ∧
        Covered (S ρ) (prov (leafAt d ρ)) (some .write) (d.eval ρ).addr (len.eval ρ).toNat)
      (.mhavoc m hv d len) m :=
  (mhavoc_noop dead (fun _ _ => True) m hv d len h).weaken fun ρ hp =>
    range_aggregate_null dead R prov hdead (S ρ) d len ρ _ hp.1 hp.2

theorem mcopy_noop_dst_null {n : Nat} (dead : Term n .ptr → Bool) (R : Registry n)
    (prov : Term n .ptr → Nat) (hdead : ∀ p, dead p = true → (R (prov p)).size = 0)
    (S : Environment n → AccessSet n) (md ms : Term n .memory) (d s : Term n .ptr)
    (len : Term n (.bv n)) (h : prune dead d = none) :
    Term.ObsEquiv
      (fun ρ => ANull R (S ρ) ∧
        Covered (S ρ) (prov (leafAt d ρ)) (some .write) (d.eval ρ).addr (len.eval ρ).toNat)
      (.mcopy md ms d s len) md :=
  (mcopy_noop_dst dead (fun _ _ => True) md ms d s len h).weaken fun ρ hp =>
    range_aggregate_null dead R prov hdead (S ρ) d len ρ _ hp.1 hp.2

theorem mcopy_noop_src_null {n : Nat} (dead : Term n .ptr → Bool) (R : Registry n)
    (prov : Term n .ptr → Nat) (hdead : ∀ p, dead p = true → (R (prov p)).size = 0)
    (S : Environment n → AccessSet n) (md ms : Term n .memory) (d s : Term n .ptr)
    (len : Term n (.bv n)) (h : prune dead s = none) :
    Term.ObsEquiv
      (fun ρ => ANull R (S ρ) ∧
        Covered (S ρ) (prov (leafAt s ρ)) (some .read) (s.eval ρ).addr (len.eval ρ).toNat)
      (.mcopy md ms d s len) md :=
  (mcopy_noop_src dead (fun _ _ => True) md ms d s len h).weaken fun ρ hp =>
    range_aggregate_null dead R prov hdead (S ρ) s len ρ _ hp.1 hp.2

end Prune
end SeaM.Pointer

namespace SeaM.Pointer.CompanionExpr
open SeaM.Premises

/-- The companion-layer `wide.skip` under A-SEP (cf. `wide_skip_objects`). -/
theorem wide_skip_sep {n : Nat} (S : AccessSet n) (pw pr : Nat) (hpq : pw ≠ pr)
    (w r : Width n) (m : CompanionExpr n .memory) (p q : CompanionExpr n .ptr)
    (v : CompanionExpr n (.bv (8*w.bytes))) (wal ral : Nat)
    (ρ : Environment n) (κ : KeyedEnv n) (hsep : ASep S)
    (hp : Covered S pw (some .write) (p.eval ρ κ).addr w.bytes)
    (hq : Covered S pr none (q.eval ρ κ).addr r.bytes) :
    (wselect r (wstore w m p v wal) q ral).eval ρ κ = (wselect r m q ral).eval ρ κ :=
  read_write_separate _ _ _ _ (hsep.separate hp hq hpq)

end SeaM.Pointer.CompanionExpr
