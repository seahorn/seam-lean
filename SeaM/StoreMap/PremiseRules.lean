-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.PremiseUses
import SeaM.StoreMap.Rewrite

/-! # Store-map rules under A-SEP

sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh`:
* `row.smap-skip` (:5546-5551), `wide.smap-skip` (`rowWideSmap`): the read is
  through another registered object than the map's (`distinctObjects`,
  :5244-5255), A-SEP for the read against each map entry;
* `row.smap-abort`, `row.smap-abort-skip` (:5552-): each entry is decided
  against the read by `decideEq` with the access context, so a skipped entry
  may use A-SEP (`SMapList.skip_entry_sep`), A-NULL
  (`SMapList.skip_entry_null`) or the placement equations
  (`SMapList.skip_entry_layout`; in a shadow memory `SMapList.skip_entry_shadow`);
* `wow.commute`, `smap.commute` (:5375-5380, :5401-5406, `commutes`
  :5279-5284): A-SEP for a pair of writes through different objects.

Each map entry that survives in the expansion (`SMapList.entries`) is a store
the program executed through the map's provenance `pw`. `Covered` for the
entries and the other access is the external obligation. -/
namespace SeaM
open SeaM.Premises

namespace StoreMap

/-- A-SEP form of `object_separation_survivors`: every byte of a read covered
through `pr` misses every map entry, when the surviving entries are covered
by writes through `pw ≠ pr`. -/
theorem object_separation_sep {n : Nat} (q : StoreMap n) (r : RangeRead n) (ρ : Env n)
    (S : AccessSet n) (pw pr : Nat) (hpq : pw ≠ pr) (hsep : ASep S)
    (hw : ∀ e ∈ SMapList.entries q.ocl,
      Covered S pw (some .write) (q.base.eval ρ + e.key) 1)
    (hr : Covered S pr none (r.address.eval ρ) r.width.bytes) :
    ∀ k, k < r.width.bytes → ∀ e ∈ q.ocl,
      offset (r.address.eval ρ) k ≠ q.base.eval ρ + e.key := by
  intro k hk e he heq
  obtain ⟨s, hs, hsk⟩ := SMapList.entries_cover q.ocl e he
  apply hsep.disjoint_spans (hw s hs) hr hpq (offset (r.address.eval ρ) k)
  · rw [heq, ← hsk]; exact span_start _ (by decide)
  · exact ⟨k, hk, rfl⟩

/-- `wide.smap-skip` under A-SEP. -/
theorem wide_skip_sep {n : Nat} (q : StoreMap n) (r : RangeRead n) (ρ : Env n)
    (S : AccessSet n) (pw pr : Nat) (hpq : pw ≠ pr) (hsep : ASep S)
    (hw : ∀ e ∈ SMapList.entries q.ocl,
      Covered S pw (some .write) (q.base.eval ρ + e.key) 1)
    (hr : Covered S pr none (r.address.eval ρ) r.width.bytes) :
    ({r with memory := q.expand} : RangeRead n).term.eval ρ =
      ({r with memory := q.memory} : RangeRead n).term.eval ρ :=
  q.wide_skip r ρ (q.object_separation_sep r ρ S pw pr hpq hsep hw hr)

/-- The byte read form of `object_separation_sep`. -/
theorem read_separation_sep {n : Nat} (q : StoreMap n) (a : RangeExpr n (.bv n))
    (ρ : Env n) (S : AccessSet n) (pw pr : Nat) (hpq : pw ≠ pr) (hsep : ASep S)
    (hw : ∀ e ∈ SMapList.entries q.ocl,
      Covered S pw (some .write) (q.base.eval ρ + e.key) 1)
    (ha : Covered S pr none (a.eval ρ) 1) :
    ∀ e ∈ q.ocl, a.eval ρ ≠ q.base.eval ρ + e.key := by
  have h := q.object_separation_sep ⟨Width.one n, q.memory, a, 1⟩ ρ S pw pr hpq hsep hw ha
    0 (by simp [Width.one])
  simpa [offset] using h

/-- `row.smap-skip` under A-SEP. -/
theorem read_skip_sep {n : Nat} (q : StoreMap n) (a : RangeExpr n (.bv n))
    (ρ : Env n) (S : AccessSet n) (pw pr : Nat) (hpq : pw ≠ pr) (hsep : ASep S)
    (hw : ∀ e ∈ SMapList.entries q.ocl,
      Covered S pw (some .write) (q.base.eval ρ + e.key) 1)
    (ha : Covered S pr none (a.eval ρ) 1) :
    (RangeExpr.select q.expand a).eval ρ = (RangeExpr.select q.memory a).eval ρ :=
  q.read_skip a ρ (q.read_separation_sep a ρ S pw pr hpq hsep hw ha)

end StoreMap

namespace SMapList

/-- `row.smap-abort`, `row.smap-abort-skip`: an entry decided apart from the
read with A-SEP (`cmp.diff-base`, `arm.skip`). This discharges the `.skip`
case of `SMapList.DecisionsValid` for that entry. -/
theorem skip_entry_sep {n : Nat} (base a : RangeExpr n (.bv n)) (e : SMapEntry n)
    (ρ : Env n) (S : AccessSet n) (pw pr : Nat) (hpq : pw ≠ pr) (hsep : ASep S)
    (he : Covered S pw (some .write) ((e.address base).eval ρ) 1)
    (ha : Covered S pr none (a.eval ρ) 1) :
    a.eval ρ ≠ (e.address base).eval ρ :=
  fun h => hsep.ne_of_covered he ha hpq h.symm

/-- `row.smap-abort-skip` with `cmp.size0-vacuous` under A-NULL
(`decidePairUncached`, sea-mlir cfe9cc3 `include/sea/Expr/SeaMRules.hh:3549-3558`):
the entry's store or the read is covered through a provenance of size `0`.
No such access of positive width executes, so the entry is skipped vacuously.
Two views over different bases record A-SEP instead (`skip_entry_sep`). -/
theorem skip_entry_null {n : Nat} (base a : RangeExpr n (.bv n)) (e : SMapEntry n)
    (ρ : Env n) (R : Registry n) (S : AccessSet n) (pz : Nat) (hz : (R pz).size = 0)
    (hnull : ANull R S)
    (hc : Covered S pz none ((e.address base).eval ρ) 1 ∨ Covered S pz none (a.eval ρ) 1) :
    a.eval ρ ≠ (e.address base).eval ρ := by
  rcases hc with hc | hc
  · exact (hnull.not_covered hc hz (by decide)).elim
  · exact (hnull.not_covered hc hz (by decide)).elim

/-- `row.smap-abort-skip` with `cmp.layout` (`SeaMRules.hh:3542-3546`, only
without the premises): the entry's address is the placed numeral `na` plus the
numeral offset `oa`, the read's is `nb + ob`, and `na + oa - nb - ob` is not
`0` modulo `2^n`. The addresses come from the placement equations, side
constraints of the VC (`PremLayout`). -/
theorem skip_entry_layout {n : Nat} (base a : RangeExpr n (.bv n)) (e : SMapEntry n)
    (ρ : Env n) (na nb oa ob : Int)
    (he : (e.address base).eval ρ = BitVec.ofInt n na + BitVec.ofInt n oa)
    (ha : a.eval ρ = BitVec.ofInt n nb + BitVec.ofInt n ob)
    (hne : BitVec.ofInt n (na + oa - nb - ob) ≠ 0) :
    a.eval ρ ≠ (e.address base).eval ρ := by
  intro h
  apply hne
  have hsub : BitVec.ofInt n (na + oa - nb - ob) =
      (BitVec.ofInt n na + BitVec.ofInt n oa) - (BitVec.ofInt n nb + BitVec.ofInt n ob) := by
    simp only [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg,
      BitVec.neg_add]
    ac_rfl
  rw [hsub, ← he, ← ha, h, BitVec.sub_self]
  rfl

/-- `row.smap-abort-skip` in a shadow memory with `shadow.distinct-base`
(`SeaMRules.hh:3535-3541`): both addresses are placed numerals with offset `0`,
and the numerals differ. Shadow cells are keyed by object identity, so no
program premise is used; the addresses come from the placement equations. -/
theorem skip_entry_shadow {n : Nat} (base a : RangeExpr n (.bv n)) (e : SMapEntry n)
    (ρ : Env n) (na nb : Address n) (hne : na ≠ nb)
    (he : (e.address base).eval ρ = na + 0) (ha : a.eval ρ = nb + 0) :
    a.eval ρ ≠ (e.address base).eval ρ := by
  rw [he, ha]
  exact fun h => hne (by simpa using h.symm)

end SMapList

/-- WOW-COMMUTE (`wow.commute`) under A-SEP: the two stores are covered
through different provenances, the first by a write. The C++ comment names
the pair write / write; the second access may have any kind. -/
theorem store_store_commute_sep {n : Nat} (m : RangeExpr n .memory)
    (i j : RangeExpr n (.bv n)) (v w : RangeExpr n (.bv 8)) (ρ : Env n)
    (S : AccessSet n) (pi pj : Nat) (hpq : pi ≠ pj) (kj : Option AccessKind)
    (hsep : ASep S) (hi : Covered S pi (some .write) (i.eval ρ) 1)
    (hj : Covered S pj kj (j.eval ρ) 1) :
    (RangeExpr.store (.store m j w) i v).eval ρ =
      (RangeExpr.store (.store m i v) j w).eval ρ :=
  store_store_commute m i j v w ρ (hsep.ne_of_covered hi hj hpq)

/-- `wow.commute` as a store-map derivation step under A-SEP (cf.
`SMapDerivation.wow_objects`). `S ρ` is the access set of the execution. -/
theorem SMapDerivation.wow_sep {n : Nat} {P : Env n → Prop}
    (m : RangeExpr n .memory) (i j : RangeExpr n (.bv n))
    (v w : RangeExpr n (.bv 8)) (S : Env n → AccessSet n) (pi pj : Nat) (hpq : pi ≠ pj)
    (hP : ∀ ρ, P ρ → ASep (S ρ) ∧ Covered (S ρ) pi (some .write) (i.eval ρ) 1 ∧
      Covered (S ρ) pj (some .write) (j.eval ρ) 1) :
    SMapDerivation P (.store (.store m j w) i v) (.store (.store m i v) j w) :=
  .rule (.wowCommute m i j v w (fun ρ hp =>
    (hP ρ hp).1.ne_of_covered (hP ρ hp).2.1 (hP ρ hp).2.2 hpq))

/-- `smap.commute` (WOSMAP-COMMUTE) under A-SEP: the surviving map entries are
covered by writes through `pw`, the moved store by a write through `pi ≠ pw`
(cf. `SMapDerivation.wosmap_objects`). -/
theorem SMapDerivation.wosmap_sep {n : Nat} {P : Env n → Prop}
    (q : StoreMap n) (i : RangeExpr n (.bv n)) (v : RangeExpr n (.bv 8))
    (S : Env n → AccessSet n) (pw pi : Nat) (hpq : pw ≠ pi)
    (hP : ∀ ρ, P ρ → ASep (S ρ) ∧
      (∀ e ∈ SMapList.entries q.ocl,
        Covered (S ρ) pw (some .write) (q.base.eval ρ + e.key) 1) ∧
      Covered (S ρ) pi (some .write) (i.eval ρ) 1) :
    SMapDerivation P (.store q.expand i v) (q.belowStore i v).expand :=
  .rule (.wosmapCommute q i v (fun ρ hp =>
    q.read_separation_sep i ρ (S ρ) pw pi hpq (hP ρ hp).1 (hP ρ hp).2.1 (hP ρ hp).2.2.any))

/-- `row.smap-skip` as a store-map derivation step under A-SEP. -/
theorem SMapDerivation.smap_skip_sep {n : Nat} {P : Env n → Prop}
    (q : StoreMap n) (a : RangeExpr n (.bv n)) (S : Env n → AccessSet n)
    (pw pr : Nat) (hpq : pw ≠ pr)
    (hP : ∀ ρ, P ρ → ASep (S ρ) ∧
      (∀ e ∈ SMapList.entries q.ocl,
        Covered (S ρ) pw (some .write) (q.base.eval ρ + e.key) 1) ∧
      Covered (S ρ) pr none (a.eval ρ) 1) :
    SMapDerivation P (.select q.expand a) (.select q.memory a) :=
  .rule (.skip q a (fun ρ hp =>
    q.read_separation_sep a ρ (S ρ) pw pr hpq (hP ρ hp).1 (hP ρ hp).2.1 (hP ρ hp).2.2))

end SeaM
