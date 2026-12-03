-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.View

/-! # Which C++ rewrites keep the view's provenance and integer offset

The program premises (A-SEP, A-NULL, A-NOWRAP) are stated on the accesses of
the *program*, with the provenance and integer offset of `SeaM.Pointer.View`.
The C++ rule that consumes them reads the *rewritten* term. A rewrite is safe
for a consumer when it keeps what the consumer reads:

* provenance (`cmp.diff-base`, `arm.skip`, `addr.prune-size0`,
  `cmp.size0-vacuous`): every rewrite modeled here keeps the view base of the
  selected leaf (`*_prov` theorems);
* the integer offset (R-STRIDE with `K ≠ 0`, the Ackermann stride with
  `K ≠ 0`, the only consumers of A-NOWRAP, sea-mlir cfe9cc3
  `include/sea/Expr/SeaMRules.hh:996-1041`, `include/sea/Expr/Ackermann.hh:1205-1277`):
  * kept exactly: `ptrindex.pull-ite` / `-index` (`pullIte_sel`),
    `ptrindex.fold` (`fold_int`), `addressPlus` on a promised node or an ite
    of them (`withByteOffset_int`: the numeral is read signed, as the
    convention reads the program's numeral);
  * kept only mod `2^n`: `addressPlus` on an unflagged node
    (`addressPlus_plain_int_iff`, control `addressPlus_plain_neg`), on any
    other term (`addressPlus_other_int_iff`), `ptrindex.merge`
    (`merge_int_iff`), `ptrindex.absorb-k` (`absorbK_int_iff`).

A rewrite of a scalar subterm that keeps its value and mentions the same bases
keeps every view's integer reading (`scalar` summands are read through their
value), so `offset.flat`
and the numeral folds inside an index or a scalar summand are harmless. A
re-association of a flat pointer sum is not (the summands change:
`flat_fold_control`), but no consumer reads a flat sum's integer offset: R-STRIDE
and the Ackermann stride read only `K` of a promised node.

Every mod-`2^n` rewrite above produces an *unflagged* node, which no consumer
reads, except `absorb-k`, which moves an unflagged node's `c + K` into the
`K` of a promised node read signed. That is the one place where a reduced
value reaches a consumer of A-NOWRAP (`validation/fuzz/regress/absorbk-rstride.mlir`, `SeaMTest.Pointer.ViewRewrites`).

`SeaM.Pointer.Readings` states this table uniformly, as `ProvReading` and
`IntReading` of each rewrite, extends it to the access set, and lists the
rewrites that create a view (a scalar rewrite that drops a base mention is
one). -/
namespace SeaM.Pointer.ViewRewrites
open SeaM.Premises SeaM.Pointer.View

def flagged : IndexFlag → Bool
  | .plain => false
  | _ => true

/-- C++ `withByteOffset` (`include/sea/Expr/ExprOpPtr.hh:381-396`): a promised
node takes `k` into `K`; an ite of such nodes takes it in every leaf. -/
def withByteOffset {n : Nat} (k : Int) : Term n .ptr → Option (Term n .ptr)
  | .index b xs c K f => if flagged f then some (.index b xs c (K + k) f) else none
  | .ite g t e => match withByteOffset k t, withByteOffset k e with
      | some t', some e' => some (.ite g t' e')
      | _, _ => none
  | _ => none

/-- C++ `addressPlus` with a numeral `o` (`ExprOpPtr.hh:412-434`): a promised
node (or an ite of them) gets `K + signed(o)`; an unflagged node gets
`c := (c + o) mod 2^n` (`o` unsigned); any other term `a` becomes
`PTR_INDEX(a, c = o mod 2^n)`. -/
def addressPlus {n : Nat} (a : Term n .ptr) (o : BitVec n) : Term n .ptr :=
  match withByteOffset o.toInt a with
  | some r => r
  | none => match a with
    | .index b xs c K .plain => .index b xs ((c + o.toNat) % 2^n) K .plain
    | _ => .index a .nil o.toNat 0 .plain

/-- The program's `addr.add(a, o)`: the address plus the numeral, the numeral
a summand of the offset (read signed by the convention). -/
def progAdd {n : Nat} (a : Term n .ptr) (o : BitVec n) : Term n .ptr :=
  .fromInt (.add (.addr a) (.bv o))

/-- The program's reading of `addr.add(a, o)`: `a`'s view plus `signed(o)`. -/
theorem progAdd_view {n : Nat} (B : Bases) (a : Term n .ptr) (o : BitVec n)
    (v : PView n) (hv : view B a = some v) :
    view B (progAdd a o) = some (v.addRight (.cast rfl (.bv o))) := by
  simp [progAdd, view, hv, mentionsBase]

theorem progAdd_int {n : Nat} (B : Bases) (ρ : Environment n) (a : Term n .ptr)
    (o : BitVec n) (v : PView n) (hv : view B a = some v) :
    ∃ v', view B (progAdd a o) = some v' ∧ v'.prov = v.prov ∧
      v'.int ρ = v.int ρ + o.toInt :=
  ⟨_, progAdd_view B a o v hv, rfl, by simp [PView.addRight, Term.eval]⟩

/-! ## Addresses -/

theorem ofInt_emod_two_pow {n : Nat} (x : Int) : BitVec.ofInt n (x % 2^n) = BitVec.ofInt n x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  rw [Int.emod_emod_of_dvd]
  exact ⟨1, by simp⟩

theorem withByteOffset_addr {n : Nat} (k : Int) (ρ : Environment n) :
    ∀ (a r : Term n .ptr), withByteOffset k a = some r →
      (r.eval ρ).addr = (a.eval ρ).addr + BitVec.ofInt n k
  | .index b xs c K f, r, h => by
      simp only [withByteOffset] at h
      split at h
      · cases h
        simp [Term.eval, Value.addr_add, BitVec.ofInt_add, BitVec.add_assoc]
      · cases h
  | .ite g t e, r, h => by
      have iht := withByteOffset_addr k ρ t
      have ihe := withByteOffset_addr k ρ e
      simp only [withByteOffset] at h
      split at h
      · rename_i t' e' ht he
        cases h
        cases hc : g.eval ρ <;> simp [Term.eval, hc, iht t' ht, ihe e' he]
      · cases h
  | .var _ _, r, h => by simp [withByteOffset] at h
  | .fromInt _, r, h => by simp [withByteOffset] at h
  | .fromBits _, r, h => by simp [withByteOffset] at h

/-- `addressPlus` is exact on addresses (every branch). -/
theorem addressPlus_addr {n : Nat} (a : Term n .ptr) (o : BitVec n) (ρ : Environment n) :
    ((addressPlus a o).eval ρ).addr = (a.eval ρ).addr + o := by
  unfold addressPlus
  split
  · rename_i r h
    rw [withByteOffset_addr _ ρ a r h]
    simp
  · split
    · simp only [Term.eval, Value.addr_add, ofInt_emod_two_pow, BitVec.ofInt_add,
        BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      ac_rfl
    · simp [Term.eval, Value.addr_add, Indices.eval]

/-! ## Provenance and integer offset -/

/-- `withByteOffset` keeps the selected leaf's provenance and adds `k` to its
integer offset: exact. -/
theorem withByteOffset_int {n : Nat} (B : Bases) (k : Int) (ρ : Environment n) :
    ∀ (a r : Term n .ptr), withByteOffset k a = some r → ∀ v, view B (sel a ρ) = some v →
      ∃ v', view B (sel r ρ) = some v' ∧ v'.prov = v.prov ∧ v'.int ρ = v.int ρ + k
  | .index b xs c K f, r, h, v, hv => by
      simp only [withByteOffset] at h
      split at h
      · cases h
        simp only [sel, view, Option.map_eq_some_iff] at hv ⊢
        obtain ⟨w, hw, rfl⟩ := hv
        exact ⟨_, ⟨w, hw, rfl⟩, rfl, by simp [PView.addNode]; omega⟩
      · cases h
  | .ite g t e, r, h, v, hv => by
      have iht := withByteOffset_int B k ρ t
      have ihe := withByteOffset_int B k ρ e
      simp only [withByteOffset] at h
      split at h
      · rename_i t' e' ht he
        cases h
        cases hc : g.eval ρ
        · simp only [sel, hc, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          exact ihe e' he v hv
        · simp only [sel, hc, ↓reduceIte] at hv ⊢
          exact iht t' ht v hv
      · cases h
  | .var _ _, r, h, _, _ => by simp [withByteOffset] at h
  | .fromInt _, r, h, _, _ => by simp [withByteOffset] at h
  | .fromBits _, r, h, _, _ => by simp [withByteOffset] at h

/-- `addressPlus` on a promised node (or an ite of them) keeps the program's
reading of `a + o`: provenance and integer offset `off + signed(o)`. -/
theorem addressPlus_flagged_int {n : Nat} (B : Bases) (ρ : Environment n)
    (a r : Term n .ptr) (o : BitVec n) (h : withByteOffset o.toInt a = some r)
    (v : PView n) (hv : view B (sel a ρ) = some v) :
    addressPlus a o = r ∧
      ∃ v', view B (sel r ρ) = some v' ∧ v'.prov = v.prov ∧ v'.int ρ = v.int ρ + o.toInt :=
  ⟨by simp [addressPlus, h], withByteOffset_int B _ ρ a r h v hv⟩

/-- `addressPlus` on an unflagged node: the provenance is kept, and the integer
offset is the program's `off + signed(o)` iff `(c + unsigned(o)) mod 2^n =
c + signed(o)`. -/
theorem addressPlus_plain_int_iff {n : Nat} (B : Bases) (ρ : Environment n)
    (b : Term n .ptr) (xs : Indices n) (c K : Int) (o : BitVec n) (v : PView n)
    (hv : view B (sel (.index b xs c K .plain) ρ) = some v) :
    ∃ v', view B (sel (addressPlus (.index b xs c K .plain) o) ρ) = some v' ∧
      v'.prov = v.prov ∧
      (v'.int ρ = v.int ρ + o.toInt ↔ (c + o.toNat) % 2^n = c + o.toInt) := by
  simp only [sel, view, Option.map_eq_some_iff] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  refine ⟨w.addNode xs ((c + o.toNat) % 2^n) K .plain, ?_, rfl, ?_⟩
  · simp [addressPlus, withByteOffset, flagged, sel, view, hw]
  · simp [PView.addNode]
    omega

/-- `addressPlus` on any other term `a` (not a node, not an ite of promised
nodes): the provenance is kept, and the integer offset is the program's iff
`signed(o) ≥ 0` (C++ stores `c = o mod 2^n`). -/
theorem addressPlus_other_int_iff {n : Nat} (B : Bases) (ρ : Environment n)
    (a : Term n .ptr) (o : BitVec n) (hw : withByteOffset o.toInt a = none)
    (hnode : ∀ b xs c K, a ≠ .index b xs c K .plain) (v : PView n)
    (hv : view B (sel a ρ) = some v) :
    ∃ v', view B (sel (addressPlus a o) ρ) = some v' ∧ v'.prov = v.prov ∧
      (v'.int ρ = v.int ρ + o.toInt ↔ 0 ≤ o.toInt) := by
  have hap : addressPlus a o = .index a .nil o.toNat 0 .plain := by
    unfold addressPlus
    rw [hw]
    cases a with
    | index b xs c K f =>
      cases f
      · exact absurd rfl (hnode b xs c K)
      all_goals simp_all [withByteOffset, flagged]
    | _ => simp
  rw [hap]
  refine ⟨v.addNode .nil o.toNat 0 .plain, by simp [sel, view, hv], rfl, ?_⟩
  simp only [PView.addNode, Indices.integerSum]
  have h1 := BitVec.toInt_eq_toNat_cond o
  have h2 := o.isLt
  constructor
  · intro h; omega
  · intro h
    split at h1 <;> omega

/-- `ptrindex.absorb-k` (SeaMRules.hh:944-958): an unflagged constant-only
node over a promised node is that node with `K + signed((c + K₀) mod 2^n)`. -/
def absorbK {n : Nat} : Term n .ptr → Option (Term n .ptr)
  | .index (.index b xs c' k' f) .nil c k .plain =>
      if flagged f then some (.index b xs c' (k' + (BitVec.ofInt n (c + k)).toInt) f)
      else none
  | _ => none

/-- `absorb-k` keeps the provenance; it keeps the integer offset iff
`signed((c + K₀) mod 2^n) = c + K₀`. -/
theorem absorbK_int_iff {n : Nat} (B : Bases) (ρ : Environment n) (b : Term n .ptr)
    (xs : Indices n) (c' k' c k : Int) (f : IndexFlag) (hf : flagged f = true)
    (v : PView n) (hv : view B (sel (.index (.index b xs c' k' f) .nil c k .plain) ρ) = some v) :
    ∃ r v', absorbK (.index (.index b xs c' k' f) .nil c k .plain) = some r ∧
      view B (sel r ρ) = some v' ∧ v'.prov = v.prov ∧
      (v'.int ρ = v.int ρ ↔ (BitVec.ofInt n (c + k)).toInt = c + k) := by
  simp only [sel, view, Option.map_map, Option.map_eq_some_iff] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  refine ⟨.index b xs c' (k' + (BitVec.ofInt n (c + k)).toInt) f,
    w.addNode xs c' (k' + (BitVec.ofInt n (c + k)).toInt) f, by simp [absorbK, hf],
    by simp [sel, view, hw], rfl, ?_⟩
  simp [PView.addNode, Indices.integerSum]
  omega

/-- `ptrindex.merge` (SeaMRules.hh:931-943) on unflagged nodes: pairs inner
first, `c` and `K` summed mod `2^n`. -/
def merge {n : Nat} (b : Term n .ptr) (xs ys : Indices n) (c1 k1 c2 k2 : Int) : Term n .ptr :=
  .index b (IndexNormalization.Indices.append xs ys) ((c1 + c2) % 2^n) ((k1 + k2) % 2^n) .plain

/-- `ptrindex.merge` keeps the provenance; it keeps the integer offset iff
the reduced `c` and `K` sum to the unreduced ones. -/
theorem merge_int_iff {n : Nat} (B : Bases) (ρ : Environment n) (b : Term n .ptr)
    (xs ys : Indices n) (c1 k1 c2 k2 : Int) (v : PView n)
    (hv : view B (sel (.index (.index b xs c1 k1 .plain) ys c2 k2 .plain) ρ) = some v) :
    ∃ v', view B (sel (merge b xs ys c1 k1 c2 k2) ρ) = some v' ∧ v'.prov = v.prov ∧
      (v'.int ρ = v.int ρ ↔ (c1 + c2) % 2^n + (k1 + k2) % 2^n = c1 + c2 + k1 + k2) := by
  simp only [sel, view, Option.map_map, Option.map_eq_some_iff] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  refine ⟨w.addNode (IndexNormalization.Indices.append xs ys) ((c1 + c2) % 2^n)
    ((k1 + k2) % 2^n) .plain, by simp [merge, sel, view, hw], rfl, ?_⟩
  simp only [PView.addNode, Function.comp, IndexNormalization.Indices.integerSum_append]
  omega

/-- `ptrindex.pull-ite` / `-index` (SeaMRules.hh:1111-1196): a node over an ite
base pushed into the branches selects the same leaf: provenance and integer
offset kept exactly. -/
theorem pullIte_sel {n : Nat} (ρ : Environment n) (g : Term n .bool) (p q : Term n .ptr)
    (xs : Indices n) (c k : Int) (f : IndexFlag) :
    sel (.index (.ite g p q) xs c k f) ρ = sel (.ite g (.index p xs c k f) (.index q xs c k f)) ρ := by
  cases hg : g.eval ρ <;> simp [sel, hg]

/-- `ptrindex.fold` keeping its flag: the numeral index `v` read with the
flag's reading goes into `c`; the integer offset is kept exactly. -/
theorem fold_int {n : Nat} (B : Bases) (ρ : Environment n) (b : Term n .ptr)
    (x : BitVec n) (s : Int) (xs : Indices n) (c k : Int) (f : IndexFlag) (v : PView n)
    (hv : view B (sel (.index b (.cons (.bv x) s xs) c k f) ρ) = some v) :
    ∃ v', view B (sel (.index b xs (c + indexInteger f x * s) k f) ρ) = some v' ∧
      v'.prov = v.prov ∧ v'.int ρ = v.int ρ := by
  simp only [sel, view, Option.map_eq_some_iff] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  refine ⟨w.addNode xs (c + indexInteger f x * s) k f, by simp [sel, view, hw], rfl, ?_⟩
  simp [PView.addNode, Indices.integerSum, Term.eval]
  omega

end SeaM.Pointer.ViewRewrites
