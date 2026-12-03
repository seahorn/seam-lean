-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Readings
import SeaM.Pointer.MemFill

/-! # The readings of `row.mfill-expand` and `row.mfill-split`

The C++ expansion of a fill (`fillStores`, `include/sea/Expr/MemOps.hh:95-119` at sea-mlir
cfe9cc3) stores byte `i` at `d` for `i = 0` and at `op::ptr::addressPlus(d, i)` otherwise
(`Term.fillAddr`). The store rules then read those stores' accesses and consume premises on
them, so the expansion must keep the fill's reading: each store's write lies within the
fill's write `accessAt d data.length .write`, through the same provenance.

* `Term.mfill_eq_fillAddr`: the expansion at these addresses is the fill
  (`Term.mfill_eq_fillStores` with its address premise discharged by `addressPlus_addr`).
* `mfill_expand_prov`: provenances and cells are kept (`ProvPreserving`) whenever the data
  fits the address space.
* `mfill_expand_reading`: the integer offsets are kept too (`ReadingPreserving`) when
  `2 * data.length ≤ 2 ^ n` (a promised node reads the numeral `i` signed) and, if `d` is an
  unflagged node `b[xs] + c + K`, `0 ≤ c` and `c + data.length ≤ 2 ^ n` (`addressPlus` stores
  `(c + i) mod 2 ^ n`).

Two cases keep only the provenance (`mfill_expand_prov`):
* an unflagged node outside `0 ≤ c`, `c + data.length ≤ 2 ^ n`, as for `wide.expand-write`;
  no integer consumer reads an unflagged node;
* a promised node with `2 * data.length > 2 ^ n`: the op verifier gives only
  `data.length < 2 ^ n`, and `addressPlus` reads `i ≥ 2 ^ (n - 1)` signed, so byte `i` is
  stored at `K + i - 2 ^ n`, outside the fill's span. Under A-INB of the fill's write and the
  `--check-inb` object-size bound (objects below `2 ^ (n - 1)` units, as for
  `ANoWrap_of_AInb_small`), `two_mul_width_le_of_AInb_small` gives the bound back.

The address terms make no access the destination does not make (`accesses_addressPlus`).

A split read of a fill at an ite destination or address (`rowFillLeaves`,
`include/sea/Expr/SeaMRules.hh:6095-6155` at sea-mlir cfe9cc3) keeps the whole reading with no
side condition. Its result is an ite tree over the conditions of `d` and the read address,
with data bytes and the read below at the read address as leaves (`FillLeafTree`). It builds
no address term, so it makes only accesses that the read it replaces makes:

* `mfill_split_reading`: the C++ tree;
* `mfill_split_dst_reading`: the destination split `Term.mfill_split_dst`. The read split
  `Term.mfill_split_read` is `select_ite_reading`.

Each leaf decision reads the fill's write at the leaf destination and the read at the leaf
address. In every environment the tree's value is a leaf decided on the pair that the ite
conditions select (`FillLeafTree.selects`, `FillLeafPair`). The accesses of the read of the
fill at that pair are accesses of the original read (`leafPair_accesses`), so the premises
the leaf rules consume on the pair transfer from the original's accesses. -/
namespace SeaM.Pointer
open SeaM.Premises SeaM.Pointer.View SeaM.Pointer.ViewRewrites

/-- The address C++ `fillStores` builds for byte `i` of a fill at `d`. -/
def Term.fillAddr {n : Nat} (d : Term n .ptr) (i : Nat) : Term n .ptr :=
  if i = 0 then d else addressPlus d (BitVec.ofNat n i)

theorem Term.fillAddr_addr {n : Nat} (d : Term n .ptr) (i : Nat) (ρ : Environment n) :
    ((Term.fillAddr d i).eval ρ).addr = SeaM.offset (d.eval ρ).addr i := by
  unfold Term.fillAddr SeaM.offset
  split
  · subst_vars; simp
  · rw [addressPlus_addr]

/-- **`row.mfill-expand` at the C++ addresses**: a fill is its store chain with byte `i` at
`Term.fillAddr d i`; no premise remains. -/
theorem Term.mfill_eq_fillAddr {n : Nat} {P : Environment n → Prop} (m : Term n .memory)
    (d : Term n .ptr) (data : List Byte) (h : data.length ≤ 2 ^ n) :
    Term.ObsEquiv P (.mfill m d data) (Term.fillStores m (Term.fillAddr d) 0 data) :=
  fun ρ _ => Term.mfill_eq_fillStores m d (Term.fillAddr d) data h ρ
    (fun i _ => Term.fillAddr_addr d i ρ)

/-- The shape of a `row.mfill-split` result for a read at `J` over a fill of `m`
(`rowFillLeaves` and `leafTree`, `include/sea/Expr/SeaMRules.hh:6095-6155` and `:2518-2569` at
sea-mlir cfe9cc3). `FillLeafTree m J d j u` says that `u` is an ite tree for the pair `(d, j)`
of destination and read address. Its conditions are the ite conditions of `d` and `j`: an ite
of both with one condition splits both, otherwise an ite of either splits that one. Its leaves
are data bytes (a hit) or `select(m, J)`, the read below at the whole read address (a skip).
On the path that selects a leaf pair, `J` evaluates to that pair's read address. The
predicate fixes only the shape; the leaf values are the hit and skip rules'. A single leaf
is a tree too, as when `leafTree` returns the one value all leaves share. -/
inductive FillLeafTree {n : Nat} (m : Term n .memory) (J : Term n .ptr) :
    Term n .ptr → Term n .ptr → Term n (.bv 8) → Prop
  | hit {d j : Term n .ptr} (b : Byte) : FillLeafTree m J d j (.bv b)
  | skip {d j : Term n .ptr} : FillLeafTree m J d j (.select m J)
  | both {c : Term n .bool} {d₁ d₂ j₁ j₂ : Term n .ptr} {u₁ u₂ : Term n (.bv 8)} :
      FillLeafTree m J d₁ j₁ u₁ → FillLeafTree m J d₂ j₂ u₂ →
      FillLeafTree m J (.ite c d₁ d₂) (.ite c j₁ j₂) (.ite c u₁ u₂)
  | dst {c : Term n .bool} {d₁ d₂ j : Term n .ptr} {u₁ u₂ : Term n (.bv 8)} :
      FillLeafTree m J d₁ j u₁ → FillLeafTree m J d₂ j u₂ →
      FillLeafTree m J (.ite c d₁ d₂) j (.ite c u₁ u₂)
  | read {c : Term n .bool} {d j₁ j₂ : Term n .ptr} {u₁ u₂ : Term n (.bv 8)} :
      FillLeafTree m J d j₁ u₁ → FillLeafTree m J d j₂ u₂ →
      FillLeafTree m J d (.ite c j₁ j₂) (.ite c u₁ u₂)

/-- `FillLeafPair ρ d j ld lj`: in the environment `ρ`, the ite conditions of the destination
`d` and the read address `j` select the leaf pair `(ld, lj)`. Each step takes the selected
branch of an ite of `d` or of `j`; the walk may stop at any pair. -/
inductive FillLeafPair {n : Nat} (ρ : Environment n) :
    Term n .ptr → Term n .ptr → Term n .ptr → Term n .ptr → Prop
  | refl {d j : Term n .ptr} : FillLeafPair ρ d j d j
  | dst {c : Term n .bool} {d₁ d₂ j ld lj : Term n .ptr} :
      FillLeafPair ρ (if c.eval ρ then d₁ else d₂) j ld lj →
      FillLeafPair ρ (.ite c d₁ d₂) j ld lj
  | read {c : Term n .bool} {d j₁ j₂ ld lj : Term n .ptr} :
      FillLeafPair ρ d (if c.eval ρ then j₁ else j₂) ld lj →
      FillLeafPair ρ d (.ite c j₁ j₂) ld lj

/-- **The leaf a `row.mfill-split` tree takes.** In every environment the tree evaluates to
one of its leaves, a data byte or `select(m, J)`, and that leaf belongs to the leaf pair
`(ld, lj)` that the ite conditions select. -/
theorem FillLeafTree.selects {n : Nat} {m : Term n .memory} {J d j : Term n .ptr}
    {u : Term n (.bv 8)} (h : FillLeafTree m J d j u) (ρ : Environment n) :
    ∃ (ld lj : Term n .ptr) (u' : Term n (.bv 8)), FillLeafPair ρ d j ld lj ∧
      ((∃ b, u' = .bv b) ∨ u' = .select m J) ∧ u.eval ρ = u'.eval ρ := by
  induction h with
  | hit b => exact ⟨_, _, _, .refl, Or.inl ⟨b, rfl⟩, rfl⟩
  | skip => exact ⟨_, _, _, .refl, Or.inr rfl, rfl⟩
  | @both c d₁ d₂ j₁ j₂ u₁ u₂ _ _ ih₁ ih₂ =>
      cases hc : c.eval ρ
      · obtain ⟨ld, lj, u', hp, hu, he⟩ := ih₂
        refine ⟨ld, lj, u', .dst ?_, hu, by simp [Term.eval, hc, he]⟩
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact .read (by simpa only [hc, Bool.false_eq_true, ↓reduceIte] using hp)
      · obtain ⟨ld, lj, u', hp, hu, he⟩ := ih₁
        refine ⟨ld, lj, u', .dst ?_, hu, by simp [Term.eval, hc, he]⟩
        simp only [hc, ↓reduceIte]
        exact .read (by simpa only [hc, ↓reduceIte] using hp)
  | @dst c d₁ d₂ j' u₁ u₂ _ _ ih₁ ih₂ =>
      cases hc : c.eval ρ
      · obtain ⟨ld, lj, u', hp, hu, he⟩ := ih₂
        exact ⟨ld, lj, u', .dst (by simpa only [hc, Bool.false_eq_true, ↓reduceIte] using hp),
          hu, by simp [Term.eval, hc, he]⟩
      · obtain ⟨ld, lj, u', hp, hu, he⟩ := ih₁
        exact ⟨ld, lj, u', .dst (by simpa only [hc, ↓reduceIte] using hp), hu,
          by simp [Term.eval, hc, he]⟩
  | @read c d' j₁ j₂ u₁ u₂ _ _ ih₁ ih₂ =>
      cases hc : c.eval ρ
      · obtain ⟨ld, lj, u', hp, hu, he⟩ := ih₂
        exact ⟨ld, lj, u', .read (by simpa only [hc, Bool.false_eq_true, ↓reduceIte] using hp),
          hu, by simp [Term.eval, hc, he]⟩
      · obtain ⟨ld, lj, u', hp, hu, he⟩ := ih₁
        exact ⟨ld, lj, u', .read (by simpa only [hc, ↓reduceIte] using hp), hu,
          by simp [Term.eval, hc, he]⟩

end SeaM.Pointer

namespace SeaM.Pointer.Readings
open SeaM.Premises SeaM.Pointer.View SeaM.Pointer.ViewRewrites

section MemFill
variable {n : Nat} {B : Bases}

/-- `withByteOffset` changes only numerals: it makes the accesses of its argument. -/
theorem accesses_withByteOffset (k : Int) (ρ : Environment n) :
    ∀ (a r : Term n .ptr), withByteOffset k a = some r →
      ∀ x, accesses B ρ r x → accesses B ρ a x
  | .index b xs c K f, r, h, x, hx => by
      simp only [withByteOffset] at h
      split at h
      · cases h; simpa only [accesses] using hx
      · cases h
  | .ite g t e, r, h, x, hx => by
      have iht := accesses_withByteOffset k ρ t
      have ihe := accesses_withByteOffset k ρ e
      simp only [withByteOffset] at h
      split at h
      · rename_i t' e' ht he
        cases h
        simp only [accesses] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl hx
        · cases hc : g.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          · exact Or.inr (ihe e' he x hx)
          · exact Or.inr (iht t' ht x hx)
      · cases h
  | .var _ _, r, h, _, _ => by simp [withByteOffset] at h
  | .fromInt _, r, h, _, _ => by simp [withByteOffset] at h
  | .fromBits _, r, h, _, _ => by simp [withByteOffset] at h

/-- `addressPlus` makes the accesses of its argument and no other. -/
theorem accesses_addressPlus (a : Term n .ptr) (o : BitVec n) (ρ : Environment n) (x : Access n)
    (hx : accesses B ρ (addressPlus a o) x) : accesses B ρ a x := by
  unfold addressPlus at hx
  split at hx
  · rename_i r hr
    exact accesses_withByteOffset _ ρ a r hr x hx
  · split at hx
    · simpa only [accesses] using hx
    · simp only [accesses, accessesIdx] at hx
      exact hx.elim id False.elim

/-- The view of a `withByteOffset` leaf comes from the view of `a`'s leaf, with `k` added. -/
theorem withByteOffset_view_rev (k : Int) (ρ : Environment n) :
    ∀ (a r : Term n .ptr), withByteOffset k a = some r → ∀ v', view B (sel r ρ) = some v' →
      ∃ v, view B (sel a ρ) = some v ∧ v'.prov = v.prov ∧ v'.int ρ = v.int ρ + k
  | .index b xs c K f, r, h, v', hv' => by
      simp only [withByteOffset] at h
      split at h
      · cases h
        simp only [sel, view, Option.map_eq_some_iff] at hv' ⊢
        obtain ⟨w, hw, rfl⟩ := hv'
        exact ⟨_, ⟨w, hw, rfl⟩, rfl, by simp [PView.addNode]; omega⟩
      · cases h
  | .ite g t e, r, h, v', hv' => by
      have iht := withByteOffset_view_rev k ρ t
      have ihe := withByteOffset_view_rev k ρ e
      simp only [withByteOffset] at h
      split at h
      · rename_i t' e' ht he
        cases h
        cases hc : g.eval ρ
        · simp only [sel, hc, Bool.false_eq_true, ↓reduceIte] at hv' ⊢
          exact ihe e' he v' hv'
        · simp only [sel, hc, ↓reduceIte] at hv' ⊢
          exact iht t' ht v' hv'
      · cases h
  | .var _ _, r, h, _, _ => by simp [withByteOffset] at h
  | .fromInt _, r, h, _, _ => by simp [withByteOffset] at h
  | .fromBits _, r, h, _, _ => by simp [withByteOffset] at h

/-- The view of `addressPlus a o`'s leaf comes from the view of `a`'s leaf, with the same
provenance; its integer offset is `a`'s plus `o` when `o` is below `2 ^ (n - 1)` and, on an
unflagged node `c + K`, `c + o` does not wrap. -/
theorem addressPlus_view_rev (a : Term n .ptr) (o : BitVec n) (ρ : Environment n) (v' : PView n)
    (hv' : view B (sel (addressPlus a o) ρ) = some v') :
    ∃ v, view B (sel a ρ) = some v ∧ v'.prov = v.prov ∧
      (2 * o.toNat < 2 ^ n →
        (∀ b xs c K, a = .index b xs c K .plain → 0 ≤ c ∧ c + o.toNat < 2 ^ n) →
        v'.int ρ = v.int ρ + o.toNat) := by
  unfold addressPlus at hv'
  split at hv'
  · rename_i r hr
    obtain ⟨v, hv, hp, hi⟩ := withByteOffset_view_rev _ ρ a r hr v' hv'
    refine ⟨v, hv, hp, fun ho _ => ?_⟩
    rw [hi, BitVec.toInt_eq_toNat_cond]
    simp [ho]
  · split at hv'
    · rename_i b xs c K _
      simp only [sel, view, Option.map_eq_some_iff] at hv' ⊢
      obtain ⟨w, hw, rfl⟩ := hv'
      refine ⟨_, ⟨w, hw, rfl⟩, rfl, fun _ hpl => ?_⟩
      obtain ⟨hc, hco⟩ := hpl b xs c K rfl
      have : (c + (o.toNat : Int)) % 2 ^ n = c + o.toNat :=
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast hco)
      simp only [PView.addNode, this]
      omega
    · simp only [sel, view, Option.map_eq_some_iff] at hv' ⊢
      obtain ⟨w, hw, rfl⟩ := hv'
      exact ⟨w, hw, rfl, fun _ _ => by simp [PView.addNode, Indices.integerSum]⟩

/-- The accesses of a store chain: those of the memory below, and for each byte `k` its write
at `addr k` and the accesses of `addr k`. -/
theorem accesses_fillStores (ρ : Environment n) (addr : Nat → Term n .ptr) :
    ∀ (m : Term n .memory) (i : Nat) (data : List Byte) (x : Access n),
      accesses B ρ (Term.fillStores m addr i data) x →
      accesses B ρ m x ∨ ∃ k, i ≤ k ∧ k < i + data.length ∧
        (accessAt B (addr k) 1 .write ρ x ∨ accesses B ρ (addr k) x)
  | m, _, [], x, hx => Or.inl hx
  | m, i, b :: bs, x, hx => by
      rcases accesses_fillStores ρ addr _ (i + 1) bs x hx with hx | ⟨k, hk, hk', hx⟩
      · simp only [accesses] at hx
        rcases hx with hx | hx | hx | hx
        · exact Or.inr ⟨i, Nat.le_refl _, by simp, Or.inl hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨i, Nat.le_refl _, by simp, Or.inr hx⟩
        · exact hx.elim
      · exact Or.inr ⟨k, by omega, by simp at hk' ⊢; omega, hx⟩

/-- The write of byte `i` of the expansion lies in the fill's write: same provenance and
kind, its cell inside the fill's range, and (under the conditions of `addressPlus_view_rev`)
its integer offset `i` past the fill's. -/
theorem fillAddr_access_within (d : Term n .ptr) {len i : Nat} (hi : i < len) (hlen : len ≤ 2 ^ n)
    {ρ : Environment n} {x : Access n} (hx : accessAt B (Term.fillAddr d i) 1 .write ρ x) :
    ∃ y, accessAt B d len .write ρ y ∧ Access.CellsIn x y ∧
      (2 * len ≤ 2 ^ n →
        (∀ b xs c K, d = .index b xs c K .plain → 0 ≤ c ∧ c + len ≤ 2 ^ n) →
        Access.Within x y) := by
  obtain ⟨v', hv', rfl⟩ := hx
  have hcells : ∀ z, Span ((Term.fillAddr d i).eval ρ).addr 1 z → Span (d.eval ρ).addr len z := by
    rintro z ⟨j, hj, rfl⟩
    have : j = 0 := by omega
    subst this
    exact ⟨i, hi, by rw [Term.fillAddr_addr]; simp [SeaM.offset]⟩
  by_cases h0 : i = 0
  · subst h0
    have hd : Term.fillAddr d 0 = d := by simp [Term.fillAddr]
    rw [hd] at hv' hcells ⊢
    refine ⟨⟨v'.prov, (d.eval ρ).addr, len, .write, v'.int ρ⟩, ⟨v', hv', rfl⟩,
      ⟨rfl, rfl, hcells⟩, fun _ _ => ⟨⟨rfl, rfl, hcells⟩, ?_, ?_⟩⟩ <;> simp <;> omega
  · have hfa : Term.fillAddr d i = addressPlus d (BitVec.ofNat n i) := by simp [Term.fillAddr, h0]
    rw [hfa] at hv'
    have hon : (BitVec.ofNat n i).toNat = i := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨v, hv, hp, hint⟩ := addressPlus_view_rev d _ ρ v' hv'
    refine ⟨⟨v.prov, (d.eval ρ).addr, len, .write, v.int ρ⟩, ⟨v, hv, rfl⟩,
      ⟨hp, rfl, hcells⟩, fun h2 hpl => ⟨⟨hp, rfl, hcells⟩, ?_, ?_⟩⟩
    all_goals
      have := hint (by rw [hon]; omega) (fun b xs c K he => by
        obtain ⟨h1, h2⟩ := hpl b xs c K he; rw [hon]; exact ⟨h1, by omega⟩)
      rw [hon] at this
      simp only [this]
      omega

/-- **`row.mfill-expand` keeps provenances and cells**: every access of the expansion at the
C++ addresses lies in an access of the fill through the same provenance. -/
theorem mfill_expand_prov {P : Environment n → Prop} (m : Term n .memory) (d : Term n .ptr)
    (data : List Byte) (h : data.length ≤ 2 ^ n) :
    ProvPreserving B P (.mfill m d data) (Term.fillStores m (Term.fillAddr d) 0 data) := by
  intro ρ _ x hx
  rcases accesses_fillStores ρ _ m 0 data x hx with hx | ⟨k, -, hk, hx | hx⟩
  · exact ⟨x, Or.inr (Or.inl hx), Access.CellsIn.refl x⟩
  · obtain ⟨y, hy, hc, -⟩ := fillAddr_access_within d (len := data.length) (by omega) h hx
    exact ⟨y, Or.inl hy, hc⟩
  · refine ⟨x, Or.inr (Or.inr ?_), Access.CellsIn.refl x⟩
    unfold Term.fillAddr at hx
    split at hx
    · exact hx
    · exact accesses_addressPlus d _ ρ x hx

/-- **`row.mfill-expand` keeps the reading**: every access of the expansion at the C++
addresses lies within an access of the fill (provenance, cells and integer span), when
`2 * data.length ≤ 2 ^ n` and an unflagged destination node `b[xs] + c + K` has
`0 ≤ c` and `c + data.length ≤ 2 ^ n`. -/
theorem mfill_expand_reading {P : Environment n → Prop} (m : Term n .memory) (d : Term n .ptr)
    (data : List Byte) (h : 2 * data.length ≤ 2 ^ n)
    (hd : ∀ b xs c K, d = .index b xs c K .plain → 0 ≤ c ∧ c + data.length ≤ 2 ^ n) :
    ReadingPreserving B P (.mfill m d data) (Term.fillStores m (Term.fillAddr d) 0 data) := by
  intro ρ _ x hx
  rcases accesses_fillStores ρ _ m 0 data x hx with hx | ⟨k, -, hk, hx | hx⟩
  · exact ⟨x, Or.inr (Or.inl hx), Access.Within.refl x⟩
  · obtain ⟨y, hy, -, hw⟩ := fillAddr_access_within d (len := data.length) (by omega) (by omega) hx
    exact ⟨y, Or.inl hy, hw h hd⟩
  · refine ⟨x, Or.inr (Or.inr ?_), Access.Within.refl x⟩
    unfold Term.fillAddr at hx
    split at hx
    · exact hx
    · exact accesses_addressPlus d _ ρ x hx

/-! ## `row.mfill-split` -/

/-- On the path where `c` holds, an access at `ite c a b` is the access at `a`. -/
theorem accessAt_ite_true {c : Term n .bool} {ρ : Environment n} (hc : c.eval ρ = true)
    (a b : Term n .ptr) (w : Nat) (k : AccessKind) :
    accessAt B (.ite c a b) w k ρ = accessAt B a w k ρ := by
  funext x
  simp only [accessAt, sel, Term.eval, hc, ↓reduceIte]

/-- On the path where `c` fails, an access at `ite c a b` is the access at `b`. -/
theorem accessAt_ite_false {c : Term n .bool} {ρ : Environment n} (hc : c.eval ρ = false)
    (a b : Term n .ptr) (w : Nat) (k : AccessKind) :
    accessAt B (.ite c a b) w k ρ = accessAt B b w k ρ := by
  funext x
  simp only [accessAt, sel, Term.eval, hc, Bool.false_eq_true, ↓reduceIte]

/-- On the path where `c` selects `d₁`, the read of a fill at `d₁` makes accesses of the read
of the fill at `ite c d₁ d₂`; likewise for `d₂`. -/
theorem accesses_select_mfill_dst (m : Term n .memory) (c : Term n .bool) (d₁ d₂ j : Term n .ptr)
    (data : List Byte) (ρ : Environment n) (x : Access n)
    (hx : accesses B ρ (.select (.mfill m (if c.eval ρ then d₁ else d₂) data) j) x) :
    accesses B ρ (.select (.mfill m (.ite c d₁ d₂) data) j) x := by
  simp only [accesses] at hx ⊢
  cases hc : c.eval ρ <;>
    simp only [hc, accessAt_ite_true, accessAt_ite_false, Bool.false_eq_true, ↓reduceIte]
      at hx ⊢ <;>
    rcases hx with hx | (hx | hx | hx) | hx
  all_goals first
    | exact Or.inl hx
    | exact Or.inr (Or.inl (Or.inl hx))
    | exact Or.inr (Or.inl (Or.inr (Or.inl hx)))
    | exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr hx))))
    | exact Or.inr (Or.inr hx)

/-- On the path where `c` selects `j₁`, the read of a fill at `j₁` makes accesses of the read
at `ite c j₁ j₂`; likewise for `j₂`. -/
theorem accesses_select_mfill_read (m : Term n .memory) (c : Term n .bool) (d j₁ j₂ : Term n .ptr)
    (data : List Byte) (ρ : Environment n) (x : Access n)
    (hx : accesses B ρ (.select (.mfill m d data) (if c.eval ρ then j₁ else j₂)) x) :
    accesses B ρ (.select (.mfill m d data) (.ite c j₁ j₂)) x := by
  simp only [accesses] at hx ⊢
  cases hc : c.eval ρ <;>
    simp only [hc, accessAt_ite_true, accessAt_ite_false, Bool.false_eq_true, ↓reduceIte]
      at hx ⊢ <;>
    rcases hx with hx | hx | hx
  all_goals first
    | exact Or.inl hx
    | exact Or.inr (Or.inl hx)
    | exact Or.inr (Or.inr (Or.inr hx))

/-- **`row.mfill-split`, destination side, keeps the reading**: the read of a fill at
`ite c d₁ d₂` split into the reads of the fills at `d₁` and `d₂` (`Term.mfill_split_dst`)
makes only accesses of the original. On the path `c`, the fill's write at `d₁` is its write at
`ite c d₁ d₂`: same selected leaf, same address. The read side is `select_ite_reading`. -/
theorem mfill_split_dst_reading {P : Environment n → Prop} (m : Term n .memory)
    (c : Term n .bool) (d₁ d₂ j : Term n .ptr) (data : List Byte) :
    ReadingPreserving B P (.select (.mfill m (.ite c d₁ d₂) data) j)
      (.ite c (.select (.mfill m d₁ data) j) (.select (.mfill m d₂ data) j)) :=
  ReadingPreserving.of_subset fun ρ _ x hx => by
    simp only [accesses] at hx
    rcases hx with hx | hx
    · simp only [accesses]
      exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hx))))
    · apply accesses_select_mfill_dst m c d₁ d₂ j data ρ x
      cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;>
        exact hx

/-- **The leaf decisions read the original's accesses.** On the path that selects the leaf
pair `(ld, lj)`, the read of the fill at the pair, with the fill's write at `ld` and the read
at `lj` that a leaf rule's decision reads, makes only accesses of the read of the fill at
`(d, j)`. A premise of the program's accesses (A-SEP, A-NULL, `Covered`) that holds for the
original read thus holds for the leaf decision. -/
theorem leafPair_accesses (m : Term n .memory) (data : List Byte) {ρ : Environment n}
    {d j ld lj : Term n .ptr} (hp : FillLeafPair ρ d j ld lj) (x : Access n)
    (hx : accesses B ρ (.select (.mfill m ld data) lj) x) :
    accesses B ρ (.select (.mfill m d data) j) x := by
  induction hp with
  | refl => exact hx
  | dst _ ih => exact accesses_select_mfill_dst m _ _ _ _ data ρ x (ih hx)
  | read _ ih => exact accesses_select_mfill_read m _ _ _ _ data ρ x (ih hx)

/-- A `row.mfill-split` tree makes only accesses of the read of the fill at its pair `(d, j)`
and of the read below at the whole read address `J`. -/
theorem _root_.SeaM.Pointer.FillLeafTree.accesses_sub {m : Term n .memory} {J d j : Term n .ptr}
    {u : Term n (.bv 8)} (h : FillLeafTree m J d j u) (data : List Byte) (ρ : Environment n)
    (x : Access n) (hx : accesses B ρ u x) :
    accesses B ρ (.select (.mfill m d data) j) x ∨ accesses B ρ (.select m J) x := by
  induction h with
  | hit => exact hx.elim
  | skip => exact Or.inr hx
  | both h₁ h₂ ih₁ ih₂ =>
      rename_i c d₁ d₂ j₁ j₂ u₁ u₂
      simp only [accesses] at hx
      rcases hx with hx | hx
      · exact Or.inl (by simp only [accesses]; exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hx)))))
      · refine (show accesses B ρ (.select (.mfill m (if c.eval ρ then d₁ else d₂) data)
            (if c.eval ρ then j₁ else j₂)) x ∨ accesses B ρ (.select m J) x by
          cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          · exact ih₂ hx
          · exact ih₁ hx).imp_left fun hx => ?_
        apply accesses_select_mfill_dst m c d₁ d₂ _ data ρ x
        cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx ⊢ <;>
          apply accesses_select_mfill_read m c _ j₁ j₂ data ρ x <;>
          simpa only [hc, Bool.false_eq_true, ↓reduceIte] using hx
  | dst h₁ h₂ ih₁ ih₂ =>
      rename_i c d₁ d₂ j' u₁ u₂
      simp only [accesses] at hx
      rcases hx with hx | hx
      · exact Or.inl (by simp only [accesses]; exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hx)))))
      · refine (show accesses B ρ (.select (.mfill m (if c.eval ρ then d₁ else d₂) data) j') x ∨
            accesses B ρ (.select m J) x by
          cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          · exact ih₂ hx
          · exact ih₁ hx).imp_left (accesses_select_mfill_dst m c d₁ d₂ j' data ρ x)
  | read h₁ h₂ ih₁ ih₂ =>
      rename_i c d' j₁ j₂ u₁ u₂
      simp only [accesses] at hx
      rcases hx with hx | hx
      · exact Or.inl (by simp only [accesses]; exact Or.inr (Or.inr (Or.inl hx)))
      · refine (show accesses B ρ (.select (.mfill m d' data) (if c.eval ρ then j₁ else j₂)) x ∨
            accesses B ρ (.select m J) x by
          cases hc : c.eval ρ <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at hx ⊢
          · exact ih₂ hx
          · exact ih₁ hx).imp_left (accesses_select_mfill_read m c d' j₁ j₂ data ρ x)

/-- **`row.mfill-split` keeps the reading**: the C++ result of a split read of a fill, the ite
tree of data bytes and of the read below at the read address (`FillLeafTree`), makes only
accesses of the read it replaces. No side condition: the tree builds no address term, so every
access it makes is one of the original's, with its provenance, cells and integer offset. -/
theorem mfill_split_reading {P : Environment n → Prop} {m : Term n .memory}
    {d j : Term n .ptr} {u : Term n (.bv 8)} (data : List Byte) (h : FillLeafTree m j d j u) :
    ReadingPreserving B P (.select (.mfill m d data) j) u :=
  ReadingPreserving.of_subset fun ρ _ x hx =>
    (h.accesses_sub data ρ x hx).elim id fun hx => by
      simp only [accesses] at hx ⊢
      rcases hx with hx | hx | hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl (Or.inr (Or.inl hx)))
      · exact Or.inr (Or.inr hx)

/-- **The fill-length bound from A-INB.** An access of an A-INB access set through an object
of fewer than `2 ^ (n - 1)` units (the `--check-inb` size test, `ANoWrap_of_AInb_small`) has
`2 * width ≤ 2 ^ n`: applied to the fill's write, the length condition of
`mfill_expand_reading`. -/
theorem two_mul_width_le_of_AInb_small {R : Registry n} {S : AccessSet n} (hinb : AInb R S)
    {a : Access n} (ha : S a) (hsmall : (R a.prov).size < 2 ^ (n - 1)) : 2 * a.width ≤ 2 ^ n := by
  have hw := (hinb a ha).1
  cases n with
  | zero => simp at hsmall; omega
  | succ k => simp only [Nat.add_sub_cancel, Nat.pow_succ] at hsmall ⊢; omega

end MemFill
end SeaM.Pointer.Readings
