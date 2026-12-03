-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Object.Eval

/-! # The bridge between the object and the flat semantics

* `provO_registered`: a provenance is a registered index;
  `provAt_of_provO`: a pointer term with a provenance has it in every flat
  execution.
* `bridge`: in a flat execution `ρ` where `t` agrees (`Agree`, every reached
  access footprint, byte, wide, range or store-map, and every reached cell
  compare operand lies in the object of its provenance), on a layout whose owner
  map owns the registered objects (`OwnsViews`, e.g. the canonical owner of a
  disjoint layout), the object semantics of `t` in any O model whose
  memories agree with `ρ` on the diagonal equals `t.eval ρ` (a memory
  through its diagonal, a pointer through its flat value).
* `row_skip_O`: a store and a read whose addresses have provenances on two
  different objects commute in the object semantics, with no hypothesis.
* `row_O`: the ROW expansion `Term.row`, with `unitOverlap` the cell compare,
  is an equality of the object semantics, with no hypothesis.
* `keyO_loadResolve`, `select_loadResolve_O`, `store_loadResolve_O`,
  `unitOverlap_loadResolve_O`: `ptr.load-resolve` (`from_bits(to_bits(p))`
  for `p`) in the object semantics, under the side condition that `own`
  maps `p`'s address to `p`'s provenance; `loadResolve_cell_of_inObject`
  derives it from `Agree`, `InObject` and `OwnsViews`.
* `Term.row_skip_objects_via_O`: the A-INB theorem `Term.row_skip_objects`
  recovered from `row_skip_O` and `bridge`.

`bridge` is a statement about one term. Using object-semantics steps on a
rewrite trail needs `Agree` at every term of the trail; that invariant (a
rewrite trail keeps `Agree` and the observed value) is `trail_sound` in
`SeaM.Object.Trail`. -/
namespace SeaM.Pointer.Object
open SeaM.Pointer.View SeaM.Premises

/-! ## Provenances name registered bases -/

theorem provO_registered {n : Nat} (B : Bases) :
    ∀ (t : Term n .ptr) (k : Nat), provO B t = some k → Registered B k
  | .var _ name, k, h => ⟨name, by simpa [provO] using h⟩
  | .ite c t e, k, h => by
      have iht := provO_registered B t k
      simp only [provO] at h
      split at h
      · exact iht h
      · cases h
  | .index b _ _ _ _, k, h => provO_registered B b k (by simpa [provO] using h)
  | .fromInt _, k, h => by simp [provO] at h
  | .fromBits _, k, h => by simp [provO] at h

/-- A pointer term with a provenance (`provO`) has it in every flat
execution: the selected leaf carries it (the provenance does not depend on
which leaf is selected). -/
theorem provAt_of_provO {n : Nat} (B : Bases) (ρ : Environment n) :
    ∀ (p : Term n .ptr) (k : Nat), provO B p = some k → provAt B ρ p = some k
  | .ite c t e, k, h => by
      have iht := provAt_of_provO B ρ t k
      have ihe := provAt_of_provO B ρ e k
      simp only [provO] at h
      split at h
      · rename_i hte
        simp only [provAt, sel] at iht ihe ⊢
        cases c.eval ρ
        · simpa using ihe (hte ▸ h)
        · simpa using iht h
      · cases h
  | .index b _ _ _ _, k, h => by
      have ihb := provAt_of_provO B ρ b k (by simpa [provO] using h)
      simpa [provAt, sel, provO] using ihb
  | .var _ _, _, h => by simpa [provAt, sel] using h
  | .fromInt _, _, h => by simp [provO] at h
  | .fromBits _, _, h => by simp [provO] at h

/-! ## The bridge -/

/-- The flat value an object value stands for: a memory through its
diagonal, a pointer through its flat value. -/
def projO {n : Nat} (own : Address n → Key) : (s : PTy) → s.ValueO n → s.Value n
  | .bool, v => v
  | .bv _, v => v
  | .ptr, p => p.1
  | .memory, M => diag own M

/-- At pointer sort, the provenance the object semantics computes is the
`provO` of the leaf the flat execution selects. -/
def PtrProv {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n) {s : PTy}
    (t : Term n s) : Prop :=
  match s, t with
  | .ptr, t => (evalO B own ρ t).2 = provAt B ρ.env t
  | _, _ => True

/-- `keyO` is `keyAt` at the pointer's own address. -/
theorem keyO_eq_keyAt {n : Nat} (own : Address n → Key) (p : Pointer.Value n × Prov) :
    keyO own p = keyAt own p p.1.addr := by
  unfold keyO keyAt
  cases p.2 <;> rfl

/-- `InObject` is `InObjectOn` for the one byte at the pointer's address. -/
theorem inObject_iff_on {n : Nat} (B : Bases) (R : Registry n) (ρ : Environment n)
    (a : Term n .ptr) : InObject B R ρ a ↔ InObjectOn B R ρ a (· = (a.eval ρ).addr) := by
  constructor
  · intro h k hk X hX
    subst hX
    exact h k hk
  · intro h k hk
    exact h k hk _ rfl

/-- A cell of a store-map write has the offset of an entry. -/
theorem lookupO_entHit {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (k : Address n) : ∀ (es : Entries n) (b : Byte), lookupO B own ρ k es = some b → EntHit es k
  | .nil, _, h => by simp [lookupO] at h
  | .cons off v es, b, h => by
      simp only [lookupO] at h
      split at h
      · exact Or.inl ‹_›
      · exact Or.inr (lookupO_entHit B own ρ k es b h)

/-- The diagonal of a patched memory, when every written cell is an owner
cell. -/
theorem diag_patchO {n : Nat} (own : Address n → Key) (M : MemoryO n) (key : Address n → Key)
    (f : Address n → Option Byte) (hk : ∀ X b, f X = some b → key X = own X) :
    diag own (patchO M key f) = fun X => (f X).getD (diag own M X) := by
  funext X
  simp only [diag, patchO]
  cases h : f X with
  | none => rfl
  | some b => simp [hk X b h]

theorem packLE_congr (b b' : Nat → Byte) :
    ∀ (w : Nat), (∀ k, k < w → b k = b' k) → packLE b w = packLE b' w
  | 0, _ => rfl
  | w + 1, h => by
      simp only [packLE]
      rw [h w (by omega), packLE_congr b b' w (fun k hk => h k (by omega))]

/-- In the copy of `[d, d + len)` from `src`, the source byte of a destination
byte in range is in `[src, src + len)`. -/
theorem inRange_copySource {n : Nat} (d src len X : Address n) (h : inRange d len X) :
    inRange src len (src + (X - d)) := by
  unfold inRange distance at *
  rwa [BitVec.add_comm src, BitVec.add_sub_cancel]

/-- Under `InObject` and `OwnsViews`, a byte access uses the owner cell. -/
theorem keyO_eq {n : Nat} {B : Bases} {R : Registry n} {own : Address n → Key}
    (hown : OwnsViews B R own) (ρ : Environment n) (a : Term n .ptr)
    (po : Pointer.Value n × Prov) (h1 : po.1 = a.eval ρ)
    (h2 : po.2 = provAt B ρ a) (hin : InObject B R ρ a) :
    keyO own po = own (a.eval ρ).addr := by
  cases hv : provAt B ρ a with
  | none =>
      rw [hv] at h2
      simp [keyO, h2, h1]
  | some k =>
      rw [hv] at h2
      have hreg := provO_registered B (sel a ρ) k hv
      have hc := hin k hv
      simp [keyO, h2, hown k _ hreg hc]

/-- Under `InObjectOn` and `OwnsViews`, a byte in the footprint of an access
uses the owner cell. -/
theorem keyAt_eq {n : Nat} {B : Bases} {R : Registry n} {own : Address n → Key}
    (hown : OwnsViews B R own) (ρ : Environment n) (a : Term n .ptr)
    (po : Pointer.Value n × Prov) (h2 : po.2 = provAt B ρ a) {P : Address n → Prop}
    (hin : InObjectOn B R ρ a P) (X : Address n) (hX : P X) : keyAt own po X = own X := by
  cases hv : provAt B ρ a with
  | none =>
      rw [hv] at h2
      simp [keyAt, h2]
  | some k =>
      rw [hv] at h2
      have hreg := provO_registered B (sel a ρ) k hv
      simp [keyAt, h2, hown k _ hreg (hin k hv X hX)]

mutual
theorem bridge_aux {n : Nat} {B : Bases} {R : Registry n} {own : Address n → Key}
    (hown : OwnsViews B R own) (ρ : EnvO n)
    (hmem : ∀ name, diag own (ρ.mem name) = ρ.env .memory name) {s : PTy} (t : Term n s) :
    Agree B R ρ.env t →
      projO own s (evalO B own ρ t) = t.eval ρ.env ∧ PtrProv B own ρ t :=
  match t with
  | .var s name => fun _ => by
      cases s <;> simp [evalO, Term.eval, projO, PtrProv, provAt, sel, provO, hmem]
  | .bool b => fun _ => ⟨by simp only [evalO, Term.eval, projO], trivial⟩
  | .bv v => fun _ => ⟨by simp only [evalO, Term.eval, projO], trivial⟩
  | .ite c t e => fun h => by
      simp only [Agree] at h
      obtain ⟨hc, hb⟩ := h
      have ihc := (bridge_aux hown ρ hmem c hc).1
      simp only [projO] at ihc
      cases hce : c.eval ρ.env
      · simp only [hce, Bool.false_eq_true, ↓reduceIte] at hb
        obtain ⟨ih1, ih2⟩ := bridge_aux hown ρ hmem e hb
        refine ⟨?_, ?_⟩
        · simp only [evalO, Term.eval, ihc, hce, Bool.false_eq_true, ↓reduceIte]
          exact ih1
        · cases s
          case ptr =>
            simp only [PtrProv, provAt] at ih2 ⊢
            simp only [evalO, ihc, hce, sel, Bool.false_eq_true, ↓reduceIte]
            exact ih2
          all_goals trivial
      · simp only [hce, ↓reduceIte] at hb
        obtain ⟨ih1, ih2⟩ := bridge_aux hown ρ hmem t hb
        refine ⟨?_, ?_⟩
        · simp only [evalO, Term.eval, ihc, hce, ↓reduceIte]
          exact ih1
        · cases s
          case ptr =>
            simp only [PtrProv, provAt] at ih2 ⊢
            simp only [evalO, ihc, hce, sel, ↓reduceIte]
            exact ih2
          all_goals trivial
  | .eq a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .ult a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .add a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .sub a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .mul a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .udiv a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .sdiv a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .urem a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .srem a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .bvAnd a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .bvOr a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .bvXor a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .shl a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .lshr a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .ashr a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .sext _ v => fun h => by
      simp only [Agree] at h
      have ih := (bridge_aux hown ρ hmem v h).1
      simp only [projO] at ih
      exact ⟨by simp only [evalO, Term.eval, projO, ih], trivial⟩
  | .zext _ v => fun h => by
      simp only [Agree] at h
      have ih := (bridge_aux hown ρ hmem v h).1
      simp only [projO] at ih
      exact ⟨by simp only [evalO, Term.eval, projO, ih], trivial⟩
  | .ne a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .ule a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .ugt a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .uge a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .slt a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .sle a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .sgt a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .sge a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .umulNoOverflow a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .smulNoOverflow a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .smulNoUnderflow a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .boolNot a => fun h => by
      simp only [Agree] at h
      have ih := (bridge_aux hown ρ hmem a h).1
      simp only [projO] at ih
      exact ⟨by simp only [evalO, Term.eval, projO, ih], trivial⟩
  | .boolEq a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .boolNe a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .extract _ _ v => fun h => by
      simp only [Agree] at h
      have ih := (bridge_aux hown ρ hmem v h).1
      simp only [projO] at ih
      exact ⟨by simp only [evalO, Term.eval, projO, ih], trivial⟩
  | .concat a b => fun h => by
      simp only [Agree] at h
      have iha := (bridge_aux hown ρ hmem a h.1).1
      have ihb := (bridge_aux hown ρ hmem b h.2).1
      simp only [projO] at iha ihb
      exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
  | .cast _ v => fun h => by
      simp only [Agree] at h
      have ih := (bridge_aux hown ρ hmem v h).1
      simp only [projO] at ih
      exact ⟨by simp only [evalO, Term.eval, projO, ih], trivial⟩
  | .boolAnd a b => fun h => by
      simp only [Agree] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hf⟩ | ⟨hb, hf⟩
      · have iha := (bridge_aux hown ρ hmem a ha).1
        have ihb := (bridge_aux hown ρ hmem b hb).1
        simp only [projO] at iha ihb
        exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
      · have iha := (bridge_aux hown ρ hmem a ha).1
        simp only [projO] at iha
        exact ⟨by simp [evalO, Term.eval, projO, iha, hf], trivial⟩
      · have ihb := (bridge_aux hown ρ hmem b hb).1
        simp only [projO] at ihb
        exact ⟨by simp [evalO, Term.eval, projO, ihb, hf], trivial⟩
  | .boolOr a b => fun h => by
      simp only [Agree] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hf⟩ | ⟨hb, hf⟩
      · have iha := (bridge_aux hown ρ hmem a ha).1
        have ihb := (bridge_aux hown ρ hmem b hb).1
        simp only [projO] at iha ihb
        exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
      · have iha := (bridge_aux hown ρ hmem a ha).1
        simp only [projO] at iha
        exact ⟨by simp [evalO, Term.eval, projO, iha, hf], trivial⟩
      · have ihb := (bridge_aux hown ρ hmem b hb).1
        simp only [projO] at ihb
        exact ⟨by simp [evalO, Term.eval, projO, ihb, hf], trivial⟩
  | .boolImpl a b => fun h => by
      simp only [Agree] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, hf⟩ | ⟨hb, hf⟩
      · have iha := (bridge_aux hown ρ hmem a ha).1
        have ihb := (bridge_aux hown ρ hmem b hb).1
        simp only [projO] at iha ihb
        exact ⟨by simp only [evalO, Term.eval, projO, iha, ihb], trivial⟩
      · have iha := (bridge_aux hown ρ hmem a ha).1
        simp only [projO] at iha
        exact ⟨by simp [evalO, Term.eval, projO, iha, hf], trivial⟩
      · have ihb := (bridge_aux hown ρ hmem b hb).1
        simp only [projO] at ihb
        exact ⟨by simp [evalO, Term.eval, projO, ihb, hf], trivial⟩
  | .addr p => fun h => by
      simp only [Agree] at h
      have ih := (bridge_aux hown ρ hmem p h).1
      simp only [projO] at ih
      exact ⟨by simp only [evalO, Term.eval, projO, ih], trivial⟩
  | .toInt p => fun h => by
      simp only [Agree] at h
      have ih := (bridge_aux hown ρ hmem p h).1
      simp only [projO] at ih
      exact ⟨by simp only [evalO, Term.eval, projO, ih], trivial⟩
  | .toBits p => fun h => by
      simp only [Agree] at h
      have ih := (bridge_aux hown ρ hmem p h).1
      simp only [projO] at ih
      exact ⟨by simp only [evalO, Term.eval, projO, ih], trivial⟩
  | .fromInt v => fun h => by
      simp only [Agree] at h
      have ih := (bridge_aux hown ρ hmem v h).1
      simp only [projO] at ih
      exact ⟨by simp only [evalO, Term.eval, projO, ih], by simp [PtrProv, provAt, evalO, sel, provO]⟩
  | .fromBits v => fun h => by
      simp only [Agree] at h
      have ih := (bridge_aux hown ρ hmem v h).1
      simp only [projO] at ih
      exact ⟨by simp only [evalO, Term.eval, projO, ih], by simp [PtrProv, provAt, evalO, sel, provO]⟩
  | .ptrEq p q => fun h => by
      simp only [Agree] at h
      have ihp := (bridge_aux hown ρ hmem p h.1).1
      have ihq := (bridge_aux hown ρ hmem q h.2).1
      simp only [projO] at ihp ihq
      exact ⟨by simp only [evalO, Term.eval, projO, ihp, ihq], trivial⟩
  | .unitOverlap p q => fun h => by
      simp only [Agree] at h
      obtain ⟨hp, hq, hinp, hinq⟩ := h
      obtain ⟨ihp1, ihp2⟩ := bridge_aux hown ρ hmem p hp
      obtain ⟨ihq1, ihq2⟩ := bridge_aux hown ρ hmem q hq
      simp only [projO, PtrProv] at ihp1 ihp2 ihq1 ihq2
      have kp := keyO_eq hown ρ.env p _ ihp1 ihp2 hinp
      have kq := keyO_eq hown ρ.env q _ ihq1 ihq2 hinq
      refine ⟨?_, trivial⟩
      simp only [evalO, Term.eval, projO, kp, kq, ihp1, ihq1, Pointer.ptrEq]
      by_cases hpq : (p.eval ρ.env).addr = (q.eval ρ.env).addr
      · simp [hpq]
      · simp [hpq]
  | .diff p q => fun h => by
      simp only [Agree] at h
      have ihp := (bridge_aux hown ρ hmem p h.1).1
      have ihq := (bridge_aux hown ρ hmem q h.2).1
      simp only [projO] at ihp ihq
      exact ⟨by simp only [evalO, Term.eval, projO, ihp, ihq], trivial⟩
  | .index b xs c k f => fun h => by
      simp only [Agree] at h
      obtain ⟨ihb1, ihb2⟩ := bridge_aux hown ρ hmem b h.1
      have ihx := bridge_idx hown ρ hmem xs h.2
      simp only [projO, PtrProv] at ihb1 ihb2
      refine ⟨by simp only [evalO, Term.eval, projO, ihb1, ihx], ?_⟩
      simp only [PtrProv, provAt, evalO, sel, provO] at ihb2 ⊢
      exact ihb2
  | .offset xs c k => fun h => by
      simp only [Agree] at h
      have ihx := bridge_idx hown ρ hmem xs h
      exact ⟨by simp only [evalO, Term.eval, projO, ihx], trivial⟩
  | .constMem v => fun h => by
      simp only [Agree] at h
      have ih := (bridge_aux hown ρ hmem v h).1
      simp only [projO] at ih
      exact ⟨by funext A; simp only [evalO, Term.eval, projO, diag, ih], trivial⟩
  | .select m a => fun h => by
      simp only [Agree] at h
      obtain ⟨hm, ha, hin⟩ := h
      have ihm := (bridge_aux hown ρ hmem m hm).1
      obtain ⟨iha1, iha2⟩ := bridge_aux hown ρ hmem a ha
      simp only [projO, PtrProv] at ihm iha1 iha2
      have hk := keyO_eq hown ρ.env a _ iha1 iha2 hin
      refine ⟨?_, trivial⟩
      simp only [evalO, Term.eval, projO, hk, iha1]
      exact congrFun ihm _
  | .store m a v => fun h => by
      simp only [Agree] at h
      obtain ⟨hm, ha, hv, hin⟩ := h
      have ihm := (bridge_aux hown ρ hmem m hm).1
      obtain ⟨iha1, iha2⟩ := bridge_aux hown ρ hmem a ha
      have ihv := (bridge_aux hown ρ hmem v hv).1
      simp only [projO, PtrProv] at ihm iha1 iha2 ihv
      have hk := keyO_eq hown ρ.env a _ iha1 iha2 hin
      refine ⟨?_, trivial⟩
      simp only [evalO, Term.eval, projO, hk, iha1, ihv]
      funext X
      by_cases hX : X = (a.eval ρ.env).addr
      · subst hX
        simp [diag, storeO, storeByte]
      · have := congrFun ihm X
        simp only [diag] at this
        simp only [diag, storeO]
        split <;> simp [storeByte, hX, this]
  | .mset m d l v => fun h => by
      simp only [Agree] at h
      obtain ⟨hm, hd, hl, hv, hin⟩ := h
      have ihm := (bridge_aux hown ρ hmem m hm).1
      obtain ⟨ihd1, ihd2⟩ := bridge_aux hown ρ hmem d hd
      have ihl := (bridge_aux hown ρ hmem l hl).1
      have ihv := (bridge_aux hown ρ hmem v hv).1
      simp only [projO, PtrProv] at ihm ihd1 ihd2 ihl ihv
      refine ⟨?_, trivial⟩
      simp only [evalO, Term.eval, projO, ihd1, ihl, ihv]
      rw [diag_patchO]
      · funext X
        simp only [rangeSet, ihm]
        split <;> rfl
      · intro X b hX
        split at hX
        · exact keyAt_eq hown ρ.env d _ ihd2 hin X ‹_›
        · cases hX
  | .mcopy md ms d src l => fun h => by
      simp only [Agree] at h
      obtain ⟨hmd, hms, hd, hs, hl, hind, hins⟩ := h
      have ihmd := (bridge_aux hown ρ hmem md hmd).1
      have ihms := (bridge_aux hown ρ hmem ms hms).1
      obtain ⟨ihd1, ihd2⟩ := bridge_aux hown ρ hmem d hd
      obtain ⟨ihs1, ihs2⟩ := bridge_aux hown ρ hmem src hs
      have ihl := (bridge_aux hown ρ hmem l hl).1
      simp only [projO, PtrProv] at ihmd ihms ihd1 ihd2 ihs1 ihs2 ihl
      refine ⟨?_, trivial⟩
      simp only [evalO, Term.eval, projO, ihd1, ihs1, ihl]
      rw [diag_patchO]
      · funext X
        simp only [rangeCopy, ← ihmd, ← ihms]
        split
        · rename_i hX
          rw [keyAt_eq hown ρ.env src _ ihs2 hins _ (inRange_copySource _ _ _ _ hX)]
          rfl
        · rfl
      · intro X b hX
        split at hX
        · exact keyAt_eq hown ρ.env d _ ihd2 hind X ‹_›
        · cases hX
  | .mhavoc m hv d l => fun h => by
      simp only [Agree] at h
      obtain ⟨hm, hh, hd, hl, hin⟩ := h
      have ihm := (bridge_aux hown ρ hmem m hm).1
      have ihh := (bridge_aux hown ρ hmem hv hh).1
      obtain ⟨ihd1, ihd2⟩ := bridge_aux hown ρ hmem d hd
      have ihl := (bridge_aux hown ρ hmem l hl).1
      simp only [projO, PtrProv] at ihm ihh ihd1 ihd2 ihl
      refine ⟨?_, trivial⟩
      simp only [evalO, Term.eval, projO, ihd1, ihl]
      rw [diag_patchO]
      · funext X
        simp only [rangeHavoc, ← ihm, ← ihh]
        split
        · rename_i hX
          rw [keyAt_eq hown ρ.env d _ ihd2 hin X hX]
          rfl
        · rfl
      · intro X b hX
        split at hX
        · exact keyAt_eq hown ρ.env d _ ihd2 hin X ‹_›
        · cases hX
  | .mfill m d data => fun h => by
      simp only [Agree] at h
      obtain ⟨hm, hd, hin⟩ := h
      have ihm := (bridge_aux hown ρ hmem m hm).1
      obtain ⟨ihd1, ihd2⟩ := bridge_aux hown ρ hmem d hd
      simp only [projO, PtrProv] at ihm ihd1 ihd2
      refine ⟨?_, trivial⟩
      simp only [evalO, Term.eval, projO, ihd1]
      rw [diag_patchO]
      · funext X
        simp only [rangeFill, ← ihm]
        split
        · rename_i hX
          simp [List.getElem?_eq_getElem hX]
        · rename_i hX
          rw [List.getElem?_eq_none (by omega)]
          rfl
      · intro X b hX
        refine keyAt_eq hown ρ.env d _ ihd2 hin X ?_
        rcases Nat.lt_or_ge (distance (d.eval ρ.env).addr X) data.length with hc | hc
        · exact hc
        · rw [List.getElem?_eq_none hc] at hX
          cases hX
  | .smap m b es => fun h => by
      simp only [Agree] at h
      obtain ⟨hm, hb, hes, hin⟩ := h
      have ihm := (bridge_aux hown ρ hmem m hm).1
      obtain ⟨ihb1, ihb2⟩ := bridge_aux hown ρ hmem b hb
      have ihe := bridge_ent hown ρ hmem es hes
      simp only [projO, PtrProv] at ihm ihb1 ihb2
      refine ⟨?_, trivial⟩
      simp only [evalO, Term.eval, projO]
      rw [diag_patchO]
      · funext X
        rw [ihe, ihb1, ihm]
        cases es.lookup ρ.env (X - (b.eval ρ.env).addr) <;> rfl
      · intro X v hX
        exact keyAt_eq hown ρ.env b _ ihb2 hin X
          (ihb1 ▸ lookupO_entHit B own ρ _ es v hX)
  | .wselect w m a al => fun h => by
      simp only [Agree] at h
      obtain ⟨hm, ha, hin⟩ := h
      have ihm := (bridge_aux hown ρ hmem m hm).1
      obtain ⟨iha1, iha2⟩ := bridge_aux hown ρ hmem a ha
      simp only [projO, PtrProv] at ihm iha1 iha2
      refine ⟨?_, trivial⟩
      simp only [evalO, Term.eval, projO, readWideO, readWide, iha1, ← ihm]
      apply packLE_congr
      intro k hk
      rw [keyAt_eq hown ρ.env a _ iha2 hin _
        (by show distance _ _ < _; rw [distance_offset_self _ _ (by have := w.bounded; omega)]; exact hk)]
      rfl
  | .wstore w m a v al => fun h => by
      simp only [Agree] at h
      obtain ⟨hm, ha, hv, hin⟩ := h
      have ihm := (bridge_aux hown ρ hmem m hm).1
      obtain ⟨iha1, iha2⟩ := bridge_aux hown ρ hmem a ha
      have ihv := (bridge_aux hown ρ hmem v hv).1
      simp only [projO, PtrProv] at ihm iha1 iha2 ihv
      refine ⟨?_, trivial⟩
      simp only [evalO, Term.eval, projO, iha1, ihv]
      rw [diag_patchO]
      · funext X
        simp only [writeWide, ihm]
        split <;> rfl
      · intro X b hX
        split at hX
        · exact keyAt_eq hown ρ.env a _ iha2 hin X ‹_›
        · cases hX
termination_by structural t

theorem bridge_ent {n : Nat} {B : Bases} {R : Registry n} {own : Address n → Key}
    (hown : OwnsViews B R own) (ρ : EnvO n)
    (hmem : ∀ name, diag own (ρ.mem name) = ρ.env .memory name) (es : Entries n) :
    AgreeEnt B R ρ.env es → ∀ k, lookupO B own ρ k es = es.lookup ρ.env k :=
  match es with
  | .nil => fun _ _ => rfl
  | .cons off v es => fun h k => by
      simp only [AgreeEnt] at h
      have ihv := (bridge_aux hown ρ hmem v h.1).1
      have ihe := bridge_ent hown ρ hmem es h.2 k
      simp only [projO] at ihv
      simp only [lookupO, Entries.lookup, ihv, ihe]
termination_by structural es

theorem bridge_idx {n : Nat} {B : Bases} {R : Registry n} {own : Address n → Key}
    (hown : OwnsViews B R own) (ρ : EnvO n)
    (hmem : ∀ name, diag own (ρ.mem name) = ρ.env .memory name) (xs : Indices n) :
    AgreeIdx B R ρ.env xs → evalIdxO B own ρ xs = xs.eval ρ.env :=
  match xs with
  | .nil => fun _ => rfl
  | .cons x stride xs => fun h => by
      simp only [AgreeIdx] at h
      have ihx := (bridge_aux hown ρ hmem x h.1).1
      have ihs := bridge_idx hown ρ hmem xs h.2
      simp only [projO] at ihx
      simp only [evalIdxO, Indices.eval, ihx, ihs]
termination_by structural xs
end

/-- **The bridge.** If every byte access the flat execution `ρ` reaches in
`t` lies in the object of its provenance (`Agree`), and the owner map owns
the registered objects (`OwnsViews`), then the object semantics of `t` in
any O model with flat part `ρ` whose memories agree with `ρ` on the diagonal
is the flat meaning of `t` (`projO`: a memory through its diagonal, a pointer
through its flat value). -/
theorem bridge {n : Nat} {B : Bases} {R : Registry n} {own : Address n → Key}
    (hown : OwnsViews B R own) (ρ : EnvO n)
    (hmem : ∀ name, diag own (ρ.mem name) = ρ.env .memory name) {s : PTy} (t : Term n s)
    (h : Agree B R ρ.env t) : projO own s (evalO B own ρ t) = t.eval ρ.env :=
  (bridge_aux hown ρ hmem t h).1

/-- The bridge for the O model a flat environment induces. -/
theorem bridge_lift {n : Nat} {B : Bases} {R : Registry n} {own : Address n → Key}
    (hown : OwnsViews B R own) (ρ : Environment n) {s : PTy} (t : Term n s)
    (h : Agree B R ρ t) : projO own s (evalO B own (EnvO.lift ρ) t) = t.eval ρ :=
  bridge hown (EnvO.lift ρ) (fun _ => rfl) t h

/-! ## ROW across objects is an equality of the object semantics -/

/-- A pointer with a provenance (`provO`) has it in every O model (the
provenance does not depend on which leaf is selected). -/
theorem evalO_prov_of_provO {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n) :
    ∀ (p : Term n .ptr) (k : Nat), provO B p = some k → (evalO B own ρ p).2 = some k
  | .ite c t e, k, h => by
      have iht := evalO_prov_of_provO B own ρ t k
      have ihe := evalO_prov_of_provO B own ρ e k
      simp only [provO] at h
      split at h
      · rename_i hte
        cases hc : evalO B own ρ c
        · simp [evalO, hc, ihe (hte ▸ h)]
        · simp [evalO, hc, iht h]
      · cases h
  | .index b xs c k' f, k, h => by
      simp only [provO] at h
      simp [evalO, evalO_prov_of_provO B own ρ b k h]
  | .var _ _, k, h => by
      simp only [provO] at h
      simp [evalO, h]
  | .fromInt _, k, h => by simp [provO] at h
  | .fromBits _, k, h => by simp [provO] at h

/-- **`row.store-skip` across objects, in the object semantics.** When the
addresses of a store and a read have provenances on two different objects,
the read skips the store, in every O model and for every owner map. No
premise. -/
theorem row_skip_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) (kp kq : Nat)
    (hp : provO B p = some kp) (hq : provO B q = some kq) (hpq : kp ≠ kq) :
    evalO B own ρ (.select (.store m p v) q) = evalO B own ρ (.select m q) := by
  have kp : keyO own (evalO B own ρ p) = some kp := by
    simp [keyO, evalO_prov_of_provO B own ρ p kp hp]
  have kq : keyO own (evalO B own ρ q) = some kq := by
    simp [keyO, evalO_prov_of_provO B own ρ q kq hq]
  simp only [evalO, storeO, kp, kq]
  simp [Ne.symm hpq]

/-! ## ROW is an equality of the object semantics -/

/-- **`Term.row` in the object semantics.** A read after a store is the
stored byte when the two accesses use one cell (`unitOverlap`, the cell
compare: same key, same address), and the read of the memory under the
store otherwise. In every O model and for every owner map; no premise. The
statement has the shape of `Term.row`. -/
theorem row_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (m : Term n .memory) (p q : Term n .ptr) (v : Term n (.bv 8)) :
    evalO B own ρ (.select (.store m p v) q) =
      evalO B own ρ (.ite (.unitOverlap p q) v (.select m q)) := by
  simp only [evalO, storeO, Pointer.ptrEq]
  by_cases hk : keyO own (evalO B own ρ q) = keyO own (evalO B own ρ p)
  · by_cases ha : (evalO B own ρ q).1.addr = (evalO B own ρ p).1.addr
    · simp [hk, ha, storeByte]
    · simp [hk, ha, storeByte, Ne.symm ha]
  · simp [hk, Ne.symm hk]

/-! ## `ptr.load-resolve` in the object semantics

`Term.load_resolve` (`from_bits(to_bits(p))` and `p` observe the same) is
not an equality of the object semantics. The two sides have the same
address, but `from_bits(to_bits(p))` has no provenance and `p` has
`provO B p` (`evalO_fromBits_toBits`): an access through the left side uses
the owner cell `(own A, A)`, one through `p` the cell of its provenance.
The two cells are one when `p`'s address lies in the object of its
provenance and `own` owns it (the side condition `hcell` below); in a flat
execution this follows from `Agree` and `InObject` of `p` and `OwnsViews`
(`loadResolve_cell_of_inObject`). Under it the two terms are interchangeable
as the address of a byte access (`select_loadResolve_O`,
`store_loadResolve_O`) and as an operand of the cell compare
(`unitOverlap_loadResolve_O`), when the resolved term is itself the access
address or compare operand. Under an `index` or `ite` it changes the
provenance of the enclosing pointer, so these lemmas are not a congruence
for every position; in a context where `Agree` holds, `bridge` with
`Term.load_resolve` applies instead. As an address, a pointer equality
operand or a difference operand (and as the operand of `to_int` and
`to_bits`, which read only the address) they are interchangeable with no
hypothesis (`evalO_fromBits_toBits_addr`). As the pointer of a wide access,
a range operation or a store-map they are not: those key every byte of
their footprint by the provenance (`keyAt`), so the side condition would be
needed on the whole footprint, not only at `p`'s address; that form is not
stated here. -/

/-- The object value of `from_bits(to_bits(p))`: `p`'s address, as raw bits,
with no provenance, whatever the provenance of `p`. -/
theorem evalO_fromBits_toBits {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (p : Term n .ptr) :
    evalO B own ρ (.fromBits (.toBits p)) = (fromRaw (evalO B own ρ p).1.addr, none) := by
  simp only [evalO]

/-- `from_bits(to_bits(p))` and `p` have the same address, with no hypothesis. -/
theorem evalO_fromBits_toBits_addr {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (p : Term n .ptr) :
    (evalO B own ρ (.fromBits (.toBits p))).1.addr = (evalO B own ρ p).1.addr := by
  simp only [evalO, addr_fromRaw]

/-- **`ptr.load-resolve`, key level.** If `p`'s object pointer is owned (when
it has provenance `k`, `own` maps its address to `k`), then
`from_bits(to_bits(p))` and `p` use the same cell key. The side condition is
also necessary: without it the keys differ (`some k` against `own A`). -/
theorem keyO_loadResolve {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (p : Term n .ptr)
    (hcell : ∀ k, (evalO B own ρ p).2 = some k → own (evalO B own ρ p).1.addr = some k) :
    keyO own (evalO B own ρ (.fromBits (.toBits p))) = keyO own (evalO B own ρ p) := by
  rw [evalO_fromBits_toBits]
  unfold keyO
  cases h : (evalO B own ρ p).2 with
  | none => simp
  | some k => simpa using hcell k h

/-- **`ptr.load-resolve` for a read.** Under the side condition of
`keyO_loadResolve`, a read at `from_bits(to_bits(p))` is the read at `p`. -/
theorem select_loadResolve_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (m : Term n .memory) (p : Term n .ptr)
    (hcell : ∀ k, (evalO B own ρ p).2 = some k → own (evalO B own ρ p).1.addr = some k) :
    evalO B own ρ (.select m (.fromBits (.toBits p))) = evalO B own ρ (.select m p) := by
  have hk := keyO_loadResolve B own ρ p hcell
  have ha := evalO_fromBits_toBits_addr B own ρ p
  simp only [evalO] at hk ha ⊢
  rw [hk, ha]

/-- **`ptr.load-resolve` for a write.** Under the side condition of
`keyO_loadResolve`, a store at `from_bits(to_bits(p))` is the store at `p`. -/
theorem store_loadResolve_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (m : Term n .memory) (p : Term n .ptr) (v : Term n (.bv 8))
    (hcell : ∀ k, (evalO B own ρ p).2 = some k → own (evalO B own ρ p).1.addr = some k) :
    evalO B own ρ (.store m (.fromBits (.toBits p)) v) = evalO B own ρ (.store m p v) := by
  have hk := keyO_loadResolve B own ρ p hcell
  have ha := evalO_fromBits_toBits_addr B own ρ p
  simp only [evalO] at hk ha ⊢
  rw [hk, ha]

/-- **`ptr.load-resolve` in the cell compare.** Under the side condition of
`keyO_loadResolve`, `unitOverlap(from_bits(to_bits(p)), q)` is
`unitOverlap(p, q)` (and symmetrically in the second operand). -/
theorem unitOverlap_loadResolve_O {n : Nat} (B : Bases) (own : Address n → Key) (ρ : EnvO n)
    (p q : Term n .ptr)
    (hcell : ∀ k, (evalO B own ρ p).2 = some k → own (evalO B own ρ p).1.addr = some k) :
    evalO B own ρ (.unitOverlap (.fromBits (.toBits p)) q) = evalO B own ρ (.unitOverlap p q) ∧
      evalO B own ρ (.unitOverlap q (.fromBits (.toBits p))) =
        evalO B own ρ (.unitOverlap q p) := by
  have hk := keyO_loadResolve B own ρ p hcell
  have ha := evalO_fromBits_toBits_addr B own ρ p
  simp only [evalO, Pointer.ptrEq] at hk ha ⊢
  rw [hk, ha]
  exact ⟨rfl, rfl⟩

/-- The side condition of `ptr.load-resolve` in a flat execution: if `p`
agrees and lies in the object of its provenance (`InObject`), the owner map
owns the registered objects (`OwnsViews`), and the O model's memories agree
with `ρ` on the diagonal, then `p`'s object pointer is owned. -/
theorem loadResolve_cell_of_inObject {n : Nat} {B : Bases} {R : Registry n}
    {own : Address n → Key} (hown : OwnsViews B R own) (ρ : EnvO n)
    (hmem : ∀ name, diag own (ρ.mem name) = ρ.env .memory name) (p : Term n .ptr)
    (hag : Agree B R ρ.env p) (hin : InObject B R ρ.env p) :
    ∀ k, (evalO B own ρ p).2 = some k → own (evalO B own ρ p).1.addr = some k := by
  obtain ⟨h1, h2⟩ := bridge_aux hown ρ hmem p hag
  simp only [projO] at h1
  simp only [PtrProv] at h2
  intro k hk
  rw [h2] at hk
  rw [h1]
  exact hown k _ (provO_registered B _ k hk) (hin k hk)

/-- `select_loadResolve_O` in a flat execution where `p` agrees and lies in
the object of its provenance. -/
theorem select_loadResolve_of_inObject {n : Nat} {B : Bases} {R : Registry n}
    {own : Address n → Key} (hown : OwnsViews B R own) (ρ : EnvO n)
    (hmem : ∀ name, diag own (ρ.mem name) = ρ.env .memory name) (m : Term n .memory)
    (p : Term n .ptr) (hag : Agree B R ρ.env p) (hin : InObject B R ρ.env p) :
    evalO B own ρ (.select m (.fromBits (.toBits p))) = evalO B own ρ (.select m p) :=
  select_loadResolve_O B own ρ m p (loadResolve_cell_of_inObject hown ρ hmem p hag hin)

/-- `store_loadResolve_O` in a flat execution where `p` agrees and lies in
the object of its provenance. -/
theorem store_loadResolve_of_inObject {n : Nat} {B : Bases} {R : Registry n}
    {own : Address n → Key} (hown : OwnsViews B R own) (ρ : EnvO n)
    (hmem : ∀ name, diag own (ρ.mem name) = ρ.env .memory name) (m : Term n .memory)
    (p : Term n .ptr) (v : Term n (.bv 8)) (hag : Agree B R ρ.env p)
    (hin : InObject B R ρ.env p) :
    evalO B own ρ (.store m (.fromBits (.toBits p)) v) = evalO B own ρ (.store m p v) :=
  store_loadResolve_O B own ρ m p v (loadResolve_cell_of_inObject hown ρ hmem p hag hin)

end SeaM.Pointer.Object
