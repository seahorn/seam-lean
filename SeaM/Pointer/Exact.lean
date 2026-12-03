-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Rules

/-! Address-observational pointer equations. These justify rule schemas, not
C++ matching, traversal, budgets, metadata recovery or completeness. -/
namespace SeaM.Pointer

/-- Loaded pointer bits recover an address, not a pointer's metadata. -/
theorem Term.load_resolve {n : Nat} (p : Term n .ptr) :
    Term.ObsEquiv (fun _ => True) (.fromBits (.toBits p)) p := by
  intro ρ _
  simp [observe, Term.eval]

theorem Term.fromBits_ite {n : Nat} (c : Term n .bool) (x y : Term n (.bv n)) :
    Term.ObsEquiv (fun _ => True) (.fromBits (.ite c x y))
      (.ite c (.fromBits x) (.fromBits y)) := by
  intro ρ _
  cases h : c.eval ρ <;> simp [observe, Term.eval, h]

/-- A logical certificate for any chosen finite set of ITE pulls. Keeping a
subtree is always allowed; production budgets and registered-base guards decide
where to stop. Shared DAG nodes need no new semantic equation. -/
inductive LoadResolution {n : Nat} : Term n (.bv n) → Term n .ptr → Prop where
  | keep (x) : LoadResolution x (.fromBits x)
  | stored (p) : LoadResolution (.toBits p) p
  | branch (c) {x y p q} : LoadResolution x p → LoadResolution y q →
      LoadResolution (.ite c x y) (.ite c p q)

theorem LoadResolution.sound {n : Nat} {x : Term n (.bv n)} {p : Term n .ptr}
    (h : LoadResolution x p) : Term.ObsEquiv (fun _ => True) (.fromBits x) p := by
  induction h with
  | keep x => exact Term.ObsEquiv.refl _ _
  | stored p => exact Term.load_resolve p
  | branch c hx hy ihx ihy =>
      intro ρ _
      cases hc : c.eval ρ <;> simp_all [Term.ObsEquiv, observe, Term.eval]

theorem Term.diff_self {n : Nat} (p : Term n .ptr) :
    Term.ObsEquiv (fun _ => True) (.diff p p) (.bv 0) := by
  intro ρ _
  simp [observe, Term.eval]

theorem Term.diff_erase {n : Nat} (p q : Term n .ptr) :
    Term.ObsEquiv (fun _ => True) (.diff p q) (.sub (.addr p) (.addr q)) := by
  intro ρ _
  rfl

theorem Term.diff_ite_left {n : Nat} (c : Term n .bool) (p q r : Term n .ptr) :
    Term.ObsEquiv (fun _ => True) (.diff (.ite c p q) r)
      (.ite c (.diff p r) (.diff q r)) := by
  intro ρ _
  cases h : c.eval ρ <;> simp [observe, Term.eval, h]

theorem Term.diff_ite_right {n : Nat} (c : Term n .bool) (p q r : Term n .ptr) :
    Term.ObsEquiv (fun _ => True) (.diff p (.ite c q r))
      (.ite c (.diff p q) (.diff p r)) := by
  intro ρ _
  cases h : c.eval ρ <;> simp [observe, Term.eval, h]

theorem Term.ptrEq_symmetric {n : Nat} (p q : Term n .ptr) :
    Term.ObsEquiv (fun _ => True) (.ptrEq p q) (.ptrEq q p) := by
  intro ρ _
  exact Bool.beq_comm

/-- Modular cancellation needs no no-wrap or provenance assumption. -/
theorem address_add_sub_cancel {n : Nat} (b x y : Address n) :
    (b + x) - (b + y) = x - y := by
  apply BitVec.sub_eq_iff_eq_add.mpr
  calc
    b + x = b + ((x - y) + y) := by rw [BitVec.sub_add_cancel]
    _ = (x - y) + (b + y) := by ac_rfl

/-- Common-base subtraction depends only on these address equations, regardless
of how the two pointers or their offsets are written. -/
theorem Term.diff_of_common_address {n : Nat} (p q : Term n .ptr)
    (b o₁ o₂ : Term n (.bv n)) :
    Term.ObsEquiv (fun ρ => (p.eval ρ).addr = b.eval ρ + o₁.eval ρ ∧
                            (q.eval ρ).addr = b.eval ρ + o₂.eval ρ)
      (.diff p q) (.sub o₁ o₂) := by
  intro ρ ⟨hp, hq⟩
  simp only [observe, Term.eval, hp, hq]
  exact address_add_sub_cancel _ _ _

/-- The view recognizer must establish the displayed common-base form. Index
flags are preserved syntactically but contribute no assumptions to this equation. -/
theorem Term.diff_same_base {n : Nat} (b : Term n .ptr) (xs ys : Indices n)
    (c k d l : Int) (f g : IndexFlag) :
    Term.ObsEquiv (fun _ => True)
      (.diff (.index b xs c k f) (.index b ys d l g))
      (.sub (.offset xs c k) (.offset ys d l)) := by
  intro ρ _
  simp only [observe, Term.eval, Value.addr_add]
  exact address_add_sub_cancel _ _ _

/-- A local concat/ITE pull. Production instead case-splits all bytes and
substitutes the condition along their ITE spines before contiguous reconstruction.
The logical case-split and reconstruction laws are in PointerReassembly. -/
theorem Term.concat_ite_left {n hi lo : Nat} (c : Term n .bool)
    (x y : Term n (.bv hi)) (z : Term n (.bv lo)) :
    Term.ObsEquiv (fun _ => True) (.concat (.ite c x y) z)
      (.ite c (.concat x z) (.concat y z)) := by
  intro ρ _
  cases h : c.eval ρ <;> simp [observe, Term.eval, h]

theorem Term.concat_ite_right {n hi lo : Nat} (c : Term n .bool)
    (x : Term n (.bv hi)) (y z : Term n (.bv lo)) :
    Term.ObsEquiv (fun _ => True) (.concat x (.ite c y z))
      (.ite c (.concat x y) (.concat x z)) := by
  intro ρ _
  cases h : c.eval ρ <;> simp [observe, Term.eval, h]

end SeaM.Pointer
