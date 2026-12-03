-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Rewrite

/-! Concrete result-shape and premise-bridge regressions. -/
namespace SeaM.RepairExamples

/-- C++ byte-read skip ends in plain select, not an internal width-one read. -/
theorem byte_skip_derivable {n : Nat} (w : Width n) (m : Expr n .memory)
    (a b : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes))) :
    Derivation n
      (fun ρ => w.bytes ≤ distance (a.eval ρ) (b.eval ρ) ∧
        1 ≤ distance (b.eval ρ) (a.eval ρ))
      (.select (.wstore w m a v) b) (.select m b) := by
  apply Derivation.assuming
    (P := fun ρ => True ∧
      ((w.bytes ≤ distance (a.eval ρ) (b.eval ρ) ∧
        1 ≤ distance (b.eval ρ) (a.eval ρ)) ∧ True))
  · intro ρ h; exact ⟨trivial, h, trivial⟩
  · exact .trans (.rule (.byteReadAsWide _ _))
      (.trans (.rule (.skip w (Width.one n) m a b v)) (.rule (.wideReadAsByte m b)))

/-- The reverse bridge is also available for stores; it is a proof convenience. -/
theorem wide_one_store_derivable {n : Nat} (m : Expr n .memory)
    (a : Expr n (.bv n)) (v : Expr n (.bv 8)) :
    Derivation n (fun _ => True) (.wstore (Width.one n) m a v) (.store m a v) :=
  .rule (.wideWriteAsByte m a v)

/-- Distinct source syntax can evaluate to the same address; RHS is exactly v. -/
theorem semantic_hit_derivable {n : Nat} (w : Width n) (m : Expr n .memory)
    (a : Expr n (.bv n)) (v : Expr n (.bv (8 * w.bytes))) :
    Derivation n (fun _ => True)
      (.wselect w (.wstore w m a v) (.add a (.bv 0))) v := by
  apply Derivation.assuming (P := fun ρ =>
    distance (a.eval ρ) ((Expr.add a (.bv 0)).eval ρ) = 0)
  · intro ρ _; simp [Expr.eval, distance]
  · exact .rule (.hitEqual w m a (.add a (.bv 0)) v)

def width2 (n : Nat) (h : 2 ≤ 2 ^ n) : Width n := ⟨2, by decide, h⟩

/-- Source fallback is the first byte followed by concat, with no empty seed. -/
theorem read_two_shape {n : Nat} (m : Expr n .memory) (a : Expr n (.bv n)) :
    Expr.readBytes m a 2 =
      .concat (.select m (.add a (.bv (BitVec.ofNat n 1)))) (.select m a) := by
  rfl

/-- Boundary compiler has the same positive byte-read construction. -/
theorem target_read_two_shape {n : Nat} (m : Target n .memory) (a : Target n (.bv n)) :
    Target.readBytes m a 2 =
      .concat (.select m (.add a (.bv (BitVec.ofNat n 1)))) (.select m a) := by
  rfl

/-- The first store is at a itself, not add(a,0). -/
theorem write_two_shape {n : Nat} (m : Expr n .memory) (a : Expr n (.bv n))
    (v : Expr n (.bv 16)) :
    Expr.writeBytes (w := 2) m a v 2 =
      .store (.store m a (.extract 0 8 v))
        (.add a (.bv (BitVec.ofNat n 1))) (.extract 8 8 v) := by
  rfl

/-- The fallback branch's concrete RHS is the C++ two-byte store chain. -/
theorem byte_fallback_derivable {n : Nat} (h : 2 ≤ 2 ^ n) (m : Expr n .memory)
    (a b : Expr n (.bv n)) (v : Expr n (.bv 16)) :
    Derivation n (fun _ => True)
      (.select (.wstore (width2 n h) m a v) b)
      (.select (.store (.store m a (.extract 0 8 v))
        (.add a (.bv (BitVec.ofNat n 1))) (.extract 8 8 v)) b) := by
  exact .under (.selectMem b) (.rule (.expandWrite (width2 n h) m a v))

theorem wide_fallback_derivable {n : Nat} (h : 2 ≤ 2 ^ n) (m : Expr n .memory)
    (a : Expr n (.bv n)) :
    Derivation n (fun _ => True) (.wselect (width2 n h) m a)
      (.concat (.select m (.add a (.bv (BitVec.ofNat n 1)))) (.select m a)) := by
  exact .rule (.splitRead (width2 n h) m a)

def objectA : Obj 4 := ⟨0, 8⟩
def objectB : Obj 4 := ⟨8, 8⟩
def writerWidth : Width 4 := ⟨4, by decide, by decide⟩
def readerWidth : Width 4 := ⟨2, by decide, by decide⟩

theorem registry_disjoint : RegistryDisjoint objectA objectB := by
  refine ⟨by unfold Obj.fits objectA; decide, by unfold Obj.fits objectB; decide, ?_⟩
  intro x ha hb
  change 0 ≤ x.toNat ∧ x.toNat < 8 at ha
  change 8 ≤ x.toNat ∧ x.toNat < 16 at hb
  omega

/-- Concrete layout and unequal reader/writer widths give the exact skipped term. -/
theorem placed_skip_derivable (m : Expr 4 .memory) (v : Expr 4 (.bv 32)) :
    Derivation 4 (fun _ => True)
      (.wselect readerWidth (.wstore writerWidth m (.bv 2) v) (.bv 9))
      (.wselect readerWidth m (.bv 9)) := by
  apply Derivation.assuming (P := fun ρ =>
    layout (.bv 0) objectA.base ρ ∧ layout (.bv 8) objectB.base ρ ∧
      aInb objectA (.bv 0) (.bv 2) writerWidth ρ ∧
      aInb objectB (.bv 8) (.bv 9) readerWidth ρ)
  · intro ρ _
    change (0 : Address 4) = 0 ∧ (8 : Address 4) = 8 ∧
      rangeCond 0 2 8 4 ∧ rangeCond 8 9 8 2
    unfold rangeCond
    decide
  · exact .skipPlacedObjects objectA objectB registry_disjoint writerWidth readerWidth
      m (.bv 0) (.bv 8) (.bv 2) (.bv 9) v

/-- Non-vacuous concrete application of the compiled theorem. -/
theorem compiled_placed_skip (ρ : Env 4) (m : Expr 4 .memory) (v : Expr 4 (.bv 32)) :
    (compile (.wselect readerWidth (.wstore writerWidth m (.bv 2) v) (.bv 9))).eval ρ =
      (compile (.wselect readerWidth m (.bv 9))).eval ρ :=
  compiled_rewrite_sound (placed_skip_derivable m v) ρ trivial

/-- Merely checking the start byte is insufficient for the writer's whole span. -/
theorem narrowed_writer_is_not_in_bounds :
    objectA.inBounds 6 1 ∧ ¬ objectA.inBounds 6 4 := by
  unfold Obj.inBounds objectA distance
  decide

/-- Layout cannot be omitted: a symbolic base at 8 can make an A access pass
rangeCond although the actual A footprint is [0,8). -/
theorem layout_is_needed :
    rangeCond (8 : Address 4) 8 objectA.size 1 ∧ ¬ objectA.contains 8 := by
  unfold rangeCond Obj.contains objectA distance
  decide

/-- Empty objects cannot admit a positive-width access. -/
theorem zero_object_no_access : ¬ (Obj.mk (0 : Address 4) 0).inBounds 0 1 := by
  unfold Obj.inBounds
  decide

/-- Branch-local obligations need hold only if that branch is selected. -/
theorem guarded_dead_then (w : Width 4) (m : Expr 4 .memory)
    (v : Expr 4 (.bv (8 * w.bytes))) :
    Derivation 4 (fun _ => True)
      (.ite (.bool false) (.wselect w (.wstore w m (.bv 0) v) (.bv 1)) v)
      (.ite (.bool false) v v) := by
  apply Derivation.assuming
    (P := fun ρ => (Expr.bool false : Expr 4 .bool).eval ρ = true →
      distance ((Expr.bv 0 : Expr 4 (.bv 4)).eval ρ)
        ((Expr.bv 1 : Expr 4 (.bv 4)).eval ρ) = 0)
  · intro ρ _ h; cases h
  · exact .underIteThen (.bool false) v (.rule (.hitEqual w m (.bv 0) (.bv 1) v))

def wrappingObject : Obj 4 := ⟨14, 4⟩
def lowObject : Obj 4 := ⟨0, 2⟩

/-- Widened linear interval nonoverlap alone is weaker than circular disjointness. -/
theorem wrapping_objects_linear_disjoint :
    ∀ x, wrappingObject.linearContains x → lowObject.linearContains x → False := by
  intro x ha hb
  change 14 ≤ x.toNat ∧ x.toNat < 18 at ha
  change 0 ≤ x.toNat ∧ x.toNat < 2 at hb
  omega

/-- Both finite range conditions accept address0, but it belongs to both objects.
Thus the bridge needs the explicit no-wrap layout invariant, not just names or
widened linear nonoverlap. -/
theorem wrapping_objects_alias :
    rangeCond wrappingObject.base 0 wrappingObject.size 1 ∧
    rangeCond lowObject.base 0 lowObject.size 1 ∧
    wrappingObject.contains 0 ∧ lowObject.contains 0 ∧ ¬ wrappingObject.fits := by
  unfold rangeCond Obj.contains Obj.fits wrappingObject lowObject distance
  decide

/-- The corresponding cross-object skip is semantically false without that invariant. -/
theorem wrapping_object_skip_fails :
    readWide (writeWide (fun _ : Address 4 => (0 : Byte)) 0 (7 : BitVec (8 * 1))) 0 1 ≠
      readWide (fun _ : Address 4 => (0 : Byte)) 0 1 := by
  decide

end SeaM.RepairExamples
