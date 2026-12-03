-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.LeafSplit
import SeaMTest.Pointer.Basic

/-! Instances and negative controls for the per-leaf read splits. -/
namespace SeaM.Pointer.LeafSplitExamples
open Examples

abbrev at8 (k : Nat) : Term 8 .ptr := .fromInt (.bv (BitVec.ofNat 8 k))

/-- Memory with 42 at address 5 and 0 elsewhere. -/
def mem : Term 8 .memory := .store (.constMem (.bv 0)) (at8 5) (.bv 42)

/-- The residual leaves: every address but 6 (the leaf at 6 is decided). -/
def undecided (t : Term 8 .ptr) : Bool := (t.eval env).addr != 6

/-- ite(false, ite(true, @5, @6), @7): the path selects @7, undecided. -/
def tree : ATree 8 :=
  .node (.bool false) (.node (.bool true) (.leaf (at8 5)) (.leaf (at8 6))) (.leaf (at8 7))

/-- R-LEAVES-PARTIAL on a three-leaf DAG, one leaf decided. -/
theorem partial_split :
    Term.ObsEquiv (fun _ => True) (.select mem tree.toTerm)
      (tree.split undecided (fun a => .select mem a)
        (.select mem (tree.pruned undecided).toTerm)) :=
  ATree.split_sound undecided _ (ReadContext.select mem) tree

/-- The pruned residual keeps both undecided leaves under their conditions. -/
theorem pruned_shape :
    ((tree.pruned undecided).toTerm.eval env).addr = 7 := by decide

/-- Negative control: a residual that drops an undecided leaf (here the
read at @5 alone) is wrong on the path selecting @7. -/
theorem residual_dropping_a_leaf_rejected :
    ¬ Term.ObsEquiv (fun _ => True) (.select mem tree.toTerm)
      (tree.split undecided (fun a => .select mem a) (.select mem (at8 5))) := by
  intro h
  have bad := h env trivial
  exact absurd bad (by decide)

/-- Negative control for `leafTree`'s pairing: ites of i and j on different
conditions must not be paired branch by branch. Pairing (@1, @1) and
(@2, @2) as hits gives 42; the paths select i = @1, j = @2 (a miss). -/
theorem pairing_needs_one_condition :
    ¬ Term.ObsEquiv (fun _ => True)
      (.select (.store (.constMem (.bv 0)) (.ite (.bool true) (at8 1) (at8 2)) (.bv 42))
        (.ite (.bool false) (at8 1) (at8 2)))
      (PTree.value (fun _ _ => (.bv 42 : Term 8 (.bv 8)))
        (.node (.bool true) (.leaf (at8 1) (at8 1)) (.leaf (at8 2) (at8 2)))) := by
  intro h
  have bad := h env trivial
  exact absurd bad (by decide)

def w1 : Width 8 := Width.one 8
def w2 : Width 8 := ⟨2, by decide, by decide⟩

/-- Negative control for the W-SPLICE offset direction: k is distance j i
(the write after the read's start, C++ `back`), not distance i j. A read of
two bytes at @11 over a byte write at @10 is not a splice at k = 1. -/
theorem splice_offset_direction :
    ¬ Term.ObsEquiv (fun ρ => distance ((at8 10).eval ρ).addr ((at8 11).eval ρ).addr = 1)
      (.wselect w2 (.wstore w1 (.constMem (.bv 0)) (at8 10) (.bv 42) 1) (at8 11) 1)
      (Term.splice (w := 1) (.wselect w2 (.constMem (.bv 0)) (at8 11) 1) (.bv 42) 1
        (by decide)) := by
  intro h
  have bad := h env (by decide)
  exact absurd bad (by decide)

/-- W-SPLICE at both ends of the read (k = 0, k + w = r): the word below at
@5 is 0x002A; v = 7 lands in byte k (little endian). -/
theorem splice_ends :
    (Term.splice (w := 1) (.wselect w2 mem (at8 5) 1) (.bv 7) 1 (by decide)).eval env =
      0x072A ∧
    (Term.splice (w := 1) (.wselect w2 mem (at8 5) 1) (.bv 7) 0 (by decide)).eval env =
      0x0007 := by decide

/-- W-ITE with one Hit leaf and one Skip leaf (the i32 store at @0, the read
at ite(c, @0, @8)): the leaf lemmas compose under their path conditions. -/
def w4 : Width 8 := ⟨4, by decide, by decide⟩

theorem wite_hit_skip (m : Term 8 .memory) (c : Term 8 .bool) (v : Term 8 (.bv (8 * w4.bytes))) :
    Term.ObsEquiv (fun _ => True)
      (.wselect w4 (.wstore w4 m (at8 0) v 4) (.ite c (at8 0) (at8 8)) 4)
      (PTree.value (fun _ lj => if (lj.eval env).addr = 0 then v
          else .wselect w4 m (.ite c (at8 0) (at8 8)) 4)
        (.node c (.leaf (at8 0) (at8 0)) (.leaf (at8 0) (at8 8)))) := by
  apply PTree.leaves_sound (.right c (.leaf _ _) (.leaf _ _))
  intro li lj hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (Term.wite_leaf_hit w4 m _ _ _ _ v 4 4).weaken
      (fun ρ h => ⟨h.2.1, h.2.2, rfl⟩)
  · exact (Term.wite_leaf_skip w4 w4 m _ _ _ _ v 4 4).weaken
      (fun ρ h => ⟨h.2.1, h.2.2, by simp only [Term.eval, addr_fromRaw]; unfold Separate; decide⟩)

/-- A leaf pair decided No with congruent starts: writes at 0 and reads at 8,
both 4 bytes, skip (`Term.wite_leaf_skip_congruent`). -/
theorem wite_skip_congruent (m : Term 8 .memory) (v : Term 8 (.bv (8 * w4.bytes))) :
    Term.ObsEquiv (fun _ => True)
      (.wselect w4 (.wstore w4 m (at8 0) v 4) (at8 8) 4) (.wselect w4 m (at8 8) 4) :=
  (Term.wite_leaf_skip_congruent w4 (by decide) m _ _ (at8 0) (at8 8) v 4 4).weaken
    (fun ρ _ => ⟨rfl, rfl, by simp only [Term.eval, addr_fromRaw]; decide,
      by simp only [Term.eval, addr_fromRaw]; decide⟩)

/-- Negative control: different starts alone do not separate two 4-byte spans.
Starts 0 and 2 differ but are not congruent modulo 4, and the spans overlap, so
`Term.wite_leaf_skip_congruent` needs its residue hypothesis. -/
theorem skip_congruent_needs_residues :
    (0 : Address 8) ≠ 2 ∧ (0 : Address 8).toNat % 4 ≠ (2 : Address 8).toNat % 4 ∧
      ¬ Separate (0 : Address 8) 4 (2 : Address 8) 4 :=
  ⟨by decide, by decide, fun h => h 0 (by decide) (by decide)⟩

end SeaM.Pointer.LeafSplitExamples
