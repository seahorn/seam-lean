-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Object.IteSameCanon
import SeaMTest.Pointer.Readings

/-! Controls for `SeaM.Object.IteSameCanon` (the `ite.same` guard of sea-mlir
15538fc). n = 8, objects `a` (pointer variable 0) and `b` (pointer variable 1)
of `SeaM.Pointer.ViewRewritesExamples`.

* **The a8ea692 control shapes are refused.** `ite_same_creates` and its
  siblings keep `a + (b - a) + 1` for `b + 1`. The two branches have one
  address but different canonical forms, for every node order `key`: `canon`
  keeps the provenance of the selected leaf (`provAt_canon`), and the two
  provenances differ (`iteSame_canon_ne`). So the C++ guard (one canonical
  form) does not fire on them.
* **The integer reading is not kept.** `a + 257` and `a + 1` (unflagged
  nodes, no promise) have one canonical form (`canon` folds `c` modulo
  `2^n`), so the guard fires; the kept branch reads the integer offset `257`
  where the selected one reads `1` (`iteSame_canon_loses_int`): the
  provenance is kept, the integer reading changes by `2^n`.
* **The access hypothesis is needed.** A node with a stride-0 index that
  reads memory has the canonical form of the node without it
  (`canonStep` drops stride-0 pairs), but makes an access the other branch
  does not (`iteSame_canon_extra_access`): one canonical form does not give
  the `accessTerms` inclusion `sim_ite_same_then_canon` asks for. -/
namespace SeaM.Pointer.Object.IteSameCanonExamples
open SeaM.Pointer.View SeaM.Pointer.Readings SeaM.Pointer.ReadingsExamples
open SeaM.Pointer.ViewRewritesExamples

/-- The a8ea692 control branches (`ite_same_creates`) have different
canonical forms for every node order: their provenances in `vEnv` are `a`
and `b`, and `canon` keeps the provenance. -/
theorem iteSame_canon_ne (key : Term 8 (.bv 8) → Nat) :
    iteSameT.canon key ≠ iteSameE.canon key := by
  intro h
  have := congrArg (provAt vB vEnv) h
  rw [provAt_canon, provAt_canon] at this
  simp [provAt, sel, provO, iteSameT, iteSameE, va, vb, vB] at this

/-- `a + 257`, an unflagged node over `a`. -/
def lossT : Term 8 .ptr := .index va .nil 257 0 .plain
/-- `a + 1`: the same address. -/
def lossE : Term 8 .ptr := .index va .nil 1 0 .plain
/-- The program: the condition is false in `vEnv`, so it selects `lossE`. -/
def lossProg : Term 8 .ptr := .ite (.var .bool 0) lossT lossE

/-- `a + 257` and `a + 1` have one canonical form (for every node order),
and keeping `a + 257` does not keep the integer reading. -/
theorem iteSame_canon_loses_int (key : Term 8 (.bv 8) → Nat) :
    lossT.canon key = lossE.canon key ∧
      ¬ IntReading vB (fun _ => True) lossProg lossT := by
  refine ⟨by simp [lossT, lossE, va, Term.canon, canonNode, canonStart, Indices.canon, Indices.toList],
    ?_⟩
  intro h
  obtain ⟨-, hr⟩ := h vEnv trivial
  have hv : view vB (sel lossT vEnv) =
      some ((⟨0, .bv 0, fun _ => 0⟩ : PView 8).addNode .nil 257 0 .plain) := by
    simp [sel, view, lossT, va, vB]
  obtain ⟨v, hv1, -, hi⟩ := hr _ hv
  have hf : view vB (sel lossProg vEnv) =
      some ((⟨0, .bv 0, fun _ => 0⟩ : PView 8).addNode .nil 1 0 .plain) := by
    simp [sel, view, lossProg, lossE, va, vB, vEnv, Term.eval]
  rw [hf] at hv1
  cases hv1
  revert hi
  simp only [PView.addNode, Indices.integerSum]
  decide

/-- `a + 1` with a stride-0 index that reads memory: its canonical form is
that of `a + 1`. -/
def accT : Term 8 .ptr := .index va (.cons (.select (.var .memory 0) va) 0 .nil) 1 0 .plain

/-- One canonical form does not give the access inclusion: the kept branch
reads memory, the other does not. -/
theorem iteSame_canon_extra_access (key : Term 8 (.bv 8) → Nat) :
    accT.canon key = lossE.canon key ∧
      ∃ x ∈ accessTerms accT, x ∉ accessTerms lossE := by
  refine ⟨by simp [accT, lossE, va, Term.canon, canonNode, canonStart, Indices.canon,
      Indices.toList, canonStep]; split <;> simp [Indices.ofList],
    ⟨_, .select (.var .memory 0) va⟩, ?_, ?_⟩
  · simp [accT, accessTerms, accessTermsIdx]
  · simp [lossE, va, accessTerms, accessTermsIdx]

end SeaM.Pointer.Object.IteSameCanonExamples
