-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.MemFillReading
import SeaMTest.Pointer.ViewRewrites

/-! Witnesses and controls for `SeaM.Pointer.Readings.mfill_expand_reading` and
`mfill_split_reading` (below). n = 8, object `a` (pointer variable 0) at 16, object `b`
(pointer variable 1) at 64 (`SeaM.Pointer.ViewRewritesExamples`).

* Witness: a fill of 3 bytes at the promised node `a + 0`. The expansion writes byte 2 at
  `addressPlus(a + 0, 2)` = `a + 2`, the access `(a, 18, 1, write, 2)`, and the theorem places
  it within the fill's write `(a, 16, 3, write, 0)`.
* Control: at the unflagged node `a + (-2)`, `addressPlus` stores `c = (-2 + 1) mod 256 = 255`
  for byte 1. Its integer offset `255` lies outside the fill's span `[-2, 1)`: the condition
  on an unflagged destination is needed (`c ≥ 0`). At `a + 254`, byte 2 is stored at
  `c = (254 + 2) mod 256 = 0`, outside `[254, 257)` (`c + data.length ≤ 2 ^ n`).
* Control: at n = 2, a 3-byte fill at the promised node `a + 0` (`2 * 3 > 2 ^ 2`): byte 2
  reads `K = signed(2) = -2`, outside `[0, 3)`. -/
namespace SeaM.Pointer.MemFillReadingExamples
open SeaM.Premises SeaM.Pointer.View SeaM.Pointer.ViewRewrites SeaM.Pointer.Readings
open SeaM.Pointer.ViewRewritesExamples

def fM : Term 8 .memory := .var .memory 0
def fData : List Byte := [1, 2, 3]
/-- The promised node `a + 0`. -/
def fDst : Term 8 .ptr := .index va .nil 0 0 .nusw

/-- The expansion makes the write of byte 2 at `a + 2`. -/
theorem expansion_writes_byte2 :
    accesses vB vEnv (Term.fillStores fM (Term.fillAddr fDst) 0 fData) ⟨0, 18, 1, .write, 2⟩ := by
  simp only [fData, Term.fillStores, accesses]
  have ha : Term.fillAddr fDst (0 + 1 + 1) = .index va .nil 0 (0 + (BitVec.ofNat 8 2).toInt) .nusw := by
    simp [Term.fillAddr, addressPlus, withByteOffset, flagged, fDst]
  refine Or.inl ⟨(⟨0, .bv 0, fun _ => 0⟩ : PView 8).addNode .nil 0 (0 + (BitVec.ofNat 8 2).toInt) .nusw,
    ?_, ?_⟩ <;> rw [ha]
  · simp [sel, view, va, vB]
  · simp [PView.addNode, Indices.integerSum, va, vEnv, Term.eval, Value.addr_add, Indices.eval]

/-- **Witness for `mfill_expand_reading`**: its conditions hold at the promised node, and the
byte-2 write of the expansion lies within a write of the fill. -/
theorem mfill_expand_reading_witness :
    ∃ y, accesses vB vEnv (.mfill fM fDst fData) y ∧ Access.Within ⟨0, 18, 1, .write, 2⟩ y :=
  mfill_expand_reading (B := vB) (P := fun _ => True) fM fDst fData (by decide)
    (fun _ _ _ _ h => by cases h) vEnv trivial _ expansion_writes_byte2

/-- The unflagged node `a + (-2)`. -/
def fPlain : Term 8 .ptr := .index va .nil (-2) 0 .plain

/-- The expansion at `a + (-2)` writes byte 1 at `addressPlus(a + (-2), 1)`, the node with
`c = 255`. -/
theorem plain_writes_byte1 :
    accesses vB vEnv (Term.fillStores fM (Term.fillAddr fPlain) 0 fData) ⟨0, 15, 1, .write, 255⟩ := by
  simp only [fData, Term.fillStores, accesses]
  have ha : Term.fillAddr fPlain (0 + 1) = .index va .nil 255 0 .plain := by
    simp [Term.fillAddr, addressPlus, withByteOffset, flagged, fPlain]
  refine Or.inr (Or.inl (Or.inl ⟨(⟨0, .bv 0, fun _ => 0⟩ : PView 8).addNode .nil 255 0 .plain,
    ?_, ?_⟩)) <;> rw [ha]
  · simp [sel, view, va, vB]
  · simp [PView.addNode, Indices.integerSum, va, vEnv, Term.eval, Value.addr_add, Indices.eval]

/-- **Control for `mfill_expand_reading`**: at the unflagged node `a + (-2)` (`c < 0`) the
byte-1 write reads offset `255`, outside the fill's span `[-2, 1)`; the expansion keeps the
provenance (`mfill_expand_prov`) but not the reading. -/
theorem expand_reading_needs_plain_bound :
    ¬ ReadingPreserving vB (fun _ => True) (.mfill fM fPlain fData)
      (Term.fillStores fM (Term.fillAddr fPlain) 0 fData) := by
  intro h
  obtain ⟨y, hy, -, -, hw⟩ := h vEnv trivial _ plain_writes_byte1
  simp only [accesses, fM, fPlain, va, accessesIdx] at hy
  rcases hy with ⟨v, hv, rfl⟩ | hy | hy | hy
  · simp [sel, view, vB] at hv
    subst hv
    simp [PView.addNode, Indices.integerSum, fData] at hw
  all_goals exact hy

/-- Byte 0 of the expansion is stored at the destination itself. -/
example (d : Term 8 .ptr) : Term.fillAddr d 0 = d := by simp [Term.fillAddr]

/-- The unflagged node `a + 254`. -/
def fHigh : Term 8 .ptr := .index va .nil 254 0 .plain

theorem high_writes_byte2 :
    accesses vB vEnv (Term.fillStores fM (Term.fillAddr fHigh) 0 fData) ⟨0, 16, 1, .write, 0⟩ := by
  simp only [fData, Term.fillStores, accesses]
  have ha : Term.fillAddr fHigh (0 + 1 + 1) = .index va .nil 0 0 .plain := by
    simp [Term.fillAddr, addressPlus, withByteOffset, flagged, fHigh]
  refine Or.inl ⟨(⟨0, .bv 0, fun _ => 0⟩ : PView 8).addNode .nil 0 0 .plain, ?_, ?_⟩ <;> rw [ha]
  · simp [sel, view, va, vB]
  · simp [PView.addNode, Indices.integerSum, va, vEnv, Term.eval, Value.addr_add, Indices.eval]

/-- **Control for `mfill_expand_reading`, `c + data.length ≤ 2 ^ n`**: at `a + 254` byte 2
reads offset `0`, outside the fill's span `[254, 257)`. -/
theorem expand_reading_needs_plain_end :
    ¬ ReadingPreserving vB (fun _ => True) (.mfill fM fHigh fData)
      (Term.fillStores fM (Term.fillAddr fHigh) 0 fData) := by
  intro h
  obtain ⟨y, hy, -, hw, -⟩ := h vEnv trivial _ high_writes_byte2
  simp only [accesses, fM, fHigh, va, accessesIdx] at hy
  rcases hy with ⟨v, hv, rfl⟩ | hy | hy | hy
  · simp [sel, view, vB] at hv
    subst hv
    simp [PView.addNode, Indices.integerSum] at hw
  all_goals exact hy

/-- A 2-bit environment: pointer variable 0 at address 0. -/
def env2 : Environment 2
  | .bool, _ => false
  | .bv w, _ => BitVec.ofNat w 0
  | .ptr, _ => fromRaw 0
  | .memory, _ => fun _ => 0

def m2 : Term 2 .memory := .var .memory 0
/-- The promised node `a + 0` at n = 2. -/
def d2 : Term 2 .ptr := .index (.var .ptr 0) .nil 0 0 .nusw

theorem wide_writes_byte2 :
    accesses vB env2 (Term.fillStores m2 (Term.fillAddr d2) 0 fData) ⟨0, 2, 1, .write, -2⟩ := by
  simp only [fData, Term.fillStores, accesses]
  have ha : Term.fillAddr d2 (0 + 1 + 1) = .index (.var .ptr 0) .nil 0 (-2) .nusw := by
    simp [Term.fillAddr, addressPlus, withByteOffset, flagged, d2]
  refine Or.inl ⟨(⟨0, .bv 0, fun _ => 0⟩ : PView 2).addNode .nil 0 (-2) .nusw, ?_, ?_⟩ <;> rw [ha]
  · simp [sel, view, vB]
  · simp [PView.addNode, Indices.integerSum, env2, Term.eval, Value.addr_add, Indices.eval]

/-- **Control for `mfill_expand_reading`, `2 * data.length ≤ 2 ^ n`**: at n = 2 a 3-byte fill
at a promised node stores byte 2 at `K = signed(2) = -2`, outside the fill's span `[0, 3)`;
the op verifier allows it (`3 < 2 ^ 2`). -/
theorem expand_reading_needs_half_bound :
    ¬ ReadingPreserving vB (fun _ => True) (.mfill m2 d2 fData)
      (Term.fillStores m2 (Term.fillAddr d2) 0 fData) := by
  intro h
  obtain ⟨y, hy, -, hw, -⟩ := h env2 trivial _ wide_writes_byte2
  simp only [accesses, m2, d2, accessesIdx] at hy
  rcases hy with ⟨v, hv, rfl⟩ | hy | hy | hy
  · simp [sel, view, vB] at hv
    subst hv
    simp [PView.addNode, Indices.integerSum] at hw
  all_goals exact hy

/-! ### `row.mfill-split`

* Witness: a read at `ite c (a + 1) (b + 5)` of a fill at `ite c (a + 0) (b + 0)`, split as
  the C++ splits it (both ites share `c`): on `c` the pair `(a + 0, a + 1)` hits data byte 1,
  otherwise the pair `(b + 0, b + 5)` skips to the read below at the whole read address.
  `mfill_split_reading` applies with no side condition.
* Control: a read below at the fill's destination `a + 0` makes the access
  `(a, 16, 1, read, 0)`, which no access of the original read at `a + 5` contains. -/

/-- The promised node `b + 0` (pointer variable 1). -/
def fDstB : Term 8 .ptr := .index vb .nil 0 0 .nusw
/-- The promised node `a + 1`. -/
def fReadA : Term 8 .ptr := .index va .nil 0 1 .nusw
/-- The promised node `b + 5`. -/
def fReadB : Term 8 .ptr := .index vb .nil 0 5 .nusw
def fCond : Term 8 .bool := .var .bool 0

/-- **Witness for `mfill_split_reading`**: the C++ result of the split keeps the reading. -/
theorem mfill_split_reading_witness :
    ReadingPreserving vB (fun _ => True)
      (.select (.mfill fM (.ite fCond fDst fDstB) fData) (.ite fCond fReadA fReadB))
      (.ite fCond (.bv 2) (.select fM (.ite fCond fReadA fReadB))) :=
  mfill_split_reading fData (.both (.hit 2) .skip)

/-- The promised node `a + 5`. -/
def fRead5 : Term 8 .ptr := .index va .nil 0 5 .nusw

/-- A read below at the fill's destination `a + 0` reads `(a, 16, 1, read, 0)`. -/
theorem below_at_dst_reads :
    accesses vB vEnv (.select fM fDst) ⟨0, 16, 1, .read, 0⟩ := by
  refine Or.inl ⟨(⟨0, .bv 0, fun _ => 0⟩ : PView 8).addNode .nil 0 0 .nusw, ?_, ?_⟩
  · simp [sel, view, fDst, va, vB]
  · simp [PView.addNode, Indices.integerSum, fDst, va, vEnv, Term.eval, Value.addr_add,
      Indices.eval]

/-- **Control for `FillLeafTree`**: a read below at the fill's destination `a + 0` does not
keep the reading of a read at `a + 5`. Its read at offset `0` lies in no read of the
original, whose only read is at offset `5`. This pins the address of the skip leaf. -/
theorem split_skip_needs_read_address :
    ¬ ReadingPreserving vB (fun _ => True) (.select (.mfill fM fDst fData) fRead5)
      (.select fM fDst) := by
  intro h
  obtain ⟨y, hy, ⟨-, hk, -⟩, hlo, -⟩ := h vEnv trivial _ below_at_dst_reads
  simp only [accesses, fM, fDst, fRead5, va, accessesIdx] at hy
  rcases hy with ⟨v, hv, rfl⟩ | (⟨v, hv, rfl⟩ | hy | hy) | hy
  · simp [sel, view, vB] at hv
    subst hv
    simp [PView.addNode, Indices.integerSum] at hlo
  · simp at hk
  all_goals simp_all

end SeaM.Pointer.MemFillReadingExamples
