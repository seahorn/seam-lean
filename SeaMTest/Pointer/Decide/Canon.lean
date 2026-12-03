-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Canon
import SeaM.Pointer.Decide.CancelSum

/-! Tests and negative controls for `sameAddr`'s canonical forms (`canon`,
`canonNode`) and for `cancelDiff` on bvadds (8-bit addresses). -/
namespace SeaM.Pointer.CanonExamples

open SeaM.Pointer

/-- A pointer variable and two index variables. -/
abbrev p : Term 8 .ptr := .var .ptr 0
abbrev x : Term 8 (.bv 8) := .var (.bv 8) 1
abbrev y : Term 8 (.bv 8) := .var (.bv 8) 2

/-- The node id order: the variable's name. -/
def key : Term 8 (.bv 8) → Nat
  | .var _ k => k
  | _ => 0

/-- A nusw node over a node: merged over the innermost base, the numeral index
folded (`3 + 1 + 4 * 2 = 12`), unflagged. -/
example : (Term.index (.index p .nil 3 0 .plain) (.cons (.bv 2#8) 4 .nil) 1 0 .nusw).canon key =
    .index p .nil 12 0 .plain := by with_unfolding_all rfl

/-- `c` is reduced mod `2^8`: `256` is 0, and the node with no pair left is its base. -/
example : (Term.index p (.cons (.bv 0#8) 5 .nil) 256 0 .plain).canon key = p := rfl

/-- A stride that is 0 mod `2^8` drops its pair. -/
example : (Term.index p (.cons x 256 .nil) 0 0 .nusw).canon key = p := rfl

/-- `K` is added into `c`: an expander's byte (`K = 1`) of `p + 7` is `p + 8`. -/
example : (Term.index p .nil 7 1 .nusw).canon key = (Term.index p .nil 8 0 .plain).canon key := rfl

/-- An environment: every pointer at address 0. -/
def ρ0 : Environment 8
  | .ptr, _ => fromRaw 0
  | .bool, _ => false
  | .bv _, _ => 0
  | .memory, _ => fun _ => 0

/-- **Negative control: the merge needs `K = 0` of the base** (`Canonical`).
`canonNode` reads the base node's constant, not its `K`
(`SeaMRules.hh:849-853`): on the non-canonical base `p + K 1` it returns `p`,
one byte off. `canon` never builds such a base (`Term.canon_canonical`). -/
theorem merge_needs_kzero :
    canonNode key (.index p .nil 0 1 .plain) .nil 0 0 = p ∧
      ((Term.index (.index p .nil 0 1 .plain) .nil 0 0 .plain).eval ρ0).addr ≠ (p.eval ρ0).addr :=
  ⟨rfl, by decide⟩

/-! ### `cancelDiff` on bvadds -/

/-- Atom equality by the variable's name. -/
def beq (a b : Atom 8) : Bool :=
  match a.t, b.t with
  | .var _ i, .var _ j => a.s == b.s && i == j
  | _, _ => false

/-- The flat form `addr(p) + 8` against the node `p + 8`: difference 0. -/
example : cancelDiffAny beq id 4 (Term.add (.addr p) (.bv 8#8)) (Term.index p .nil 8 0 .nusw) =
    some 0 := rfl

/-- The numerals are read unsigned and the difference reduced once:
`addr(p) + 250` against the nusw node `p + 2` is `248` (that is, `-8`). -/
example : cancelDiffAny beq id 4 (Term.add (.addr p) (.bv 250#8)) (Term.index p .nil 2 0 .nusw) =
    some 248 := rfl

/-- Neither side a bvadd nor a node: no answer (the C++ guard), even for equal terms. -/
example : cancelDiffAny beq id 4 (Term.addr p) (Term.toInt p) = none := rfl

end SeaM.Pointer.CanonExamples
