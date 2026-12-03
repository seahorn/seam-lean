-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.ParentBounds
import SeaMTest.Pointer.Index.Stride

namespace SeaM.Pointer.ParentBoundExamples
open StrideExamples

def allSpace : Obj 8 := ⟨0, 256⟩
def whole : Width 8 := ⟨256, by decide, by decide⟩
def byte : Width 8 := ⟨1, by decide, by decide⟩
def zero : Term 8 .ptr := .fromBits (.bv 0)

/-- The last byte fits even when the parent occupies the entire address space. -/
theorem last_byte_bounds :
    0 ≤ indexAddress zero .nil 0 255 .nusw env ∧
      indexAddress zero .nil 0 255 .nusw env + 1 ≤ 256 := by
  apply index_derived_span_bounds allSpace (by unfold Obj.fits allSpace; decide) zero .nil 0 255 .nusw whole byte env
  · constructor <;> simp [zero, Indices.productsFit, indexFits, Indices.integerSum,
      Term.eval, fromRaw, Value.addr]
  · unfold rangeCond
    decide
  · decide

/-- The bridge supplies exactly the hfit consumed by span_in_space. -/
theorem parent_cells_linear {n : Nat} (o : Obj n) (a x : Address n) (w : Width n)
    (hf : o.fits) (hi : rangeCond o.base a o.size w.bytes) (hx : Span a w.bytes x) :
    a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + w.bytes :=
  span_in_space a x (o.rangeCond_end a w hf hi) hx

/-- Own-address A-INB does not establish an unwrapped integer lower bound.
The derived address -1 wraps to 255, still inside a full-space object.
Production rejects it because -1 is outside the layout interval [0,0]. -/
theorem modular_ainb_does_not_bound_negative_k :
    rangeCond allSpace.base ((Term.index zero .nil 0 (-1) .nusw).eval env).addr
      allSpace.size 1 ∧ ¬ (0 ≤ indexAddress zero .nil 0 (-1) .nusw env) := by
  unfold rangeCond
  decide

/-- Object fitness is necessary: modular A-INB alone can admit a wrapping span. -/
theorem no_end_bound_without_fits :
    ¬ (∀ (o : Obj 8) (a : Address 8), o.inBounds a 2 → a.toNat + 2 ≤ 256) := by
  intro h
  have he := h ⟨255, 2⟩ 255 (by unfold Obj.inBounds distance; decide)
  exact absurd he (by decide)

/-- Both bounds passed to the stride theorem come from parent containment. -/
theorem separated_parent_bytes :
    Separate ((Term.index zero .nil 0 254 .nusw).eval env).addr 1
      ((Term.index zero .nil 0 255 .nusw).eval env).addr 1 := by
  have hp : IndexPromise zero .nil 0 .nusw env := by
    constructor <;> simp [zero, Indices.productsFit, indexFits, Indices.integerSum,
      Term.eval, fromRaw, Value.addr]
  have hi : rangeCond allSpace.base ((Term.index zero .nil 0 0 .nusw).eval env).addr
      allSpace.size whole.bytes := by unfold rangeCond; decide
  have hx := index_derived_span_bounds allSpace (by unfold Obj.fits allSpace; decide)
    zero .nil 0 254 .nusw whole byte env hp hi (by decide)
  have hy := index_derived_span_bounds allSpace (by unfold Obj.fits allSpace; decide)
    zero .nil 0 255 .nusw whole byte env hp hi (by decide)
  exact index_spans_separate zero .nil .nil 0 254 0 255 256 .nusw .nusw
    byte byte env hx hy (by simp [Indices.integerSum])
    (by intro m; simp only [byte]; omega)

/-- Without K+r ≤ parentWidth, a derived span may cross the address boundary. -/
theorem subaccess_must_fit_parent :
    rangeCond (255 : Address 8)
      ((Term.index (.fromBits (.bv 255)) .nil 0 0 .nusw).eval env).addr 1 1 ∧
      ¬ (indexAddress (.fromBits (.bv 255)) .nil 0 1 .nusw env + 1 ≤ 256) := by
  unfold rangeCond
  decide

end SeaM.Pointer.ParentBoundExamples
