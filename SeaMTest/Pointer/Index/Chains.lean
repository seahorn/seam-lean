-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.Chains
import SeaM.Pointer.Index.Normalization

namespace SeaM.Pointer.IndexChainExamples

def root : Term 8 .ptr := .fromBits (.bv 0)
def first : Term 8 .ptr := .index root .nil 120 0 .nusw
def second : Term 8 .ptr := .index first .nil 120 0 .nusw

theorem first_promise (ρ : Environment 8) : IndexPromise root .nil 120 .nusw ρ := by
  constructor <;> simp [root, Indices.productsFit, indexFits, Indices.integerSum,
    Term.eval, fromRaw, Value.addr]

theorem second_promise (ρ : Environment 8) : IndexPromise first .nil 120 .nusw ρ := by
  constructor <;> simp [first, root, Indices.productsFit, indexFits, Indices.integerSum,
    Term.eval, Indices.eval, fromRaw, Value.addr, Value.add]

theorem two_steps : IndexChain (fun _ => True) root second (fun _ => 240) := by
  exact .step .nil 120 .nusw
    (.step .nil 120 .nusw .root (fun ρ _ => first_promise ρ))
    (fun ρ _ => second_promise ρ)

theorem composed_address (ρ : Environment 8) :
    ((second.eval ρ).addr.toNat : Int) = 240 := by
  simpa [root, Term.eval, fromRaw, Value.addr] using two_steps.exact_address ρ trivial

/-- Folding the sum into a new signed promised node would assert a false P2. -/
theorem folded_promise_invalid (ρ : Environment 8) :
    ¬ IndexPromise root .nil 240 .nusw ρ := by
  intro h
  have ht := h.total
  simp [indexFits, Indices.integerSum] at ht

/-- An environment with every pointer at address 0. -/
def env0 : Environment 8
  | .bool, _ => false
  | .bv _, _ => 0
  | .ptr, _ => fromRaw 0
  | .memory, _ => fun _ => 0

/-- `ptrindex.cancel-neg` needs one stride for `x` and `0 - x`
(`IndexNormalization.index_cancel_neg`): with `x = 1`, the pairs `(x, 1)` and
`(0 - x, 2)` add `1 - 2 = 255` at n = 8, so dropping them moves the address. -/
theorem cancelNeg_stride_needed :
    ¬ Term.ObsEquiv (fun _ => True)
      (.index root (.cons (.bv 1) 1 (.cons (.sub (.bv 0) (.bv 1)) 2 .nil)) 0 0 .plain)
      (.index root .nil 0 0 .plain) := by
  intro h
  have := h env0 trivial
  revert this
  decide

end SeaM.Pointer.IndexChainExamples
