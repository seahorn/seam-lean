-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.PromiseReading

/-!
Negative control: `ptrindex.absorb-k` is not `PromisePreserving`.

sea-mlir cfe9cc3, include/sea/Expr/SeaMRules.hh:944-958 (`ptrindex.absorb-k`)
rewrites an unflagged constant-only node over a flagged node into the flagged
node with a new `K`. The original read reads the outer, unflagged node, so it
reads no promise. The rewritten read reads the inner node's promise. Below the
inner node is `250 + 10` in 8 bits, so its P3 fails, and the rewrite makes the
read claim a promise the read did not make. The promise holds when the
program executed the inner node on that path; that is a program fact, not
something the read's local reading shows.
-/

namespace SeaM.Pointer.PromiseReadingExamples

def env : Environment 8
  | .bool, _ => false
  | .bv w, _ => BitVec.ofNat w 0
  | .ptr, _ => fromRaw 0
  | .memory, _ => fun _ => 0

def base : Term 8 .ptr := .fromBits (.bv 250)
def inner : Term 8 .ptr := .index base .nil 10 0 .nusw
def outer : Term 8 .ptr := .index inner .nil 1 0 .plain
def absorbed : Term 8 .ptr := .index base .nil 10 1 .nusw

/-- The modelled `absorbK` fires on `outer` and yields `absorbed`. -/
theorem absorbK_fires : ViewRewrites.absorbK outer = some absorbed := by
  simp only [ViewRewrites.absorbK, outer, inner, absorbed, ViewRewrites.flagged, ite_true]
  rfl

/-- The inner node's promise is false in `env`: `250 + 10` exceeds 8 bits. -/
theorem inner_promise_false : ¬ IndexPromise base .nil 10 .nusw env := by
  intro h
  have ha := h.address.2
  simp [base, Term.eval, Indices.integerSum] at ha

/-- absorb-k breaks the obligation: `outer` reads no promise, `absorbed`
reads the false promise of `inner`. -/
theorem absorbK_not_preserving : ¬ PromisePreserving outer absorbed := by
  intro h
  have hr := h env (by simp [outer])
  simp only [absorbed, Term.promiseHolds_index] at hr
  exact inner_promise_false (hr (by decide))

end SeaM.Pointer.PromiseReadingExamples
