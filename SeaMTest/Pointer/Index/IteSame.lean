-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.Stride
import SeaM.Pointer.Index.Guards
import SeaM.Pointer.Decide.Witnesses
import SeaM.Pointer.Index.PromiseReading

/-!
Negative control: `ite.same` followed by R-STRIDE, as sea-mlir 5d4c546 fired it.

At sea-mlir 5d4c546, include/sea/Expr/SeaMRules.hh:4735-4738 (`ite.same`)
rewrote `ite(c, t, e)` to `t` when `sameAddr(t, e)`. At cfe9cc3
(`SeaMRules.hh:5147-5153`) it keeps a branch only when `samePromise` agrees;
the controls at the end show that it keeps the plain branch on both terms
below. The citations that follow are at cfe9cc3, where that code is unchanged.
`sameAddr`
(:676-705) compares `canon` forms (:716-), which read every node under the
unflagged operator, and flat forms (`m_cmpOld`, :380-381). So
`ite(c, a[3x] nusw, a[3x])` becomes the flagged node, and the read's
ptr-index premise (`accessPtrIndexPremise`, :1057-) becomes P3 of that node on
both paths. `strideApartEntry` (:996-) then skips the entry `a + 1`.

The value equation is valid (`Term.index_flags_equal`). The premise moves:
on the path that selects the plain node, no promise is made, and P3 of the
flagged node is false there. Below, `x` is a variable (a numeral index would
be folded into `c` by `ptrIndex`, :866-897, which drops the flag when `c` does
not fit), and `env` gives it the bits 171 (`x = -85`), `a = 16`, `n = 8`: the
plain node is at `16 - 255 = 17 = a + 1` (mod 256), the entry's cell.
`ite_same_fires` and `stride_fires` show that the modelled matchers fire on
these terms.
-/

namespace SeaM.Pointer.IteSameExamples

def env : Environment 8
  | .bool, _ => false
  | .bv w, 1 => BitVec.ofNat w 171
  | .bv w, _ => BitVec.ofNat w 0
  | .ptr, _ => fromRaw 0
  | .memory, _ => fun _ => 0

def base : Term 8 .ptr := .fromBits (.bv 16)
def xs : Indices 8 := .cons (.var (.bv 8) 1) 3 .nil
def cond : Term 8 .bool := .var .bool 0
def flagged : Term 8 .ptr := .index base xs 0 0 .nusw
def plain : Term 8 .ptr := .index base xs 0 0 .plain
def mem : Term 8 .memory := .constMem (.bv 0)

/-- `ite.same` fires: the modelled `canon` (`canonNode` reads the node under
the unflagged operator) equates the two branches, so `sameAddr` answers
"same" for any equality tests, numbering and normalizer. -/
theorem ite_same_fires [∀ s, DecidableEq (Term 8 s)] [DecidableEq (MapExpr 8 (.bv 8))]
    (key : Term 8 (.bv 8) → Nat) (norm : MapExpr 8 (.bv 8) → MapExpr 8 (.bv 8)) :
    flagged.canon key = plain.canon key ∧ sameAddr key norm flagged plain = true := by
  have h : flagged.canon key = plain.canon key := rfl
  refine ⟨h, ?_⟩
  simp [sameAddr, h]

/-- R-STRIDE fires on the rewritten address (the flagged node) for the entry
`o = 1`: the leaf is flagged, over the base, `g = 3` and `3 ∤ 1`; `K = 0`, so
no A-NOWRAP is recorded. Any key, any sound base test (`ptrCodeEq`). -/
theorem stride_fires {κ : Type} [DecidableEq κ] (key : Term 8 (.bv 8) → κ)
    (maxLeaves : Nat) (hm : 1 ≤ maxLeaves) (ap : Bool) :
    strideApartEntry key ptrCodeEq maxLeaves ap base 16 16 1 (.leaf flagged) = some false := by
  have : ¬ maxLeaves < 1 := by omega
  simp [strideApartEntry, strideLeaf, ATree.leaves, flagged, xs, Indices.isNil, ptrCodeEq_self,
    collectCoef, addCoef, coefGcd, this]

/-- The value step of `ite.same` holds: both branches have one address. -/
theorem ite_same_value :
    Term.ObsEquiv (fun _ => True) (.ite cond flagged plain) flagged := by
  intro ρ _
  cases hc : cond.eval ρ <;> simp [observe, Term.eval, hc, flagged, plain]

/-- The program's premise at the read (a leaf's promise under its guard; a
plain leaf promises nothing) holds in `env`: `cond` is false there. -/
theorem guarded_premise_holds :
    (if cond.eval env then IndexPromise base xs 0 .nusw env else True) := by
  simp [cond, env, Term.eval]

/-- The premise after `ite.same`, P3 of the flagged node, is false in `env`:
`3 * -85 = -255` does not fit 8 signed bits. -/
theorem rewritten_premise_false : ¬ IndexPromise base xs 0 .nusw env := by
  intro h
  have hp := h.products.1
  simp [env, indexFits, indexInteger, Term.eval] at hp

/-- The plain node is the entry's cell `a + 1`; 3 does not divide 1. -/
theorem plain_at_entry :
    (plain.eval env).addr = (base.eval env).addr + BitVec.ofInt 8 1 ∧
      ¬ (3 : Int) ∣ 1 - 0 - 0 := by
  constructor
  · decide
  · decide

/-- The composed firing (ite.same, then the stride skip of entry 1) changes the
read under the program's premise: the C++ firing is wrong here. -/
theorem ite_same_then_stride_wrong :
    ¬ Term.ObsEquiv
      (fun ρ => if cond.eval ρ then IndexPromise base xs 0 .nusw ρ else True)
      (.select (.smap mem base (.cons 1 (.bv 7) .nil)) (.ite cond flagged plain))
      (.select (.smap mem base .nil) (.ite cond flagged plain)) := by
  intro h
  have := h env guarded_premise_holds
  revert this
  decide

/-! The mod-2^n fold variant (`cmp.refl-erase`): `flat` (:641-652) folds
c = -1 to 255 (:628), so a flagged node with c = -1 and the plain sum
`a + 3x + 255` (an `addr.add`, modelled as a plain node with integer c = 255)
have one flat form. `ite.same` keeps the flagged node. -/

def flaggedNeg : Term 8 .ptr := .index base xs (-1) 0 .nusw
def plainSum : Term 8 .ptr := .index base xs 255 0 .plain

theorem fold_value :
    Term.ObsEquiv (fun _ => True) (.ite cond plainSum flaggedNeg) flaggedNeg := by
  intro ρ _
  cases hc : cond.eval ρ <;> simp [observe, Term.eval, hc, flaggedNeg, plainSum]
  all_goals
    simp [Value.addr_add]
    rw [show (BitVec.ofInt 8 255 : BitVec 8) = BitVec.ofInt 8 (-1) by decide]

theorem fold_rewritten_premise_false : ¬ IndexPromise base xs (-1) .nusw env := by
  intro h
  have hp := h.products.1
  simp [env, indexFits, indexInteger, Term.eval] at hp

/-- Entries 0 and 1 (3 divides neither 0 + 1 nor 1 + 1); the plain sum is at
`a + 0` in `env`, where the guard `!cond` selects it. Under the program's
premise (the selected plain sum promises nothing) the composed firing is
wrong. -/
theorem fold_then_stride_wrong :
    ¬ Term.ObsEquiv
      (fun ρ => if (Term.ite cond (.bool false) (.bool true) : Term 8 .bool).eval ρ then True
        else IndexPromise base xs (-1) .nusw ρ)
      (.select (.smap mem base (.cons 0 (.bv 7) (.cons 1 (.bv 7) .nil)))
        (.ite (.ite cond (.bool false) (.bool true)) plainSum flaggedNeg))
      (.select (.smap mem base .nil)
        (.ite (.ite cond (.bool false) (.bool true)) plainSum flaggedNeg)) := by
  intro h
  have := h env (by simp [cond, env, Term.eval])
  revert this
  decide

/-! ## The firing breaks the promise obligation

The program's premise above is the promise reading of the address
(`Term.promiseHolds`, the C++ `accessPtrIndexPremise`). `ite.same` keeps the
flagged branch, so on the path that selects the plain branch the rewritten
address reads a promise the program did not make: the firing is not
`PromisePreserving`. The C++ `sameAddr` does not compare flags; with agreeing
branches the rule preserves the reading (`SeaM.Pointer.ite_same_index_promise`). -/

/-- The program's premise used above is exactly the promise reading of the
address `ite(cond, flagged, plain)`. -/
theorem guarded_premise_is_reading (ρ : Environment 8) :
    (Term.ite cond flagged plain).promiseHolds ρ ↔
      (if cond.eval ρ then IndexPromise base xs 0 .nusw ρ else True) := by
  cases hc : cond.eval ρ <;> simp [hc, flagged, plain]

/-- `ite.same` on this address is not `PromisePreserving`: in `env` the
original reads no promise, and the kept node's promise is false. -/
theorem ite_same_not_preserving : ¬ PromisePreserving (Term.ite cond flagged plain) flagged := by
  intro h
  have hr := h env ((guarded_premise_is_reading env).mpr guarded_premise_holds)
  exact rewritten_premise_false (by simpa [flagged] using hr)

/-- `env` with `cond` true, so that the plain branch of
`ite(cond, plainSum, flaggedNeg)` is selected. -/
def envTrue : Environment 8
  | .bool, _ => true
  | s, k => env s k

/-- The fold variant is not `PromisePreserving` either: where `cond` holds,
the original selects the plain sum, and the kept node `flaggedNeg` promises
`3 * -85 - 1` fits 8 signed bits, which is false. -/
theorem fold_not_preserving : ¬ PromisePreserving (Term.ite cond plainSum flaggedNeg) flaggedNeg := by
  intro h
  have hr := h envTrue (by simp [cond, envTrue, Term.eval, plainSum])
  simp only [flaggedNeg, Term.promiseHolds_index] at hr
  have hp := (hr (by decide)).products.1
  simp [envTrue, env, indexFits, indexInteger, Term.eval] at hp

/-! ## At sea-mlir cfe9cc3: `samePromise` keeps the plain branch

`samePromise(t, e)` (`SeaMRules.hh:5086-5120`) keeps a branch with no promise.
On `ite(cond, flagged, plain)` it keeps `plain`, never `flagged`; on the fold
variant `ite(cond, plainSum, flaggedNeg)` it keeps `plainSum`. Each kept
branch preserves the promise reading (`SeaM.Pointer.ite_same_samePromise`),
so R-STRIDE reads no promise the program did not make. -/

theorem ab_keeps_plain : SamePromise flagged plain plain := .elseFree _ rfl

theorem ab_not_flagged : ¬ SamePromise flagged plain flagged := by
  intro h
  cases h with
  | thenFree _ ht => exact Bool.false_ne_true ht

theorem ab_preserving : PromisePreserving (Term.ite cond flagged plain) plain :=
  ite_same_samePromise cond ab_keeps_plain

theorem ab_fold_keeps_plain : SamePromise plainSum flaggedNeg plainSum := .thenFree _ rfl

theorem ab_fold_not_flagged : ¬ SamePromise plainSum flaggedNeg flaggedNeg := by
  intro h
  cases h with
  | elseFree _ he => exact Bool.false_ne_true he

end SeaM.Pointer.IteSameExamples
