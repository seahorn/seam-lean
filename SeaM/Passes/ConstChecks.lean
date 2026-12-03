-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Passes.Program

/-! # Checks of a constant: the canonicalizer folds `FoldConstAssume` and `FoldConstAssert`

sea-mlir cfe9cc3, `lib/Dialect/Sea/SeaOps.cpp:273-350`. The canonicalizer
folds an `assume` or `assert` whose condition is a constant:

* `assume(1)` and `assert(1)` are erased (labels `canon.fold.assume-true`,
  `canon.fold.assert-true`);
* `assume(0)` ends its block in `sea.unreachable`; the rest of the block goes
  (`canon.fold.assume-false`);
* `assert(0)` stays and the block ends in `sea.halt` right after it; the rest
  of the block goes (`canon.fold.assert-false`).

The straight-line model of `SeaM.Passes.Program` has no checks of a constant
and no block ends. This file extends it (`CStmt`) with `assume b`,
`assert b`, `unreachable` and `halt`, and keeps every statement of the base
model (`CStmt.stmt`, `crun_stmts`). An execution is live until an
`assume false`, an `unreachable` or a `halt` stops it; a stopped execution
runs nothing more. A program fails if some execution reaches a false assert
(`CFails`); an assert after the execution stopped is not reached.

Each fold is proved on any prefix `P` (the block up to the check) and any rest
`Q` (the rest of the block):

* `fold_assume_true`, `fold_assert_true`: erasing the check leaves every final
  state unchanged;
* `fold_assume_false`: the final states equal those of `P ++ [unreachable]`,
  so the program fails exactly when `P` fails (`fails_assume_false_iff`);
* `fold_assert_false`: the assert outcome equals that of
  `P ++ [assert false, halt]`; and a prefix of plain statements reaches the
  assert, so the program fails (`fails_assert_false`).

Not modelled: the reach-site markers that replace an erased check under
`kKeepReachSitesAttr` (they encode nothing), and the region simplification
that erases the blocks the rest reached. The model also gives `unreachable`
and `halt` the same meaning for failures; the C++ tells them apart for the
VC's reachability of the block, which this model does not have. -/
namespace SeaM.Passes

open SeaM.Premises

/-- A statement of the extended model. -/
inductive CStmt where
  /-- A statement of the base model. -/
  | stmt (s : Stmt)
  /-- `sea.assume` of the constant `b`. -/
  | assume (b : Bool)
  /-- `sea.assert` of the constant `b`. -/
  | assert (b : Bool)
  /-- `sea.unreachable`: the execution blocks. -/
  | unreachable
  /-- `sea.halt`: the execution ends. -/
  | halt
  deriving DecidableEq, Repr

abbrev CProg := List CStmt

/-- A base state and whether the execution still runs. -/
structure CState (n : Nat) where
  st : State n
  live : Bool

def cstep {n : Nat} (R : Registry n) (h : Oracle n) (s : CStmt) (cs : CState n) : CState n :=
  if cs.live then
    match s with
    | .stmt s => { cs with st := step R h s cs.st }
    | .assume b => { cs with live := b }
    | .assert b => { cs with st := { cs.st with ok := cs.st.ok && b } }
    | .unreachable => { cs with live := false }
    | .halt => { cs with live := false }
  else cs

def crun {n : Nat} (R : Registry n) (h : Oracle n) : CProg → CState n → CState n
  | [], cs => cs
  | s :: P, cs => crun R h P (cstep R h s cs)

/-- Some execution reaches a false assert. -/
def CFails {n : Nat} (R : Registry n) (P : CProg) : Prop :=
  ∃ (m0 : Memory n) (h : Oracle n), (crun R h P ⟨State.init m0, true⟩).st.ok = false

theorem crun_append {n : Nat} (R : Registry n) (h : Oracle n) (P Q : CProg) (cs : CState n) :
    crun R h (P ++ Q) cs = crun R h Q (crun R h P cs) := by
  induction P generalizing cs with
  | nil => rfl
  | cons s P ih => exact ih _

/-- A stopped execution runs nothing more. -/
theorem crun_stopped {n : Nat} (R : Registry n) (h : Oracle n) (P : CProg) (cs : CState n)
    (hl : cs.live = false) : crun R h P cs = cs := by
  induction P with
  | nil => rfl
  | cons s P ih => simp only [crun, cstep, hl, Bool.false_eq_true, ite_false, ih]

/-- The base model embeds: a live run of plain statements is `run`. -/
theorem crun_stmts {n : Nat} (R : Registry n) (h : Oracle n) (P : Prog) (st : State n) :
    crun R h (P.map .stmt) ⟨st, true⟩ = ⟨run R h P st, true⟩ := by
  induction P generalizing st with
  | nil => rfl
  | cons s P ih => simp only [List.map_cons, crun, cstep, ite_true, run]; exact ih _

/-- No statement clears a failure. -/
theorem crun_ok_false {n : Nat} (R : Registry n) (h : Oracle n) (P : CProg) (cs : CState n)
    (hok : cs.st.ok = false) : (crun R h P cs).st.ok = false := by
  induction P generalizing cs with
  | nil => exact hok
  | cons s P ih =>
    apply ih
    unfold cstep
    split
    · cases s with
      | stmt s => cases s <;> simp [step, hok]
      | assert b => simp [hok]
      | _ => exact hok
    · exact hok

/-- **`canon.fold.assume-true`**: erasing `assume(1)` changes no final state. -/
theorem fold_assume_true {n : Nat} (R : Registry n) (h : Oracle n) (P Q : CProg)
    (cs : CState n) :
    crun R h (P ++ .assume true :: Q) cs = crun R h (P ++ Q) cs := by
  rw [crun_append, crun_append, crun]
  congr 1
  unfold cstep
  split
  · rename_i hl; simp only [← hl]
  · rfl

/-- **`canon.fold.assert-true`**: erasing `assert(1)` changes no final state. -/
theorem fold_assert_true {n : Nat} (R : Registry n) (h : Oracle n) (P Q : CProg)
    (cs : CState n) :
    crun R h (P ++ .assert true :: Q) cs = crun R h (P ++ Q) cs := by
  rw [crun_append, crun_append, crun]
  congr 1
  unfold cstep
  split <;> simp

/-- **`canon.fold.assume-false`**: `assume(0)` and the rest of the block have
the final states of `sea.unreachable` in its place. -/
theorem fold_assume_false {n : Nat} (R : Registry n) (h : Oracle n) (P Q : CProg)
    (cs : CState n) :
    crun R h (P ++ .assume false :: Q) cs = crun R h (P ++ [.unreachable]) cs := by
  rw [crun_append, crun_append, crun, crun, crun]
  unfold cstep
  split
  · exact crun_stopped R h Q _ rfl
  · rename_i hl; exact crun_stopped R h Q _ (by simpa using hl)

/-- After `assume(0)` nothing fails: the program fails exactly when the
prefix does. -/
theorem fails_assume_false_iff {n : Nat} (R : Registry n) (P Q : CProg) :
    CFails R (P ++ .assume false :: Q) ↔ CFails R P := by
  have hu : ∀ (h : Oracle n) (cs : CState n),
      (crun R h (P ++ .assume false :: Q) cs).st.ok = (crun R h P cs).st.ok := by
    intro h cs
    rw [fold_assume_false, crun_append]
    simp only [crun, cstep]
    split <;> rfl
  simp only [CFails, hu]

/-- **`canon.fold.assert-false`**: `assert(0)` with the rest of the block has
the assert outcome of `assert(0)` then `sea.halt`. -/
theorem fold_assert_false {n : Nat} (R : Registry n) (h : Oracle n) (P Q : CProg)
    (cs : CState n) :
    (crun R h (P ++ .assert false :: Q) cs).st.ok =
      (crun R h (P ++ [.assert false, .halt]) cs).st.ok := by
  rw [crun_append, crun_append, crun, crun, crun, crun]
  generalize crun R h P cs = c
  unfold cstep
  split
  · rename_i hl
    rw [crun_ok_false R h Q _ (by simp)]
    simp
  · rename_i hl
    rw [crun_stopped R h Q _ (by simpa using hl)]

/-- A prefix of plain statements reaches `assert(0)`: the program fails. -/
theorem fails_assert_false {n : Nat} (R : Registry n) (P : Prog) (Q : CProg) :
    CFails R (P.map .stmt ++ .assert false :: Q) := by
  refine ⟨fun _ => 0, fun _ _ => 0, ?_⟩
  rw [crun_append, crun_stmts, crun]
  apply crun_ok_false
  simp [cstep]

end SeaM.Passes
