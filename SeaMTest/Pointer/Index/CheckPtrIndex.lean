-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.Stride
import SeaM.Pointer.Index.Guards
import SeaM.Pointer.Decide.Witnesses

/-!
Negative control: the GEP-promise discharge job does not reach every promise
the stride rule consumes.

sea-mlir cfe9cc3. The job (lib/Transforms/CheckPtrIndex.cpp:107-152,
217-231) asserts, before each load / store / memset / memmove, the promise
P1-P3 (:154-215) of every flagged `sea.ptr.index` on the def chain of the
access address: the GEP itself, its base, the base of a `ptr.add` /
`addr.add`, and both operands of a `sea.select` under the select's
condition. The walk stops at every other definition. At a block argument it
sets a flag and warns (`check-ptr-index.phi`, :256-259); at a load, an
`addr.from_bits`, or any other op it does not follow it warns at that def
(`check-ptr-index.not-followed`, :139-151; silent at sea-mlir 5d4c546); at a
fresh object, null or a nondeterministic pointer it stops silently. The
warnings name the gap; the job still asserts nothing past it.

The rule side consumes the promise of every flagged leaf of the read's
address term, under the term's ite guards (`accessPtrIndexPremise`,
include/sea/Expr/SeaMRules.hh:1052-1084; R-STRIDE, :996-1041). In that term a
block argument is the incoming value (an ite over the path conditions at a
join) and a loaded pointer is the stored one once the read-over-write
resolves. So a GEP reaching the access through a phi or through memory is
consumed but not checked.

`Chain` is only the shape of a def chain that this control needs: `discharged`
is what the job asserts, `consumed` what the rule uses. On a chain the job
follows the two agree exactly (`discharged_iff_consumed`); through a block
argument or memory the job asserts nothing and the stride skip is wrong.
The numbers are those of the IteSame control: `x` a variable (a numeral index
would be folded by `ptrIndex`, SeaMRules.hh:866-897, dropping the flag) with the
bits 171 in `env` (`x = -85`), `a = 16`, `n = 8`, stride 3; the node is at
`16 - 255 = 17 = a + 1`, the entry's cell. `stride_fires` shows that the
modelled R-STRIDE fires on the read's address.
-/

namespace SeaM.Pointer.CheckPtrIndexExamples

def env : Environment 8
  | .bool, _ => false
  | .bv w, 1 => BitVec.ofNat w 171
  | .bv w, _ => BitVec.ofNat w 0
  | .ptr, _ => fromRaw 0
  | .memory, _ => fun _ => 0

def base : Term 8 .ptr := .fromBits (.bv 16)
def xs : Indices 8 := .cons (.var (.bv 8) 1) 3 .nil
def mem : Term 8 .memory := .constMem (.bv 0)

/-- How the address of an access is defined in the program. -/
inductive Chain where
  /-- the GEP `base[3x] + 0` with flag `f` -/
  | gep (f : IndexFlag)
  /-- `sea.select c, t, e` -/
  | select (c : Term 8 .bool) (t e : Chain)
  /-- a block argument, on the edge that brings `incoming` -/
  | blockArg (incoming : Chain)
  /-- stored to memory and loaded back (or `addr.to_bits` / `addr.from_bits`) -/
  | viaMemory (stored : Chain)

/-- The address term the VC builds: a block argument and a pointer read back
are the incoming / stored value. -/
def Chain.term : Chain → Term 8 .ptr
  | .gep f => .index base xs 0 0 f
  | .select c t e => .ite c t.term e.term
  | .blockArg i => i.term
  | .viaMemory s => s.term

/-- A flagged GEP's promise; an unflagged one promises nothing. -/
def gepPromise (f : IndexFlag) (ρ : Environment 8) : Prop :=
  match f with
  | .plain => True
  | f => IndexPromise base xs 0 f ρ

/-- What sea-check-ptr-index asserts at the access (CheckPtrIndex.cpp:108-152,
222-230): a select guards each operand by its condition; the walk stops at a
block argument and at a load. -/
def Chain.discharged : Chain → Environment 8 → Prop
  | .gep f, ρ => gepPromise f ρ
  | .select c t e, ρ => (c.eval ρ = true → t.discharged ρ) ∧ (c.eval ρ = false → e.discharged ρ)
  | .blockArg _, _ => True
  | .viaMemory _, _ => True

/-- What a firing at the read uses (accessPtrIndexPremise, SeaMRules.hh:1052-1084):
the promise of each flagged leaf of the address term, under its ite guard. -/
def Chain.consumed : Chain → Environment 8 → Prop
  | .gep f, ρ => gepPromise f ρ
  | .select c t e, ρ => (c.eval ρ = true → t.consumed ρ) ∧ (c.eval ρ = false → e.consumed ρ)
  | .blockArg i, ρ => i.consumed ρ
  | .viaMemory s, ρ => s.consumed ρ

/-- The chains the job walks to the end: GEPs under selects. -/
def Chain.followed : Chain → Bool
  | .gep _ => true
  | .select _ t e => t.followed && e.followed
  | .blockArg _ => false
  | .viaMemory _ => false

/-- Where the job follows the chain, its assertion is exactly the consumed
premise, guard for guard (path-sensitive as the premise is). -/
theorem discharged_iff_consumed (ch : Chain) (h : ch.followed = true) (ρ : Environment 8) :
    ch.discharged ρ ↔ ch.consumed ρ := by
  induction ch with
  | gep f => rfl
  | select c t e iht ihe =>
      simp only [Chain.followed, Bool.and_eq_true] at h
      simp only [Chain.discharged, Chain.consumed, iht h.1, ihe h.2]
  | blockArg _ _ => simp [Chain.followed] at h
  | viaMemory _ _ => simp [Chain.followed] at h

/-- The nusw promise of `base[3x]` is false in `env`: `3 * -85 = -255` does not
fit 8 signed bits (P1). -/
theorem promise_false : ¬ IndexPromise base xs 0 .nusw env := by
  intro h
  have hp := h.products.1
  simp [env, indexFits, indexInteger, Term.eval] at hp

/-- R-STRIDE fires on the address term of the read (the GEP, through the block
argument or memory alike) for the entry `o = 1`: flagged, over the base,
`g = 3`, `3 ∤ 1`, `K = 0`. Any key, any sound base test (`ptrCodeEq`). -/
theorem stride_fires {κ : Type} [DecidableEq κ] (key : Term 8 (.bv 8) → κ)
    (maxLeaves : Nat) (hm : 1 ≤ maxLeaves) (ap : Bool) :
    strideApartEntry key ptrCodeEq maxLeaves ap base 16 16 1
      (.leaf (Chain.blockArg (.gep .nusw)).term) = some false ∧
    strideApartEntry key ptrCodeEq maxLeaves ap base 16 16 1
      (.leaf (Chain.viaMemory (.gep .nusw)).term) = some false := by
  have : ¬ maxLeaves < 1 := by omega
  constructor <;>
  simp [strideApartEntry, strideLeaf, ATree.leaves, Chain.term, xs, Indices.isNil, ptrCodeEq_self,
    collectCoef, addCoef, coefGcd, this]

/-- Through a block argument the job asserts nothing, the rule consumes the
broken promise. -/
theorem blockArg_unchecked :
    (Chain.blockArg (.gep .nusw)).discharged env ∧
      ¬ (Chain.blockArg (.gep .nusw)).consumed env :=
  ⟨trivial, promise_false⟩

/-- The same through memory (a stored GEP loaded back). -/
theorem viaMemory_unchecked :
    (Chain.viaMemory (.gep .nusw)).discharged env ∧
      ¬ (Chain.viaMemory (.gep .nusw)).consumed env :=
  ⟨trivial, promise_false⟩

/-- R-STRIDE skips the entry `a + 1` (3 does not divide 1) for the read at a
GEP that reached it through a block argument. Under what the job discharges
the skip is wrong: the read is at `a + 1` in `env`. -/
theorem blockArg_then_stride_wrong :
    ¬ Term.ObsEquiv (Chain.blockArg (.gep .nusw)).discharged
      (.select (.smap mem base (.cons 1 (.bv 7) .nil)) (Chain.blockArg (.gep .nusw)).term)
      (.select (.smap mem base .nil) (Chain.blockArg (.gep .nusw)).term) := by
  intro h
  have := h env trivial
  revert this
  decide

/-- The same for a GEP stored to memory and loaded back. -/
theorem viaMemory_then_stride_wrong :
    ¬ Term.ObsEquiv (Chain.viaMemory (.gep .nusw)).discharged
      (.select (.smap mem base (.cons 1 (.bv 7) .nil)) (Chain.viaMemory (.gep .nusw)).term)
      (.select (.smap mem base .nil) (Chain.viaMemory (.gep .nusw)).term) := by
  intro h
  have := h env trivial
  revert this
  decide

/-- Control: with the GEP as the address (followed), the discharged statement is
the promise and the skip is the proved `Term.smap_stride_skip_promised`. -/
theorem gep_stride_sound :
    Term.ObsEquiv (fun ρ => (Chain.gep .nusw).discharged ρ ∧
        (0 ≤ ((base.eval ρ).addr.toNat : Int) + 1 ∧
          ((base.eval ρ).addr.toNat : Int) + 1 < (2^8 : Nat)) ∧
        (3 : Int) ∣ xs.integerSum .nusw ρ)
      (.select (.smap mem base (.cons 1 (.bv 7) .nil)) (Chain.gep .nusw).term)
      (.select (.smap mem base .nil) (Chain.gep .nusw).term) :=
  Term.smap_stride_skip_promised mem base xs 0 1 3 .nusw (.bv 7) .nil (by decide)

end SeaM.Pointer.CheckPtrIndexExamples
