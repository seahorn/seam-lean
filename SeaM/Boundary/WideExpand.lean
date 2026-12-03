-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Syntax
import SeaM.Pointer.Decide.Overlap

/-! # The solver boundary: the width-term expansion as the C++ builds it

sea-mlir cfe9cc3, `include/sea/Expr/MemOps.hh` (`WideExpander`, `:220-384`) and
`include/sea/Expr/ExprOpPtr.hh:371-497` (`withByteOffset`, `addressPlus`,
`byteAddress`); the boundary drivers are `SeaMRewriter::solverTerm` and
`solverTermWords` (`include/sea/Expr/SeaMRules.hh:6756-6840`).

`compile` (`SeaM.Core.Syntax`) already expands `wselect`/`wstore` into byte
selects/stores at `a + k`. The C++ differs in two ways, both modelled here:

1. **The byte address.** Byte `k` of an access at `a` is `at(a, k)`
   (`MemOps.hh:335-349`): `byteAddress(a, k, maxOffsetLeaves)`, which pushes
   `k` into the leaves of an ite address when its spine has at most
   `maxOffsetLeaves` leaves (`ite(c, x, y) + k ~> ite(c, x + k, y + k)`),
   and otherwise `addressPlus(a, k)` (a `K`-node for a promised node, a
   folded constant for an unflagged one; its value is `a + k` by
   `SeaM.Pointer.ViewRewrites.addressPlus_addr`). `compileWith` is `compile`
   parametric in the address builder; any builder whose value is `a + k`
   gives the same meaning (`compileWith_correct`), and `byteAddress` is one
   (`eval_byteAddress`).
2. **Staged expansion.** `solverTermWords` first expands every width term
   except a `wselect` directly over an array constant
   (`keepOverArrayConstants`, `MemOps.hh:317-320`), lets InitialWords read
   those, and expands the rest later. `Expr.expandWideKeep` is the first
   stage; it preserves meaning (`eval_expandWideKeep`) and leaves only
   `wselect`s over memory variables (`keptOnly_expandWideKeep`), so the
   later "a width term is left" refusal (`SeaMRules.hh:6834-6837`) cannot
   fire after the second stage (`compile` has no width constructor).

The memo (DAG sharing) and the leaf cap counted over distinct nodes are not
modelled: the cap only chooses between two forms of the same value.

The erasure of a non-unit `IS_OVERLAP(p, w, q, r)` (`ExprOpPtr.hh:678-696`)
emits the numerals `w` and `r` at the address width, and `true` when one of
them is `2^n` or more; `circularOverlap_iff` proves the circular test exact for
`1 ≤ w, r`, `emittedOverlap_iff` states the reduced-numeral reading the solver
sees (exact when `w, r < 2^n`), and `emittedOverlapSat_iff` the whole erasure
(exact for every `1 ≤ w, r`). At sea-mlir 5d4c546 the erasure had no
saturation, so a width of `2^n` or more was read modulo `2^n`. The C++ only
builds unit widths today (`SeaMRules.hh:4247, 4251, 5437`). -/
namespace SeaM.Boundary
open SeaM

/-! ## The byte address -/

/-- `byteAddress`'s push: `k` added at every leaf of the ite spine. -/
def pushOffset {n : Nat} (k : Nat) : Target n (.bv n) → Target n (.bv n)
  | .ite c t e => .ite c (pushOffset k t) (pushOffset k e)
  | a => a.offset k

theorem eval_pushOffset {n : Nat} (k : Nat) (ρ : Env n) (a : Target n (.bv n)) :
    (pushOffset k a).eval ρ = offset (a.eval ρ) k := by
  induction a using pushOffset.induct with
  | case1 c t e iht ihe =>
      simp only [pushOffset, Target.eval, iht, ihe]; split <;> rfl
  | case2 a h =>
      rw [pushOffset.eq_2 k a h]; exact Target.eval_offset ρ a k

/-- Leaves of the ite spine (a tree count; the C++ counts distinct nodes). -/
def spineLeaves {n : Nat} : Target n (.bv n) → Nat
  | .ite _ t e => spineLeaves t + spineLeaves e
  | _ => 1

/-- `op::ptr::byteAddress(a, k, cap)` after erasure: `a` for `k = 0`
(`WideExpander::at`), the push when `a` is an ite whose spine fits the cap,
else `a + k`. -/
def byteAddress {n : Nat} (cap k : Nat) (a : Target n (.bv n)) : Target n (.bv n) :=
  if k = 0 then a
  else match a with
    | .ite c t e =>
        if 0 < cap ∧ spineLeaves (.ite c t e) ≤ cap then pushOffset k (.ite c t e)
        else Target.offset (.ite c t e) k
    | a => a.offset k

/-- An address builder for byte `k` of an access: its value is `a + k`. -/
def AddrBuilder {n : Nat} (adr : Nat → Target n (.bv n) → Target n (.bv n)) : Prop :=
  ∀ (ρ : Env n) k a, (adr k a).eval ρ = offset (a.eval ρ) k

theorem offset_zero {n : Nat} (a : Address n) : offset a 0 = a := by
  simp [offset]

/-- **The pushed byte address has the value `a + k`**, for every cap. -/
theorem eval_byteAddress {n : Nat} (cap : Nat) : AddrBuilder (n := n) (byteAddress cap) := by
  intro ρ k a
  unfold byteAddress
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ite_false]
    split
    · split
      · exact eval_pushOffset k ρ _
      · exact Target.eval_offset ρ _ k
    · exact Target.eval_offset ρ _ k

theorem offset_builder {n : Nat} : AddrBuilder (n := n) (fun k a => a.offset k) :=
  fun ρ k a => Target.eval_offset ρ a k

/-! ## The expansion with a given address builder -/

/-- `WideExpander::select` (`MemOps.hh:359-366`): byte 0 adr `at(a, 0)`, then
`concat(select(m, at(a, k)), res)` for `k = 1 .. r-1`. -/
def readBytesAt {n : Nat} (adr : Nat → Target n (.bv n) → Target n (.bv n))
    (m : Target n .memory) (a : Target n (.bv n)) : (w : Nat) → Target n (.bv (8 * w))
  | 0 => .bv 0
  | 1 => .select m (adr 0 a)
  | k + 2 => Target.retype (by omega)
      (.concat (.select m (adr (k + 1) a)) (readBytesAt adr m a (k + 1)))

/-- `WideExpander::store` (`MemOps.hh:350-358`): `store(res, at(a, k),
extract(8k+7, 8k, v))` for `k = 0 .. w-1`, innermost first. -/
def writeBytesAt {n w : Nat} (adr : Nat → Target n (.bv n) → Target n (.bv n))
    (m : Target n .memory) (a : Target n (.bv n)) (v : Target n (.bv (8 * w))) :
    Nat → Target n .memory
  | 0 => m
  | k + 1 => .store (writeBytesAt adr m a v k) (adr k a) (.extract (8 * k) 8 v)

theorem eval_readBytesAt {n : Nat} {adr : Nat → Target n (.bv n) → Target n (.bv n)}
    (hat : AddrBuilder adr) (ρ : Env n) (m : Target n .memory) (a : Target n (.bv n))
    (w : Nat) : (readBytesAt adr m a w).eval ρ = readWide (m.eval ρ) (a.eval ρ) w := by
  induction w with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero =>
        simp only [readBytesAt, Target.eval, hat ρ, offset_zero]
        exact (readWide_one (m.eval ρ) (a.eval ρ)).symm
    | succ k =>
      simp only [readBytesAt, Target.eval_retype, Target.eval, hat ρ, ih, readWide, packLE]

theorem eval_writeBytesAt {n w : Nat} {adr : Nat → Target n (.bv n) → Target n (.bv n)}
    (hat : AddrBuilder adr) (ρ : Env n) (m : Target n .memory) (a : Target n (.bv n))
    (v : Target n (.bv (8 * w))) (len : Nat) :
    (writeBytesAt adr m a v len).eval ρ = storeBytes (m.eval ρ) (a.eval ρ) (v.eval ρ) len := by
  induction len with
  | zero => rfl
  | succ k ih => simp only [writeBytesAt, Target.eval, ih, storeBytes, hat ρ, byte]

/-- `compile` with the width terms expanded adr the builder's byte addresses
(`WideExpander::expand`, `MemOps.hh:234-268`). -/
def compileWith {n : Nat} (adr : Nat → Target n (.bv n) → Target n (.bv n)) :
    {s : Ty} → Expr n s → Target n s
  | _, .var s name => .var s name
  | _, .bool b => .bool b
  | _, .bv v => .bv v
  | _, .ite c t e => .ite (compileWith adr c) (compileWith adr t) (compileWith adr e)
  | _, .eq a b => .eq (compileWith adr a) (compileWith adr b)
  | _, .ult a b => .ult (compileWith adr a) (compileWith adr b)
  | _, .add a b => .add (compileWith adr a) (compileWith adr b)
  | _, .sub a b => .sub (compileWith adr a) (compileWith adr b)
  | _, .mul a b => .mul (compileWith adr a) (compileWith adr b)
  | _, .udiv a b => .udiv (compileWith adr a) (compileWith adr b)
  | _, .sdiv a b => .sdiv (compileWith adr a) (compileWith adr b)
  | _, .urem a b => .urem (compileWith adr a) (compileWith adr b)
  | _, .srem a b => .srem (compileWith adr a) (compileWith adr b)
  | _, .bvAnd a b => .bvAnd (compileWith adr a) (compileWith adr b)
  | _, .bvOr a b => .bvOr (compileWith adr a) (compileWith adr b)
  | _, .bvXor a b => .bvXor (compileWith adr a) (compileWith adr b)
  | _, .shl a b => .shl (compileWith adr a) (compileWith adr b)
  | _, .lshr a b => .lshr (compileWith adr a) (compileWith adr b)
  | _, .ashr a b => .ashr (compileWith adr a) (compileWith adr b)
  | _, .sext k v => .sext k (compileWith adr v)
  | _, .zext k v => .zext k (compileWith adr v)
  | _, .ne a b => .ne (compileWith adr a) (compileWith adr b)
  | _, .ule a b => .ule (compileWith adr a) (compileWith adr b)
  | _, .ugt a b => .ugt (compileWith adr a) (compileWith adr b)
  | _, .uge a b => .uge (compileWith adr a) (compileWith adr b)
  | _, .slt a b => .slt (compileWith adr a) (compileWith adr b)
  | _, .sle a b => .sle (compileWith adr a) (compileWith adr b)
  | _, .sgt a b => .sgt (compileWith adr a) (compileWith adr b)
  | _, .sge a b => .sge (compileWith adr a) (compileWith adr b)
  | _, .umulNoOverflow a b => .umulNoOverflow (compileWith adr a) (compileWith adr b)
  | _, .smulNoOverflow a b => .smulNoOverflow (compileWith adr a) (compileWith adr b)
  | _, .smulNoUnderflow a b => .smulNoUnderflow (compileWith adr a) (compileWith adr b)
  | _, .boolNot a => .boolNot (compileWith adr a)
  | _, .boolAnd a b => .boolAnd (compileWith adr a) (compileWith adr b)
  | _, .boolOr a b => .boolOr (compileWith adr a) (compileWith adr b)
  | _, .boolImpl a b => .boolImpl (compileWith adr a) (compileWith adr b)
  | _, .boolEq a b => .boolEq (compileWith adr a) (compileWith adr b)
  | _, .boolNe a b => .boolNe (compileWith adr a) (compileWith adr b)
  | _, .extract start len v => .extract start len (compileWith adr v)
  | _, .concat a b => .concat (compileWith adr a) (compileWith adr b)
  | _, .cast h v => .cast h (compileWith adr v)
  | _, .constMem v => .constMem (compileWith adr v)
  | _, .select m a => .select (compileWith adr m) (compileWith adr a)
  | _, .store m a v => .store (compileWith adr m) (compileWith adr a) (compileWith adr v)
  | _, .wselect w m a => readBytesAt adr (compileWith adr m) (compileWith adr a) w.bytes
  | _, .wstore w m a v =>
      writeBytesAt adr (compileWith adr m) (compileWith adr a) (compileWith adr v) w.bytes
  | _, .awselect w m a _ => readBytesAt adr (compileWith adr m) (compileWith adr a) w.bytes
  | _, .awstore w m a v _ =>
      writeBytesAt adr (compileWith adr m) (compileWith adr a) (compileWith adr v) w.bytes

/-- **The width expansion preserves meaning for every address builder whose
value is `a + k`**, in particular for `byteAddress` adr any leaf cap. -/
theorem compileWith_correct {n : Nat} {adr : Nat → Target n (.bv n) → Target n (.bv n)}
    (hat : AddrBuilder adr) {s : Ty} (t : Expr n s) (ρ : Env n) :
    (compileWith adr t).eval ρ = t.eval ρ := by
  induction t <;>
    simp_all only [compileWith, Expr.eval, Target.eval, eval_readBytesAt hat,
      eval_writeBytesAt hat]
  all_goals first | rfl | exact storeBytes_eq_writeWide _ _ _ (Width.bounded _)

/-- The boundary's expansion (`m_wide`, `maxOffsetLeaves = cap`). -/
abbrev compileBoundary {n : Nat} (cap : Nat) {s : Ty} (t : Expr n s) : Target n s :=
  compileWith (byteAddress cap) t

theorem compileBoundary_correct {n : Nat} (cap : Nat) {s : Ty} (t : Expr n s) (ρ : Env n) :
    (compileBoundary cap t).eval ρ = t.eval ρ :=
  compileWith_correct (eval_byteAddress cap) t ρ

/-- The cap changes only the form: two caps give the same meaning. -/
theorem compileBoundary_cap_irrelevant {n : Nat} (c₁ c₂ : Nat) {s : Ty} (t : Expr n s)
    (ρ : Env n) : (compileBoundary c₁ t).eval ρ = (compileBoundary c₂ t).eval ρ := by
  rw [compileBoundary_correct, compileBoundary_correct]

/-! ## Staged expansion (`keepOverArrayConstants`) -/

namespace Expr

def offsetE {n : Nat} (a : Expr n (.bv n)) (k : Nat) : Expr n (.bv n) :=
  if k = 0 then a else .add a (.bv (BitVec.ofNat n k))

@[simp] theorem eval_offsetE {n : Nat} (ρ : Env n) (a : Expr n (.bv n)) (k : Nat) :
    (offsetE a k).eval ρ = offset (a.eval ρ) k := by
  by_cases h : k = 0
  · subst k; simp [offsetE]
  · simp [offsetE, h, Expr.eval, offset]

def readBytesE {n : Nat} (m : Expr n .memory) (a : Expr n (.bv n)) :
    (w : Nat) → Expr n (.bv (8 * w))
  | 0 => .bv 0
  | 1 => .select m a
  | k + 2 => (by omega : 8 * 1 + 8 * (k + 1) = 8 * (k + 2)) ▸
      (.concat (.select m (offsetE a (k + 1))) (readBytesE m a (k + 1)))

def writeBytesE {n w : Nat} (m : Expr n .memory) (a : Expr n (.bv n))
    (v : Expr n (.bv (8 * w))) : Nat → Expr n .memory
  | 0 => m
  | k + 1 => .store (writeBytesE m a v k) (offsetE a k) (.extract (8 * k) 8 v)

theorem eval_cast_rw {n bits bits' : Nat} (ρ : Env n) (h : bits = bits')
    (v : Expr n (.bv bits)) : (h ▸ v : Expr n (.bv bits')).eval ρ = (v.eval ρ).cast h := by
  cases h; rfl

theorem eval_readBytesE {n : Nat} (ρ : Env n) (m : Expr n .memory) (a : Expr n (.bv n))
    (w : Nat) : (readBytesE m a w).eval ρ = readWide (m.eval ρ) (a.eval ρ) w := by
  induction w with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simpa only [readBytesE, Expr.eval] using (readWide_one (m.eval ρ) (a.eval ρ)).symm
    | succ k =>
      simp only [readBytesE, eval_cast_rw, Expr.eval, eval_offsetE, ih, readWide, packLE]

theorem eval_writeBytesE {n w : Nat} (ρ : Env n) (m : Expr n .memory) (a : Expr n (.bv n))
    (v : Expr n (.bv (8 * w))) (len : Nat) :
    (writeBytesE m a v len).eval ρ = storeBytes (m.eval ρ) (a.eval ρ) (v.eval ρ) len := by
  induction len with
  | zero => rfl
  | succ k ih => simp only [writeBytesE, Expr.eval, ih, storeBytes, eval_offsetE, byte]

/-- An array constant (`op::bind::isArrayConst`): a memory variable. -/
def isArrayConst {n : Nat} : Expr n .memory → Bool
  | .var _ _ => true
  | _ => false

/-- `m_wideKeep` (`keepOverArrayConstants(true)`): every width term expanded
into bytes except a `wselect` whose (expanded) memory is an array constant. -/
def expandWideKeep {n : Nat} : {s : Ty} → Expr n s → Expr n s
  | _, .var s name => .var s name
  | _, .bool b => .bool b
  | _, .bv v => .bv v
  | _, .ite c t e => .ite (expandWideKeep c) (expandWideKeep t) (expandWideKeep e)
  | _, .eq a b => .eq (expandWideKeep a) (expandWideKeep b)
  | _, .ult a b => .ult (expandWideKeep a) (expandWideKeep b)
  | _, .add a b => .add (expandWideKeep a) (expandWideKeep b)
  | _, .sub a b => .sub (expandWideKeep a) (expandWideKeep b)
  | _, .mul a b => .mul (expandWideKeep a) (expandWideKeep b)
  | _, .udiv a b => .udiv (expandWideKeep a) (expandWideKeep b)
  | _, .sdiv a b => .sdiv (expandWideKeep a) (expandWideKeep b)
  | _, .urem a b => .urem (expandWideKeep a) (expandWideKeep b)
  | _, .srem a b => .srem (expandWideKeep a) (expandWideKeep b)
  | _, .bvAnd a b => .bvAnd (expandWideKeep a) (expandWideKeep b)
  | _, .bvOr a b => .bvOr (expandWideKeep a) (expandWideKeep b)
  | _, .bvXor a b => .bvXor (expandWideKeep a) (expandWideKeep b)
  | _, .shl a b => .shl (expandWideKeep a) (expandWideKeep b)
  | _, .lshr a b => .lshr (expandWideKeep a) (expandWideKeep b)
  | _, .ashr a b => .ashr (expandWideKeep a) (expandWideKeep b)
  | _, .sext k v => .sext k (expandWideKeep v)
  | _, .zext k v => .zext k (expandWideKeep v)
  | _, .ne a b => .ne (expandWideKeep a) (expandWideKeep b)
  | _, .ule a b => .ule (expandWideKeep a) (expandWideKeep b)
  | _, .ugt a b => .ugt (expandWideKeep a) (expandWideKeep b)
  | _, .uge a b => .uge (expandWideKeep a) (expandWideKeep b)
  | _, .slt a b => .slt (expandWideKeep a) (expandWideKeep b)
  | _, .sle a b => .sle (expandWideKeep a) (expandWideKeep b)
  | _, .sgt a b => .sgt (expandWideKeep a) (expandWideKeep b)
  | _, .sge a b => .sge (expandWideKeep a) (expandWideKeep b)
  | _, .umulNoOverflow a b => .umulNoOverflow (expandWideKeep a) (expandWideKeep b)
  | _, .smulNoOverflow a b => .smulNoOverflow (expandWideKeep a) (expandWideKeep b)
  | _, .smulNoUnderflow a b => .smulNoUnderflow (expandWideKeep a) (expandWideKeep b)
  | _, .boolNot a => .boolNot (expandWideKeep a)
  | _, .boolAnd a b => .boolAnd (expandWideKeep a) (expandWideKeep b)
  | _, .boolOr a b => .boolOr (expandWideKeep a) (expandWideKeep b)
  | _, .boolImpl a b => .boolImpl (expandWideKeep a) (expandWideKeep b)
  | _, .boolEq a b => .boolEq (expandWideKeep a) (expandWideKeep b)
  | _, .boolNe a b => .boolNe (expandWideKeep a) (expandWideKeep b)
  | _, .extract start len v => .extract start len (expandWideKeep v)
  | _, .concat a b => .concat (expandWideKeep a) (expandWideKeep b)
  | _, .cast h v => .cast h (expandWideKeep v)
  | _, .constMem v => .constMem (expandWideKeep v)
  | _, .select m a => .select (expandWideKeep m) (expandWideKeep a)
  | _, .store m a v => .store (expandWideKeep m) (expandWideKeep a) (expandWideKeep v)
  | _, .wselect w m a =>
      if isArrayConst (expandWideKeep m) then .wselect w (expandWideKeep m) (expandWideKeep a)
      else readBytesE (expandWideKeep m) (expandWideKeep a) w.bytes
  | _, .wstore w m a v =>
      writeBytesE (expandWideKeep m) (expandWideKeep a) (expandWideKeep v) w.bytes
  | _, .awselect w m a al =>
      if isArrayConst (expandWideKeep m) then .awselect w (expandWideKeep m) (expandWideKeep a) al
      else readBytesE (expandWideKeep m) (expandWideKeep a) w.bytes
  | _, .awstore w m a v _ =>
      writeBytesE (expandWideKeep m) (expandWideKeep a) (expandWideKeep v) w.bytes

/-- **The first stage of the words boundary preserves meaning.** -/
theorem eval_expandWideKeep {n : Nat} {s : Ty} (t : Expr n s) (ρ : Env n) :
    (expandWideKeep t).eval ρ = t.eval ρ := by
  induction t with
  | wselect w m a hm ha =>
      simp only [expandWideKeep]; split
      · simp only [Expr.eval, hm, ha]
      · simp only [eval_readBytesE, hm, ha, Expr.eval]
  | awselect w m a al hm ha =>
      simp only [expandWideKeep]; split
      · simp only [Expr.eval, hm, ha]
      · simp only [eval_readBytesE, hm, ha, Expr.eval]
  | wstore w m a v hm ha hv =>
      simp only [expandWideKeep, eval_writeBytesE, hm, ha, hv, Expr.eval]
      exact storeBytes_eq_writeWide _ _ _ w.bounded
  | awstore w m a v al hm ha hv =>
      simp only [expandWideKeep, eval_writeBytesE, hm, ha, hv, Expr.eval]
      exact storeBytes_eq_writeWide _ _ _ w.bounded
  | _ => simp_all only [expandWideKeep, Expr.eval]

/-- No `wstore` left, and every `wselect` left reads an array constant: the
only width terms InitialWords is handed (`SeaM-initial-words.md`, point 1). -/
def keptOnly {n : Nat} : {s : Ty} → Expr n s → Bool
  | _, .var _ _ => true
  | _, .bool _ => true
  | _, .bv _ => true
  | _, .ite c t e => keptOnly c && keptOnly t && keptOnly e
  | _, .eq a b => keptOnly a && keptOnly b
  | _, .ult a b => keptOnly a && keptOnly b
  | _, .add a b => keptOnly a && keptOnly b
  | _, .sub a b => keptOnly a && keptOnly b
  | _, .mul a b => keptOnly a && keptOnly b
  | _, .udiv a b => keptOnly a && keptOnly b
  | _, .sdiv a b => keptOnly a && keptOnly b
  | _, .urem a b => keptOnly a && keptOnly b
  | _, .srem a b => keptOnly a && keptOnly b
  | _, .bvAnd a b => keptOnly a && keptOnly b
  | _, .bvOr a b => keptOnly a && keptOnly b
  | _, .bvXor a b => keptOnly a && keptOnly b
  | _, .shl a b => keptOnly a && keptOnly b
  | _, .lshr a b => keptOnly a && keptOnly b
  | _, .ashr a b => keptOnly a && keptOnly b
  | _, .sext _ v => keptOnly v
  | _, .zext _ v => keptOnly v
  | _, .ne a b => keptOnly a && keptOnly b
  | _, .ule a b => keptOnly a && keptOnly b
  | _, .ugt a b => keptOnly a && keptOnly b
  | _, .uge a b => keptOnly a && keptOnly b
  | _, .slt a b => keptOnly a && keptOnly b
  | _, .sle a b => keptOnly a && keptOnly b
  | _, .sgt a b => keptOnly a && keptOnly b
  | _, .sge a b => keptOnly a && keptOnly b
  | _, .umulNoOverflow a b => keptOnly a && keptOnly b
  | _, .smulNoOverflow a b => keptOnly a && keptOnly b
  | _, .smulNoUnderflow a b => keptOnly a && keptOnly b
  | _, .boolNot a => keptOnly a
  | _, .boolAnd a b => keptOnly a && keptOnly b
  | _, .boolOr a b => keptOnly a && keptOnly b
  | _, .boolImpl a b => keptOnly a && keptOnly b
  | _, .boolEq a b => keptOnly a && keptOnly b
  | _, .boolNe a b => keptOnly a && keptOnly b
  | _, .extract _ _ v => keptOnly v
  | _, .concat a b => keptOnly a && keptOnly b
  | _, .cast _ v => keptOnly v
  | _, .constMem v => keptOnly v
  | _, .select m a => keptOnly m && keptOnly a
  | _, .store m a v => keptOnly m && keptOnly a && keptOnly v
  | _, .wselect _ m a => isArrayConst m && keptOnly a
  | _, .wstore _ _ _ _ => false
  | _, .awselect _ m a _ => isArrayConst m && keptOnly a
  | _, .awstore _ _ _ _ _ => false

theorem keptOnly_offsetE {n : Nat} (a : Expr n (.bv n)) (k : Nat) (h : keptOnly a) :
    keptOnly (offsetE a k) := by
  unfold offsetE; split <;> simp [keptOnly, h]

theorem keptOnly_cast_rw {n bits bits' : Nat} (h : bits = bits') (v : Expr n (.bv bits)) :
    keptOnly (h ▸ v : Expr n (.bv bits')) = keptOnly v := by
  cases h; rfl

theorem keptOnly_readBytesE {n : Nat} (m : Expr n .memory) (a : Expr n (.bv n)) (w : Nat)
    (hm : keptOnly m) (ha : keptOnly a) : keptOnly (readBytesE m a w) := by
  induction w with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simp [readBytesE, keptOnly, hm, ha]
    | succ k =>
      simp only [readBytesE, keptOnly_cast_rw, keptOnly, hm, keptOnly_offsetE a _ ha, ih,
        Bool.and_self]

theorem keptOnly_writeBytesE {n w : Nat} (m : Expr n .memory) (a : Expr n (.bv n))
    (v : Expr n (.bv (8 * w))) (len : Nat) (hm : keptOnly m) (ha : keptOnly a)
    (hv : keptOnly v) : keptOnly (writeBytesE m a v len) := by
  induction len with
  | zero => exact hm
  | succ k ih => simp [writeBytesE, keptOnly, ih, keptOnly_offsetE a _ ha, hv]

/-- **After the first stage only kept `wselect`s remain.** -/
theorem keptOnly_expandWideKeep {n : Nat} {s : Ty} (t : Expr n s) :
    keptOnly (expandWideKeep t) := by
  induction t with
  | wselect w m a hm ha =>
      simp only [expandWideKeep]; split
      · rename_i h; simp [keptOnly, h, ha]
      · exact keptOnly_readBytesE _ _ _ hm ha
  | awselect w m a al hm ha =>
      simp only [expandWideKeep]; split
      · rename_i h; simp [keptOnly, h, ha]
      · exact keptOnly_readBytesE _ _ _ hm ha
  | wstore w m a v hm ha hv => exact keptOnly_writeBytesE _ _ _ _ hm ha hv
  | awstore w m a v al hm ha hv => exact keptOnly_writeBytesE _ _ _ _ hm ha hv
  | _ => simp_all [expandWideKeep, keptOnly]

end Expr

/-- **The two stages compose to the one-shot boundary**: the meaning after
`m_wideKeep` and then `m_wideRest` (any cap) is the source meaning. -/
theorem staged_correct {n : Nat} (cap : Nat) {s : Ty} (t : Expr n s) (ρ : Env n) :
    (compileBoundary cap (Expr.expandWideKeep t)).eval ρ = t.eval ρ := by
  rw [compileBoundary_correct, Expr.eval_expandWideKeep]

/-! ## The erasure of a non-unit `IS_OVERLAP` -/

theorem diff_of_eq {n : Nat} (p q a b : BitVec n) (h : p + a = q + b) : q - p = a - b := by
  have : q = p + a - b := by rw [h, BitVec.add_sub_cancel]
  subst this
  rw [BitVec.sub_eq_iff_eq_add, BitVec.add_comm (a - b), BitVec.sub_eq_add_neg,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem ofNat_sub_ofNat {n i j : Nat} (h : j ≤ i) :
    BitVec.ofNat n i - BitVec.ofNat n j = BitVec.ofNat n (i - j) := by
  rw [BitVec.sub_eq_iff_eq_add, ← BitVec.ofNat_add]; congr 1; omega

open SeaM.Pointer in
/-- The circular test of `overlapArith` is the footprint overlap for positive widths. -/
theorem circularOverlap_iff {n : Nat} (p q : Address n) (w r : Nat) (hw : 1 ≤ w)
    (hr : 1 ≤ r) : Overlaps p w q r ↔ circularOverlap p w q r := by
  unfold Overlaps circularOverlap Span
  constructor
  · rintro ⟨z, ⟨i, hi, rfl⟩, ⟨j, hj, hz⟩⟩
    unfold offset at hz
    by_cases hij : j ≤ i
    · left
      rw [diff_of_eq p q _ _ hz, ofNat_sub_ofNat hij, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    · right
      rw [diff_of_eq q p _ _ hz.symm, ofNat_sub_ofNat (by omega), BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  · rintro (h | h)
    · exact ⟨q, ⟨distance p q, h, (offset_distance p q).symm⟩, ⟨0, by omega, (offset_zero q).symm⟩⟩
    · exact ⟨p, ⟨0, by omega, (offset_zero p).symm⟩, ⟨distance q p, h, (offset_distance q p).symm⟩⟩

/-- What the solver reads from `overlapArith`'s unreduced numerals `bvnum(w, n)`:
the width modulo `2^n`. -/
def emittedOverlap {n : Nat} (p : Address n) (w : Nat) (q : Address n) (r : Nat) : Prop :=
  (q - p).toNat < (BitVec.ofNat n w).toNat ∨ (p - q).toNat < (BitVec.ofNat n r).toNat

open SeaM.Pointer in
theorem emittedOverlap_iff {n : Nat} (p q : Address n) (w r : Nat) (hw : 1 ≤ w)
    (hr : 1 ≤ r) (hw' : w < 2 ^ n) (hr' : r < 2 ^ n) :
    Overlaps p w q r ↔ emittedOverlap p w q r := by
  rw [circularOverlap_iff p q w r hw hr]
  simp [circularOverlap, emittedOverlap, Nat.mod_eq_of_lt hw', Nat.mod_eq_of_lt hr']

/-- What the solver reads from `overlapArith` at sea-mlir cfe9cc3
(`ExprOpPtr.hh:678-696`): `true` when a width is `2^n` or more (such a range
covers the whole circle), else the reduced-numeral test. -/
def emittedOverlapSat {n : Nat} (p : Address n) (w : Nat) (q : Address n) (r : Nat) : Prop :=
  2 ^ n ≤ w ∨ 2 ^ n ≤ r ∨ emittedOverlap p w q r

open SeaM.Pointer in
/-- **The erasure of `IS_OVERLAP` is exact for every pair of positive widths**
with the saturation of 19a433a. At 5d4c546 the numerals were emitted
unreduced, so a width of `2^n` read as `0` (`emittedOverlap_iff` needs
`w, r < 2^n`). -/
theorem emittedOverlapSat_iff {n : Nat} (p q : Address n) (w r : Nat) (hw : 1 ≤ w)
    (hr : 1 ≤ r) : Overlaps p w q r ↔ emittedOverlapSat p w q r := by
  by_cases hfull : 2 ^ n ≤ w ∨ 2 ^ n ≤ r
  · refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rcases hfull with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [circularOverlap_iff p q w r hw hr]
      rcases hfull with h | h
      · exact Or.inl (Nat.lt_of_lt_of_le (q - p).isLt h)
      · exact Or.inr (Nat.lt_of_lt_of_le (p - q).isLt h)
  · have hw' : w < 2 ^ n := by omega
    have hr' : r < 2 ^ n := by omega
    rw [emittedOverlap_iff p q w r hw hr hw' hr']
    unfold emittedOverlapSat
    constructor
    · exact fun h => Or.inr (Or.inr h)
    · rintro (h | h | h)
      · omega
      · omega
      · exact h

end SeaM.Boundary
