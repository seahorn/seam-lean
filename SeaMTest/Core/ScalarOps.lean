-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Syntax

/-! # The scalar operators against the C++ concrete semantics

The reference functions below transcribe sea-mlir cfe9cc3
`lib/Dialect/Sea/Semantics.cpp`: `bvUDiv` (:18-22), `bvURem` (:24-28),
`bvSDiv` (:32-41), `bvSRem` (:43-52), `bvShl` (:54-58), `bvLShr` (:60-64),
`bvAShr` (:66-71), `evalICmp` (:73-96), the bitwise cases (:123-125),
`zext`/`sext` (:159-160) and `sea.umulo`/`sea.smulo` (APInt's `umul_ov` and
`smul_ov`, :100-105,181-182). They are written with plain BitVec division,
remainder, shifts by a natural number, concatenation and products at double
width, independently of the `smt*`, `umod`, `srem`, BitVec-amount shift,
`signExtend` and `toInt` readings the model's `eval` uses.

The multiplication predicates are z3's (`bvumul_noovfl`, `bvsmul_noovfl`,
`bvsmul_noudfl`); sea-mlir encodes `sea.umulo` as the negated first and
`sea.smulo` as the negated conjunction of the other two
(`include/sea/Expr/ExprOverflow.hh:17-25` at cfe9cc3). The tests check those
encodings against `umul_ov`/`smul_ov`, and each signed predicate alone
against the side of the signed range the product leaves.

`Target.eval` agrees with them on every 4-bit operand pair (`decide`), which
includes a zero divisor, `INT_MIN / -1` (`8 / 15`) and every shift amount
at or above the width. The source `Term.eval` is pinned on the same edge
cases by name. The other languages (Expr, MapExpr, RangeExpr) are tied to
`Target.eval` by `compile_correct`, `MapExpr.expand_correct` and
`RangeExpr.lower_correct`. -/
namespace SeaMTest.Core.ScalarOps

open SeaM

/-! ## The C++ reference -/

def cppUDiv {w : Nat} (x y : BitVec w) : BitVec w :=
  if y = 0 then BitVec.allOnes w else x / y

def cppURem {w : Nat} (x y : BitVec w) : BitVec w :=
  if y = 0 then x else x % y

def cppSDiv {w : Nat} (x y : BitVec w) : BitVec w :=
  match x.msb, y.msb with
  | false, false => cppUDiv x y
  | true, false => -cppUDiv (-x) y
  | false, true => -cppUDiv x (-y)
  | true, true => cppUDiv (-x) (-y)

def cppSRem {w : Nat} (x y : BitVec w) : BitVec w :=
  match x.msb, y.msb with
  | false, false => cppURem x y
  | true, false => -cppURem (-x) y
  | false, true => cppURem x (-y)
  | true, true => -cppURem (-x) (-y)

def cppShl {w : Nat} (x y : BitVec w) : BitVec w :=
  if w ≤ y.toNat then 0 else x <<< y.toNat

def cppLShr {w : Nat} (x y : BitVec w) : BitVec w :=
  if w ≤ y.toNat then 0 else x >>> y.toNat

def cppAShr {w : Nat} (x y : BitVec w) : BitVec w :=
  if w ≤ y.toNat then (if x.msb then BitVec.allOnes w else 0) else x.sshiftRight y.toNat

/-- `APInt::zext`: zeros above the operand. -/
def cppZExt {w : Nat} (k : Nat) (x : BitVec w) : BitVec (w + k) :=
  (0#k ++ x).cast (Nat.add_comm k w)

/-- `APInt::sext`: copies of the sign bit above the operand. -/
def cppSExt {w : Nat} (k : Nat) (x : BitVec w) : BitVec (w + k) :=
  ((if x.msb then BitVec.allOnes k else 0#k) ++ x).cast (Nat.add_comm k w)

/-- `APInt::umul_ov`: the product at double width has a bit above the low `w`. -/
def cppUMulOv {w : Nat} (x y : BitVec w) : Bool :=
  (x.setWidth (2 * w) * y.setWidth (2 * w)) >>> w != 0

/-- The product of the signed readings, at double width (exact: it fits). -/
def wideSProduct {w : Nat} (x y : BitVec w) : BitVec (2 * w) :=
  x.signExtend (2 * w) * y.signExtend (2 * w)

/-- `APInt::smul_ov`: the double-width product is not the sign extension of its low `w` bits. -/
def cppSMulOv {w : Nat} (x y : BitVec w) : Bool :=
  wideSProduct x y != ((wideSProduct x y).setWidth w).signExtend (2 * w)

/-- The product is above the largest signed `w`-bit value (`2^(w-1) - 1`, the
low `w - 1` bits set), compared at double width. -/
def cppSMulAbove {w : Nat} (x y : BitVec w) : Bool :=
  BitVec.slt ((BitVec.allOnes (w - 1)).setWidth (2 * w)) (wideSProduct x y)

/-- The product is below the least signed `w`-bit value (`-2^(w-1)`). -/
def cppSMulBelow {w : Nat} (x y : BitVec w) : Bool :=
  BitVec.slt (wideSProduct x y) (((1#w) <<< (w - 1)).signExtend (2 * w))

/-! ## Target: every 4-bit operand pair -/

def zeroEnv : Env 1
  | .bool, _ => false
  | .bv _, _ => 0
  | .memory, _ => fun _ => 0

/-- A closed term's value. -/
abbrev ev {s : Ty} (t : Target 1 s) : s.Value 1 := t.eval zeroEnv

theorem target_udiv : ∀ x y : BitVec 4,
    ev (.udiv (.bv x) (.bv y)) = cppUDiv x y := by decide
theorem target_sdiv : ∀ x y : BitVec 4,
    ev (.sdiv (.bv x) (.bv y)) = cppSDiv x y := by decide
theorem target_urem : ∀ x y : BitVec 4,
    ev (.urem (.bv x) (.bv y)) = cppURem x y := by decide
theorem target_srem : ∀ x y : BitVec 4,
    ev (.srem (.bv x) (.bv y)) = cppSRem x y := by decide
theorem target_shl : ∀ x y : BitVec 4,
    ev (.shl (.bv x) (.bv y)) = cppShl x y := by decide
theorem target_lshr : ∀ x y : BitVec 4,
    ev (.lshr (.bv x) (.bv y)) = cppLShr x y := by decide
theorem target_ashr : ∀ x y : BitVec 4,
    ev (.ashr (.bv x) (.bv y)) = cppAShr x y := by decide
theorem target_bitwise : ∀ x y : BitVec 4,
    ev (.bvAnd (.bv x) (.bv y)) = BitVec.ofNat 4 (x.toNat &&& y.toNat) ∧
    ev (.bvOr (.bv x) (.bv y)) = BitVec.ofNat 4 (x.toNat ||| y.toNat) ∧
    ev (.bvXor (.bv x) (.bv y)) = BitVec.ofNat 4 (x.toNat ^^^ y.toNat) := by decide
theorem target_ext : ∀ x : BitVec 4,
    ev (.zext 3 (.bv x)) = cppZExt 3 x ∧
    ev (.sext 3 (.bv x)) = cppSExt 3 x ∧
    ev (.zext 0 (.bv x)) = x ∧
    ev (.sext 0 (.bv x)) = x := by decide
/-- `APInt::ult`/`ule`/... compare the unsigned (`toNat`) or the signed
(`toInt`) readings; `ne` is `!=`. -/
theorem target_cmp : ∀ x y : BitVec 4,
    ev (.ne (.bv x) (.bv y)) = decide (x ≠ y) ∧
    ev (.ule (.bv x) (.bv y)) = BitVec.ule x y ∧
    ev (.ugt (.bv x) (.bv y)) = BitVec.ult y x ∧
    ev (.uge (.bv x) (.bv y)) = BitVec.ule y x ∧
    ev (.slt (.bv x) (.bv y)) = BitVec.slt x y ∧
    ev (.sle (.bv x) (.bv y)) = BitVec.sle x y ∧
    ev (.sgt (.bv x) (.bv y)) = BitVec.slt y x ∧
    ev (.sge (.bv x) (.bv y)) = BitVec.sle y x := by decide
/-- sea-mlir's encodings of `sea.umulo` and `sea.smulo` are APInt's overflow
bits; each signed predicate is one side of the signed range. -/
theorem target_mulo : ∀ x y : BitVec 4,
    ev (.boolNot (.umulNoOverflow (.bv x) (.bv y))) = cppUMulOv x y ∧
    ev (.boolNot (.boolAnd (.smulNoOverflow (.bv x) (.bv y)) (.smulNoUnderflow (.bv x) (.bv y))))
      = cppSMulOv x y ∧
    ev (.smulNoOverflow (.bv x) (.bv y)) = !cppSMulAbove x y ∧
    ev (.smulNoUnderflow (.bv x) (.bv y)) = !cppSMulBelow x y := by decide
/-- Width 1: the only values are `0` and `-1` (`1#1`); `-1 * -1 = 1` overflows. -/
theorem target_mulo_width1 : ∀ x y : BitVec 1,
    ev (.boolNot (.umulNoOverflow (.bv x) (.bv y))) = cppUMulOv x y ∧
    ev (.smulNoOverflow (.bv x) (.bv y)) = !cppSMulAbove x y ∧
    ev (.smulNoUnderflow (.bv x) (.bv y)) = !cppSMulBelow x y := by decide
theorem target_bool : ∀ x y : Bool,
    ev (.boolNot (.bool x)) = !x ∧
    ev (.boolAnd (.bool x) (.bool y)) = (x && y) ∧
    ev (.boolOr (.bool x) (.bool y)) = (x || y) ∧
    ev (.boolImpl (.bool x) (.bool y)) = (!x || y) ∧
    ev (.boolEq (.bool x) (.bool y)) = (x == y) ∧
    ev (.boolNe (.bool x) (.bool y)) = (x != y) := by decide

/-! ## Term: the edge cases by name -/

section
open SeaM.Pointer

def zeroEnvironment : Environment 8
  | .bool, _ => false
  | .bv _, _ => 0
  | .ptr, _ => fromRaw 0
  | .memory, _ => fun _ => 0

/-- A closed source term's value. -/
abbrev evT {s : PTy} (t : Term 8 s) : s.Value 8 := t.eval zeroEnvironment

/-- `udiv x 0` is all ones. -/
example : evT (Term.udiv (.bv 5#4) (.bv 0#4)) = 15#4 := by decide
/-- `urem x 0` is `x`. -/
example : evT (Term.urem (.bv 5#4) (.bv 0#4)) = 5#4 := by decide
/-- `sdiv x 0` is `-1` for `x ≥ 0` and `1` for `x < 0`. -/
example : evT (Term.sdiv (.bv 5#4) (.bv 0#4)) = 15#4 := by decide
example : evT (Term.sdiv (.bv 0#4) (.bv 0#4)) = 15#4 := by decide
example : evT (Term.sdiv (.bv 12#4) (.bv 0#4)) = 1#4 := by decide
/-- `srem x 0` is `x`, of either sign. -/
example : evT (Term.srem (.bv 5#4) (.bv 0#4)) = 5#4 := by decide
example : evT (Term.srem (.bv 12#4) (.bv 0#4)) = 12#4 := by decide
/-- `INT_MIN / -1` is `INT_MIN`; the remainder is `0`. -/
example : evT (Term.sdiv (.bv 8#4) (.bv 15#4)) = 8#4 := by decide
example : evT (Term.srem (.bv 8#4) (.bv 15#4)) = 0#4 := by decide
/-- The signed quotient truncates toward zero; the remainder has the sign of the dividend. -/
example : evT (Term.sdiv (.bv 9#4) (.bv 2#4)) = 13#4 := by decide -- -7 / 2 = -3
example : evT (Term.srem (.bv 9#4) (.bv 2#4)) = 15#4 := by decide -- -7 % 2 = -1
example : evT (Term.srem (.bv 7#4) (.bv 14#4)) = 1#4 := by decide -- 7 % -2 = 1
/-- A shift by the width or more gives `0`; `ashr` fills with the sign bit. -/
example : evT (Term.shl (.bv 5#4) (.bv 4#4)) = 0#4 := by decide
example : evT (Term.shl (.bv 5#4) (.bv 15#4)) = 0#4 := by decide
example : evT (Term.lshr (.bv 13#4) (.bv 4#4)) = 0#4 := by decide
example : evT (Term.ashr (.bv 13#4) (.bv 4#4)) = 15#4 := by decide
example : evT (Term.ashr (.bv 13#4) (.bv 9#4)) = 15#4 := by decide
example : evT (Term.ashr (.bv 5#4) (.bv 4#4)) = 0#4 := by decide
example : evT (Term.ashr (.bv 13#4) (.bv 1#4)) = 14#4 := by decide
/-- The shift amount is read unsigned at its full width (here 8 bits, amount 255). -/
example : evT (Term.shl (.bv 1#8) (.bv 255#8)) = 0#8 := by decide
/-- A 64-bit shift by `2^64 - 1`, in the kernel and in compiled evaluation (which
must not build `5 <<< (2^64 - 1)`). -/
example : evT (Term.shl (.bv 5#64) (.bv (BitVec.allOnes 64))) = 0#64 := by decide
#guard evT (Term.shl (.bv 5#64) (.bv (BitVec.allOnes 64))) == 0#64
#guard ev (.shl (.bv 5#64) (.bv (BitVec.allOnes 64))) == 0#64
/-- Extensions: sign fill and zero fill. -/
example : evT (Term.sext 4 (.bv 9#4)) = 0xf9#8 := by decide
example : evT (Term.zext 4 (.bv 9#4)) = 0x09#8 := by decide
example : evT (Term.sext 4 (.bv 7#4)) = 0x07#8 := by decide
/-- Comparisons at the signed boundary: `INT_MIN` (`8`) is the least signed and
greater than `7` unsigned. -/
example : evT (Term.slt (.bv 8#4) (.bv 7#4)) = true := by decide
example : evT (Term.ult (.bv 8#4) (.bv 7#4)) = false := by decide
example : evT (Term.sgt (.bv 7#4) (.bv 8#4)) = true := by decide
example : evT (Term.ugt (.bv 7#4) (.bv 8#4)) = false := by decide
example : evT (Term.sle (.bv 15#4) (.bv 15#4)) = true := by decide
example : evT (Term.sge (.bv 15#4) (.bv 0#4)) = false := by decide
example : evT (Term.ule (.bv 15#4) (.bv 0#4)) = false := by decide
example : evT (Term.uge (.bv 15#4) (.bv 0#4)) = true := by decide
example : evT (Term.ne (.bv 3#4) (.bv 3#4)) = false := by decide
example : evT (Term.boolAnd (.bool true) (.boolNot (.bool true))) = false := by decide
example : evT (Term.boolOr (.bool false) (.boolNot (.bool false))) = true := by decide
example : evT (Term.boolImpl (.bool false) (.bool false)) = true := by decide
example : evT (Term.boolImpl (.bool true) (.bool false)) = false := by decide
example : evT (Term.boolEq (.bool false) (.bool false)) = true := by decide
example : evT (Term.boolNe (.bool true) (.bool false)) = true := by decide
/-- Multiplication overflow: `15 * 15` overflows unsigned, `0 * x` never does. -/
example : evT (Term.umulNoOverflow (.bv 15#4) (.bv 15#4)) = false := by decide
example : evT (Term.umulNoOverflow (.bv 0#4) (.bv 15#4)) = true := by decide
example : evT (Term.umulNoOverflow (.bv 3#4) (.bv 5#4)) = true := by decide  -- 15 fits
example : evT (Term.umulNoOverflow (.bv 4#4) (.bv 4#4)) = false := by decide -- 16 does not
/-- `INT_MIN * -1 = 8` is above the signed range; it is not below it. -/
example : evT (Term.smulNoOverflow (.bv 8#4) (.bv 15#4)) = false := by decide
example : evT (Term.smulNoUnderflow (.bv 8#4) (.bv 15#4)) = true := by decide
/-- `INT_MIN * 1` fits; `7 * -2 = -14` is below the range; `INT_MIN * INT_MIN = 64` above. -/
example : evT (Term.smulNoOverflow (.bv 8#4) (.bv 1#4)) = true := by decide
example : evT (Term.smulNoUnderflow (.bv 8#4) (.bv 1#4)) = true := by decide
example : evT (Term.smulNoUnderflow (.bv 7#4) (.bv 14#4)) = false := by decide
example : evT (Term.smulNoOverflow (.bv 7#4) (.bv 14#4)) = true := by decide
example : evT (Term.smulNoOverflow (.bv 8#4) (.bv 8#4)) = false := by decide
example : evT (Term.smulNoOverflow (.bv 0#4) (.bv 8#4)) = true := by decide
example : evT (Term.smulNoUnderflow (.bv 0#4) (.bv 8#4)) = true := by decide
/-- 64 bits, in the kernel and in compiled evaluation: `INT_MIN * -1` overflows,
the unsigned `max * max` overflows, `max * 1` does not. -/
example : evT (Term.smulNoOverflow (.bv (1#64 <<< 63)) (.bv (BitVec.allOnes 64))) = false := by
  decide
#guard !evT (Term.smulNoOverflow (.bv (1#64 <<< 63)) (.bv (BitVec.allOnes 64)))
#guard evT (Term.smulNoUnderflow (.bv (1#64 <<< 63)) (.bv (BitVec.allOnes 64)))
#guard !ev (.umulNoOverflow (.bv (BitVec.allOnes 64)) (.bv (BitVec.allOnes 64)))
#guard ev (.umulNoOverflow (.bv (BitVec.allOnes 64)) (.bv 1#64))

end

end SeaMTest.Core.ScalarOps
