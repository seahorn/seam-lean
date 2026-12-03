-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Memory

/-! Typed source terms and a distinct target array language. -/
namespace SeaM

inductive Ty where
  | bool
  | bv (bits : Nat)
  | memory

abbrev Ty.Value (n : Nat) : Ty → Type
  | .bool => Bool
  | .bv bits => BitVec bits
  | .memory => Memory n

abbrev Env (n : Nat) := (s : Ty) → Nat → s.Value n

/-- sea-mlir `bvShl` (lib/Dialect/Sea/Semantics.cpp:54-58 at cfe9cc3): `x` shifted
left by the unsigned amount `y`, and `0` once the amount reaches the width. It
equals `x <<< y` (`bvShl_eq`); the test keeps compiled evaluation from building
`x.toNat <<< y.toNat` for a large amount, which the runtime refuses. -/
def bvShl {w : Nat} (x y : BitVec w) : BitVec w :=
  if w ≤ y.toNat then 0 else x <<< y.toNat

theorem bvShl_eq {w : Nat} (x y : BitVec w) : bvShl x y = x <<< y := by
  rw [bvShl, BitVec.shiftLeft_eq']
  split
  · rename_i h; exact (BitVec.shiftLeft_eq_zero h).symm
  · rfl

/-- z3's `bvumul_noovfl` (`Z3_mk_bvmul_no_overflow`, unsigned): the product of
`x` and `y` read unsigned fits in `w` bits. sea-mlir encodes `sea.umulo` as its
negation (`include/sea/Expr/ExprOverflow.hh:17-19` at cfe9cc3); sea-run reads
`sea.umulo` as APInt's `umul_ov` (`lib/Dialect/Sea/Semantics.cpp:100-105,181`
at cfe9cc3). `bvUMulNoOverflow_eq` relates the two. -/
def bvUMulNoOverflow {w : Nat} (x y : BitVec w) : Bool :=
  decide (x.toNat * y.toNat < 2 ^ w)

/-- z3's `bvsmul_noovfl` (`Z3_mk_bvmul_no_overflow`, signed): the product of `x`
and `y` read signed is at most `2^(w-1) - 1`. -/
def bvSMulNoOverflow {w : Nat} (x y : BitVec w) : Bool :=
  decide (x.toInt * y.toInt < 2 ^ (w - 1))

/-- z3's `bvsmul_noudfl` (`Z3_mk_bvmul_no_underflow`): the product of `x` and
`y` read signed is at least `-2^(w-1)`. sea-mlir encodes `sea.smulo` as the
negated conjunction of this and `bvSMulNoOverflow` (`ExprOverflow.hh:20-24` at
cfe9cc3); sea-run reads it as APInt's `smul_ov` (`Semantics.cpp:182` at
cfe9cc3). `bvSMulNo_eq` relates the two. -/
def bvSMulNoUnderflow {w : Nat} (x y : BitVec w) : Bool :=
  decide (-(2 ^ (w - 1)) ≤ x.toInt * y.toInt)

/-- The negated `bvUMulNoOverflow` is Lean's `BitVec.umulOverflow` (SMT-LIB `bvumulo`). -/
theorem bvUMulNoOverflow_eq {w : Nat} (x y : BitVec w) :
    bvUMulNoOverflow x y = !BitVec.umulOverflow x y := by
  simp only [bvUMulNoOverflow, BitVec.umulOverflow]
  by_cases h : x.toNat * y.toNat < 2 ^ w <;> simp [h] <;> omega

/-- The two signed predicates together are Lean's negated `BitVec.smulOverflow`
(SMT-LIB `bvsmulo`). -/
theorem bvSMulNo_eq {w : Nat} (x y : BitVec w) :
    (bvSMulNoOverflow x y && bvSMulNoUnderflow x y) = !BitVec.smulOverflow x y := by
  simp only [bvSMulNoOverflow, bvSMulNoUnderflow, BitVec.smulOverflow]
  by_cases h1 : x.toInt * y.toInt < 2 ^ (w - 1) <;>
    by_cases h2 : -(2 ^ (w - 1)) ≤ x.toInt * y.toInt <;> simp [h1, h2] <;> omega

/-- `bvSMulNoOverflow` on bit-vectors, for `bv_decide`: the double-width product
is at most the largest signed value. -/
theorem bvSMulNoOverflow_eq_slt {w : Nat} (x y : BitVec w) :
    bvSMulNoOverflow x y = !(BitVec.signExtend (w * 2) (BitVec.intMax w)).slt
      (BitVec.signExtend (w * 2) x * BitVec.signExtend (w * 2) y) := by
  have h := BitVec.two_pow_le_toInt_mul_toInt_iff (x := x) (y := y)
  rw [bvSMulNoOverflow]
  by_cases h1 : x.toInt * y.toInt < 2 ^ (w - 1)
  · have : ¬ (2 ^ (w - 1) ≤ x.toInt * y.toInt) := by omega
    simp only [h1, decide_true]; rw [h] at this; simpa using this
  · have : 2 ^ (w - 1) ≤ x.toInt * y.toInt := by omega
    simp only [h1, decide_false]; rw [h] at this; simp [this]

/-- `bvSMulNoUnderflow` on bit-vectors, for `bv_decide`: the double-width
product is at least the least signed value. -/
theorem bvSMulNoUnderflow_eq_slt {w : Nat} (x y : BitVec w) :
    bvSMulNoUnderflow x y = !(BitVec.signExtend (w * 2) x * BitVec.signExtend (w * 2) y).slt
      (BitVec.signExtend (w * 2) (BitVec.intMin w)) := by
  have h := BitVec.toInt_mul_toInt_lt_neg_two_pow_iff (x := x) (y := y)
  rw [bvSMulNoUnderflow]
  by_cases h1 : -(2 ^ (w - 1)) ≤ x.toInt * y.toInt
  · have : ¬ (x.toInt * y.toInt < -2 ^ (w - 1)) := by omega
    simp only [h1, decide_true]; rw [h] at this; simpa using this
  · have : x.toInt * y.toInt < -2 ^ (w - 1) := by omega
    simp only [h1, decide_false]; rw [h] at this; simp [this]

/-- Scalar and memory terms share one syntax, so addresses may themselves contain reads. -/
inductive Expr (n : Nat) : Ty → Type where
  | var (s : Ty) (name : Nat) : Expr n s
  | bool (b : Bool) : Expr n .bool
  | bv {bits : Nat} (v : BitVec bits) : Expr n (.bv bits)
  | ite {s : Ty} (c : Expr n .bool) (t e : Expr n s) : Expr n s
  | eq {bits : Nat} (a b : Expr n (.bv bits)) : Expr n .bool
  | ult {bits : Nat} (a b : Expr n (.bv bits)) : Expr n .bool
  | add {bits : Nat} (a b : Expr n (.bv bits)) : Expr n (.bv bits)
  | sub {bits : Nat} (a b : Expr n (.bv bits)) : Expr n (.bv bits)
  | mul {bits : Nat} (a b : Expr n (.bv bits)) : Expr n (.bv bits)
  /-- This and the following scalar operators (to `boolNe`) follow the SMT-LIB total semantics of
  sea-mlir cfe9cc3 `lib/Dialect/Sea/Semantics.cpp:18-96,123-125,159-160`:
  `udiv x 0` is all ones and `urem x 0` is `x`; `sdiv`/`srem` reduce to them
  by the operand signs, so `INT_MIN / -1 = INT_MIN`; a shift by the width or
  more gives `0` (`ashr`: copies of the sign bit). Comparisons read the
  operands unsigned (`toNat`) or signed (`toInt`). `sext k`/`zext k` widen by
  `k` bits. The multiplication predicates are z3's (`bvUMulNoOverflow`,
  `bvSMulNoOverflow`, `bvSMulNoUnderflow`). -/
  | udiv {bits : Nat} (a b : Expr n (.bv bits)) : Expr n (.bv bits)
  | sdiv {bits : Nat} (a b : Expr n (.bv bits)) : Expr n (.bv bits)
  | urem {bits : Nat} (a b : Expr n (.bv bits)) : Expr n (.bv bits)
  | srem {bits : Nat} (a b : Expr n (.bv bits)) : Expr n (.bv bits)
  | bvAnd {bits : Nat} (a b : Expr n (.bv bits)) : Expr n (.bv bits)
  | bvOr {bits : Nat} (a b : Expr n (.bv bits)) : Expr n (.bv bits)
  | bvXor {bits : Nat} (a b : Expr n (.bv bits)) : Expr n (.bv bits)
  | shl {bits : Nat} (a b : Expr n (.bv bits)) : Expr n (.bv bits)
  | lshr {bits : Nat} (a b : Expr n (.bv bits)) : Expr n (.bv bits)
  | ashr {bits : Nat} (a b : Expr n (.bv bits)) : Expr n (.bv bits)
  | sext {bits : Nat} (k : Nat) (v : Expr n (.bv bits)) : Expr n (.bv (bits + k))
  | zext {bits : Nat} (k : Nat) (v : Expr n (.bv bits)) : Expr n (.bv (bits + k))
  | ne {bits : Nat} (a b : Expr n (.bv bits)) : Expr n .bool
  | ule {bits : Nat} (a b : Expr n (.bv bits)) : Expr n .bool
  | ugt {bits : Nat} (a b : Expr n (.bv bits)) : Expr n .bool
  | uge {bits : Nat} (a b : Expr n (.bv bits)) : Expr n .bool
  | slt {bits : Nat} (a b : Expr n (.bv bits)) : Expr n .bool
  | sle {bits : Nat} (a b : Expr n (.bv bits)) : Expr n .bool
  | sgt {bits : Nat} (a b : Expr n (.bv bits)) : Expr n .bool
  | sge {bits : Nat} (a b : Expr n (.bv bits)) : Expr n .bool
  | umulNoOverflow {bits : Nat} (a b : Expr n (.bv bits)) : Expr n .bool
  | smulNoOverflow {bits : Nat} (a b : Expr n (.bv bits)) : Expr n .bool
  | smulNoUnderflow {bits : Nat} (a b : Expr n (.bv bits)) : Expr n .bool
  | boolNot (a : Expr n .bool) : Expr n .bool
  | boolAnd (a b : Expr n .bool) : Expr n .bool
  | boolOr (a b : Expr n .bool) : Expr n .bool
  | boolImpl (a b : Expr n .bool) : Expr n .bool
  | boolEq (a b : Expr n .bool) : Expr n .bool
  | boolNe (a b : Expr n .bool) : Expr n .bool
  | extract {bits : Nat} (start len : Nat) (v : Expr n (.bv bits)) : Expr n (.bv len)
  | concat {hi lo : Nat} (a : Expr n (.bv hi)) (b : Expr n (.bv lo)) : Expr n (.bv (hi + lo))
  | cast {bits bits' : Nat} (h : bits = bits') (v : Expr n (.bv bits)) : Expr n (.bv bits')
  | constMem (v : Expr n (.bv 8)) : Expr n .memory
  | select (m : Expr n .memory) (a : Expr n (.bv n)) : Expr n (.bv 8)
  | store (m : Expr n .memory) (a : Expr n (.bv n)) (v : Expr n (.bv 8)) : Expr n .memory
  | wselect (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n)) : Expr n (.bv (8 * w.bytes))
  | wstore (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n))
      (v : Expr n (.bv (8 * w.bytes))) : Expr n .memory

/-- Production four-operand width terms retain their non-semantic alignment.
The earlier wselect/wstore constructors are unannotated internal forms. -/
  | awselect (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n))
      (alignment : Nat) : Expr n (.bv (8 * w.bytes))
  | awstore (w : Width n) (m : Expr n .memory) (a : Expr n (.bv n))
      (v : Expr n (.bv (8 * w.bytes))) (alignment : Nat) : Expr n .memory

/-- Target array theory plus scalar operations; there are no wide-access constructors. -/
inductive Target (n : Nat) : Ty → Type where
  | var (s : Ty) (name : Nat) : Target n s
  | bool (b : Bool) : Target n .bool
  | bv {bits : Nat} (v : BitVec bits) : Target n (.bv bits)
  | ite {s : Ty} (c : Target n .bool) (t e : Target n s) : Target n s
  | eq {bits : Nat} (a b : Target n (.bv bits)) : Target n .bool
  | ne {bits : Nat} (a b : Target n (.bv bits)) : Target n .bool
  | boolNe (a b : Target n .bool) : Target n .bool
  | boolNot (a : Target n .bool) : Target n .bool
  | boolAnd (a b : Target n .bool) : Target n .bool
  | boolOr (a b : Target n .bool) : Target n .bool
  | boolImpl (a b : Target n .bool) : Target n .bool
  | boolEq (a b : Target n .bool) : Target n .bool
  | ult {bits : Nat} (a b : Target n (.bv bits)) : Target n .bool
  | add {bits : Nat} (a b : Target n (.bv bits)) : Target n (.bv bits)
  | sub {bits : Nat} (a b : Target n (.bv bits)) : Target n (.bv bits)
  | mul {bits : Nat} (a b : Target n (.bv bits)) : Target n (.bv bits)
  | bvAnd {bits : Nat} (a b : Target n (.bv bits)) : Target n (.bv bits)
  | bvOr {bits : Nat} (a b : Target n (.bv bits)) : Target n (.bv bits)
  | bvXor {bits : Nat} (a b : Target n (.bv bits)) : Target n (.bv bits)
  /-- This and the following scalar operators (to `smulNoUnderflow`) are those of `Expr` (`SeaM.Expr.udiv`). -/
  | udiv {bits : Nat} (a b : Target n (.bv bits)) : Target n (.bv bits)
  | sdiv {bits : Nat} (a b : Target n (.bv bits)) : Target n (.bv bits)
  | urem {bits : Nat} (a b : Target n (.bv bits)) : Target n (.bv bits)
  | srem {bits : Nat} (a b : Target n (.bv bits)) : Target n (.bv bits)
  | shl {bits : Nat} (a b : Target n (.bv bits)) : Target n (.bv bits)
  | lshr {bits : Nat} (a b : Target n (.bv bits)) : Target n (.bv bits)
  | ashr {bits : Nat} (a b : Target n (.bv bits)) : Target n (.bv bits)
  | sext {bits : Nat} (k : Nat) (v : Target n (.bv bits)) : Target n (.bv (bits + k))
  | zext {bits : Nat} (k : Nat) (v : Target n (.bv bits)) : Target n (.bv (bits + k))
  | ule {bits : Nat} (a b : Target n (.bv bits)) : Target n .bool
  | ugt {bits : Nat} (a b : Target n (.bv bits)) : Target n .bool
  | uge {bits : Nat} (a b : Target n (.bv bits)) : Target n .bool
  | slt {bits : Nat} (a b : Target n (.bv bits)) : Target n .bool
  | sle {bits : Nat} (a b : Target n (.bv bits)) : Target n .bool
  | sgt {bits : Nat} (a b : Target n (.bv bits)) : Target n .bool
  | sge {bits : Nat} (a b : Target n (.bv bits)) : Target n .bool
  | umulNoOverflow {bits : Nat} (a b : Target n (.bv bits)) : Target n .bool
  | smulNoOverflow {bits : Nat} (a b : Target n (.bv bits)) : Target n .bool
  | smulNoUnderflow {bits : Nat} (a b : Target n (.bv bits)) : Target n .bool
  | extract {bits : Nat} (start len : Nat) (v : Target n (.bv bits)) : Target n (.bv len)
  | concat {hi lo : Nat} (a : Target n (.bv hi)) (b : Target n (.bv lo)) : Target n (.bv (hi + lo))
  | cast {bits bits' : Nat} (h : bits = bits') (v : Target n (.bv bits)) : Target n (.bv bits')
  | constMem (v : Target n (.bv 8)) : Target n .memory
  | select (m : Target n .memory) (a : Target n (.bv n)) : Target n (.bv 8)
  | store (m : Target n .memory) (a : Target n (.bv n)) (v : Target n (.bv 8)) : Target n .memory

def Expr.eval {n : Nat} (ρ : Env n) : {s : Ty} → Expr n s → s.Value n
  | _, .var s name => ρ s name
  | _, .bool b => b
  | _, .bv v => v
  | _, .ite c t e => if c.eval ρ then t.eval ρ else e.eval ρ
  | _, .eq a b => a.eval ρ == b.eval ρ
  | _, .ult a b => decide ((a.eval ρ).toNat < (b.eval ρ).toNat)
  | _, .add a b => a.eval ρ + b.eval ρ
  | _, .sub a b => a.eval ρ - b.eval ρ
  | _, .mul a b => a.eval ρ * b.eval ρ
  | _, .udiv a b => BitVec.smtUDiv (a.eval ρ) (b.eval ρ)
  | _, .sdiv a b => BitVec.smtSDiv (a.eval ρ) (b.eval ρ)
  | _, .urem a b => BitVec.umod (a.eval ρ) (b.eval ρ)
  | _, .srem a b => BitVec.srem (a.eval ρ) (b.eval ρ)
  | _, .bvAnd a b => a.eval ρ &&& b.eval ρ
  | _, .bvOr a b => a.eval ρ ||| b.eval ρ
  | _, .bvXor a b => a.eval ρ ^^^ b.eval ρ
  | _, .shl a b => bvShl (a.eval ρ) (b.eval ρ)
  | _, .lshr a b => a.eval ρ >>> b.eval ρ
  | _, .ashr a b => BitVec.sshiftRight' (a.eval ρ) (b.eval ρ)
  | _, .sext _ v => (v.eval ρ).signExtend _
  | _, .zext _ v => (v.eval ρ).setWidth _
  | _, .ne a b => !(a.eval ρ == b.eval ρ)
  | _, .ule a b => decide ((a.eval ρ).toNat ≤ (b.eval ρ).toNat)
  | _, .ugt a b => decide ((a.eval ρ).toNat > (b.eval ρ).toNat)
  | _, .uge a b => decide ((a.eval ρ).toNat ≥ (b.eval ρ).toNat)
  | _, .slt a b => decide ((a.eval ρ).toInt < (b.eval ρ).toInt)
  | _, .sle a b => decide ((a.eval ρ).toInt ≤ (b.eval ρ).toInt)
  | _, .sgt a b => decide ((a.eval ρ).toInt > (b.eval ρ).toInt)
  | _, .sge a b => decide ((a.eval ρ).toInt ≥ (b.eval ρ).toInt)
  | _, .umulNoOverflow a b => bvUMulNoOverflow (a.eval ρ) (b.eval ρ)
  | _, .smulNoOverflow a b => bvSMulNoOverflow (a.eval ρ) (b.eval ρ)
  | _, .smulNoUnderflow a b => bvSMulNoUnderflow (a.eval ρ) (b.eval ρ)
  | _, .boolNot a => !(a.eval ρ)
  | _, .boolAnd a b => a.eval ρ && b.eval ρ
  | _, .boolOr a b => a.eval ρ || b.eval ρ
  | _, .boolImpl a b => !(a.eval ρ) || b.eval ρ
  | _, .boolEq a b => a.eval ρ == b.eval ρ
  | _, .boolNe a b => !(a.eval ρ == b.eval ρ)
  | _, .extract start len v => (v.eval ρ).extractLsb' start len
  | _, .concat a b => a.eval ρ ++ b.eval ρ
  | _, .cast h v => (v.eval ρ).cast h
  | _, .constMem v => fun _ => v.eval ρ
  | _, .select m a => m.eval ρ (a.eval ρ)
  | _, .store m a v => storeByte (m.eval ρ) (a.eval ρ) (v.eval ρ)
  | _, .wselect w m a => readWide (m.eval ρ) (a.eval ρ) w.bytes
  | _, .wstore _ m a v => writeWide (m.eval ρ) (a.eval ρ) (v.eval ρ)
  | _, .awselect w m a _ => readWide (m.eval ρ) (a.eval ρ) w.bytes
  | _, .awstore _ m a v _ => writeWide (m.eval ρ) (a.eval ρ) (v.eval ρ)

def Target.eval {n : Nat} (ρ : Env n) : {s : Ty} → Target n s → s.Value n
  | _, .var s name => ρ s name
  | _, .bool b => b
  | _, .bv v => v
  | _, .ite c t e => if c.eval ρ then t.eval ρ else e.eval ρ
  | _, .eq a b => a.eval ρ == b.eval ρ
  | _, .ne a b => !(a.eval ρ == b.eval ρ)
  | _, .boolNe a b => !(a.eval ρ == b.eval ρ)
  | _, .boolNot a => !(a.eval ρ)
  | _, .boolAnd a b => a.eval ρ && b.eval ρ
  | _, .boolOr a b => a.eval ρ || b.eval ρ
  | _, .boolImpl a b => !(a.eval ρ) || b.eval ρ
  | _, .boolEq a b => a.eval ρ == b.eval ρ
  | _, .ult a b => decide ((a.eval ρ).toNat < (b.eval ρ).toNat)
  | _, .add a b => a.eval ρ + b.eval ρ
  | _, .sub a b => a.eval ρ - b.eval ρ
  | _, .mul a b => a.eval ρ * b.eval ρ
  | _, .bvAnd a b => a.eval ρ &&& b.eval ρ
  | _, .bvOr a b => a.eval ρ ||| b.eval ρ
  | _, .bvXor a b => a.eval ρ ^^^ b.eval ρ
  | _, .udiv a b => BitVec.smtUDiv (a.eval ρ) (b.eval ρ)
  | _, .sdiv a b => BitVec.smtSDiv (a.eval ρ) (b.eval ρ)
  | _, .urem a b => BitVec.umod (a.eval ρ) (b.eval ρ)
  | _, .srem a b => BitVec.srem (a.eval ρ) (b.eval ρ)
  | _, .shl a b => bvShl (a.eval ρ) (b.eval ρ)
  | _, .lshr a b => a.eval ρ >>> b.eval ρ
  | _, .ashr a b => BitVec.sshiftRight' (a.eval ρ) (b.eval ρ)
  | _, .sext _ v => (v.eval ρ).signExtend _
  | _, .zext _ v => (v.eval ρ).setWidth _
  | _, .ule a b => decide ((a.eval ρ).toNat ≤ (b.eval ρ).toNat)
  | _, .ugt a b => decide ((a.eval ρ).toNat > (b.eval ρ).toNat)
  | _, .uge a b => decide ((a.eval ρ).toNat ≥ (b.eval ρ).toNat)
  | _, .slt a b => decide ((a.eval ρ).toInt < (b.eval ρ).toInt)
  | _, .sle a b => decide ((a.eval ρ).toInt ≤ (b.eval ρ).toInt)
  | _, .sgt a b => decide ((a.eval ρ).toInt > (b.eval ρ).toInt)
  | _, .sge a b => decide ((a.eval ρ).toInt ≥ (b.eval ρ).toInt)
  | _, .umulNoOverflow a b => bvUMulNoOverflow (a.eval ρ) (b.eval ρ)
  | _, .smulNoOverflow a b => bvSMulNoOverflow (a.eval ρ) (b.eval ρ)
  | _, .smulNoUnderflow a b => bvSMulNoUnderflow (a.eval ρ) (b.eval ρ)
  | _, .extract start len v => (v.eval ρ).extractLsb' start len
  | _, .concat a b => a.eval ρ ++ b.eval ρ
  | _, .cast h v => (v.eval ρ).cast h
  | _, .constMem v => fun _ => v.eval ρ
  | _, .select m a => m.eval ρ (a.eval ρ)
  | _, .store m a v => storeByte (m.eval ρ) (a.eval ρ) (v.eval ρ)

def Target.offset {n : Nat} (a : Target n (.bv n)) (k : Nat) : Target n (.bv n) :=
  if k = 0 then a else .add a (.bv (BitVec.ofNat n k))

@[simp] theorem Target.eval_offset {n : Nat} (ρ : Env n) (a : Target n (.bv n)) (k : Nat) :
    (a.offset k).eval ρ = SeaM.offset (a.eval ρ) k := by
  by_cases h : k = 0
  · subst k; simp [offset]
  · simp [offset, h, eval, SeaM.offset]

/-- Equality transport changes the Lean type index, not the expression tree. -/
def Target.retype {n bits bits' : Nat} (h : bits = bits') (v : Target n (.bv bits)) :
    Target n (.bv bits') := h ▸ v

@[simp] theorem Target.eval_retype {n bits bits' : Nat} (ρ : Env n)
    (h : bits = bits') (v : Target n (.bv bits)) :
    (retype h v).eval ρ = (v.eval ρ).cast h := by
  cases h; rfl

def Target.readBytes {n : Nat} (m : Target n .memory) (a : Target n (.bv n)) :
    (w : Nat) → Target n (.bv (8 * w))
  | 0 => .bv 0 -- Total helper only; positive reads never recurse to this case.
  | 1 => .select m a
  | k + 2 => retype (by omega)
      (.concat (.select m (a.offset (k + 1))) (readBytes m a (k + 1)))

def Target.writeBytes {n w : Nat} (m : Target n .memory) (a : Target n (.bv n))
    (v : Target n (.bv (8 * w))) : Nat → Target n .memory
  | 0 => m
  | k + 1 => .store (writeBytes m a v k) (a.offset k) (.extract (8 * k) 8 v)

def compile {n : Nat} : {s : Ty} → Expr n s → Target n s
  | _, .var s name => .var s name
  | _, .bool b => .bool b
  | _, .bv v => .bv v
  | _, .ite c t e => .ite (compile c) (compile t) (compile e)
  | _, .eq a b => .eq (compile a) (compile b)
  | _, .ult a b => .ult (compile a) (compile b)
  | _, .add a b => .add (compile a) (compile b)
  | _, .sub a b => .sub (compile a) (compile b)
  | _, .mul a b => .mul (compile a) (compile b)
  | _, .udiv a b => .udiv (compile a) (compile b)
  | _, .sdiv a b => .sdiv (compile a) (compile b)
  | _, .urem a b => .urem (compile a) (compile b)
  | _, .srem a b => .srem (compile a) (compile b)
  | _, .bvAnd a b => .bvAnd (compile a) (compile b)
  | _, .bvOr a b => .bvOr (compile a) (compile b)
  | _, .bvXor a b => .bvXor (compile a) (compile b)
  | _, .shl a b => .shl (compile a) (compile b)
  | _, .lshr a b => .lshr (compile a) (compile b)
  | _, .ashr a b => .ashr (compile a) (compile b)
  | _, .sext k v => .sext k (compile v)
  | _, .zext k v => .zext k (compile v)
  | _, .ne a b => .ne (compile a) (compile b)
  | _, .ule a b => .ule (compile a) (compile b)
  | _, .ugt a b => .ugt (compile a) (compile b)
  | _, .uge a b => .uge (compile a) (compile b)
  | _, .slt a b => .slt (compile a) (compile b)
  | _, .sle a b => .sle (compile a) (compile b)
  | _, .sgt a b => .sgt (compile a) (compile b)
  | _, .sge a b => .sge (compile a) (compile b)
  | _, .umulNoOverflow a b => .umulNoOverflow (compile a) (compile b)
  | _, .smulNoOverflow a b => .smulNoOverflow (compile a) (compile b)
  | _, .smulNoUnderflow a b => .smulNoUnderflow (compile a) (compile b)
  | _, .boolNot a => .boolNot (compile a)
  | _, .boolAnd a b => .boolAnd (compile a) (compile b)
  | _, .boolOr a b => .boolOr (compile a) (compile b)
  | _, .boolImpl a b => .boolImpl (compile a) (compile b)
  | _, .boolEq a b => .boolEq (compile a) (compile b)
  | _, .boolNe a b => .boolNe (compile a) (compile b)
  | _, .extract start len v => .extract start len (compile v)
  | _, .concat a b => .concat (compile a) (compile b)
  | _, .cast h v => .cast h (compile v)
  | _, .constMem v => .constMem (compile v)
  | _, .select m a => .select (compile m) (compile a)
  | _, .store m a v => .store (compile m) (compile a) (compile v)
  | _, .wselect w m a => Target.readBytes (compile m) (compile a) w.bytes
  | _, .wstore w m a v => Target.writeBytes (compile m) (compile a) (compile v) w.bytes
  | _, .awselect w m a _ => Target.readBytes (compile m) (compile a) w.bytes
  | _, .awstore w m a v _ => Target.writeBytes (compile m) (compile a) (compile v) w.bytes

theorem Target.eval_readBytes {n : Nat} (ρ : Env n) (m : Target n .memory)
    (a : Target n (.bv n)) (w : Nat) :
    (readBytes m a w).eval ρ = readWide (m.eval ρ) (a.eval ρ) w := by
  induction w with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => simpa only [readBytes, eval] using (readWide_one (m.eval ρ) (a.eval ρ)).symm
    | succ k =>
      simp only [readBytes, eval_retype, eval, eval_offset, ih, readWide, packLE]

theorem Target.eval_writeBytes {n w : Nat} (ρ : Env n) (m : Target n .memory)
    (a : Target n (.bv n)) (v : Target n (.bv (8 * w))) (len : Nat) :
    (writeBytes m a v len).eval ρ = storeBytes (m.eval ρ) (a.eval ρ) (v.eval ρ) len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    simp only [writeBytes, eval, ih, storeBytes, eval_offset, byte]

/-- Compilation preserves every typed term, including memory-dependent addresses. -/
theorem compile_correct {n : Nat} {s : Ty} (t : Expr n s) (ρ : Env n) :
    (compile t).eval ρ = t.eval ρ := by
  induction t <;>
    simp_all only [compile, Expr.eval, Target.eval, Target.eval_readBytes,
      Target.eval_writeBytes]
  all_goals first | rfl | exact storeBytes_eq_writeWide _ _ _ (Width.bounded _)

/-- Forget every access annotation, including in addresses, guards and values. -/
def Expr.eraseAlign {n : Nat} : {s : Ty} → Expr n s → Expr n s
  | _, .var s name => .var s name
  | _, .bool b => .bool b
  | _, .bv v => .bv v
  | _, .ite c t e => .ite c.eraseAlign t.eraseAlign e.eraseAlign
  | _, .eq a b => .eq a.eraseAlign b.eraseAlign
  | _, .ult a b => .ult a.eraseAlign b.eraseAlign
  | _, .add a b => .add a.eraseAlign b.eraseAlign
  | _, .sub a b => .sub a.eraseAlign b.eraseAlign
  | _, .mul a b => .mul a.eraseAlign b.eraseAlign
  | _, .udiv a b => .udiv a.eraseAlign b.eraseAlign
  | _, .sdiv a b => .sdiv a.eraseAlign b.eraseAlign
  | _, .urem a b => .urem a.eraseAlign b.eraseAlign
  | _, .srem a b => .srem a.eraseAlign b.eraseAlign
  | _, .bvAnd a b => .bvAnd a.eraseAlign b.eraseAlign
  | _, .bvOr a b => .bvOr a.eraseAlign b.eraseAlign
  | _, .bvXor a b => .bvXor a.eraseAlign b.eraseAlign
  | _, .shl a b => .shl a.eraseAlign b.eraseAlign
  | _, .lshr a b => .lshr a.eraseAlign b.eraseAlign
  | _, .ashr a b => .ashr a.eraseAlign b.eraseAlign
  | _, .sext k v => .sext k v.eraseAlign
  | _, .zext k v => .zext k v.eraseAlign
  | _, .ne a b => .ne a.eraseAlign b.eraseAlign
  | _, .ule a b => .ule a.eraseAlign b.eraseAlign
  | _, .ugt a b => .ugt a.eraseAlign b.eraseAlign
  | _, .uge a b => .uge a.eraseAlign b.eraseAlign
  | _, .slt a b => .slt a.eraseAlign b.eraseAlign
  | _, .sle a b => .sle a.eraseAlign b.eraseAlign
  | _, .sgt a b => .sgt a.eraseAlign b.eraseAlign
  | _, .sge a b => .sge a.eraseAlign b.eraseAlign
  | _, .umulNoOverflow a b => .umulNoOverflow a.eraseAlign b.eraseAlign
  | _, .smulNoOverflow a b => .smulNoOverflow a.eraseAlign b.eraseAlign
  | _, .smulNoUnderflow a b => .smulNoUnderflow a.eraseAlign b.eraseAlign
  | _, .boolNot a => .boolNot a.eraseAlign
  | _, .boolAnd a b => .boolAnd a.eraseAlign b.eraseAlign
  | _, .boolOr a b => .boolOr a.eraseAlign b.eraseAlign
  | _, .boolImpl a b => .boolImpl a.eraseAlign b.eraseAlign
  | _, .boolEq a b => .boolEq a.eraseAlign b.eraseAlign
  | _, .boolNe a b => .boolNe a.eraseAlign b.eraseAlign
  | _, .extract start len v => .extract start len v.eraseAlign
  | _, .concat a b => .concat a.eraseAlign b.eraseAlign
  | _, .cast h v => .cast h v.eraseAlign
  | _, .constMem v => .constMem v.eraseAlign
  | _, .select m a => .select m.eraseAlign a.eraseAlign
  | _, .store m a v => .store m.eraseAlign a.eraseAlign v.eraseAlign
  | _, .wselect w m a => .wselect w m.eraseAlign a.eraseAlign
  | _, .wstore w m a v => .wstore w m.eraseAlign a.eraseAlign v.eraseAlign
  | _, .awselect w m a _ => .wselect w m.eraseAlign a.eraseAlign
  | _, .awstore w m a v _ => .wstore w m.eraseAlign a.eraseAlign v.eraseAlign

/-- Annotation truth is not required for byte semantics or its compiler. -/
theorem Expr.eval_eraseAlign {n : Nat} {s : Ty} (t : Expr n s) (ρ : Env n) :
    t.eraseAlign.eval ρ = t.eval ρ := by
  induction t <;> simp_all only [eraseAlign, eval]

theorem compile_eraseAlign {n : Nat} {s : Ty} (t : Expr n s) :
    compile t.eraseAlign = compile t := by
  induction t <;> simp_all only [Expr.eraseAlign, compile]

end SeaM
