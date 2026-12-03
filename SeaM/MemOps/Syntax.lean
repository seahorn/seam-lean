-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.MemOps.Basic

/-! Range-memory terms compile only through their scalar observations.
A lowered memory is a meta-level read builder, never a target array or lambda. -/
namespace SeaM

inductive RangeExpr (n : Nat) : Ty → Type where
  | core {s : Ty} (e : Expr n s) : RangeExpr n s
  | ite {s : Ty} (c : RangeExpr n .bool) (t e : RangeExpr n s) : RangeExpr n s
  | eq {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n .bool
  | ult {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n .bool
  | add {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits)
  | sub {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits)
  | mul {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits)
  /-- This and the following scalar operators (to `boolNe`) are those of `Expr` (`SeaM.Expr.udiv`):
  SMT-LIB total semantics, as in sea-mlir's `Semantics.cpp`. -/
  | udiv {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits)
  | sdiv {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits)
  | urem {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits)
  | srem {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits)
  | bvAnd {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits)
  | bvOr {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits)
  | bvXor {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits)
  | shl {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits)
  | lshr {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits)
  | ashr {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits)
  | sext {bits : Nat} (k : Nat) (v : RangeExpr n (.bv bits)) : RangeExpr n (.bv (bits + k))
  | zext {bits : Nat} (k : Nat) (v : RangeExpr n (.bv bits)) : RangeExpr n (.bv (bits + k))
  | ne {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n .bool
  | ule {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n .bool
  | ugt {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n .bool
  | uge {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n .bool
  | slt {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n .bool
  | sle {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n .bool
  | sgt {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n .bool
  | sge {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n .bool
  | umulNoOverflow {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n .bool
  | smulNoOverflow {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n .bool
  | smulNoUnderflow {bits : Nat} (a b : RangeExpr n (.bv bits)) : RangeExpr n .bool
  | boolNot (a : RangeExpr n .bool) : RangeExpr n .bool
  | boolAnd (a b : RangeExpr n .bool) : RangeExpr n .bool
  | boolOr (a b : RangeExpr n .bool) : RangeExpr n .bool
  | boolImpl (a b : RangeExpr n .bool) : RangeExpr n .bool
  | boolEq (a b : RangeExpr n .bool) : RangeExpr n .bool
  | boolNe (a b : RangeExpr n .bool) : RangeExpr n .bool
  | extract {bits : Nat} (start len : Nat) (v : RangeExpr n (.bv bits)) : RangeExpr n (.bv len)
  | concat {hi lo : Nat} (a : RangeExpr n (.bv hi)) (b : RangeExpr n (.bv lo)) : RangeExpr n (.bv (hi+lo))
  | cast {bits bits' : Nat} (h : bits = bits') (v : RangeExpr n (.bv bits)) : RangeExpr n (.bv bits')
  | constMem (v : RangeExpr n (.bv 8)) : RangeExpr n .memory
  | select (m : RangeExpr n .memory) (a : RangeExpr n (.bv n)) : RangeExpr n (.bv 8)
  | store (m : RangeExpr n .memory) (a : RangeExpr n (.bv n)) (v : RangeExpr n (.bv 8)) : RangeExpr n .memory
  | mset (m : RangeExpr n .memory) (dst len : RangeExpr n (.bv n))
      (value : RangeExpr n (.bv 8)) : RangeExpr n .memory
  | mcopy (md ms : RangeExpr n .memory) (dst src len : RangeExpr n (.bv n)) : RangeExpr n .memory
  | mhavoc (m havoc : RangeExpr n .memory) (dst len : RangeExpr n (.bv n)) : RangeExpr n .memory
  /-- `mfill(m, dst, data)` (`rangeFill`): sea-mlir v0.6.1 (cfe9cc3) keeps a fill of a byte
  memory as this term under `--seam` (`MEM_FILL`, `include/sea/Expr/ExprOpArray.hh`) and expands
  the other fills into stores. -/
  | mfill (m : RangeExpr n .memory) (dst : RangeExpr n (.bv n)) (data : List Byte) :
      RangeExpr n .memory

def RangeExpr.eval {n : Nat} (ρ : Env n) : {s : Ty} → RangeExpr n s → s.Value n
  | _, .core e => e.eval ρ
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
  | _, .mset m dst len value => rangeSet (m.eval ρ) (dst.eval ρ) (len.eval ρ) (value.eval ρ)
  | _, .mcopy md ms dst src len => rangeCopy (md.eval ρ) (ms.eval ρ) (dst.eval ρ) (src.eval ρ) (len.eval ρ)
  | _, .mhavoc m h dst len => rangeHavoc (m.eval ρ) (h.eval ρ) (dst.eval ρ) (len.eval ρ)
  | _, .mfill m dst data => rangeFill (m.eval ρ) (dst.eval ρ) data

/-- An intermediate compiler type, not a target SMT sort. -/
abbrev RangeLowered (n : Nat) : Ty → Type
  | .memory => Target n (.bv n) → Target n (.bv 8)
  | .bool => Target n .bool
  | .bv bits => Target n (.bv bits)

def RangeLowered.embed {n : Nat} : {s : Ty} → Target n s → RangeLowered n s
  | .memory, m => fun a => .select m a
  | .bool, b => b
  | .bv _, v => v

def RangeLowered.ite {n : Nat} {s : Ty} (c : Target n .bool)
    (t e : RangeLowered n s) : RangeLowered n s :=
  match s with
  | .memory => fun a => Target.ite c (t a) (e a)
  | .bool => Target.ite c t e
  | .bv _ => Target.ite c t e

/-- The lowered store chain of a fill: byte `i` of the data is a store at `dst + (start + i)`,
the first byte innermost and the last outermost. This is the lowering of
`RangeExpr.fillStores` (`RangeExpr.lower_fillStores`). -/
def RangeLowered.fillChain {n : Nat} (dst : Target n (.bv n)) :
    (Target n (.bv n) → Target n (.bv 8)) → Nat → List Byte →
      (Target n (.bv n) → Target n (.bv 8))
  | base, _, [] => base
  | base, i, b :: bs => fillChain dst
      (fun j => .ite (.eq (.add dst (.bv (BitVec.ofNat n i))) j) (.bv b) (base j)) (i + 1) bs

theorem RangeLowered.fillChain_correct {n : Nat} (ρ : Env n) (dst : Target n (.bv n))
    (base : Target n (.bv n) → Target n (.bv 8)) (M : Memory n) (i : Nat) (data : List Byte)
    (hb : ∀ a, (base a).eval ρ = M (a.eval ρ)) :
    ∀ a, (fillChain dst base i data a).eval ρ = fillStores M (dst.eval ρ) i data (a.eval ρ) := by
  induction data generalizing base M i with
  | nil => exact hb
  | cons b bs ih =>
    apply ih
    intro a
    simp only [Target.eval, hb, storeByte, offset]
    by_cases h : dst.eval ρ + BitVec.ofNat n i = a.eval ρ
    · simp [h]
    · simp [h, Ne.symm h]

/-- Lowering is total. A fill lowers to the store chain of its first `2 ^ n` bytes, which is
the chain `sea-expand-mem-fill` emits whenever the op verifier holds
(`RangeExpr.lower_mfill`); the cut changes the lowering only for data the verifier
rejects, where it keeps it exact (`rangeFill_take`). -/
def RangeExpr.lower {n : Nat} : {s : Ty} → RangeExpr n s → RangeLowered n s
  | _, .core e => RangeLowered.embed (compile e)
  | _, .ite c t e => RangeLowered.ite c.lower t.lower e.lower
  | _, .eq a b => .eq a.lower b.lower
  | _, .ult a b => .ult a.lower b.lower
  | _, .add a b => .add a.lower b.lower
  | _, .sub a b => .sub a.lower b.lower
  | _, .mul a b => .mul a.lower b.lower
  | _, .udiv a b => .udiv a.lower b.lower
  | _, .sdiv a b => .sdiv a.lower b.lower
  | _, .urem a b => .urem a.lower b.lower
  | _, .srem a b => .srem a.lower b.lower
  | _, .bvAnd a b => .bvAnd a.lower b.lower
  | _, .bvOr a b => .bvOr a.lower b.lower
  | _, .bvXor a b => .bvXor a.lower b.lower
  | _, .shl a b => .shl a.lower b.lower
  | _, .lshr a b => .lshr a.lower b.lower
  | _, .ashr a b => .ashr a.lower b.lower
  | _, .sext k v => .sext k v.lower
  | _, .zext k v => .zext k v.lower
  | _, .ne a b => .ne a.lower b.lower
  | _, .ule a b => .ule a.lower b.lower
  | _, .ugt a b => .ugt a.lower b.lower
  | _, .uge a b => .uge a.lower b.lower
  | _, .slt a b => .slt a.lower b.lower
  | _, .sle a b => .sle a.lower b.lower
  | _, .sgt a b => .sgt a.lower b.lower
  | _, .sge a b => .sge a.lower b.lower
  | _, .umulNoOverflow a b => .umulNoOverflow a.lower b.lower
  | _, .smulNoOverflow a b => .smulNoOverflow a.lower b.lower
  | _, .smulNoUnderflow a b => .smulNoUnderflow a.lower b.lower
  | _, .boolNot a => .boolNot a.lower
  | _, .boolAnd a b => .boolAnd a.lower b.lower
  | _, .boolOr a b => .boolOr a.lower b.lower
  | _, .boolImpl a b => .boolImpl a.lower b.lower
  | _, .boolEq a b => .boolEq a.lower b.lower
  | _, .boolNe a b => .boolNe a.lower b.lower
  | _, .extract start len v => .extract start len v.lower
  | _, .concat a b => .concat a.lower b.lower
  | _, .cast h v => .cast h v.lower
  | _, .constMem v => fun _ => v.lower
  | _, .select m a => m.lower a.lower
  | _, .store m a v => fun j => .ite (.eq a.lower j) v.lower (m.lower j)
  | _, .mset m dst len value => fun j =>
      .ite (.ult (.sub j dst.lower) len.lower) value.lower (m.lower j)
  | _, .mcopy md ms dst src len => fun j =>
      .ite (.ult (.sub j dst.lower) len.lower)
        (ms.lower (.add src.lower (.sub j dst.lower))) (md.lower j)
  | _, .mhavoc m h dst len => fun j =>
      .ite (.ult (.sub j dst.lower) len.lower) (h.lower j) (m.lower j)
  | _, .mfill m dst data => RangeLowered.fillChain dst.lower m.lower 0 (data.take (2 ^ n))

/-- Scalar preservation or preservation at every read index for an intermediate memory. -/
def RangeLowered.Rel {n : Nat} (ρ : Env n) : {s : Ty} → RangeLowered n s → s.Value n → Prop
  | .memory, c, m => ∀ a, (c a).eval ρ = m (a.eval ρ)
  | .bool, c, b => c.eval ρ = b
  | .bv _, c, v => c.eval ρ = v

theorem RangeLowered.rel_embed {n : Nat} {s : Ty} (e : Expr n s) (ρ : Env n) :
    Rel ρ (embed (compile e)) (e.eval ρ) := by
  cases s <;> simp [Rel, embed, Target.eval, compile_correct]

theorem RangeLowered.rel_ite {n : Nat} {s : Ty} (ρ : Env n)
    (c : Target n .bool) (b : Bool) (t e : RangeLowered n s) (tv ev : s.Value n)
    (hc : c.eval ρ = b) (ht : Rel ρ t tv) (he : Rel ρ e ev) :
    Rel ρ (ite c t e) (if b then tv else ev) := by
  cases s <;> simp_all only [Rel, ite, Target.eval]
  intro a
  cases b <;> simp_all

/-- Total on the supported range AST; memory cases establish a reader relation,
not a serialized memory-valued target. -/
theorem RangeExpr.lower_correct {n : Nat} {s : Ty} (e : RangeExpr n s) (ρ : Env n) :
    RangeLowered.Rel ρ e.lower (e.eval ρ) := by
  induction e with
  | core e => exact RangeLowered.rel_embed e ρ
  | ite c t e hc ht he => exact RangeLowered.rel_ite ρ _ _ _ _ _ _ hc ht he
  | eq a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | ult a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | add a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | sub a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | mul a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | udiv a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | sdiv a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | urem a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | srem a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | bvAnd a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | bvOr a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | bvXor a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | shl a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | lshr a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | ashr a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | sext k v hv => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | zext k v hv => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | ne a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | ule a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | ugt a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | uge a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | slt a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | sle a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | sgt a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | sge a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | umulNoOverflow a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | smulNoOverflow a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | smulNoUnderflow a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | boolNot a ha => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | boolAnd a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | boolOr a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | boolImpl a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | boolEq a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | boolNe a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | extract start len v hv => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | concat a b ha hb => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | cast h v hv => simp_all only [lower, eval, RangeLowered.Rel, Target.eval]
  | constMem v hv =>
      intro a
      exact hv
  | select m a hm ha =>
      simp only [RangeLowered.Rel] at hm ha
      change (m.lower a.lower).eval ρ = _
      rw [hm, ha]
      rfl
  | store m a v hm ha hv =>
      simp only [RangeLowered.Rel] at hm ha hv
      intro j
      simp only [lower, eval, Target.eval, hm, ha, hv, storeByte]
      by_cases h : a.eval ρ = j.eval ρ
      · simp [h]
      · simp [h, Ne.symm h]
  | mset m dst len value hm hd hl hv =>
      simp only [RangeLowered.Rel] at hm hd hl hv
      intro j
      simp only [lower, eval, Target.eval, hm, hd, hl, hv, rangeSet, inRange, distance,
        decide_eq_true_eq]
      rfl
  | mcopy md ms dst src len hmd hms hd hs hl =>
      simp only [RangeLowered.Rel] at hmd hms hd hs hl
      intro j
      simp only [lower, eval, Target.eval, hmd, hms, hd, hs, hl, rangeCopy, inRange,
        distance, decide_eq_true_eq]
      rfl
  | mhavoc m h dst len hm hh hd hl =>
      simp only [RangeLowered.Rel] at hm hh hd hl
      intro j
      simp only [lower, eval, Target.eval, hm, hh, hd, hl, rangeHavoc, inRange,
        distance, decide_eq_true_eq]
      rfl
  | mfill m dst data hm hd =>
      simp only [RangeLowered.Rel] at hm hd
      intro j
      simp only [lower, eval]
      rw [RangeLowered.fillChain_correct ρ _ _ _ 0 _ hm, hd,
        ← rangeFill_eq_fillStores _ _ _ (by simp only [List.length_take]; omega), rangeFill_take]

/-- The store expansion of a fill as range syntax: byte `i` of the data is a `store` at
`dst + (start + i)`, in order. This is what `sea-expand-mem-fill` emits on a byte memory
(`docs/design/MemFill.md` at sea-mlir cd0e0cd). -/
def RangeExpr.fillStores {n : Nat} (m : RangeExpr n .memory) (dst : RangeExpr n (.bv n)) :
    Nat → List Byte → RangeExpr n .memory
  | _, [] => m
  | i, b :: bs =>
      fillStores (.store m (.add dst (.core (.bv (BitVec.ofNat n i)))) (.core (.bv b))) dst (i + 1) bs

theorem RangeExpr.eval_fillStores {n : Nat} (ρ : Env n) (m : RangeExpr n .memory)
    (dst : RangeExpr n (.bv n)) (i : Nat) (data : List Byte) :
    (fillStores m dst i data).eval ρ = SeaM.fillStores (m.eval ρ) (dst.eval ρ) i data := by
  induction data generalizing m i with
  | nil => rfl
  | cons b bs ih => rw [fillStores, ih]; rfl

theorem RangeExpr.lower_fillStores {n : Nat} (m : RangeExpr n .memory)
    (dst : RangeExpr n (.bv n)) (i : Nat) (data : List Byte) :
    (fillStores m dst i data).lower = RangeLowered.fillChain dst.lower m.lower i data := by
  induction data generalizing m i with
  | nil => rfl
  | cons b bs ih => rw [fillStores, ih]; rfl

/-- Expansion at the syntax level: within the verifier's bound a fill means its store
expansion (`rangeFill_eq_fillStores`). This justifies keeping the expansion as the fallback
for reads the fill read rules do not decide. -/
theorem RangeExpr.eval_mfill_eq_fillStores {n : Nat} (ρ : Env n) (m : RangeExpr n .memory)
    (dst : RangeExpr n (.bv n)) (data : List Byte) (h : data.length ≤ 2 ^ n) :
    (mfill m dst data).eval ρ = (fillStores m dst 0 data).eval ρ := by
  rw [eval_fillStores, eval, rangeFill_eq_fillStores _ _ _ h]

/-- Within the verifier's bound a fill lowers to exactly the lowering of its store expansion,
the form sea-mlir's VC builds today. -/
theorem RangeExpr.lower_mfill {n : Nat} (m : RangeExpr n .memory)
    (dst : RangeExpr n (.bv n)) (data : List Byte) (h : data.length ≤ 2 ^ n) :
    (mfill m dst data).lower = (fillStores m dst 0 data).lower := by
  rw [lower_fillStores, lower, List.take_of_length_le h]

/-- `lookup(k)` as range syntax (`fillLookup`, `include/sea/Expr/MemOps.hh:176-194` at
sea-mlir cfe9cc3): the chain `ite(k = i, b_i, … b_last)` from index `i`, the last byte the
default. Use `i = 0`. -/
def RangeExpr.fillLookup {n : Nat} (k : RangeExpr n (.bv n)) : Nat → List Byte → RangeExpr n (.bv 8)
  | _, [] => .core (.bv 0)
  | _, [b] => .core (.bv b)
  | i, b :: bs =>
      .ite (.eq k (.core (.bv (BitVec.ofNat n i)))) (.core (.bv b)) (fillLookup k (i + 1) bs)

theorem RangeExpr.eval_fillLookup {n : Nat} (ρ : Env n) (k : RangeExpr n (.bv n)) (i : Nat)
    (data : List Byte) : (fillLookup k i data).eval ρ = SeaM.fillLookup (k.eval ρ) i data := by
  induction data generalizing i with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => rfl
    | cons c cs =>
      simp only [fillLookup, eval, Expr.eval, ih, SeaM.fillLookup, beq_iff_eq]

/-- The read the boundary builds for a read at `j` of a fill (`MemOpTranslator`,
`include/sea/Expr/MemOps.hh:602-617` at sea-mlir cfe9cc3):
`ite((j - d) <u n, lookup(j - d), select(M, j))`, `n` the data length at the address width. -/
def RangeExpr.fillRead {n : Nat} (m : RangeExpr n .memory) (dst j : RangeExpr n (.bv n))
    (data : List Byte) : RangeExpr n (.bv 8) :=
  .ite (.ult (.sub j dst) (.core (.bv (BitVec.ofNat n data.length))))
    (fillLookup (.sub j dst) 0 data) (.select m j)

/-- **The boundary of a fill read is exact**: within the verifier's bound, the read of a fill
equals the read equation the boundary substitutes for it (`rangeFill_readEq`). -/
theorem RangeExpr.select_mfill_readEq {n : Nat} (ρ : Env n) (m : RangeExpr n .memory)
    (dst j : RangeExpr n (.bv n)) (data : List Byte) (h : data.length < 2 ^ n) :
    (select (mfill m dst data) j).eval ρ = (fillRead m dst j data).eval ρ := by
  simp only [fillRead, eval, Expr.eval, eval_fillLookup]
  rw [rangeFill_readEq _ _ _ _ h]
  simp

/-- **Replicate** (`mem.fill-replicate`, `include/sea/Expr/SeaMRules.hh` at sea-mlir cfe9cc3): a
fill of `k` copies of byte `v` is a memset of length `k` with value `v` (`rangeFill_replicate`).
The bound is strict (`SeaM.FillExamples.fill_replicate_needs_bound`). -/
theorem RangeExpr.eval_mfill_replicate {n : Nat} (ρ : Env n) (m : RangeExpr n .memory)
    (dst : RangeExpr n (.bv n)) (k : Nat) (v : Byte) (hk : k < 2 ^ n) :
    (mfill m dst (List.replicate k v)).eval ρ =
      (mset m dst (.core (.bv (BitVec.ofNat n k))) (.core (.bv v))).eval ρ := by
  simp only [eval, Expr.eval]
  exact rangeFill_replicate _ _ k v hk

/-- Replicate as the rule tests it: every byte of the data is `v` (`fillSplat`), and the
length is the data's (`fillLengthOk`). -/
theorem RangeExpr.eval_mfill_splat {n : Nat} (ρ : Env n) (m : RangeExpr n .memory)
    (dst : RangeExpr n (.bv n)) (data : List Byte) (v : Byte) (hv : ∀ b ∈ data, b = v)
    (h : data.length < 2 ^ n) :
    (mfill m dst data).eval ρ =
      (mset m dst (.core (.bv (BitVec.ofNat n data.length))) (.core (.bv v))).eval ρ := by
  have hd : data = List.replicate data.length v := List.eq_replicate_iff.mpr ⟨rfl, hv⟩
  conv => lhs; rw [hd]
  exact eval_mfill_replicate ρ m dst data.length v h

/-- The public serialization boundary rejects all memory roots. There is no
memory-equality constructor. Production accepts term-free memory roots.
Constant-array values may contain scalar observations of range terms;
these are recursively lowered. -/
def RangeExpr.compileObservation {n : Nat} : {s : Ty} → RangeExpr n s → Option (Target n s)
  | .memory, _ => none
  | .bool, e => some e.lower
  | .bv _, e => some e.lower

theorem RangeExpr.compileObservation_correct {n : Nat} {s : Ty} (e : RangeExpr n s)
    (t : Target n s) (h : e.compileObservation = some t) (ρ : Env n) :
    t.eval ρ = e.eval ρ := by
  cases s with
  | memory => simp [compileObservation] at h
  | bool => cases Option.some.inj h; exact e.lower_correct ρ
  | bv bits => cases Option.some.inj h; exact e.lower_correct ρ

@[simp] theorem RangeExpr.memory_root_rejected {n : Nat} (e : RangeExpr n .memory) :
    e.compileObservation = none := rfl

end SeaM
