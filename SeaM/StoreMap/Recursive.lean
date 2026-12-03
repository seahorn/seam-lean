-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.StoreMap.Rewrite

/-! Recursive byte-memory syntax with StoreMaps in every operand position.
Direct semantics is newest-match lookup. The total tree expansion reuses
per-map deduplication/chronology and wide-byte expansion. It does
not model production's iterative DAG traversal, sharing or memo tables. -/
namespace SeaM

mutual
inductive MapExpr (n : Nat) : Ty → Type where
  /-- Expr has no StoreMap or range-op constructor; this leaf cannot hide a map. -/
  | core {s : Ty} (e : Expr n s) : MapExpr n s
  | ite {s : Ty} (c : MapExpr n .bool) (t e : MapExpr n s) : MapExpr n s
  | eq {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n .bool
  | ult {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n .bool
  | add {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n (.bv bits)
  | sub {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n (.bv bits)
  | mul {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n (.bv bits)
  /-- This and the following scalar operators (to `boolNe`) are those of `Expr` (`SeaM.Expr.udiv`):
  SMT-LIB total semantics, as in sea-mlir's `Semantics.cpp`. -/
  | udiv {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n (.bv bits)
  | sdiv {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n (.bv bits)
  | urem {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n (.bv bits)
  | srem {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n (.bv bits)
  | bvAnd {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n (.bv bits)
  | bvOr {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n (.bv bits)
  | bvXor {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n (.bv bits)
  | shl {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n (.bv bits)
  | lshr {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n (.bv bits)
  | ashr {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n (.bv bits)
  | sext {bits : Nat} (k : Nat) (v : MapExpr n (.bv bits)) : MapExpr n (.bv (bits + k))
  | zext {bits : Nat} (k : Nat) (v : MapExpr n (.bv bits)) : MapExpr n (.bv (bits + k))
  | ne {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n .bool
  | ule {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n .bool
  | ugt {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n .bool
  | uge {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n .bool
  | slt {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n .bool
  | sle {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n .bool
  | sgt {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n .bool
  | sge {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n .bool
  | umulNoOverflow {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n .bool
  | smulNoOverflow {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n .bool
  | smulNoUnderflow {bits : Nat} (a b : MapExpr n (.bv bits)) : MapExpr n .bool
  | boolNot (a : MapExpr n .bool) : MapExpr n .bool
  | boolAnd (a b : MapExpr n .bool) : MapExpr n .bool
  | boolOr (a b : MapExpr n .bool) : MapExpr n .bool
  | boolImpl (a b : MapExpr n .bool) : MapExpr n .bool
  | boolEq (a b : MapExpr n .bool) : MapExpr n .bool
  | boolNe (a b : MapExpr n .bool) : MapExpr n .bool
  | extract {bits : Nat} (start len : Nat) (v : MapExpr n (.bv bits)) : MapExpr n (.bv len)
  | concat {hi lo : Nat} (a : MapExpr n (.bv hi)) (b : MapExpr n (.bv lo)) : MapExpr n (.bv (hi+lo))
  | cast {bits bits' : Nat} (h : bits = bits') (v : MapExpr n (.bv bits)) : MapExpr n (.bv bits')
  | constMem (v : MapExpr n (.bv 8)) : MapExpr n .memory
  | select (m : MapExpr n .memory) (a : MapExpr n (.bv n)) : MapExpr n (.bv 8)
  | store (m : MapExpr n .memory) (a : MapExpr n (.bv n)) (v : MapExpr n (.bv 8)) : MapExpr n .memory
  | mset (m : MapExpr n .memory) (dst len : MapExpr n (.bv n))
      (value : MapExpr n (.bv 8)) : MapExpr n .memory
  | mcopy (md ms : MapExpr n .memory) (dst src len : MapExpr n (.bv n)) : MapExpr n .memory
  | mhavoc (m havoc : MapExpr n .memory) (dst len : MapExpr n (.bv n)) : MapExpr n .memory
  /-- `mfill(M, d, data)` (`RangeExpr.mfill`): sea-mlir v0.6.1 (cfe9cc3) exports it as `mfill` in
  the `--seam` lanes (`validation/import_erased.py`). -/
  | mfill (m : MapExpr n .memory) (dst : MapExpr n (.bv n)) (data : List Byte) : MapExpr n .memory

  | smap (m : MapExpr n .memory) (base : MapExpr n (.bv n)) (entries : MapEntries n) : MapExpr n .memory
  | wselect (w : Width n) (m : MapExpr n .memory) (a : MapExpr n (.bv n))
      (alignment : Nat) : MapExpr n (.bv (8*w.bytes))
  | wstore (w : Width n) (m : MapExpr n .memory) (a : MapExpr n (.bv n))
      (v : MapExpr n (.bv (8*w.bytes))) (alignment : Nat) : MapExpr n .memory
/-- Raw numeral offsets, newest entry first; values may contain nested maps. -/
inductive MapEntries (n : Nat) where
  | nil : MapEntries n
  | cons (offset : Int) (value : MapExpr n (.bv 8)) (rest : MapEntries n) : MapEntries n
end

mutual
def MapExpr.eval {n : Nat} (ρ : Env n) : {s : Ty} → MapExpr n s → s.Value n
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

  | _, .smap m base es => fun a =>
      match es.lookup ρ (a - base.eval ρ) with
      | some v => v
      | none => m.eval ρ a
  | _, .wselect w m a _ => readWide (m.eval ρ) (a.eval ρ) w.bytes
  | _, .wstore _ m a v _ => writeWide (m.eval ρ) (a.eval ρ) (v.eval ρ)
def MapEntries.lookup {n : Nat} (ρ : Env n) (k : Address n) : MapEntries n → Option Byte
  | .nil => none
  | .cons off v es => if k = BitVec.ofInt n off then some (v.eval ρ) else es.lookup ρ k
end

namespace RangeExpr
/-- Wide stores into arbitrary range-language memories, using the byte-store loop. -/
def writeBytes {n w : Nat} (m : RangeExpr n .memory) (a : RangeExpr n (.bv n))
    (v : RangeExpr n (.bv (8*w))) : Nat → RangeExpr n .memory
  | 0 => m
  | k+1 => .store (writeBytes m a v k) (atOffset a k) (.extract (8*k) 8 v)
theorem eval_writeBytes {n w : Nat} (m : RangeExpr n .memory) (a : RangeExpr n (.bv n))
    (v : RangeExpr n (.bv (8*w))) (len : Nat) (ρ : Env n) :
    (writeBytes m a v len).eval ρ = storeBytes (m.eval ρ) (a.eval ρ) (v.eval ρ) len := by
  induction len with
  | zero => rfl
  | succ k ih => simp only [writeBytes, eval, eval_atOffset, ih, storeBytes, byte]
end RangeExpr

mutual
/-- The map-free result type makes residual StoreMaps impossible. Wide macros
are expanded here too; this fuses two production passes semantically. -/
def MapExpr.expand {n : Nat} : {s : Ty} → MapExpr n s → RangeExpr n s
  | _, .core e => .core e
  | _, .ite c t e => .ite c.expand t.expand e.expand
  | _, .eq a b => .eq a.expand b.expand
  | _, .ult a b => .ult a.expand b.expand
  | _, .add a b => .add a.expand b.expand
  | _, .sub a b => .sub a.expand b.expand
  | _, .mul a b => .mul a.expand b.expand
  | _, .udiv a b => .udiv a.expand b.expand
  | _, .sdiv a b => .sdiv a.expand b.expand
  | _, .urem a b => .urem a.expand b.expand
  | _, .srem a b => .srem a.expand b.expand
  | _, .bvAnd a b => .bvAnd a.expand b.expand
  | _, .bvOr a b => .bvOr a.expand b.expand
  | _, .bvXor a b => .bvXor a.expand b.expand
  | _, .shl a b => .shl a.expand b.expand
  | _, .lshr a b => .lshr a.expand b.expand
  | _, .ashr a b => .ashr a.expand b.expand
  | _, .sext k v => .sext k v.expand
  | _, .zext k v => .zext k v.expand
  | _, .ne a b => .ne a.expand b.expand
  | _, .ule a b => .ule a.expand b.expand
  | _, .ugt a b => .ugt a.expand b.expand
  | _, .uge a b => .uge a.expand b.expand
  | _, .slt a b => .slt a.expand b.expand
  | _, .sle a b => .sle a.expand b.expand
  | _, .sgt a b => .sgt a.expand b.expand
  | _, .sge a b => .sge a.expand b.expand
  | _, .umulNoOverflow a b => .umulNoOverflow a.expand b.expand
  | _, .smulNoOverflow a b => .smulNoOverflow a.expand b.expand
  | _, .smulNoUnderflow a b => .smulNoUnderflow a.expand b.expand
  | _, .boolNot a => .boolNot a.expand
  | _, .boolAnd a b => .boolAnd a.expand b.expand
  | _, .boolOr a b => .boolOr a.expand b.expand
  | _, .boolImpl a b => .boolImpl a.expand b.expand
  | _, .boolEq a b => .boolEq a.expand b.expand
  | _, .boolNe a b => .boolNe a.expand b.expand
  | _, .extract start len v => .extract start len v.expand
  | _, .concat a b => .concat a.expand b.expand
  | _, .cast h v => .cast h v.expand
  | _, .constMem v => .constMem v.expand
  | _, .select m a => .select m.expand a.expand
  | _, .store m a v => .store m.expand a.expand v.expand
  | _, .mset m d l v => .mset m.expand d.expand l.expand v.expand
  | _, .mcopy md ms d src l => .mcopy md.expand ms.expand d.expand src.expand l.expand
  | _, .mhavoc m h d l => .mhavoc m.expand h.expand d.expand l.expand
  | _, .mfill m d data => .mfill m.expand d.expand data
  | _, .smap m b es => SMapList.expand b.expand m.expand es.expand
  | _, .wselect w m a al => (RangeRead.mk w m.expand a.expand al).term
  | _, .wstore w m a v _ => RangeExpr.writeBytes m.expand a.expand v.expand w.bytes
def MapEntries.expand {n : Nat} : MapEntries n → List (SMapEntry n)
  | .nil => []
  | .cons off v es => ⟨off, v.expand⟩ :: es.expand
end

mutual
theorem MapExpr.expand_correct {n : Nat} {s : Ty} (e : MapExpr n s) (ρ : Env n) :
    e.expand.eval ρ = e.eval ρ :=
  match e with
  | .core e => by rfl
  | .smap m b es => by
      simp only [MapExpr.expand, SMapList.expand_correct, MapExpr.eval,
        MapExpr.expand_correct m ρ, MapExpr.expand_correct b ρ]
      funext a
      simp only [SMapList.eval]
      have h := MapEntries.expand_lookup_correct es ρ (a - b.eval ρ)
      cases hl : SMapList.lookup (a - b.eval ρ) es.expand <;>
        cases hr : es.lookup ρ (a - b.eval ρ) <;> simp_all
  | .wselect w m a al => by
      simp only [MapExpr.expand, RangeRead.eval_term, MapExpr.eval, MapExpr.expand_correct m ρ, MapExpr.expand_correct a ρ]
  | .wstore w m a v al => by
      simp only [MapExpr.expand, RangeExpr.eval_writeBytes, MapExpr.eval, MapExpr.expand_correct m ρ,
        MapExpr.expand_correct a ρ, MapExpr.expand_correct v ρ]
      exact storeBytes_eq_writeWide _ _ _ w.bounded
  | .ite c t e => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct c ρ,
        MapExpr.expand_correct t ρ, MapExpr.expand_correct e ρ]
  | .eq a b => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ,
        MapExpr.expand_correct b ρ]
  | .ult a b => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ,
        MapExpr.expand_correct b ρ]
  | .add a b => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ,
        MapExpr.expand_correct b ρ]
  | .sub a b => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ,
        MapExpr.expand_correct b ρ]
  | .mul a b => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ,
        MapExpr.expand_correct b ρ]
  | .udiv a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .sdiv a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .urem a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .srem a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .bvAnd a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .bvOr a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .bvXor a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .shl a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .lshr a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .ashr a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .sext k v => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct v ρ]
  | .zext k v => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct v ρ]
  | .ne a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .ule a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .ugt a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .uge a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .slt a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .sle a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .sgt a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .sge a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .umulNoOverflow a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .smulNoOverflow a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .smulNoUnderflow a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .boolNot a => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ]
  | .boolAnd a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .boolOr a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .boolImpl a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .boolEq a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .boolNe a b => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ, MapExpr.expand_correct b ρ]
  | .extract start len v => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct v ρ]
  | .concat a b => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct a ρ,
        MapExpr.expand_correct b ρ]
  | .cast h v => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct v ρ]
  | .constMem v => by simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct v ρ]
  | .select m a => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct m ρ,
        MapExpr.expand_correct a ρ]
  | .store m a v => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct m ρ,
        MapExpr.expand_correct a ρ, MapExpr.expand_correct v ρ]
  | .mset m d l v => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct m ρ,
        MapExpr.expand_correct d ρ, MapExpr.expand_correct l ρ, MapExpr.expand_correct v ρ]
  | .mcopy md ms d src l => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct md ρ,
        MapExpr.expand_correct ms ρ, MapExpr.expand_correct d ρ, MapExpr.expand_correct src ρ,
        MapExpr.expand_correct l ρ]
  | .mhavoc m h d l => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct m ρ,
        MapExpr.expand_correct h ρ, MapExpr.expand_correct d ρ, MapExpr.expand_correct l ρ]
  | .mfill m d data => by
      simp only [MapExpr.expand, RangeExpr.eval, MapExpr.eval, MapExpr.expand_correct m ρ,
        MapExpr.expand_correct d ρ]
termination_by structural e

theorem MapEntries.expand_lookup_correct {n : Nat} (es : MapEntries n) (ρ : Env n) (k : Address n) :
    (SMapList.lookup k es.expand).map (fun v => v.eval ρ) = es.lookup ρ k := by
  cases es with
  | nil => rfl
  | cons off v es =>
      change (if k = BitVec.ofInt n off then some v.expand else SMapList.lookup k es.expand).map
        (fun v => v.eval ρ) = if k = BitVec.ofInt n off then some (v.eval ρ) else es.lookup ρ k
      by_cases h : k = BitVec.ofInt n off
      · simp only [h, ite_true, Option.map_some, MapExpr.expand_correct v ρ]
      · simp only [h, ite_false]
        exact MapEntries.expand_lookup_correct es ρ k
termination_by structural es
end

/-- Map-free range terms embed transparently. No map can be hidden in Expr. -/
def RangeExpr.toMap {n : Nat} : {s : Ty} → RangeExpr n s → MapExpr n s
  | _, .core e => .core e
  | _, .ite c t e => .ite c.toMap t.toMap e.toMap
  | _, .eq a b => .eq a.toMap b.toMap
  | _, .ult a b => .ult a.toMap b.toMap
  | _, .add a b => .add a.toMap b.toMap
  | _, .sub a b => .sub a.toMap b.toMap
  | _, .mul a b => .mul a.toMap b.toMap
  | _, .udiv a b => .udiv a.toMap b.toMap
  | _, .sdiv a b => .sdiv a.toMap b.toMap
  | _, .urem a b => .urem a.toMap b.toMap
  | _, .srem a b => .srem a.toMap b.toMap
  | _, .bvAnd a b => .bvAnd a.toMap b.toMap
  | _, .bvOr a b => .bvOr a.toMap b.toMap
  | _, .bvXor a b => .bvXor a.toMap b.toMap
  | _, .shl a b => .shl a.toMap b.toMap
  | _, .lshr a b => .lshr a.toMap b.toMap
  | _, .ashr a b => .ashr a.toMap b.toMap
  | _, .sext k v => .sext k v.toMap
  | _, .zext k v => .zext k v.toMap
  | _, .ne a b => .ne a.toMap b.toMap
  | _, .ule a b => .ule a.toMap b.toMap
  | _, .ugt a b => .ugt a.toMap b.toMap
  | _, .uge a b => .uge a.toMap b.toMap
  | _, .slt a b => .slt a.toMap b.toMap
  | _, .sle a b => .sle a.toMap b.toMap
  | _, .sgt a b => .sgt a.toMap b.toMap
  | _, .sge a b => .sge a.toMap b.toMap
  | _, .umulNoOverflow a b => .umulNoOverflow a.toMap b.toMap
  | _, .smulNoOverflow a b => .smulNoOverflow a.toMap b.toMap
  | _, .smulNoUnderflow a b => .smulNoUnderflow a.toMap b.toMap
  | _, .boolNot a => .boolNot a.toMap
  | _, .boolAnd a b => .boolAnd a.toMap b.toMap
  | _, .boolOr a b => .boolOr a.toMap b.toMap
  | _, .boolImpl a b => .boolImpl a.toMap b.toMap
  | _, .boolEq a b => .boolEq a.toMap b.toMap
  | _, .boolNe a b => .boolNe a.toMap b.toMap
  | _, .extract start len v => .extract start len v.toMap
  | _, .concat a b => .concat a.toMap b.toMap
  | _, .cast h v => .cast h v.toMap
  | _, .constMem v => .constMem v.toMap
  | _, .select m a => .select m.toMap a.toMap
  | _, .store m a v => .store m.toMap a.toMap v.toMap
  | _, .mset m d l v => .mset m.toMap d.toMap l.toMap v.toMap
  | _, .mcopy md ms d src l => .mcopy md.toMap ms.toMap d.toMap src.toMap l.toMap
  | _, .mhavoc m h d l => .mhavoc m.toMap h.toMap d.toMap l.toMap
  | _, .mfill m d data => .mfill m.toMap d.toMap data

@[simp] theorem MapExpr.expand_ofRange {n : Nat} {s : Ty} (e : RangeExpr n s) :
    e.toMap.expand = e := by
  induction e <;> simp_all only [RangeExpr.toMap, expand]

def MapEntries.ofList {n : Nat} : List (SMapEntry n) → MapEntries n
  | [] => .nil
  | e :: es => .cons e.offset e.value.toMap (ofList es)
@[simp] theorem MapEntries.expand_ofList {n : Nat} (es : List (SMapEntry n)) :
    (ofList es).expand = es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [ofList, expand, MapExpr.expand_ofRange, ih]

def StoreMap.toRecursive {n : Nat} (q : StoreMap n) : MapExpr n .memory :=
  .smap q.memory.toMap q.base.toMap (MapEntries.ofList q.ocl)
@[simp] theorem StoreMap.expand_toRecursive {n : Nat} (q : StoreMap n) :
    q.toRecursive.expand = q.expand := by
  simp only [toRecursive, MapExpr.expand, MapExpr.expand_ofRange, MapEntries.expand_ofList,
    StoreMap.expand]
theorem StoreMap.eval_toRecursive {n : Nat} (q : StoreMap n) (ρ : Env n) :
    q.toRecursive.eval ρ = q.eval ρ := by
  rw [← MapExpr.expand_correct, expand_toRecursive, expand_correct]

/-- Recursive expressions have no residual StoreMap after expansion, by target type. -/
def MapExpr.compileObservation {n : Nat} {s : Ty} (e : MapExpr n s) : Option (Target n s) :=
  e.expand.compileObservation

theorem MapExpr.compileObservation_correct {n : Nat} {s : Ty} (e : MapExpr n s)
    (t : Target n s) (h : e.compileObservation = some t) (ρ : Env n) :
    t.eval ρ = e.eval ρ := by
  rw [← expand_correct]
  exact e.expand.compileObservation_correct t h ρ

@[simp] theorem MapExpr.memory_root_rejected {n : Nat} (e : MapExpr n .memory) :
    e.compileObservation = none := rfl

/-- Accepted rewrite derivations on expanded endpoints imply source equivalence. -/
theorem MapExpr.rewrite_sound {n : Nat} {s : Ty} {P : Env n → Prop}
    (a b : MapExpr n s) (h : SMapDerivation P a.expand b.expand) (ρ : Env n) (hp : P ρ) :
    a.eval ρ = b.eval ρ := by
  rw [← a.expand_correct, ← b.expand_correct]
  exact h.sound ρ hp

theorem MapExpr.rewrite_compiled {n : Nat} {s : Ty} {P : Env n → Prop}
    (a b : MapExpr n s) (h : SMapDerivation P a.expand b.expand)
    (ta tb : Target n s) (ha : a.compileObservation = some ta)
    (hb : b.compileObservation = some tb) (ρ : Env n) (hp : P ρ) :
    ta.eval ρ = tb.eval ρ := h.compiled ta tb ha hb ρ hp
end SeaM
