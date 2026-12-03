-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Basic

/-! Typed pointer-source terms, independent evaluation, and address erasure.
The flags on an index do not assert their promises: later rules must name them
as hypotheses. This module establishes observable meaning, not metadata recovery. -/
namespace SeaM.Pointer

inductive IndexFlag where
  | plain | nusw | nuw
  deriving DecidableEq

mutual
inductive Term (n : Nat) : PTy → Type where
  | var (s : PTy) (name : Nat) : Term n s
  | bool (b : Bool) : Term n .bool
  | bv {bits : Nat} (v : BitVec bits) : Term n (.bv bits)
  | ite {s : PTy} (c : Term n .bool) (t e : Term n s) : Term n s
  | eq {bits : Nat} (a b : Term n (.bv bits)) : Term n .bool
  | ult {bits : Nat} (a b : Term n (.bv bits)) : Term n .bool
  | add {bits : Nat} (a b : Term n (.bv bits)) : Term n (.bv bits)
  | sub {bits : Nat} (a b : Term n (.bv bits)) : Term n (.bv bits)
  | mul {bits : Nat} (a b : Term n (.bv bits)) : Term n (.bv bits)
  /-- This and the following scalar operators (to `boolNe`) are those of `Expr` (`SeaM.Expr.udiv`):
  SMT-LIB total semantics, as in sea-mlir's `Semantics.cpp`. -/
  | udiv {bits : Nat} (a b : Term n (.bv bits)) : Term n (.bv bits)
  | sdiv {bits : Nat} (a b : Term n (.bv bits)) : Term n (.bv bits)
  | urem {bits : Nat} (a b : Term n (.bv bits)) : Term n (.bv bits)
  | srem {bits : Nat} (a b : Term n (.bv bits)) : Term n (.bv bits)
  | bvAnd {bits : Nat} (a b : Term n (.bv bits)) : Term n (.bv bits)
  | bvOr {bits : Nat} (a b : Term n (.bv bits)) : Term n (.bv bits)
  | bvXor {bits : Nat} (a b : Term n (.bv bits)) : Term n (.bv bits)
  | shl {bits : Nat} (a b : Term n (.bv bits)) : Term n (.bv bits)
  | lshr {bits : Nat} (a b : Term n (.bv bits)) : Term n (.bv bits)
  | ashr {bits : Nat} (a b : Term n (.bv bits)) : Term n (.bv bits)
  | sext {bits : Nat} (k : Nat) (v : Term n (.bv bits)) : Term n (.bv (bits + k))
  | zext {bits : Nat} (k : Nat) (v : Term n (.bv bits)) : Term n (.bv (bits + k))
  | ne {bits : Nat} (a b : Term n (.bv bits)) : Term n .bool
  | ule {bits : Nat} (a b : Term n (.bv bits)) : Term n .bool
  | ugt {bits : Nat} (a b : Term n (.bv bits)) : Term n .bool
  | uge {bits : Nat} (a b : Term n (.bv bits)) : Term n .bool
  | slt {bits : Nat} (a b : Term n (.bv bits)) : Term n .bool
  | sle {bits : Nat} (a b : Term n (.bv bits)) : Term n .bool
  | sgt {bits : Nat} (a b : Term n (.bv bits)) : Term n .bool
  | sge {bits : Nat} (a b : Term n (.bv bits)) : Term n .bool
  | umulNoOverflow {bits : Nat} (a b : Term n (.bv bits)) : Term n .bool
  | smulNoOverflow {bits : Nat} (a b : Term n (.bv bits)) : Term n .bool
  | smulNoUnderflow {bits : Nat} (a b : Term n (.bv bits)) : Term n .bool
  | boolNot (a : Term n .bool) : Term n .bool
  | boolAnd (a b : Term n .bool) : Term n .bool
  | boolOr (a b : Term n .bool) : Term n .bool
  | boolImpl (a b : Term n .bool) : Term n .bool
  | boolEq (a b : Term n .bool) : Term n .bool
  | boolNe (a b : Term n .bool) : Term n .bool
  | extract {bits : Nat} (start len : Nat) (v : Term n (.bv bits)) : Term n (.bv len)
  | concat {hi lo : Nat} (a : Term n (.bv hi)) (b : Term n (.bv lo)) : Term n (.bv (hi+lo))
  | cast {bits bits' : Nat} (h : bits = bits') (v : Term n (.bv bits)) : Term n (.bv bits')
  | addr (p : Term n .ptr) : Term n (.bv n)
  | toInt (p : Term n .ptr) : Term n (.bv n)
  | toBits (p : Term n .ptr) : Term n (.bv n)
  | fromInt (v : Term n (.bv n)) : Term n .ptr
  | fromBits (v : Term n (.bv n)) : Term n .ptr
  | ptrEq (p q : Term n .ptr) : Term n .bool
  /-- IS_OVERLAP(p, 1, q, 1), the currently emitted alias query. -/
  | unitOverlap (p q : Term n .ptr) : Term n .bool
  | diff (p q : Term n .ptr) : Term n (.bv n)
  | index (base : Term n .ptr) (indices : Indices n) (constant byteOffset : Int)
      (flag : IndexFlag) : Term n .ptr
  | offset (indices : Indices n) (constant byteOffset : Int) : Term n (.bv n)
  | constMem (v : Term n (.bv 8)) : Term n .memory
  | select (m : Term n .memory) (a : Term n .ptr) : Term n (.bv 8)
  | store (m : Term n .memory) (a : Term n .ptr) (v : Term n (.bv 8)) : Term n .memory
  | mset (m : Term n .memory) (dst : Term n .ptr) (len : Term n (.bv n))
      (value : Term n (.bv 8)) : Term n .memory
  | mcopy (md ms : Term n .memory) (dst src : Term n .ptr)
      (len : Term n (.bv n)) : Term n .memory
  | mhavoc (m havoc : Term n .memory) (dst : Term n .ptr)
      (len : Term n (.bv n)) : Term n .memory
  /-- `mfill(M, d, n, data)` (sea-mlir cfe9cc3, `MEM_FILL`, `include/sea/Expr/ExprOpArray.hh`;
  `docs/design/MemFill.md`): the bytes of `data` at `d`, `d + 1`, …. The length `n` is the
  data's, as in the export (`tools/sea-seam-export/sea-seam-export.cpp:458-473`). -/
  | mfill (m : Term n .memory) (dst : Term n .ptr) (data : List Byte) : Term n .memory
  | smap (m : Term n .memory) (base : Term n .ptr) (entries : Entries n) : Term n .memory
  | wselect (w : Width n) (m : Term n .memory) (a : Term n .ptr)
      (alignment : Nat) : Term n (.bv (8*w.bytes))
  | wstore (w : Width n) (m : Term n .memory) (a : Term n .ptr)
      (v : Term n (.bv (8*w.bytes))) (alignment : Nat) : Term n .memory
/-- Newest entry first, with offsets normalized only when comparing addresses. -/
inductive Entries (n : Nat) where
  | nil : Entries n
  | cons (offset : Int) (value : Term n (.bv 8)) (rest : Entries n) : Entries n
/-- Each index may itself depend on loads, including loads through pointers. -/
inductive Indices (n : Nat) where
  | nil : Indices n
  | cons (value : Term n (.bv n)) (stride : Int) (rest : Indices n) : Indices n
end

mutual
def Term.eval {n : Nat} (ρ : Environment n) : {s : PTy} → Term n s → s.Value n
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
  | _, .addr p => (p.eval ρ).addr
  | _, .toInt p => (p.eval ρ).addr
  | _, .toBits p => (p.eval ρ).addr
  | _, .fromInt v => fromRaw (v.eval ρ)
  | _, .fromBits v => fromRaw (v.eval ρ)
  | _, .ptrEq p q => Pointer.ptrEq (p.eval ρ) (q.eval ρ)
  | _, .unitOverlap p q => Pointer.ptrEq (p.eval ρ) (q.eval ρ)
  | _, .diff p q => (p.eval ρ).addr - (q.eval ρ).addr
  | _, .index b xs c k _ => (b.eval ρ).add (xs.eval ρ + BitVec.ofInt n c + BitVec.ofInt n k)
  | _, .offset xs c k => xs.eval ρ + BitVec.ofInt n c + BitVec.ofInt n k
  | _, .constMem v => fun _ => v.eval ρ
  | _, .select m a => m.eval ρ (a.eval ρ).addr
  | _, .store m a v => storeByte (m.eval ρ) (a.eval ρ).addr (v.eval ρ)
  | _, .mset m d l v => rangeSet (m.eval ρ) (d.eval ρ).addr (l.eval ρ) (v.eval ρ)
  | _, .mcopy md ms d src l => rangeCopy (md.eval ρ) (ms.eval ρ) (d.eval ρ).addr (src.eval ρ).addr (l.eval ρ)
  | _, .mhavoc m h d l => rangeHavoc (m.eval ρ) (h.eval ρ) (d.eval ρ).addr (l.eval ρ)
  | _, .mfill m d data => rangeFill (m.eval ρ) (d.eval ρ).addr data
  | _, .smap m b es => fun a => match es.lookup ρ (a - (b.eval ρ).addr) with
      | some v => v
      | none => m.eval ρ a
  | _, .wselect w m a _ => readWide (m.eval ρ) (a.eval ρ).addr w.bytes
  | _, .wstore _ m a v _ => writeWide (m.eval ρ) (a.eval ρ).addr (v.eval ρ)
def Entries.lookup {n : Nat} (ρ : Environment n) (k : Address n) : Entries n → Option Byte
  | .nil => none
  | .cons off v es => if k = BitVec.ofInt n off then some (v.eval ρ) else es.lookup ρ k
def Indices.eval {n : Nat} (ρ : Environment n) : Indices n → Address n
  | .nil => 0
  | .cons x stride xs => x.eval ρ * BitVec.ofInt n stride + xs.eval ρ
end

mutual
def Term.erase {n : Nat} : {s : PTy} → Term n s → MapExpr n (s.erase n)
  | _, .var s name => .core (.var (s.erase n) (variableName s name))
  | _, .bool b => .core (.bool b)
  | _, .bv v => .core (.bv v)
  | _, .ite c t e => .ite c.erase t.erase e.erase
  | _, .eq a b => .eq a.erase b.erase
  | _, .ult a b => .ult a.erase b.erase
  | _, .add a b => .add a.erase b.erase
  | _, .sub a b => .sub a.erase b.erase
  | _, .mul a b => .mul a.erase b.erase
  | _, .udiv a b => .udiv a.erase b.erase
  | _, .sdiv a b => .sdiv a.erase b.erase
  | _, .urem a b => .urem a.erase b.erase
  | _, .srem a b => .srem a.erase b.erase
  | _, .bvAnd a b => .bvAnd a.erase b.erase
  | _, .bvOr a b => .bvOr a.erase b.erase
  | _, .bvXor a b => .bvXor a.erase b.erase
  | _, .shl a b => .shl a.erase b.erase
  | _, .lshr a b => .lshr a.erase b.erase
  | _, .ashr a b => .ashr a.erase b.erase
  | _, .sext k v => .sext k v.erase
  | _, .zext k v => .zext k v.erase
  | _, .ne a b => .ne a.erase b.erase
  | _, .ule a b => .ule a.erase b.erase
  | _, .ugt a b => .ugt a.erase b.erase
  | _, .uge a b => .uge a.erase b.erase
  | _, .slt a b => .slt a.erase b.erase
  | _, .sle a b => .sle a.erase b.erase
  | _, .sgt a b => .sgt a.erase b.erase
  | _, .sge a b => .sge a.erase b.erase
  | _, .umulNoOverflow a b => .umulNoOverflow a.erase b.erase
  | _, .smulNoOverflow a b => .smulNoOverflow a.erase b.erase
  | _, .smulNoUnderflow a b => .smulNoUnderflow a.erase b.erase
  | _, .boolNot a => .boolNot a.erase
  | _, .boolAnd a b => .boolAnd a.erase b.erase
  | _, .boolOr a b => .boolOr a.erase b.erase
  | _, .boolImpl a b => .boolImpl a.erase b.erase
  | _, .boolEq a b => .boolEq a.erase b.erase
  | _, .boolNe a b => .boolNe a.erase b.erase
  | _, .extract start len v => .extract start len v.erase
  | _, .concat a b => .concat a.erase b.erase
  | _, .cast h v => .cast h v.erase
  | _, .addr p => p.erase
  | _, .toInt p => p.erase
  | _, .toBits p => p.erase
  | _, .fromInt v => v.erase
  | _, .fromBits v => v.erase
  | _, .ptrEq p q => .eq p.erase q.erase
  | _, .unitOverlap p q => .eq p.erase q.erase
  | _, .diff p q => .sub p.erase q.erase
  | _, .index b xs c k _ => .add b.erase (.add (.add xs.erase (.core (.bv (BitVec.ofInt n c)))) (.core (.bv (BitVec.ofInt n k))))
  | _, .offset xs c k => .add (.add xs.erase (.core (.bv (BitVec.ofInt n c)))) (.core (.bv (BitVec.ofInt n k)))
  | _, .constMem v => .constMem v.erase
  | _, .select m a => .select m.erase a.erase
  | _, .store m a v => .store m.erase a.erase v.erase
  | _, .mset m d l v => .mset m.erase d.erase l.erase v.erase
  | _, .mcopy md ms d src l => .mcopy md.erase ms.erase d.erase src.erase l.erase
  | _, .mhavoc m h d l => .mhavoc m.erase h.erase d.erase l.erase
  | _, .mfill m d data => .mfill m.erase d.erase data
  | _, .smap m b es => .smap m.erase b.erase es.erase
  | _, .wselect w m a al => .wselect w m.erase a.erase al
  | _, .wstore w m a v al => .wstore w m.erase a.erase v.erase al
def Entries.erase {n : Nat} : Entries n → MapEntries n
  | .nil => .nil
  | .cons off v es => .cons off v.erase es.erase
def Indices.erase {n : Nat} : Indices n → MapExpr n (.bv n)
  | .nil => .core (.bv 0)
  | .cons x stride xs => .add (.mul x.erase (.core (.bv (BitVec.ofInt n stride)))) xs.erase
end

mutual
/-- Erasure preserves observations under any related pair of environments. -/
theorem Term.erase_correct {n : Nat} {s : PTy} (e : Term n s)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) :
    e.erase.eval σ = observe s (e.eval ρ) :=
  match e with
  | .var s name => by
      exact hρ s name
  | .bool b => by
      rfl
  | .bv v => by
      rfl
  | .ite c t e => by
      simp only [Term.erase, Term.eval, MapExpr.eval, Term.erase_correct c ρ σ hρ,
        Term.erase_correct t ρ σ hρ, Term.erase_correct e ρ σ hρ]
      exact (observe_ite _ (c.eval ρ) (t.eval ρ) (e.eval ρ)).symm
  | .eq a b => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ,
        Term.erase_correct b ρ σ hρ]
  | .ult a b => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ,
        Term.erase_correct b ρ σ hρ]
  | .add a b => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ,
        Term.erase_correct b ρ σ hρ]
  | .sub a b => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ,
        Term.erase_correct b ρ σ hρ]
  | .mul a b => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ,
        Term.erase_correct b ρ σ hρ]
  | .udiv a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .sdiv a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .urem a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .srem a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .bvAnd a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .bvOr a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .bvXor a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .shl a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .lshr a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .ashr a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .sext k v => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct v ρ σ hρ]
  | .zext k v => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct v ρ σ hρ]
  | .ne a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .ule a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .ugt a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .uge a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .slt a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .sle a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .sgt a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .sge a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .umulNoOverflow a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .smulNoOverflow a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .smulNoUnderflow a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .boolNot a => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ]
  | .boolAnd a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .boolOr a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .boolImpl a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .boolEq a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .boolNe a b => by simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ, Term.erase_correct b ρ σ hρ]
  | .extract start len v => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct v ρ σ hρ]
  | .concat a b => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct a ρ σ hρ,
        Term.erase_correct b ρ σ hρ]
  | .cast h v => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct v ρ σ hρ]
  | .addr p => by
      simp only [Term.erase, Term.eval, observe, Term.erase_correct p ρ σ hρ]
  | .toInt p => by
      simp only [Term.erase, Term.eval, observe, Term.erase_correct p ρ σ hρ]
  | .toBits p => by
      simp only [Term.erase, Term.eval, observe, Term.erase_correct p ρ σ hρ]
  | .fromInt v => by
      simp only [Term.erase, Term.eval, observe, Term.erase_correct v ρ σ hρ, addr_fromRaw]
  | .fromBits v => by
      simp only [Term.erase, Term.eval, observe, Term.erase_correct v ρ σ hρ, addr_fromRaw]
  | .ptrEq p q => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct p ρ σ hρ,
        Term.erase_correct q ρ σ hρ, Pointer.ptrEq]
  | .unitOverlap p q => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct p ρ σ hρ,
        Term.erase_correct q ρ σ hρ, Pointer.ptrEq]
  | .diff p q => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct p ρ σ hρ,
        Term.erase_correct q ρ σ hρ]
  | .index b xs c k _ => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct b ρ σ hρ,
        Indices.erase_correct xs ρ σ hρ, Expr.eval, Value.addr_add]
  | .offset xs c k => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Indices.erase_correct xs ρ σ hρ,
        Expr.eval]
  | .constMem v => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct v ρ σ hρ]
  | .select m a => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct m ρ σ hρ,
        Term.erase_correct a ρ σ hρ]
  | .store m a v => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct m ρ σ hρ,
        Term.erase_correct a ρ σ hρ, Term.erase_correct v ρ σ hρ]
  | .mset m d l v => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct m ρ σ hρ,
        Term.erase_correct d ρ σ hρ, Term.erase_correct l ρ σ hρ, Term.erase_correct v ρ σ hρ]
  | .mcopy md ms d src l => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct md ρ σ hρ,
        Term.erase_correct ms ρ σ hρ, Term.erase_correct d ρ σ hρ, Term.erase_correct src ρ σ hρ,
        Term.erase_correct l ρ σ hρ]
  | .mhavoc m h d l => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct m ρ σ hρ,
        Term.erase_correct h ρ σ hρ, Term.erase_correct d ρ σ hρ, Term.erase_correct l ρ σ hρ]
  | .mfill m d data => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct m ρ σ hρ,
        Term.erase_correct d ρ σ hρ]
  | .smap m b es => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct m ρ σ hρ,
        Term.erase_correct b ρ σ hρ, Entries.erase_correct es ρ σ hρ]
      rfl
  | .wselect w m a al => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct m ρ σ hρ,
        Term.erase_correct a ρ σ hρ]
  | .wstore w m a v al => by
      simp only [Term.erase, Term.eval, MapExpr.eval, observe, Term.erase_correct m ρ σ hρ,
        Term.erase_correct a ρ σ hρ, Term.erase_correct v ρ σ hρ]
termination_by structural e

theorem Entries.erase_correct {n : Nat} (es : Entries n)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (k : Address n) :
    es.erase.lookup σ k = es.lookup ρ k :=
  match es with
  | .nil => rfl
  | .cons off v es => by
      simp only [Entries.erase, Entries.lookup, MapEntries.lookup,
        Term.erase_correct v ρ σ hρ, observe, Entries.erase_correct es ρ σ hρ k]
termination_by structural es

theorem Indices.erase_correct {n : Nat} (xs : Indices n)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) :
    xs.erase.eval σ = xs.eval ρ :=
  match xs with
  | .nil => rfl
  | .cons x stride xs => by
      simp only [Indices.erase, Indices.eval, MapExpr.eval, Expr.eval,
        Term.erase_correct x ρ σ hρ, observe, Indices.erase_correct xs ρ σ hρ]
termination_by structural xs
end

/-- Compilation under any related environment, including a lifted solver model. -/
theorem Term.compile_correct_related {n : Nat} {s : PTy} (e : Term n s)
    (t : Target n (s.erase n)) (hc : e.erase.compileObservation = some t)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) :
    t.eval σ = observe s (e.eval ρ) := by
  rw [MapExpr.compileObservation_correct e.erase t hc]
  exact e.erase_correct ρ σ hρ

/-- The new source boundary composes with the existing memory compiler. -/
theorem Term.compile_correct {n : Nat} {s : PTy} (e : Term n s)
    (t : Target n (s.erase n)) (hc : e.erase.compileObservation = some t)
    (ρ : Environment n) :
    t.eval (eraseEnv ρ) = observe s (e.eval ρ) := by
  exact e.compile_correct_related t hc ρ (eraseEnv ρ) (eraseEnv_related ρ)

/-- Existing memory derivations connect typed endpoints under their stated premise.
This is a transport theorem; it does not claim all new pointer rewrites have
already been derived in SMapDerivation. -/
theorem Term.rewrite_compiled {n : Nat} {s : PTy} {P : Env n → Prop}
    (a b : Term n s) (d : SMapDerivation P a.erase.expand b.erase.expand)
    (ta tb : Target n (s.erase n))
    (ha : a.erase.compileObservation = some ta)
    (hb : b.erase.compileObservation = some tb)
    (ρ : Environment n) (hp : P (eraseEnv ρ)) :
    ta.eval (eraseEnv ρ) = tb.eval (eraseEnv ρ) :=
  MapExpr.rewrite_compiled a.erase b.erase d ta tb ha hb (eraseEnv ρ) hp

/-- A source-level conditional equation. Premises are not inferred or discharged. -/
def Term.ObsEquiv {n : Nat} {s : PTy} (P : Environment n → Prop)
    (a b : Term n s) : Prop :=
  ∀ ρ, P ρ → observe s (a.eval ρ) = observe s (b.eval ρ)

theorem Term.obs_equiv_erase {n : Nat} {s : PTy} (a b : Term n s)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ)
    (h : observe s (a.eval ρ) = observe s (b.eval ρ)) :
    a.erase.eval σ = b.erase.eval σ := by
  rw [a.erase_correct ρ σ hρ, b.erase_correct ρ σ hρ, h]

/-- Typed rule proofs transfer directly to compiled endpoints. The caller must
establish the source premise in the related environment; metadata-dependent
premises are not automatically preserved by erasure or model lifting. -/
theorem Term.ObsEquiv.compiled {n : Nat} {s : PTy} {P : Environment n → Prop}
    {a b : Term n s} (h : Term.ObsEquiv P a b)
    (ta tb : Target n (s.erase n))
    (ha : a.erase.compileObservation = some ta)
    (hb : b.erase.compileObservation = some tb)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (hp : P ρ) :
    ta.eval σ = tb.eval σ := by
  rw [a.compile_correct_related ta ha ρ σ hρ, b.compile_correct_related tb hb ρ σ hρ]
  exact h ρ hp

/-- Both verdict directions for a Boolean query. External side conditions must
be included in the query or related separately; no metadata constraints are implied. -/
theorem Term.sat_iff_compiled {n : Nat} (e : Term n .bool) (t : Target n .bool)
    (hc : e.erase.compileObservation = some t) :
    (∃ ρ, e.eval ρ = true) ↔ (∃ σ, t.eval σ = true) := by
  constructor
  · rintro ⟨ρ, h⟩
    exact ⟨eraseEnv ρ, (e.compile_correct t hc ρ).trans h⟩
  · rintro ⟨σ, h⟩
    refine ⟨liftEnv σ, ?_⟩
    exact (e.compile_correct_related t hc (liftEnv σ) σ (liftEnv_related σ)).symm.trans h

end SeaM.Pointer
