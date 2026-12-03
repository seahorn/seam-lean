-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Keyed.Rules

namespace SeaM.Pointer

/-- One-level consumer syntax. Keyed memories and their read keys use the old
scalar Term language, so a companion read cannot feed another keyed operation. -/
inductive CompanionExpr (n : Nat) : PTy → Type where
  | boolean (t : Term n .bool) : CompanionExpr n .bool
  | bvTerm {w : Nat} (t : Term n (.bv w)) : CompanionExpr n (.bv w)
  | pointer (t : Term n .ptr) : CompanionExpr n .ptr
  | read (m : KeyedExpr n) (key : Term n .ptr) : CompanionExpr n .ptr
  | ite {s : PTy} (c : CompanionExpr n .bool) (t e : CompanionExpr n s) : CompanionExpr n s
  | toBits (p : CompanionExpr n .ptr) : CompanionExpr n (.bv n)
  | fromBits (bits : CompanionExpr n (.bv n)) : CompanionExpr n .ptr
  | eq {bits : Nat} (a b : CompanionExpr n (.bv bits)) : CompanionExpr n .bool
  | ptrEq (a b : CompanionExpr n .ptr) : CompanionExpr n .bool
  | diff (a b : CompanionExpr n .ptr) : CompanionExpr n (.bv n)
  | unitOverlap (a b : CompanionExpr n .ptr) : CompanionExpr n .bool
  /-- The export's `implies` over operands that read a keyed memory. -/
  | boolImpl (a b : CompanionExpr n .bool) : CompanionExpr n .bool
  | index (base : CompanionExpr n .ptr) (indices : Indices n) (constant byteOffset : Int)
      (flag : IndexFlag) : CompanionExpr n .ptr
  | memory (m : Term n .memory) : CompanionExpr n .memory
  | select (m : CompanionExpr n .memory) (a : CompanionExpr n .ptr) : CompanionExpr n (.bv 8)
  | store (m : CompanionExpr n .memory) (a : CompanionExpr n .ptr)
      (v : CompanionExpr n (.bv 8)) : CompanionExpr n .memory

  | extract {bits : Nat} (start len : Nat) (v : CompanionExpr n (.bv bits)) : CompanionExpr n (.bv len)
  | concat {hi lo : Nat} (a : CompanionExpr n (.bv hi)) (b : CompanionExpr n (.bv lo)) : CompanionExpr n (.bv (hi + lo))
  | cast {bits bits' : Nat} (h : bits = bits') (v : CompanionExpr n (.bv bits)) : CompanionExpr n (.bv bits')
  | wselect (w : Width n) (m : CompanionExpr n .memory) (a : CompanionExpr n .ptr)
      (alignment : Nat) : CompanionExpr n (.bv (8 * w.bytes))
  | wstore (w : Width n) (m : CompanionExpr n .memory) (a : CompanionExpr n .ptr)
      (v : CompanionExpr n (.bv (8 * w.bytes))) (alignment : Nat) : CompanionExpr n .memory

  | mset (m : CompanionExpr n .memory) (dst : CompanionExpr n .ptr)
      (len : CompanionExpr n (.bv n)) (value : CompanionExpr n (.bv 8)) : CompanionExpr n .memory
  | mcopy (md ms : CompanionExpr n .memory) (dst src : CompanionExpr n .ptr)
      (len : CompanionExpr n (.bv n)) : CompanionExpr n .memory
  | mhavoc (m havoc : CompanionExpr n .memory) (dst : CompanionExpr n .ptr)
      (len : CompanionExpr n (.bv n)) : CompanionExpr n .memory

def CompanionExpr.eval {n : Nat} (ρ : Environment n) (κ : KeyedEnv n) :
    {s : PTy} → CompanionExpr n s → s.Value n
  | _, .boolean t => t.eval ρ
  | _, .bvTerm t => t.eval ρ
  | _, .pointer t => t.eval ρ
  | _, .read m key => m.eval ρ κ (key.eval ρ).addr
  | _, .ite c t e => if c.eval ρ κ then t.eval ρ κ else e.eval ρ κ
  | _, .toBits p => (p.eval ρ κ).addr
  | _, .fromBits bits => fromRaw (bits.eval ρ κ)
  | _, .eq a b => a.eval ρ κ == b.eval ρ κ
  | _, .ptrEq a b => Pointer.ptrEq (a.eval ρ κ) (b.eval ρ κ)
  | _, .diff a b => (a.eval ρ κ).addr - (b.eval ρ κ).addr
  | _, .unitOverlap a b => Pointer.ptrEq (a.eval ρ κ) (b.eval ρ κ)
  | _, .boolImpl a b => !(a.eval ρ κ) || b.eval ρ κ
  | _, .index b xs c k _ => (b.eval ρ κ).add (xs.eval ρ + BitVec.ofInt n c + BitVec.ofInt n k)
  | _, .memory m => m.eval ρ
  | _, .select m a => m.eval ρ κ (a.eval ρ κ).addr
  | _, .store m a v => storeByte (m.eval ρ κ) (a.eval ρ κ).addr (v.eval ρ κ)

  | _, .extract start len v => (v.eval ρ κ).extractLsb' start len
  | _, .concat a b => a.eval ρ κ ++ b.eval ρ κ
  | _, .cast h v => (v.eval ρ κ).cast h
  | _, .wselect w m a _ => readWide (m.eval ρ κ) (a.eval ρ κ).addr w.bytes
  | _, .wstore _ m a v _ => writeWide (m.eval ρ κ) (a.eval ρ κ).addr (v.eval ρ κ)

  | _, .mset m dst len v => rangeSet (m.eval ρ κ) (dst.eval ρ κ).addr (len.eval ρ κ) (v.eval ρ κ)
  | _, .mcopy md ms dst src len =>
      rangeCopy (md.eval ρ κ) (ms.eval ρ κ) (dst.eval ρ κ).addr (src.eval ρ κ).addr (len.eval ρ κ)
  | _, .mhavoc m h dst len => rangeHavoc (m.eval ρ κ) (h.eval ρ κ) (dst.eval ρ κ).addr (len.eval ρ κ)

/-- Existing scalar targets, keyed reads and their scalar/data-memory consumers.
This layer retains root arrays and is not an Ackermann/BV backend.
`memoryReader` embeds the existing meta-level range read builder: it is not
serialized as a lambda or a whole-memory SMT term. memoryBuild additionally
allows keyed reads in the builder body; both constructors have logical,
extensional memory semantics. Compiler-generated builders are substitutive;
the function types alone do not guarantee that property. -/
inductive CompanionTarget (n : Nat) : Ty → Type where
  | memoryBuild (r : Target n (.bv n) → CompanionTarget n (.bv 8)) : CompanionTarget n .memory
  | ult {bits : Nat} (a b : CompanionTarget n (.bv bits)) : CompanionTarget n .bool
  | scalar {s : Ty} (t : Target n s) : CompanionTarget n s
  | memoryReader (r : Target n (.bv n) → Target n (.bv 8)) : CompanionTarget n .memory
  | read (r : KeyedReadTarget n) : CompanionTarget n (.bv n)
  | ite {s : Ty} (c : CompanionTarget n .bool) (t e : CompanionTarget n s) : CompanionTarget n s
  | eq {bits : Nat} (a b : CompanionTarget n (.bv bits)) : CompanionTarget n .bool
  | sub {bits : Nat} (a b : CompanionTarget n (.bv bits)) : CompanionTarget n (.bv bits)
  | add {bits : Nat} (a b : CompanionTarget n (.bv bits)) : CompanionTarget n (.bv bits)
  | select (m : CompanionTarget n .memory) (a : CompanionTarget n (.bv n)) : CompanionTarget n (.bv 8)
  | store (m : CompanionTarget n .memory) (a : CompanionTarget n (.bv n))
      (v : CompanionTarget n (.bv 8)) : CompanionTarget n .memory

  | extract {bits : Nat} (start len : Nat) (v : CompanionTarget n (.bv bits)) : CompanionTarget n (.bv len)
  | concat {hi lo : Nat} (a : CompanionTarget n (.bv hi)) (b : CompanionTarget n (.bv lo)) : CompanionTarget n (.bv (hi + lo))
  | cast {bits bits' : Nat} (h : bits = bits') (v : CompanionTarget n (.bv bits)) : CompanionTarget n (.bv bits')

def CompanionTarget.eval {n : Nat} (σ : Env n) (κ : KeyedTargetEnv n) :
    {s : Ty} → CompanionTarget n s → s.Value n
  | _, .memoryBuild r => fun a => (r (.bv a)).eval σ κ
  | _, .ult a b => decide ((a.eval σ κ).toNat < (b.eval σ κ).toNat)
  | _, .scalar t => t.eval σ
  | _, .read r => r.eval σ κ
  | _, .memoryReader r => fun a => (r (.bv a)).eval σ
  | _, .ite c t e => if c.eval σ κ then t.eval σ κ else e.eval σ κ
  | _, .eq a b => a.eval σ κ == b.eval σ κ
  | _, .sub a b => a.eval σ κ - b.eval σ κ
  | _, .add a b => a.eval σ κ + b.eval σ κ
  | _, .select m a => m.eval σ κ (a.eval σ κ)
  | _, .store m a v => storeByte (m.eval σ κ) (a.eval σ κ) (v.eval σ κ)

  | _, .extract start len v => (v.eval σ κ).extractLsb' start len
  | _, .concat a b => a.eval σ κ ++ b.eval σ κ
  | _, .cast h v => (v.eval σ κ).cast h

/-- Range read builders retain their explicit source snapshot/shared havoc memory.
The builder argument is an old Target term; its body can contain keyed reads. -/
def CompanionTarget.setRead {n : Nat} (m : CompanionTarget n .memory)
    (dst len : CompanionTarget n (.bv n)) (v : CompanionTarget n (.bv 8))
    (j : Target n (.bv n)) : CompanionTarget n (.bv 8) :=
  .ite (.ult (.sub (.scalar j) dst) len) v (.select m (.scalar j))

def CompanionTarget.copyRead {n : Nat} (md ms : CompanionTarget n .memory)
    (dst src len : CompanionTarget n (.bv n)) (j : Target n (.bv n)) : CompanionTarget n (.bv 8) :=
  .ite (.ult (.sub (.scalar j) dst) len)
    (.select ms (.add src (.sub (.scalar j) dst))) (.select md (.scalar j))

def CompanionTarget.havocRead {n : Nat} (m h : CompanionTarget n .memory)
    (dst len : CompanionTarget n (.bv n)) (j : Target n (.bv n)) : CompanionTarget n (.bv 8) :=
  .ite (.ult (.sub (.scalar j) dst) len) (.select h (.scalar j)) (.select m (.scalar j))

theorem CompanionTarget.setRead_eval {n : Nat} (m : CompanionTarget n .memory)
    (dst len : CompanionTarget n (.bv n)) (v : CompanionTarget n (.bv 8))
    (j : Target n (.bv n)) (σ : Env n) (κ : KeyedTargetEnv n) :
    (setRead m dst len v j).eval σ κ =
      rangeSet (m.eval σ κ) (dst.eval σ κ) (len.eval σ κ) (v.eval σ κ) (j.eval σ) := by
  simp only [setRead, eval, rangeSet, inRange, distance]
  congr 1
  exact decide_eq_true_eq

theorem CompanionTarget.copyRead_eval {n : Nat} (md ms : CompanionTarget n .memory)
    (dst src len : CompanionTarget n (.bv n)) (j : Target n (.bv n))
    (σ : Env n) (κ : KeyedTargetEnv n) :
    (copyRead md ms dst src len j).eval σ κ =
      rangeCopy (md.eval σ κ) (ms.eval σ κ) (dst.eval σ κ) (src.eval σ κ) (len.eval σ κ) (j.eval σ) := by
  simp only [copyRead, eval, rangeCopy, inRange, distance]
  congr 1
  exact decide_eq_true_eq

theorem CompanionTarget.havocRead_eval {n : Nat} (m h : CompanionTarget n .memory)
    (dst len : CompanionTarget n (.bv n)) (j : Target n (.bv n))
    (σ : Env n) (κ : KeyedTargetEnv n) :
    (havocRead m h dst len j).eval σ κ =
      rangeHavoc (m.eval σ κ) (h.eval σ κ) (dst.eval σ κ) (len.eval σ κ) (j.eval σ) := by
  simp only [havocRead, eval, rangeHavoc, inRange, distance]
  congr 1
  exact decide_eq_true_eq

/-- Little-endian byte expansion; the target has no wide-access primitive. -/
def CompanionTarget.readBytes {n : Nat} (m : CompanionTarget n .memory)
    (a : CompanionTarget n (.bv n)) : (w : Nat) → CompanionTarget n (.bv (8*w))
  | 0 => .scalar (.bv 0)
  | k+1 => .cast (by omega) (.concat (.select m (.add a (.scalar (.bv (BitVec.ofNat n k)))))
      (readBytes m a k))

def CompanionTarget.writeBytes {n w : Nat} (m : CompanionTarget n .memory)
    (a : CompanionTarget n (.bv n)) (v : CompanionTarget n (.bv (8*w))) :
    Nat → CompanionTarget n .memory
  | 0 => m
  | k+1 => .store (writeBytes m a v k) (.add a (.scalar (.bv (BitVec.ofNat n k))))
      (.extract (8*k) 8 v)

theorem CompanionTarget.readBytes_eval {n : Nat} (m : CompanionTarget n .memory)
    (a : CompanionTarget n (.bv n)) (w : Nat) (σ : Env n) (κ : KeyedTargetEnv n) :
    (readBytes m a w).eval σ κ = readWide (m.eval σ κ) (a.eval σ κ) w := by
  induction w with
  | zero => rfl
  | succ k ih => simp only [readBytes, eval, Target.eval, ih, readWide, packLE, offset]

theorem CompanionTarget.writeBytes_eval {n w : Nat} (m : CompanionTarget n .memory)
    (a : CompanionTarget n (.bv n)) (v : CompanionTarget n (.bv (8*w))) (k : Nat)
    (σ : Env n) (κ : KeyedTargetEnv n) :
    (writeBytes m a v k).eval σ κ = storeBytes (m.eval σ κ) (a.eval σ κ) (v.eval σ κ) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [writeBytes, eval, Target.eval, ih, storeBytes, offset, byte]

/-- CompanionTarget is exempt from the rule that every term the C++ produces has its
own constructor: it is not an import target but the image of this proved
compilation, which lowers some consumers (`boolImpl` to an `ite`, `diff` to `sub`,
`ptrEq` to `eq`) with `compile_correct` as their proof; the importers map the
export's nodes to CompanionExpr constructors one to one. -/
def CompanionExpr.compile {n : Nat} : {s : PTy} → CompanionExpr n s → CompanionTarget n (s.erase n)
  | _, .boolean t => .scalar (booleanScalar t)
  | _, .bvTerm t => .scalar (bitsScalar t)
  | _, .pointer t => .scalar (pointerScalar t)
  | _, .read m key => .read (m.compileRead (pointerScalar key))
  | _, .ite c t e => .ite c.compile t.compile e.compile
  | _, .toBits p => p.compile
  | _, .fromBits bits => bits.compile
  | _, .eq a b => .eq a.compile b.compile
  | _, .ptrEq a b => .eq a.compile b.compile
  | _, .diff a b => .sub a.compile b.compile
  | _, .unitOverlap a b => .eq a.compile b.compile
  | _, .boolImpl a b => .ite a.compile b.compile (.scalar (.bool true))
  | _, .index b xs c k _ => .add b.compile (.scalar (bitsScalar (.offset xs c k)))
  | _, .memory m => .memoryReader m.erase.expand.lower
  | _, .select m a => .select m.compile a.compile
  | _, .store m a v => .store m.compile a.compile v.compile

  | _, .extract start len v => .extract start len v.compile
  | _, .concat a b => .concat a.compile b.compile
  | _, .cast h v => .cast h v.compile
  | _, .wselect w m a _ => CompanionTarget.readBytes m.compile a.compile w.bytes
  | _, .wstore w m a v _ => CompanionTarget.writeBytes m.compile a.compile v.compile w.bytes

  | _, .mset m dst len v => .memoryBuild (CompanionTarget.setRead m.compile dst.compile len.compile v.compile)
  | _, .mcopy md ms dst src len =>
      .memoryBuild (CompanionTarget.copyRead md.compile ms.compile dst.compile src.compile len.compile)
  | _, .mhavoc m h dst len => .memoryBuild (CompanionTarget.havocRead m.compile h.compile dst.compile len.compile)

theorem CompanionExpr.compile_correct {n : Nat} {s : PTy} (e : CompanionExpr n s)
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    e.compile.eval σ (eraseKeyedEnv κ) = observe s (e.eval ρ κ) := by
  induction e with
  | boolean t => exact booleanScalar_correct t ρ σ hρ
  | bvTerm t => exact bitsScalar_correct t ρ σ hρ
  | pointer t => exact pointerScalar_correct t ρ σ hρ
  | read m key => exact m.read_correct key ρ σ hρ κ
  | ite c t e ihc iht ihe =>
      simp only [compile, CompanionTarget.eval, ihc, iht, ihe, eval]
      cases hc : c.eval ρ κ <;> rfl
  | toBits p ih => exact ih
  | fromBits bits ih => simpa only [compile, eval, observe, addr_fromRaw] using ih
  | eq a b iha ihb => simp only [compile, CompanionTarget.eval, iha, ihb, eval, observe]
  | ptrEq a b iha ihb => simp only [compile, CompanionTarget.eval, iha, ihb, eval, observe, Pointer.ptrEq]
  | diff a b iha ihb => simp only [compile, CompanionTarget.eval, iha, ihb, eval, observe]

  | unitOverlap a b iha ihb =>
      simp only [compile, CompanionTarget.eval, iha, ihb, eval, observe, Pointer.ptrEq]
  | boolImpl a b iha ihb =>
      simp only [compile, CompanionTarget.eval, iha, ihb, eval, observe, Target.eval]
      cases a.eval ρ κ <;> rfl
  | index b xs c k flag ih =>
      simp only [compile, CompanionTarget.eval, ih, bitsScalar_correct _ ρ σ hρ,
        eval, Term.eval, observe, Value.addr_add]
  | memory m =>
      funext a
      have h := RangeExpr.lower_correct m.erase.expand σ
      have ha := h (Target.bv a)
      simpa only [compile, CompanionTarget.eval, MapExpr.expand_correct,
        Term.erase_correct _ ρ σ hρ, Target.eval, observe, eval] using ha
  | select m a ihm iha => simp only [compile, CompanionTarget.eval, ihm, iha, eval, observe]
  | store m a v ihm iha ihv => simp only [compile, CompanionTarget.eval, ihm, iha, ihv, eval, observe]

  | extract start len v ih => simp only [compile, CompanionTarget.eval, ih, eval, observe]
  | concat a b iha ihb => simp only [compile, CompanionTarget.eval, iha, ihb, eval, observe]
  | cast h v ih => simp only [compile, CompanionTarget.eval, ih, eval, observe]
  | wselect w m a al ihm iha =>
      simp only [compile, CompanionTarget.readBytes_eval, ihm, iha, eval, observe]
  | wstore w m a v al ihm iha ihv =>
      simp only [compile, CompanionTarget.writeBytes_eval, ihm, iha, ihv, eval, observe]
      exact storeBytes_eq_writeWide _ _ _ w.bounded

  | mset m dst len v ihm ihd ihl ihv =>
      funext a
      simp only [compile, CompanionTarget.eval, CompanionTarget.setRead_eval, Target.eval,
        ihm, ihd, ihl, ihv, observe, eval]
  | mcopy md ms dst src len ihmd ihms ihd ihs ihl =>
      funext a
      simp only [compile, CompanionTarget.eval, CompanionTarget.copyRead_eval, Target.eval,
        ihmd, ihms, ihd, ihs, ihl, observe, eval]
  | mhavoc m h dst len ihm ihh ihd ihl =>
      funext a
      simp only [compile, CompanionTarget.eval, CompanionTarget.havocRead_eval, Target.eval,
        ihm, ihh, ihd, ihl, observe, eval]

/-- Compiled readers respect symbolic substitution; arbitrary readers need not. -/
theorem CompanionTarget.memoryReader_symbolic {n : Nat} (m : Term n .memory) (t : Target n (.bv n))
    (σ : Env n) (κ : KeyedTargetEnv n) :
    (m.erase.expand.lower t).eval σ =
      (CompanionTarget.memoryReader m.erase.expand.lower).eval σ κ (t.eval σ) := by
  have h := RangeExpr.lower_correct m.erase.expand σ
  simp only [RangeLowered.Rel] at h
  simp only [CompanionTarget.eval, h, Target.eval]

/-- All Boolean queries in this one-level language share the same keyed roots. -/
theorem CompanionExpr.sat_iff {n : Nat} (e : CompanionExpr n .bool) :
    (∃ ρ κ, e.eval ρ κ = true) ↔ (∃ σ κ, e.compile.eval σ κ = true) := by
  constructor
  · rintro ⟨ρ, κ, h⟩
    refine ⟨eraseEnv ρ, eraseKeyedEnv κ, ?_⟩
    rw [e.compile_correct ρ _ (eraseEnv_related ρ) κ]
    exact h
  · rintro ⟨σ, κ, h⟩
    refine ⟨liftEnv σ, liftKeyedEnv κ, ?_⟩
    have hc := e.compile_correct (liftEnv σ) σ (liftEnv_related σ) (liftKeyedEnv κ)
    rw [erase_liftKeyedEnv] at hc
    rw [hc] at h
    exact h

namespace CompanionExpr

def guard {n : Nat} (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n)) :
    CompanionExpr n .bool := .eq (.toBits (.read m key)) (.bvTerm bits)

def exactLoad {n : Nat} (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n)) :
    CompanionExpr n .ptr := .ite (guard m key bits) (.read m key) (.fromBits (.bvTerm bits))

/-- Check mode tests precisely the address agreement assumed by assume mode. -/
theorem guard_iff {n : Nat} (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) (κ : KeyedEnv n) :
    (guard m key bits).eval ρ κ = true ↔ (m.eval ρ κ (key.eval ρ).addr).addr = bits.eval ρ := by
  simp [guard, eval]

/-- Exact reconstruction is address-exact for any candidate cell. -/
theorem exact_address {n : Nat} (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) (κ : KeyedEnv n) :
    ((exactLoad m key bits).eval ρ κ).addr = bits.eval ρ := by
  by_cases h : (m.eval ρ κ (key.eval ρ).addr).addr = bits.eval ρ
  all_goals simp [exactLoad, guard, eval, h]

/-- Passing the guard returns the entire candidate record. This does not prove
that the candidate is historically the last pointer stored in data memory. -/
theorem exact_record {n : Nat} (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) (κ : KeyedEnv n)
    (h : (m.eval ρ κ (key.eval ρ).addr).addr = bits.eval ρ) :
    (exactLoad m key bits).eval ρ κ = m.eval ρ κ (key.eval ρ).addr := by
  simp [exactLoad, guard, eval, h]

theorem exact_compiled {n : Nat} (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n) :
    (exactLoad m key bits).compile.eval σ (eraseKeyedEnv κ) = (bitsScalar bits).eval σ := by
  rw [compile_correct _ ρ σ hρ κ, bitsScalar_correct bits ρ σ hρ]
  exact exact_address m key bits ρ κ

/-- Assume mode returns the read directly, and needs address agreement to
replace it by the loaded data bits at the boundary. -/
theorem assume_compiled {n : Nat} (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) (σ : Env n) (hρ : EnvRel ρ σ) (κ : KeyedEnv n)
    (h : (m.eval ρ κ (key.eval ρ).addr).addr = bits.eval ρ) :
    (CompanionExpr.read m key).compile.eval σ (eraseKeyedEnv κ) = (bitsScalar bits).eval σ := by
  rw [compile_correct _ ρ σ hρ κ, bitsScalar_correct bits ρ σ hρ]
  exact h

/-- Instantiating the earlier scalar candidate by the actual keyed cell
connects the wrapper to the original exact-mode term. -/
theorem exactLoad_is_companion_term {n : Nat} (candidate : Term n .ptr)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) (κ : KeyedEnv n)
    (hc : candidate.eval ρ = m.eval ρ κ (key.eval ρ).addr) :
    (exactLoad m key bits).eval ρ κ =
      (Term.ite (.eq (.toBits candidate) bits) candidate (.fromBits bits)).eval ρ := by
  simp [exactLoad, guard, eval, Term.eval, hc]

theorem guard_is_PtrIntAgreement {n : Nat} (candidate : Term n .ptr)
    (m : KeyedExpr n) (key : Term n .ptr) (bits : Term n (.bv n))
    (ρ : Environment n) (κ : KeyedEnv n)
    (hc : candidate.eval ρ = m.eval ρ κ (key.eval ρ).addr) :
    (guard m key bits).eval ρ κ = true ↔ PtrIntAgreement candidate bits ρ := by
  rw [guard_iff]
  simp only [PtrIntAgreement, hc]

/-- Exact and assume results are the same record precisely when the guard passes. -/
theorem modes_agree_iff_guard {n : Nat} (m : KeyedExpr n) (key : Term n .ptr)
    (bits : Term n (.bv n)) (ρ : Environment n) (κ : KeyedEnv n) :
    (exactLoad m key bits).eval ρ κ = (CompanionExpr.read m key).eval ρ κ ↔
      (guard m key bits).eval ρ κ = true := by
  constructor
  · intro h
    apply (guard_iff m key bits ρ κ).mpr
    have ha := congrArg Value.addr h
    rw [exact_address] at ha
    exact ha.symm
  · intro h
    exact exact_record m key bits ρ κ ((guard_iff m key bits ρ κ).mp h)

end CompanionExpr
end SeaM.Pointer
