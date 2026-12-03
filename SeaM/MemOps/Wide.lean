-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.MemOps.Bounds
import SeaM.MemOps.Rewrite
import SeaM.Core.WideOps

namespace SeaM

/-- Complete circular read footprint, not merely its start. -/
def RangeContains {n : Nat} (d len a : Address n) (r : Nat) : Prop :=
  ∀ k, k < r → inRange d len (offset a k)
def RangeDisjoint {n : Nat} (d len a : Address n) (r : Nat) : Prop :=
  ∀ k, k < r → ¬ inRange d len (offset a k)

theorem rangeContains_of_guard {n : Nat} (d len a : Address n) (r : Nat)
    (h : distance d a + r ≤ len.toNat) : RangeContains d len a r := by
  intro k hk
  unfold inRange
  rw [distance_offset]
  have := Nat.mod_le (distance d a + k) (2 ^ n)
  omega

theorem rangeDisjoint_zero {n : Nat} (d a : Address n) (r : Nat) :
    RangeDisjoint d 0 a r := by intro k hk; exact inRange_zero _ _

theorem rangeDisjoint_of_guard {n : Nat} (d len a : Address n) (r : Nat)
    (hf : len.toNat ≤ distance d a) (hb : r ≤ distance a d) :
    RangeDisjoint d len a r := by
  by_cases hz : len.toNat = 0
  · intro k hk; unfold inRange; omega
  · exact separate_of_circular_bounds d a len.toNat r (by omega) hf hb

/-- Bitvector range lengths cannot cover a positive full-circle reader. -/
theorem rangeContains_not_full_circle {n : Nat} (d len a : Address n) :
    ¬ RangeContains d len a (2^n) := by
  intro h
  let x := offset d len.toNat
  have hk : distance a x < 2^n := (x-a).isLt
  have hx := h (distance a x) hk
  rw [offset_distance] at hx
  unfold inRange at hx
  change distance d (offset d len.toNat) < len.toNat at hx
  rw [distance_offset_self d len.toNat len.isLt] at hx
  omega

theorem rangeDisjoint_of_production_bounds {n : Nat} (A B : Obj n)
    (d len a : Address n) (r : Width n) (hreg : RegistryDisjoint A B)
    (hsize : A.size < 2 ^ n) (hwrite : prodRangeLeaf A d len)
    (hread : rangeCond B.base a B.size r.bytes) : RangeDisjoint d len a r.bytes := by
  intro k hk
  exact outside_range_of_production_bounds A B d len a r hreg hsize hwrite hread
    _ ⟨k, hk, rfl⟩

/-- A fallback-created byte read has width one, while its justification
retains the original complete r-byte span. This does not reclassify the
original operation as a one-byte access. -/
theorem fallback_byte_bound {n : Nat} (o : Obj n) (a : Address n) (r : Width n)
    (hf : o.fits) (hread : rangeCond o.base a o.size r.bytes)
    (k : Nat) (hk : k < r.bytes) :
    rangeCond o.base (offset a k) o.size 1 := by
  have hs : o.size ≤ 2^n := by unfold Obj.fits at hf; omega
  have hi := (rangeCond_iff_inBounds o a r.bytes r.positive hs).mp hread
  have hc := o.span_contained a r.bytes hi (offset a k) ⟨k, hk, rfl⟩
  apply (rangeCond_iff_inBounds o (offset a k) 1 (by decide) hs).mpr
  unfold Obj.contains at hc
  unfold Obj.inBounds
  omega

theorem packLE_congr (f g : Nat → Byte) (r : Nat)
    (h : ∀ k, k < r → f k = g k) : packLE f r = packLE g r := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [packLE]
      rw [h r (by omega), ih (fun k hk => h k (by omega))]

theorem copy_offset {n : Nat} (s a d : Address n) (k : Nat) :
    s + (offset a k - d) = offset (s + (a-d)) k := by
  simp only [offset, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [BitVec.add_comm (BitVec.ofNat n k) (-d)]

theorem wide_set_hit {n : Nat} (m : Memory n) (d len a : Address n) (v : Byte)
    (r : Nat) (h : RangeContains d len a r) :
    readWide (rangeSet m d len v) a r = packLE (fun _ => v) r := by
  apply packLE_congr
  intro k hk; exact rangeSet_hit _ _ _ _ _ (h k hk)

theorem wide_copy_hit {n : Nat} (md ms : Memory n) (d s len a : Address n)
    (r : Nat) (h : RangeContains d len a r) :
    readWide (rangeCopy md ms d s len) a r = readWide ms (s+(a-d)) r := by
  apply packLE_congr
  intro k hk
  rw [rangeCopy_hit _ _ _ _ _ _ (h k hk), copy_offset]

theorem wide_havoc_hit {n : Nat} (m H : Memory n) (d len a : Address n)
    (r : Nat) (h : RangeContains d len a r) :
    readWide (rangeHavoc m H d len) a r = readWide H a r := by
  apply packLE_congr
  intro k hk; exact rangeHavoc_hit _ _ _ _ _ (h k hk)

theorem wide_set_skip {n : Nat} (m : Memory n) (d len a : Address n) (v : Byte)
    (r : Nat) (h : RangeDisjoint d len a r) :
    readWide (rangeSet m d len v) a r = readWide m a r := by
  apply packLE_congr
  intro k hk; exact rangeSet_skip _ _ _ _ _ (h k hk)
theorem wide_copy_skip {n : Nat} (md ms : Memory n) (d s len a : Address n)
    (r : Nat) (h : RangeDisjoint d len a r) :
    readWide (rangeCopy md ms d s len) a r = readWide md a r := by
  apply packLE_congr
  intro k hk; exact rangeCopy_skip _ _ _ _ _ _ (h k hk)
theorem wide_havoc_skip {n : Nat} (m H : Memory n) (d len a : Address n)
    (r : Nat) (h : RangeDisjoint d len a r) :
    readWide (rangeHavoc m H d len) a r = readWide m a r := by
  apply packLE_congr
  intro k hk; exact rangeHavoc_skip _ _ _ _ _ (h k hk)

namespace RangeExpr
/-- Syntax macro: scalar observations remain the only serialization boundary. -/
def pack {n : Nat} (f : Nat → RangeExpr n (.bv 8)) : (r : Nat) → RangeExpr n (.bv (8*r))
  | 0 => .core (.bv 0)
  | r+1 => .cast (by omega) (.concat (f r) (pack f r))
def atOffset {n : Nat} (a : RangeExpr n (.bv n)) (k : Nat) : RangeExpr n (.bv n) :=
  .add a (.core (.bv (BitVec.ofNat n k)))
@[simp] theorem eval_atOffset {n : Nat} (a : RangeExpr n (.bv n)) (k : Nat) (ρ : Env n) :
    (atOffset a k).eval ρ = offset (a.eval ρ) k := rfl
@[simp] theorem eval_pack {n : Nat} (f : Nat → RangeExpr n (.bv 8)) (r : Nat) (ρ : Env n) :
    (pack f r).eval ρ = packLE (fun k => (f k).eval ρ) r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [pack, eval, packLE, ih]
end RangeExpr

/-- A bounded wide observation, represented compositionally in RangeExpr.
Alignment is metadata, never inferred evidence. -/
structure RangeRead (n : Nat) where
  width : Width n
  memory : RangeExpr n .memory
  address : RangeExpr n (.bv n)
  alignment : Nat
namespace RangeRead

/-- Trusted frontend fact about the evaluated, post-placement address. -/
def PromiseHolds {n : Nat} (q : RangeRead n) (ρ : Env n) : Prop :=
  Aligned (q.address.eval ρ) q.alignment

theorem promise_with_memory {n : Nat} (q : RangeRead n) (m : RangeExpr n .memory)
    (ρ : Env n) (h : q.PromiseHolds ρ) :
    ({q with memory := m} : RangeRead n).PromiseHolds ρ := h

def term {n : Nat} (q : RangeRead n) : RangeExpr n (.bv (8*q.width.bytes)) :=
  RangeExpr.pack (fun k => .select q.memory (RangeExpr.atOffset q.address k)) q.width.bytes
@[simp] theorem eval_term {n : Nat} (q : RangeRead n) (ρ : Env n) :
    q.term.eval ρ = readWide (q.memory.eval ρ) (q.address.eval ρ) q.width.bytes := by
  simp only [term, RangeExpr.eval_pack, RangeExpr.eval, RangeExpr.eval_atOffset, readWide]
end RangeRead
end SeaM

namespace SeaM
/-- The source memory in copy and the havoc array are explicit snapshots. -/
inductive RangeAction (n : Nat) where
  | set (value : RangeExpr n (.bv 8))
  | copy (source : RangeExpr n .memory) (start : RangeExpr n (.bv n))
  | havoc (H : RangeExpr n .memory)
namespace RangeAction
open RangeExpr

def apply {n : Nat} (op : RangeAction n) (m : RangeExpr n .memory)
    (d len : RangeExpr n (.bv n)) : RangeExpr n .memory :=
  match op with
  | .set v => .mset m d len v
  | .copy ms s => .mcopy m ms d s len
  | .havoc H => .mhavoc m H d len

def hitByte {n : Nat} (op : RangeAction n) (d a : RangeExpr n (.bv n)) : RangeExpr n (.bv 8) :=
  match op with
  | .set v => v
  | .copy ms s => .select ms (.add s (.sub a d))
  | .havoc H => .select H a

def copyReader {n : Nat} (q : RangeRead n) (ms : RangeExpr n .memory)
    (src d : RangeExpr n (.bv n)) : RangeRead n :=
  ⟨q.width, ms, .add src (.sub q.address d), 1⟩

/-- Numeral normalization preserves the copy reader's alignment-one promise. -/
theorem copyReader_numeral_promise {n : Nat} (q : RangeRead n)
    (ms : RangeExpr n .memory) (src d : RangeExpr n (.bv n)) (k : Nat)
    (ρ : Env n) :
    ({copyReader q ms src d with
      address := .add src (.core (.bv (BitVec.ofNat n k)))} : RangeRead n).PromiseHolds ρ := by
  exact aligned_one _

def havocReader {n : Nat} (q : RangeRead n) (H : RangeExpr n .memory) : RangeRead n :=
  {q with memory := H}

/-- Actual reader descriptor of a hit; set produces bytes, not a reader. -/
def hitRead {n : Nat} (op : RangeAction n) (q : RangeRead n)
    (d : RangeExpr n (.bv n)) : Option (RangeRead n) :=
  match op with
  | .set _ => none
  | .copy ms s => some (copyReader q ms s d)
  | .havoc H => some (havocReader q H)

theorem hitRead_promise {n : Nat} (op : RangeAction n) (q r : RangeRead n)
    (d : RangeExpr n (.bv n)) (ρ : Env n) (hq : q.PromiseHolds ρ)
    (hr : op.hitRead q d = some r) : r.PromiseHolds ρ := by
  cases op with
  | set v => simp [hitRead] at hr
  | copy ms s => cases Option.some.inj hr; exact aligned_one _
  | havoc H => cases Option.some.inj hr; exact hq

/-- Copy changes the address and drops the promise to 1. Havoc retains it. -/
def hit {n : Nat} (op : RangeAction n) (q : RangeRead n) (d : RangeExpr n (.bv n)) :
    RangeExpr n (.bv (8*q.width.bytes)) :=
  match op with
  | .set v => pack (fun _ => v) q.width.bytes
  | .copy ms s => (copyReader q ms s d).term
  | .havoc H => (havocReader q H).term

/-- The exposed descriptor is the reader actually used by the hit endpoint.
HEq accounts only for the equal width carried by the returned descriptor. -/
theorem hitRead_term {n : Nat} (op : RangeAction n) (q r : RangeRead n)
    (d : RangeExpr n (.bv n)) (hr : op.hitRead q d = some r) :
    HEq (op.hit q d) r.term := by
  cases op with
  | set v => simp [hitRead] at hr
  | copy ms src => cases Option.some.inj hr; rfl
  | havoc H => cases Option.some.inj hr; rfl

def before {n : Nat} (op : RangeAction n) (q : RangeRead n) (d len : RangeExpr n (.bv n)) :
    RangeExpr n (.bv (8*q.width.bytes)) :=
  ({ q with memory := op.apply q.memory d len } : RangeRead n).term

/-- Exact byte fallback for every case, with no decision premise. -/
def fallback {n : Nat} (op : RangeAction n) (q : RangeRead n) (d len : RangeExpr n (.bv n)) :
    RangeExpr n (.bv (8*q.width.bytes)) :=
  pack (fun k => let a := atOffset q.address k
    .ite (guard d len a) (op.hitByte d a) (.select q.memory a)) q.width.bytes

theorem hit_sound {n : Nat} (op : RangeAction n) (q : RangeRead n)
    (d len : RangeExpr n (.bv n)) (ρ : Env n)
    (h : RangeContains (d.eval ρ) (len.eval ρ) (q.address.eval ρ) q.width.bytes) :
    (op.before q d len).eval ρ = (op.hit q d).eval ρ := by
  cases op with
  | set v => exact (by simpa [before, apply, hit, copyReader, havocReader, RangeExpr.eval] using
      (wide_set_hit (q.memory.eval ρ) (d.eval ρ) (len.eval ρ) (q.address.eval ρ)
        (v.eval ρ) q.width.bytes h))
  | copy ms s => exact (by simpa [before, apply, hit, copyReader, havocReader, RangeExpr.eval] using
      (wide_copy_hit (q.memory.eval ρ) (ms.eval ρ) (d.eval ρ) (s.eval ρ)
        (len.eval ρ) (q.address.eval ρ) q.width.bytes h))
  | havoc H => exact (by simpa [before, apply, hit, copyReader, havocReader, RangeExpr.eval] using
      (wide_havoc_hit (q.memory.eval ρ) (H.eval ρ) (d.eval ρ) (len.eval ρ)
        (q.address.eval ρ) q.width.bytes h))

theorem skip_sound {n : Nat} (op : RangeAction n) (q : RangeRead n)
    (d len : RangeExpr n (.bv n)) (ρ : Env n)
    (h : RangeDisjoint (d.eval ρ) (len.eval ρ) (q.address.eval ρ) q.width.bytes) :
    (op.before q d len).eval ρ = q.term.eval ρ := by
  cases op with
  | set v => exact (by simpa [before, apply, RangeExpr.eval] using
      (wide_set_skip (q.memory.eval ρ) (d.eval ρ) (len.eval ρ) (q.address.eval ρ)
        (v.eval ρ) q.width.bytes h))
  | copy ms s => exact (by simpa [before, apply, RangeExpr.eval] using
      (wide_copy_skip (q.memory.eval ρ) (ms.eval ρ) (d.eval ρ) (s.eval ρ)
        (len.eval ρ) (q.address.eval ρ) q.width.bytes h))
  | havoc H => exact (by simpa [before, apply, RangeExpr.eval] using
      (wide_havoc_skip (q.memory.eval ρ) (H.eval ρ) (d.eval ρ) (len.eval ρ)
        (q.address.eval ρ) q.width.bytes h))

theorem fallback_sound {n : Nat} (op : RangeAction n) (q : RangeRead n)
    (d len : RangeExpr n (.bv n)) (ρ : Env n) :
    (op.before q d len).eval ρ = (op.fallback q d len).eval ρ := by
  simp only [before, RangeRead.eval_term, fallback, eval_pack, readWide]
  apply packLE_congr
  intro k hk
  cases op <;> simp [apply, eval, hitByte, RangeExpr.guard, atOffset, Expr.eval,
    rangeSet, rangeCopy, rangeHavoc, inRange, distance, offset]
theorem byte_unknown_sound {n : Nat} (op : RangeAction n)
    (m : RangeExpr n .memory) (d len a : RangeExpr n (.bv n)) (ρ : Env n) :
    (select (op.apply m d len) a).eval ρ =
      (ite (guard d len a) (op.hitByte d a) (select m a)).eval ρ := by
  cases op with
  | set v => exact read_mset m d len a v ρ
  | copy ms src => exact read_mcopy m ms d src len a ρ
  | havoc H => exact read_mhavoc m H d len a ρ

theorem byte_hit_sound {n : Nat} (op : RangeAction n)
    (m : RangeExpr n .memory) (d len a : RangeExpr n (.bv n)) (ρ : Env n)
    (h : inRange (d.eval ρ) (len.eval ρ) (a.eval ρ)) :
    (select (op.apply m d len) a).eval ρ = (op.hitByte d a).eval ρ := by
  rw [byte_unknown_sound]; simp [eval, eval_guard, h]

theorem byte_skip_sound {n : Nat} (op : RangeAction n)
    (m : RangeExpr n .memory) (d len a : RangeExpr n (.bv n)) (ρ : Env n)
    (h : ¬ inRange (d.eval ρ) (len.eval ρ) (a.eval ρ)) :
    (select (op.apply m d len) a).eval ρ = (select m a).eval ρ := by
  rw [byte_unknown_sound]; simp [eval, eval_guard, h]

end RangeAction

/-- Cancellation is modular, including bases and offsets that wrap. -/
theorem same_base_cancel {n : Nat} (b x y : Address n) :
    (b + y) - (b + x) = y - x := by
  rw [← BitVec.sub_sub, BitVec.add_comm b y, BitVec.add_sub_cancel]

/-- A bounded range-wide rule layer, independent of the core Expr judgment. -/
inductive RangeRule {n : Nat} (P : Env n → Prop) :
    {s : Ty} → RangeExpr n s → RangeExpr n s → Prop where
  | hit (op : RangeAction n) (q : RangeRead n) (d len : RangeExpr n (.bv n))
      (h : ∀ ρ, P ρ → RangeContains (d.eval ρ) (len.eval ρ) (q.address.eval ρ) q.width.bytes) :
      RangeRule P (op.before q d len) (op.hit q d)
  | skip (op : RangeAction n) (q : RangeRead n) (d len : RangeExpr n (.bv n))
      (h : ∀ ρ, P ρ → RangeDisjoint (d.eval ρ) (len.eval ρ) (q.address.eval ρ) q.width.bytes) :
      RangeRule P (op.before q d len) q.term
  | fallback (op : RangeAction n) (q : RangeRead n) (d len : RangeExpr n (.bv n)) :
      RangeRule P (op.before q d len) (op.fallback q d len)

  | byteHit (op : RangeAction n) (m : RangeExpr n .memory) (d len a : RangeExpr n (.bv n))
      (h : ∀ ρ, P ρ → inRange (d.eval ρ) (len.eval ρ) (a.eval ρ)) :
      RangeRule P (.select (op.apply m d len) a) (op.hitByte d a)
  | byteSkip (op : RangeAction n) (m : RangeExpr n .memory) (d len a : RangeExpr n (.bv n))
      (h : ∀ ρ, P ρ → ¬ inRange (d.eval ρ) (len.eval ρ) (a.eval ρ)) :
      RangeRule P (.select (op.apply m d len) a) (.select m a)
  | byteUnknown (op : RangeAction n) (m : RangeExpr n .memory) (d len a : RangeExpr n (.bv n)) :
      RangeRule P (.select (op.apply m d len) a)
        (.ite (RangeExpr.guard d len a) (op.hitByte d a) (.select m a))
  | selectIte (c : RangeExpr n .bool) (m t : RangeExpr n .memory) (a : RangeExpr n (.bv n)) :
      RangeRule P (.select (.ite c m t) a) (.ite c (.select m a) (.select t a))
  | packIte (c : RangeExpr n .bool) (f g : Nat → RangeExpr n (.bv 8)) (r : Nat) :
      RangeRule P (RangeExpr.pack (fun k => .ite c (f k) (g k)) r)
        (.ite c (RangeExpr.pack f r) (RangeExpr.pack g r))

  /-- The view decomposition is an input obligation, not a certified recognizer. -/
  | viewSub (a d base : RangeExpr n (.bv n)) (x y : Address n)
      (ha : ∀ ρ, P ρ → a.eval ρ = base.eval ρ + y)
      (hd : ∀ ρ, P ρ → d.eval ρ = base.eval ρ + x) :
      RangeRule P (.sub a d) (.core (.bv (BitVec.ofNat n (y-x).toNat)))

theorem RangeRule.sound {n : Nat} {P : Env n → Prop} {s : Ty} {a b : RangeExpr n s}
    (h : RangeRule P a b) (ρ : Env n) (hp : P ρ) : a.eval ρ = b.eval ρ := by
  cases h with
  | hit op q d len h => exact op.hit_sound q d len ρ (h ρ hp)
  | skip op q d len h => exact op.skip_sound q d len ρ (h ρ hp)
  | fallback op q d len => exact op.fallback_sound q d len ρ
  | byteHit op m d len a h => exact op.byte_hit_sound m d len a ρ (h ρ hp)
  | byteSkip op m d len a h => exact op.byte_skip_sound m d len a ρ (h ρ hp)
  | byteUnknown op m d len a => exact op.byte_unknown_sound m d len a ρ
  | selectIte c m t a => simp only [RangeExpr.eval]; split <;> rfl
  | viewSub a d base x y ha hd =>
      simp only [RangeExpr.eval, Expr.eval, ha ρ hp, hd ρ hp]
      rw [same_base_cancel, BitVec.ofNat_toNat]
      simp
  | packIte c f g r =>
      simp only [RangeExpr.eval_pack, RangeExpr.eval]
      split <;> simp_all

/-- Strengthening a guard retains every premise required by the old step. -/
theorem RangeRule.under {n : Nat} {P Q : Env n → Prop} {s : Ty} {a b : RangeExpr n s}
    (h : RangeRule P a b) (hq : ∀ ρ, Q ρ → P ρ) : RangeRule Q a b := by
  cases h with
  | hit op q d len h => exact .hit op q d len (fun ρ hp => h ρ (hq ρ hp))
  | skip op q d len h => exact .skip op q d len (fun ρ hp => h ρ (hq ρ hp))
  | fallback op q d len => exact .fallback op q d len
  | byteHit op m d len a h => exact .byteHit op m d len a (fun ρ hp => h ρ (hq ρ hp))
  | byteSkip op m d len a h => exact .byteSkip op m d len a (fun ρ hp => h ρ (hq ρ hp))
  | byteUnknown op m d len a => exact .byteUnknown op m d len a
  | selectIte c m t a => exact .selectIte c m t a
  | packIte c f g r => exact .packIte c f g r
  | viewSub a d base x y ha hd =>
    exact .viewSub a d base x y
      (fun ρ hp => ha ρ (hq ρ hp)) (fun ρ hp => hd ρ (hq ρ hp))

/-- Selected typed context closure sufficient for scalar observation rewriting.
This is not a claim of full production rewriter contextual coverage. -/
inductive RangeDerivation {n : Nat} (P : Env n → Prop) :
    {s : Ty} → RangeExpr n s → RangeExpr n s → Prop where
  | rule {s} {a b : RangeExpr n s} (h : RangeRule P a b) : RangeDerivation P a b
  | refl {s} (a : RangeExpr n s) : RangeDerivation P a a
  | trans {s} {a b c : RangeExpr n s} (h : RangeDerivation P a b)
      (k : RangeDerivation P b c) : RangeDerivation P a c
  | ite {s} {c c' : RangeExpr n .bool} {t t' e e' : RangeExpr n s}
      (hc : RangeDerivation P c c') (ht : RangeDerivation P t t')
      (he : RangeDerivation P e e') : RangeDerivation P (.ite c t e) (.ite c' t' e')
  | extract {bits} (start len : Nat) {a b : RangeExpr n (.bv bits)}
      (h : RangeDerivation P a b) : RangeDerivation P (.extract start len a) (.extract start len b)
  | eq {bits} {a a' b b' : RangeExpr n (.bv bits)}
      (ha : RangeDerivation P a a') (hb : RangeDerivation P b b') :
      RangeDerivation P (.eq a b) (.eq a' b')
  | select {m m' : RangeExpr n .memory} {a a' : RangeExpr n (.bv n)}
      (hm : RangeDerivation P m m') (ha : RangeDerivation P a a') :
      RangeDerivation P (.select m a) (.select m' a')

  | concat {hi lo} {a a' : RangeExpr n (.bv hi)} {b b' : RangeExpr n (.bv lo)}
      (ha : RangeDerivation P a a') (hb : RangeDerivation P b b') :
      RangeDerivation P (.concat a b) (.concat a' b')
  | cast {bits bits'} (heq : bits = bits') {a b : RangeExpr n (.bv bits)}
      (h : RangeDerivation P a b) : RangeDerivation P (.cast heq a) (.cast heq b)
  | add {bits} {a a' b b' : RangeExpr n (.bv bits)}
      (ha : RangeDerivation P a a') (hb : RangeDerivation P b b') :
      RangeDerivation P (.add a b) (.add a' b')
  | sub {bits} {a a' b b' : RangeExpr n (.bv bits)}
      (ha : RangeDerivation P a a') (hb : RangeDerivation P b b') :
      RangeDerivation P (.sub a b) (.sub a' b')
  | ult {bits} {a a' b b' : RangeExpr n (.bv bits)}
      (ha : RangeDerivation P a a') (hb : RangeDerivation P b b') :
      RangeDerivation P (.ult a b) (.ult a' b')

theorem RangeDerivation.sound {n : Nat} {P : Env n → Prop} {s : Ty} {a b : RangeExpr n s}
    (h : RangeDerivation P a b) (ρ : Env n) (hp : P ρ) : a.eval ρ = b.eval ρ := by
  induction h with
  | rule h => exact h.sound ρ hp
  | refl => rfl
  | trans h k ih ik => exact ih.trans ik
  | ite hc ht he ic it ie => simp only [RangeExpr.eval, ic, it, ie]
  | extract start len h ih => simp only [RangeExpr.eval, ih]
  | eq ha hb ia ib => simp only [RangeExpr.eval, ia, ib]
  | select hm ha im ia => simp only [RangeExpr.eval, im, ia]
  | concat ha hb ia ib => simp only [RangeExpr.eval, ia, ib]
  | cast heq h ih => simp only [RangeExpr.eval, ih]
  | add ha hb ia ib => simp only [RangeExpr.eval, ia, ib]
  | sub ha hb ia ib => simp only [RangeExpr.eval, ia, ib]
  | ult ha hb ia ib => simp only [RangeExpr.eval, ia, ib]

theorem RangeDerivation.compiled {n : Nat} {P : Env n → Prop} {s : Ty} {a b : RangeExpr n s}
    (h : RangeDerivation P a b) (ta tb : Target n s)
    (ha : a.compileObservation = some ta) (hb : b.compileObservation = some tb)
    (ρ : Env n) (hp : P ρ) : ta.eval ρ = tb.eval ρ :=
  RangeExpr.compiled_equivalence a b ta tb ha hb ρ (h.sound ρ hp)
namespace RangeDerivation
theorem under {n : Nat} {P Q : Env n → Prop} {s : Ty} {a b : RangeExpr n s}
    (h : RangeDerivation P a b) (hq : ∀ ρ, Q ρ → P ρ) : RangeDerivation Q a b := by
  induction h with
  | rule h => exact .rule (h.under hq)
  | refl a => exact .refl a
  | trans h k ih ik => exact .trans ih ik
  | ite hc ht he ic it ie => exact .ite ic it ie
  | extract start len h ih => exact .extract start len ih
  | eq ha hb ia ib => exact .eq ia ib
  | select hm ha im ia => exact .select im ia
  | concat ha hb ia ib => exact .concat ia ib
  | cast heq h ih => exact .cast heq ih
  | add ha hb ia ib => exact .add ia ib
  | sub ha hb ia ib => exact .sub ia ib
  | ult ha hb ia ib => exact .ult ia ib

theorem trans_premises {n : Nat} {P Q : Env n → Prop} {s : Ty} {a b c : RangeExpr n s}
    (h : RangeDerivation P a b) (k : RangeDerivation Q b c) :
    RangeDerivation (fun ρ => P ρ ∧ Q ρ) a c :=
  .trans (h.under (fun _ hp => hp.1)) (k.under (fun _ hp => hp.2))

/-- Lift independent byte derivations through the explicit concat/cast macro. -/
theorem pack {n : Nat} {P : Env n → Prop} (f g : Nat → RangeExpr n (.bv 8))
    (r : Nat) (h : ∀ k, k < r → RangeDerivation P (f k) (g k)) :
    RangeDerivation P (RangeExpr.pack f r) (RangeExpr.pack g r) := by
  induction r with
  | zero => exact .refl _
  | succ r ih => exact .cast _ (.concat (h r (by omega)) (ih (fun k hk => h k (by omega))))

theorem read_address {n : Nat} {P : Env n → Prop} (q : RangeRead n)
    (a : RangeExpr n (.bv n)) (h : RangeDerivation P q.address a) :
    RangeDerivation P q.term ({q with address := a} : RangeRead n).term := by
  apply pack
  intro k hk
  exact .select (.refl _) (.add h (.refl _))

/-- Memory-ite push first applies to each byte, then gathers the pack. -/
theorem wide_ite {n : Nat} {P : Env n → Prop} (q : RangeRead n)
    (c : RangeExpr n .bool) (m t : RangeExpr n .memory) :
    RangeDerivation P ({q with memory := .ite c m t} : RangeRead n).term
      (.ite c ({q with memory := m} : RangeRead n).term
        ({q with memory := t} : RangeRead n).term) := by
  exact .trans (pack _ _ q.width.bytes (fun k _ =>
    .rule (.selectIte c m t (RangeExpr.atOffset q.address k))))
    (.rule (.packIte c _ _ q.width.bytes))

/-- Exact production numeral endpoint after a wide copy hit. -/
theorem copy_numeral {n : Nat} {P : Env n → Prop} (q : RangeRead n)
    (ms : RangeExpr n .memory) (src d len base : RangeExpr n (.bv n))
    (x y : Address n)
    (ha : ∀ ρ, P ρ → q.address.eval ρ = base.eval ρ + y)
    (hd : ∀ ρ, P ρ → d.eval ρ = base.eval ρ + x)
    (hh : ∀ ρ, P ρ → RangeContains (d.eval ρ) (len.eval ρ) (q.address.eval ρ) q.width.bytes) :
    RangeDerivation P ((RangeAction.copy ms src).before q d len)
      ({RangeAction.copyReader q ms src d with
        address := .add src (.core (.bv (BitVec.ofNat n (y-x).toNat)))} : RangeRead n).term := by
  exact .trans (.rule (.hit _ q d len hh))
    (read_address _ _ (.add (.refl _) (.rule (.viewSub q.address d base x y ha hd))))
end RangeDerivation

inductive ByteDecision where
  | hit | skip | unknown
  deriving DecidableEq

namespace ByteDecision
/-- Each decided byte retains its condition; unknown requires no decision. -/
def Valid {n : Nat} (choice : ByteDecision) (d len a : Address n) : Prop :=
  match choice with
  | .hit => inRange d len a
  | .skip => ¬ inRange d len a
  | .unknown => True

instance validDecidable {n : Nat} (choice : ByteDecision) (d len a : Address n) :
    Decidable (choice.Valid d len a) := by
  cases choice <;> unfold Valid <;> infer_instance

def result {n : Nat} (choice : ByteDecision) (op : RangeAction n)
    (m : RangeExpr n .memory) (d len a : RangeExpr n (.bv n)) : RangeExpr n (.bv 8) :=
  match choice with
  | .hit => op.hitByte d a
  | .skip => .select m a
  | .unknown => .ite (RangeExpr.guard d len a) (op.hitByte d a) (.select m a)

theorem derive {n : Nat} {P : Env n → Prop} (choice : ByteDecision)
    (op : RangeAction n) (m : RangeExpr n .memory) (d len a : RangeExpr n (.bv n))
    (h : ∀ ρ, P ρ → choice.Valid (d.eval ρ) (len.eval ρ) (a.eval ρ)) :
    RangeDerivation P (.select (op.apply m d len) a) (choice.result op m d len a) := by
  cases choice with
  | hit => exact .rule (.byteHit op m d len a h)
  | skip => exact .rule (.byteSkip op m d len a h)
  | unknown => exact .rule (.byteUnknown op m d len a)
end ByteDecision

namespace RangeAction
/-- Arbitrary mixed post-fallback endpoint, including partially decided bytes. -/
def mixed {n : Nat} (op : RangeAction n) (q : RangeRead n)
    (d len : RangeExpr n (.bv n)) (choices : Nat → ByteDecision) :
    RangeExpr n (.bv (8*q.width.bytes)) :=
  RangeExpr.pack (fun k => (choices k).result op q.memory d len
    (RangeExpr.atOffset q.address k)) q.width.bytes

theorem mixed_derivation {n : Nat} {P : Env n → Prop} (op : RangeAction n)
    (q : RangeRead n) (d len : RangeExpr n (.bv n)) (choices : Nat → ByteDecision)
    (h : ∀ ρ, P ρ → ∀ k, k < q.width.bytes →
      (choices k).Valid (d.eval ρ) (len.eval ρ) (offset (q.address.eval ρ) k)) :
    RangeDerivation P (op.before q d len) (op.mixed q d len choices) := by
  apply RangeDerivation.pack
  intro k hk
  exact (choices k).derive op q.memory d len _ (fun ρ hp => h ρ hp k hk)

/-- A-INB full-span premises are retained in P when supplying byte skip decisions. -/
theorem object_mixed_derivation {n : Nat} {P : Env n → Prop} (op : RangeAction n)
    (q : RangeRead n) (d len : RangeExpr n (.bv n)) (A B : Obj n)
    (hreg : RegistryDisjoint A B) (hsize : A.size < 2^n)
    (hw : ∀ ρ, P ρ → prodRangeLeaf A (d.eval ρ) (len.eval ρ))
    (hr : ∀ ρ, P ρ → rangeCond B.base (q.address.eval ρ) B.size q.width.bytes)
    (choices : Nat → ByteDecision) (hc : ∀ k, k < q.width.bytes → choices k ≠ .hit) :
    RangeDerivation P (op.before q d len) (op.mixed q d len choices) := by
  apply mixed_derivation
  intro ρ hp k hk
  have hd := rangeDisjoint_of_production_bounds A B _ _ _ q.width hreg hsize (hw ρ hp) (hr ρ hp) k hk
  have hn := hc k hk
  cases he : choices k <;> simp_all [ByteDecision.Valid]
end RangeAction

/-! ## Reads of a constant-data fill at a decided offset

These rules are the reads through `RangeExpr.mfill`; sea-mlir v0.6.1 (cfe9cc3) has the term
under `--seam` and maps its rules to them (`docs/design/MemFill.md`, section "SeaM"; the pointer
forms are in `SeaM.Pointer.MemFill`). The main use is a global initializer:
the destination is a fixed pointer and the data is known, so a read whose offset `k` from the
destination is decided resolves each of its bytes statically. Reads at an undecided offset keep
the store expansion (`RangeExpr.eval_mfill_eq_fillStores`). `RangeAction` does not cover fills:
its length is a separate operand and its hit byte would need a symbolic lookup in the data. -/

/-- The `r` data bytes from index `k`, packed little-endian into one numeral. -/
def fillValue (data : List Byte) (k r : Nat) : BitVec (8 * r) :=
  packLE (fun i => data.getD (k + i) 0) r

/-- Byte `i` of a read at `d + k` is data byte `(k + i) mod 2 ^ n` if that index is in the
data, and the old byte otherwise. -/
theorem fill_read_byte {n : Nat} (m : Memory n) (d : Address n) (data : List Byte)
    (k i : Nat) :
    rangeFill m d data (offset (offset d k) i) =
      if h : (k + i) % 2 ^ n < data.length then data[(k + i) % 2 ^ n]
      else m (offset (offset d k) i) := by
  have hd : distance d (offset (offset d k) i) = (k + i) % 2 ^ n := by
    rw [offset_offset, distance_offset]
    simp [distance]
  simp only [rangeFill, hd]

/-- Partial overlap: the read is the pack of its bytes, each the constant data byte or the old
byte, chosen by `(k + i) mod 2 ^ n < data.length`. No side condition. -/
theorem wide_fill_mixed {n : Nat} (m : Memory n) (d : Address n) (data : List Byte)
    (k r : Nat) :
    readWide (rangeFill m d data) (offset d k) r =
      packLE (fun i => if h : (k + i) % 2 ^ n < data.length then data[(k + i) % 2 ^ n]
        else m (offset (offset d k) i)) r := by
  apply packLE_congr
  intro i _
  exact fill_read_byte m d data k i

/-- Full hit: a read inside the data is the numeral of its data bytes. `k + r ≤ 2 ^ n` follows from `hk`
under the verifier's bound `data.length < 2 ^ n`; without either, a read inside over-long data
wraps (`SeaM.FillExamples.fill_hit_needs_bound`). -/
theorem wide_fill_hit {n : Nat} (m : Memory n) (d : Address n) (data : List Byte)
    (k r : Nat) (hk : k + r ≤ data.length) (hn : k + r ≤ 2 ^ n) :
    readWide (rangeFill m d data) (offset d k) r = fillValue data k r := by
  rw [wide_fill_mixed]
  apply packLE_congr
  intro i hi
  have hm : (k + i) % 2 ^ n = k + i := Nat.mod_eq_of_lt (by omega)
  have hl : k + i < data.length := by omega
  simp [hm, hl, List.getD_eq_getElem?_getD]

/-- Disjoint: a read after the data that does not wrap back onto it reads the old memory
(`SeaM.FillExamples.fill_skip_needs_bound`). -/
theorem wide_fill_skip {n : Nat} (m : Memory n) (d : Address n) (data : List Byte)
    (k r : Nat) (hk : data.length ≤ k) (hn : k + r ≤ 2 ^ n) :
    readWide (rangeFill m d data) (offset d k) r = readWide m (offset d k) r := by
  rw [wide_fill_mixed]
  apply packLE_congr
  intro i hi
  have hm : (k + i) % 2 ^ n = k + i := Nat.mod_eq_of_lt (by omega)
  have hl : ¬ k + i < data.length := by omega
  simp only [hm, hl, ↓reduceDIte]

/-- Disjoint by footprint, at any address: the read misses the fill's circular range. This
form takes the existing footprint lemmas (`rangeDisjoint_of_guard`,
`rangeDisjoint_of_production_bounds`) with length `BitVec.ofNat n data.length`. -/
theorem wide_fill_skip_of_disjoint {n : Nat} (m : Memory n) (d a : Address n)
    (data : List Byte) (r : Nat) (hl : data.length < 2 ^ n)
    (h : RangeDisjoint d (BitVec.ofNat n data.length) a r) :
    readWide (rangeFill m d data) a r = readWide m a r := by
  apply packLE_congr
  intro i hi
  exact rangeFill_skip_inRange m d _ data hl (h i hi)

namespace RangeFill
open RangeExpr

/-- The read `q` with its memory replaced by a fill of `m`. -/
def before {n : Nat} (q : RangeRead n) (m : RangeExpr n .memory) (d : RangeExpr n (.bv n))
    (data : List Byte) : RangeExpr n (.bv (8 * q.width.bytes)) :=
  ({q with memory := .mfill m d data} : RangeRead n).term

/-- Full-hit endpoint: one numeral. -/
def hitNumeral {n : Nat} (data : List Byte) (k r : Nat) : RangeExpr n (.bv (8 * r)) :=
  .core (.bv (fillValue data k r))

/-- Byte `i` of a read at `a = d + k`: a constant data byte or a select of the old memory,
decided by the numerals `k`, `i`, `n` and the data length. -/
def piece {n : Nat} (m : RangeExpr n .memory) (a : RangeExpr n (.bv n)) (data : List Byte)
    (k i : Nat) : RangeExpr n (.bv 8) :=
  if h : (k + i) % 2 ^ n < data.length then .core (.bv data[(k + i) % 2 ^ n])
  else .select m (atOffset a i)

/-- Partial-overlap endpoint: the pack of the decided pieces, with no guard term. -/
def mixed {n : Nat} (q : RangeRead n) (m : RangeExpr n .memory) (data : List Byte)
    (k : Nat) : RangeExpr n (.bv (8 * q.width.bytes)) :=
  pack (fun i => piece m q.address data k i) q.width.bytes

theorem eval_before {n : Nat} (q : RangeRead n) (m : RangeExpr n .memory)
    (d : RangeExpr n (.bv n)) (data : List Byte) (ρ : Env n) :
    (before q m d data).eval ρ =
      readWide (rangeFill (m.eval ρ) (d.eval ρ) data) (q.address.eval ρ) q.width.bytes := by
  simp only [before, RangeRead.eval_term, eval]

/-- Every read at a decided offset `k` from the fill destination equals its decided pieces. -/
theorem mixed_sound {n : Nat} (q : RangeRead n) (m : RangeExpr n .memory)
    (d : RangeExpr n (.bv n)) (data : List Byte) (k : Nat) (ρ : Env n)
    (ha : q.address.eval ρ = offset (d.eval ρ) k) :
    (before q m d data).eval ρ = (mixed q m data k).eval ρ := by
  rw [eval_before, ha, wide_fill_mixed, mixed, eval_pack]
  apply packLE_congr
  intro i _
  unfold piece
  split <;> simp [eval, Expr.eval, ha]

/-- A read inside the data equals one numeral. -/
theorem hit_sound {n : Nat} (q : RangeRead n) (m : RangeExpr n .memory)
    (d : RangeExpr n (.bv n)) (data : List Byte) (k : Nat) (ρ : Env n)
    (ha : q.address.eval ρ = offset (d.eval ρ) k)
    (hk : k + q.width.bytes ≤ data.length) (hn : k + q.width.bytes ≤ 2 ^ n) :
    (before q m d data).eval ρ = (hitNumeral data k q.width.bytes : RangeExpr n _).eval ρ := by
  rw [eval_before, ha, wide_fill_hit _ _ _ _ _ hk hn]
  rfl

/-- A read after the data that does not wrap equals the read of the older memory. -/
theorem skip_sound {n : Nat} (q : RangeRead n) (m : RangeExpr n .memory)
    (d : RangeExpr n (.bv n)) (data : List Byte) (k : Nat) (ρ : Env n)
    (ha : q.address.eval ρ = offset (d.eval ρ) k)
    (hk : data.length ≤ k) (hn : k + q.width.bytes ≤ 2 ^ n) :
    (before q m d data).eval ρ = ({q with memory := m} : RangeRead n).term.eval ρ := by
  rw [eval_before, RangeRead.eval_term, ha, wide_fill_skip _ _ _ _ _ hk hn]

/-- A read whose whole span misses the fill's range equals the read of the older memory. -/
theorem skip_disjoint_sound {n : Nat} (q : RangeRead n) (m : RangeExpr n .memory)
    (d : RangeExpr n (.bv n)) (data : List Byte) (ρ : Env n) (hl : data.length < 2 ^ n)
    (h : RangeDisjoint (d.eval ρ) (BitVec.ofNat n data.length) (q.address.eval ρ)
      q.width.bytes) :
    (before q m d data).eval ρ = ({q with memory := m} : RangeRead n).term.eval ρ := by
  rw [eval_before, RangeRead.eval_term, wide_fill_skip_of_disjoint _ _ _ _ _ hl h]

end RangeFill
end SeaM
