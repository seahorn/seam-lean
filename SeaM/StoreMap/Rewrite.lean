-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.StoreMap.Commute

namespace SeaM
namespace StoreMap

theorem read_hit {n : Nat} (q : StoreMap n) (a : RangeExpr n (.bv n))
    (k : Address n) (v : RangeExpr n (.bv 8)) (ρ : Env n)
    (ha : a.eval ρ = q.base.eval ρ + k) (hv : SMapList.lookup k q.ocl = some v) :
    (RangeExpr.select q.expand a).eval ρ = v.eval ρ := by
  have hk : a.eval ρ - q.base.eval ρ = k := by
    rw [ha, BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [RangeExpr.eval, expand_correct, eval, SMapList.eval, hk, hv]

theorem read_miss {n : Nat} (q : StoreMap n) (a : RangeExpr n (.bv n))
    (k : Address n) (ρ : Env n)
    (ha : a.eval ρ = q.base.eval ρ + k) (hv : SMapList.lookup k q.ocl = none) :
    (RangeExpr.select q.expand a).eval ρ = (RangeExpr.select q.memory a).eval ρ := by
  have hk : a.eval ρ - q.base.eval ρ = k := by
    rw [ha, BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [RangeExpr.eval, expand_correct, eval, SMapList.eval, hk, hv]

theorem lookup_none_of_separate {n : Nat} (es : List (SMapEntry n))
    (base a : Address n) (h : ∀ e ∈ es, a ≠ base + e.key) :
    SMapList.lookup (a - base) es = none := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : a - base ≠ e.key := by
      intro he
      exact h e (by simp) (by simpa [BitVec.add_comm] using BitVec.sub_eq_iff_eq_add.mp he)
    simp only [SMapList.lookup, ite_eq_right he]
    exact ih (fun e he => h e (by simp [he]))

/-- The semantic footprint premise; object recognition and A-INB collection
must supply it, and are not certified by this theorem. -/
theorem read_skip {n : Nat} (q : StoreMap n) (a : RangeExpr n (.bv n)) (ρ : Env n)
    (h : ∀ e ∈ q.ocl, a.eval ρ ≠ q.base.eval ρ + e.key) :
    (RangeExpr.select q.expand a).eval ρ = (RangeExpr.select q.memory a).eval ρ := by
  simp only [RangeExpr.eval, expand_correct, eval, SMapList.eval,
    lookup_none_of_separate q.ocl _ _ h]

theorem insert_equivalence {n : Nat} (q : StoreMap n) (e : SMapEntry n) (ρ : Env n) :
    (RangeExpr.store q.expand (e.address q.base) e.value).eval ρ = (q.insert e).expand.eval ρ := by
  simp only [RangeExpr.eval, expand_correct, insert_correct]

theorem insert_noop {n : Nat} (q : StoreMap n) (e : SMapEntry n) (ρ : Env n)
    (h : SMapList.lookup e.key q.ocl = some e.value) :
    (q.insert e).eval ρ = q.eval ρ := by
  rw [insert_correct, SMapEntry.address_eval]
  funext a
  simp only [storeByte]
  split
  next he =>
    have hk : a - q.base.eval ρ = e.key := by
      rw [he, BitVec.add_comm, BitVec.add_sub_cancel]
    simp only [eval, SMapList.eval, hk, h]
  next => rfl

theorem make2 {n : Nat} (m : RangeExpr n .memory) (b : RangeExpr n (.bv n))
    (older newer : SMapEntry n) (ρ : Env n) :
    (RangeExpr.store (.store m (older.address b) older.value) (newer.address b) newer.value).eval ρ =
      (StoreMap.mk m b [newer, older]).expand.eval ρ := by
  rw [expand_correct]
  simp only [eval, SMapList.eval_cons, RangeExpr.eval, SMapEntry.address_eval]
  rfl

end StoreMap

inductive SMapDecision where
  | hit | skip | unknown

namespace SMapList
/-- Validity only requires decisions reached before the first hit. An unknown
newer entry remains outside that hit; it is never discarded. -/
def DecisionsValid {n : Nat} (base a : RangeExpr n (.bv n)) (ρ : Env n)
    (choices : Nat → SMapDecision) : Nat → List (SMapEntry n) → Prop
  | _, [] => True
  | k, e :: es => match choices k with
    | .hit => a.eval ρ = (e.address base).eval ρ
    | .skip => a.eval ρ ≠ (e.address base).eval ρ ∧ DecisionsValid base a ρ choices (k+1) es
    | .unknown => DecisionsValid base a ρ choices (k+1) es

def readDecided {n : Nat} (base a : RangeExpr n (.bv n)) (m : RangeExpr n .memory)
    (choices : Nat → SMapDecision) : Nat → List (SMapEntry n) → RangeExpr n (.bv 8)
  | _, [] => .select m a
  | k, e :: es => match choices k with
    | .hit => e.value
    | .skip => readDecided base a m choices (k+1) es
    | .unknown => .ite (.eq (e.address base) a) e.value (readDecided base a m choices (k+1) es)

/-- expandUnknownRow=false retains a store chain. A decided hit supplies a
store at the queried index below the still-open newer entries. -/
def memoryDecided {n : Nat} (base a : RangeExpr n (.bv n)) (m : RangeExpr n .memory)
    (choices : Nat → SMapDecision) : Nat → List (SMapEntry n) → RangeExpr n .memory
  | _, [] => m
  | k, e :: es => match choices k with
    | .hit => .store m a e.value
    | .skip => memoryDecided base a m choices (k+1) es
    | .unknown => .store (memoryDecided base a m choices (k+1) es) (e.address base) e.value

theorem readDecided_sound {n : Nat} (es : List (SMapEntry n)) (base a : RangeExpr n (.bv n))
    (m : RangeExpr n .memory) (choices : Nat → SMapDecision) (k : Nat) (ρ : Env n)
    (h : DecisionsValid base a ρ choices k es) :
    (readDecided base a m choices k es).eval ρ = eval es ρ (base.eval ρ) (m.eval ρ) (a.eval ρ) := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih =>
    rw [eval_cons]
    rw [← SMapEntry.address_eval base e ρ]
    cases hc : choices k with
    | hit =>
      simp only [DecisionsValid, hc] at h
      simp [readDecided, hc, storeByte, h]
    | skip =>
      simp only [DecisionsValid, hc] at h
      simp only [readDecided, hc, storeByte, ite_eq_right h.1]
      exact ih (k+1) h.2
    | unknown =>
      simp only [DecisionsValid, hc] at h
      simp only [readDecided, hc, RangeExpr.eval, ih (k+1) h, storeByte]
      by_cases he : a.eval ρ = (e.address base).eval ρ
      · simp [he]
      · simp [he, Ne.symm he]

theorem memoryDecided_sound {n : Nat} (es : List (SMapEntry n)) (base a : RangeExpr n (.bv n))
    (m : RangeExpr n .memory) (choices : Nat → SMapDecision) (k : Nat) (ρ : Env n)
    (h : DecisionsValid base a ρ choices k es) :
    (memoryDecided base a m choices k es).eval ρ (a.eval ρ) =
      eval es ρ (base.eval ρ) (m.eval ρ) (a.eval ρ) := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih =>
    rw [eval_cons, ← SMapEntry.address_eval base e ρ]
    cases hc : choices k with
    | hit =>
      simp only [DecisionsValid, hc] at h
      simp [memoryDecided, hc, RangeExpr.eval, storeByte, h]
    | skip =>
      simp only [DecisionsValid, hc] at h
      simp only [memoryDecided, hc, storeByte, ite_eq_right h.1]
      exact ih (k+1) h.2
    | unknown =>
      simp only [DecisionsValid, hc] at h
      simp only [memoryDecided, hc, RangeExpr.eval, storeByte, ih (k+1) h]

end SMapList
namespace StoreMap
def abortRead {n : Nat} (q : StoreMap n) (a : RangeExpr n (.bv n))
    (choices : Nat → SMapDecision) : RangeExpr n (.bv 8) :=
  SMapList.readDecided q.base a q.memory choices 0 (SMapList.collect [] q.ocl)

def abortMemoryRead {n : Nat} (q : StoreMap n) (a : RangeExpr n (.bv n))
    (choices : Nat → SMapDecision) : RangeExpr n (.bv 8) :=
  .select (SMapList.memoryDecided q.base a q.memory choices 0 (SMapList.collect [] q.ocl)) a

def DecisionsValid {n : Nat} (q : StoreMap n) (a : RangeExpr n (.bv n))
    (choices : Nat → SMapDecision) (ρ : Env n) : Prop :=
  SMapList.DecisionsValid q.base a ρ choices 0 (SMapList.collect [] q.ocl)

theorem abortRead_sound {n : Nat} (q : StoreMap n) (a : RangeExpr n (.bv n))
    (choices : Nat → SMapDecision) (ρ : Env n) (h : q.DecisionsValid a choices ρ) :
    (RangeExpr.select q.expand a).eval ρ = (q.abortRead a choices).eval ρ := by
  rw [abortRead, SMapList.readDecided_sound _ _ _ _ _ _ _ h, SMapList.eval_collect]
  simp only [RangeExpr.eval, expand_correct, eval]

theorem abortMemoryRead_sound {n : Nat} (q : StoreMap n) (a : RangeExpr n (.bv n))
    (choices : Nat → SMapDecision) (ρ : Env n) (h : q.DecisionsValid a choices ρ) :
    (RangeExpr.select q.expand a).eval ρ = (q.abortMemoryRead a choices).eval ρ := by
  change _ = (SMapList.memoryDecided _ _ _ _ _ _).eval ρ (a.eval ρ)
  rw [SMapList.memoryDecided_sound _ _ _ _ _ _ _ h, SMapList.eval_collect]
  simp only [RangeExpr.eval, expand_correct, eval]

/-- Every byte of the reader must miss every map entry. -/
theorem wide_skip {n : Nat} (q : StoreMap n) (r : RangeRead n) (ρ : Env n)
    (h : ∀ k, k < r.width.bytes → ∀ e ∈ q.ocl,
      offset (r.address.eval ρ) k ≠ q.base.eval ρ + e.key) :
    ({r with memory := q.expand} : RangeRead n).term.eval ρ =
      ({r with memory := q.memory} : RangeRead n).term.eval ρ := by
  simp only [RangeRead.eval_term, readWide]
  apply packLE_congr
  intro k hk
  exact q.read_skip (RangeExpr.atOffset r.address k) ρ (h k hk)

/-- Production-shaped A-INB bridge: one byte per map cell and the whole
reader's own width. Duplicate raw entries do not change these addresses. -/
theorem object_separation {n : Nat} (q : StoreMap n) (r : RangeRead n)
    (A B : Obj n) (ρ : Env n) (hreg : RegistryDisjoint A B)
    (hw : ∀ e ∈ q.ocl, rangeCond A.base (q.base.eval ρ + e.key) A.size 1)
    (hr : rangeCond B.base (r.address.eval ρ) B.size r.width.bytes) :
    ∀ k, k < r.width.bytes → ∀ e ∈ q.ocl,
      offset (r.address.eval ρ) k ≠ q.base.eval ρ + e.key := by
  intro k hk e he heq
  have hs := separate_of_rangeCond A B (q.base.eval ρ + e.key) (r.address.eval ρ)
    (Width.one n) r.width hreg (hw e he) hr k hk
  apply hs
  rw [heq]
  simp [distance, Width.one]
/-- object_separation with the production (survivor) bound premise. -/
theorem object_separation_survivors {n : Nat} (q : StoreMap n) (r : RangeRead n)
    (A B : Obj n) (ρ : Env n) (hreg : RegistryDisjoint A B)
    (hw : ∀ e ∈ SMapList.entries q.ocl, rangeCond A.base (q.base.eval ρ + e.key) A.size 1)
    (hr : rangeCond B.base (r.address.eval ρ) B.size r.width.bytes) :
    ∀ k, k < r.width.bytes → ∀ e ∈ q.ocl,
      offset (r.address.eval ρ) k ≠ q.base.eval ρ + e.key := by
  apply q.object_separation r A B ρ hreg _ hr
  intro e he
  obtain ⟨s, hs, hk⟩ := SMapList.entries_cover q.ocl e he
  rw [← hk]; exact hw s hs
end StoreMap

namespace StoreMap
/-- Survivor-only A-INB premises for the map and the outer one-byte store. -/
theorem store_object_separation {n : Nat} (q : StoreMap n)
    (i : RangeExpr n (.bv n)) (A B : Obj n) (ρ : Env n)
    (hreg : RegistryDisjoint A B)
    (hw : ∀ e ∈ SMapList.entries q.ocl,
      rangeCond A.base (q.base.eval ρ + e.key) A.size 1)
    (hi : rangeCond B.base (i.eval ρ) B.size 1) :
    ∀ e ∈ q.ocl, i.eval ρ ≠ q.base.eval ρ + e.key := by
  have h := q.object_separation_survivors ⟨Width.one n, q.memory, i, 1⟩
    A B ρ hreg hw hi 0 (by simp [Width.one])
  simpa [offset] using h
end StoreMap

/-- Proved StoreMap schemas at expanded macro endpoints. View/decision facts
are explicit premises, not certified recognition procedures. -/
inductive SMapRule {n : Nat} (P : Env n → Prop) : {s : Ty} → RangeExpr n s → RangeExpr n s → Prop where
  | wowCommute (m : RangeExpr n .memory) (i j : RangeExpr n (.bv n))
      (v w : RangeExpr n (.bv 8)) (h : ∀ ρ, P ρ → i.eval ρ ≠ j.eval ρ) :
      SMapRule P (.store (.store m j w) i v) (.store (.store m i v) j w)
  | wosmapCommute (q : StoreMap n) (i : RangeExpr n (.bv n))
      (v : RangeExpr n (.bv 8))
      (h : ∀ ρ, P ρ → ∀ e ∈ q.ocl, i.eval ρ ≠ q.base.eval ρ + e.key) :
      SMapRule P (.store q.expand i v) (q.belowStore i v).expand
  | hit (q : StoreMap n) (a : RangeExpr n (.bv n)) (k : Address n) (v : RangeExpr n (.bv 8))
      (ha : ∀ ρ, P ρ → a.eval ρ = q.base.eval ρ + k)
      (hv : SMapList.lookup k q.ocl = some v) :
      SMapRule P (.select q.expand a) v
  | miss (q : StoreMap n) (a : RangeExpr n (.bv n)) (k : Address n)
      (ha : ∀ ρ, P ρ → a.eval ρ = q.base.eval ρ + k)
      (hv : SMapList.lookup k q.ocl = none) :
      SMapRule P (.select q.expand a) (.select q.memory a)
  | skip (q : StoreMap n) (a : RangeExpr n (.bv n))
      (h : ∀ ρ, P ρ → ∀ e ∈ q.ocl, a.eval ρ ≠ q.base.eval ρ + e.key) :
      SMapRule P (.select q.expand a) (.select q.memory a)
  | insert (q : StoreMap n) (e : SMapEntry n) :
      SMapRule P (.store q.expand (e.address q.base) e.value) (q.insert e).expand
  | noop (q : StoreMap n) (e : SMapEntry n) (h : SMapList.lookup e.key q.ocl = some e.value) :
      SMapRule P (.store q.expand (e.address q.base) e.value) q.expand
  | make2 (m : RangeExpr n .memory) (b : RangeExpr n (.bv n)) (older newer : SMapEntry n) :
      SMapRule P (.store (.store m (older.address b) older.value) (newer.address b) newer.value)
        (StoreMap.mk m b [newer, older]).expand
  | abort (q : StoreMap n) (a : RangeExpr n (.bv n)) (choices : Nat → SMapDecision)
      (h : ∀ ρ, P ρ → q.DecisionsValid a choices ρ) :
      SMapRule P (.select q.expand a) (q.abortRead a choices)
  | abortOff (q : StoreMap n) (a : RangeExpr n (.bv n)) (choices : Nat → SMapDecision)
      (h : ∀ ρ, P ρ → q.DecisionsValid a choices ρ) :
      SMapRule P (.select q.expand a) (q.abortMemoryRead a choices)
  | wideSkip (q : StoreMap n) (r : RangeRead n)
      (h : ∀ ρ, P ρ → ∀ k, k < r.width.bytes → ∀ e ∈ q.ocl,
        offset (r.address.eval ρ) k ≠ q.base.eval ρ + e.key) :
      SMapRule P ({r with memory := q.expand} : RangeRead n).term
        ({r with memory := q.memory} : RangeRead n).term

theorem SMapRule.sound {n : Nat} {P : Env n → Prop} {s : Ty} {a b : RangeExpr n s}
    (h : SMapRule P a b) (ρ : Env n) (hp : P ρ) : a.eval ρ = b.eval ρ := by
  cases h with
  | wowCommute m i j v w h => exact store_store_commute m i j v w ρ (h ρ hp)
  | wosmapCommute q i v h => exact q.store_commute i v ρ (h ρ hp)
  | hit q a k v ha hv => exact q.read_hit a k v ρ (ha ρ hp) hv
  | miss q a k ha hv => exact q.read_miss a k ρ (ha ρ hp) hv
  | skip q a h => exact q.read_skip a ρ (h ρ hp)
  | insert q e => exact q.insert_equivalence e ρ
  | noop q e h =>
      rw [q.insert_equivalence e ρ, StoreMap.expand_correct, q.insert_noop e ρ h,
        StoreMap.expand_correct]
  | make2 m b older newer => exact StoreMap.make2 m b older newer ρ
  | abort q a choices h => exact q.abortRead_sound a choices ρ (h ρ hp)
  | abortOff q a choices h => exact q.abortMemoryRead_sound a choices ρ (h ρ hp)
  | wideSkip q r h => exact q.wide_skip r ρ (h ρ hp)

/-- Finite rule chains and selected typed contexts, interoperating with the
range derivations. There is no arbitrary semantic-equality rule. -/
inductive SMapDerivation {n : Nat} (P : Env n → Prop) : {s : Ty} → RangeExpr n s → RangeExpr n s → Prop where
  | rule {s} {a b : RangeExpr n s} (h : SMapRule P a b) : SMapDerivation P a b
  | range {s} {a b : RangeExpr n s} (h : RangeDerivation P a b) : SMapDerivation P a b
  | refl {s} (a : RangeExpr n s) : SMapDerivation P a a
  | trans {s} {a b c : RangeExpr n s} (h : SMapDerivation P a b) (k : SMapDerivation P b c) :
      SMapDerivation P a c
  | ite {s} {c c' : RangeExpr n .bool} {t t' e e' : RangeExpr n s}
      (hc : SMapDerivation P c c') (ht : SMapDerivation P t t') (he : SMapDerivation P e e') :
      SMapDerivation P (.ite c t e) (.ite c' t' e')
  | select {m m' : RangeExpr n .memory} {a a' : RangeExpr n (.bv n)}
      (hm : SMapDerivation P m m') (ha : SMapDerivation P a a') :
      SMapDerivation P (.select m a) (.select m' a')
  | store {m m' : RangeExpr n .memory} {a a' : RangeExpr n (.bv n)} {v v' : RangeExpr n (.bv 8)}
      (hm : SMapDerivation P m m') (ha : SMapDerivation P a a') (hv : SMapDerivation P v v') :
      SMapDerivation P (.store m a v) (.store m' a' v')
  | eq {bits} {a a' b b' : RangeExpr n (.bv bits)}
      (ha : SMapDerivation P a a') (hb : SMapDerivation P b b') :
      SMapDerivation P (.eq a b) (.eq a' b')

theorem SMapDerivation.sound {n : Nat} {P : Env n → Prop} {s : Ty} {a b : RangeExpr n s}
    (h : SMapDerivation P a b) (ρ : Env n) (hp : P ρ) : a.eval ρ = b.eval ρ := by
  induction h with
  | rule h => exact h.sound ρ hp
  | range h => exact h.sound ρ hp
  | refl => rfl
  | trans h k ih ik => exact ih.trans ik
  | ite hc ht he ic it ie => simp only [RangeExpr.eval, ic, it, ie]
  | select hm ha im ia => simp only [RangeExpr.eval, im, ia]
  | store hm ha hv im ia iv => simp only [RangeExpr.eval, im, ia, iv]
  | eq ha hb ia ib => simp only [RangeExpr.eval, ia, ib]

theorem SMapDerivation.compiled {n : Nat} {P : Env n → Prop} {s : Ty} {a b : RangeExpr n s}
    (h : SMapDerivation P a b) (ta tb : Target n s)
    (ha : a.compileObservation = some ta) (hb : b.compileObservation = some tb)
    (ρ : Env n) (hp : P ρ) : ta.eval ρ = tb.eval ρ :=
  RangeExpr.compiled_equivalence a b ta tb ha hb ρ (h.sound ρ hp)

/-- A-INB instantiation for WOW-COMMUTE, keeping both access bounds under P. -/
theorem SMapDerivation.wow_objects {n : Nat} {P : Env n → Prop}
    (m : RangeExpr n .memory) (i j : RangeExpr n (.bv n))
    (v w : RangeExpr n (.bv 8)) (A B : Obj n) (hreg : RegistryDisjoint A B)
    (hi : ∀ ρ, P ρ → rangeCond A.base (i.eval ρ) A.size 1)
    (hj : ∀ ρ, P ρ → rangeCond B.base (j.eval ρ) B.size 1) :
    SMapDerivation P (.store (.store m j w) i v) (.store (.store m i v) j w) :=
  .rule (.wowCommute m i j v w (fun ρ hp =>
    store_store_object_separation A B _ _ hreg (hi ρ hp) (hj ρ hp)))

/-- A-INB instantiation for WOSMAP-COMMUTE using exactly the survivor bounds. -/
theorem SMapDerivation.wosmap_objects {n : Nat} {P : Env n → Prop}
    (q : StoreMap n) (i : RangeExpr n (.bv n)) (v : RangeExpr n (.bv 8))
    (A B : Obj n) (hreg : RegistryDisjoint A B)
    (hw : ∀ ρ, P ρ → ∀ e ∈ SMapList.entries q.ocl,
      rangeCond A.base (q.base.eval ρ + e.key) A.size 1)
    (hi : ∀ ρ, P ρ → rangeCond B.base (i.eval ρ) B.size 1) :
    SMapDerivation P (.store q.expand i v) (q.belowStore i v).expand :=
  .rule (.wosmapCommute q i v (fun ρ hp =>
    q.store_object_separation i A B ρ hreg (hw ρ hp) (hi ρ hp)))

end SeaM
