-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.MemOps.Wide
import SeaM.MemOps.Undecided

namespace SeaM.WideMemOpsExamples

def w2 : Width 3 := ⟨2, by decide, by decide⟩
def w3 : Width 3 := ⟨3, by decide, by decide⟩
def w8 : Width 3 := ⟨8, by decide, by decide⟩
def old : Memory 3 := fun a => BitVec.ofNat 8 a.toNat

theorem wrapping_hit :
    readWide (rangeSet old 6 4 99) 7 3 = packLE (fun _ => 99) 3 := by decide
/-- A full-circle reader has two hit fragments with an old-memory gap.
It is neither a full hit nor a skip; fallback must keep all three pieces. -/
theorem circular_split :
    readWide (rangeSet old 6 5 99) 0 8 =
      packLE (fun k => if k < 3 ∨ 6 ≤ k then 99 else BitVec.ofNat 8 k) 8 := by decide

theorem full_circle_cannot_hit : ¬ RangeContains (6 : Address 3) 7 7 8 := by
  intro h
  have bad := h 6 (by decide)
  have hn : ¬ inRange (6 : Address 3) 7 (offset 7 6) := by decide
  exact hn bad

theorem full_circle_rotation_matters :
    readWide (rangeSet old 6 5 99) 0 8 ≠ readWide (rangeSet old 6 5 99) 1 8 := by decide

theorem zero_full_reader : readWide (rangeSet old 7 0 99) 3 8 = readWide old 3 8 := by decide

theorem overlapping_copy_snapshot :
    readWide (rangeCopy old old 1 0 3) 1 3 = packLE (fun k => BitVec.ofNat 8 k) 3 := by decide

theorem updated_source_is_wrong :
    readWide (rangeCopy old old 1 0 3) 1 3 ≠
      readWide (rangeCopy old (rangeCopy old old 1 0 3) 1 0 3) 1 3 := by decide

theorem havoc_same_array_address :
    readWide (rangeHavoc (fun _ => 99) old 6 5) 7 3 = readWide old 7 3 := by decide

theorem havoc_rebased_address_wrong :
    readWide (rangeHavoc (fun _ => 99) old 6 5) 7 3 ≠ readWide old 1 3 := by decide

theorem changed_copy_address_alignment :
    Aligned (4 : Address 3) 4 ∧ ¬ Aligned ((1 : Address 3)+(4-4)) 4 := by unfold Aligned; decide

/-- Start-only disjointness misses the second reader byte. -/
theorem start_only_reader_wrong :
    ¬ inRange (0 : Address 3) 1 7 ∧
    readWide (rangeSet old 0 1 99) 7 2 ≠ readWide old 7 2 := by decide

/-- Truncating a four-byte range to the two-byte reader width is unsound. -/
theorem differing_range_reader_widths :
    readWide (rangeSet old 0 4 99) 2 2 ≠ readWide old 2 2 ∧
    readWide (rangeSet old 0 2 99) 2 2 = readWide old 2 2 := by decide

/-- The symbolic wide-hit branch yields an actual derivation, also for symbolic len. -/
theorem symbolic_hit_derivation {n : Nat} (op : RangeAction n) (q : RangeRead n)
    (d len : RangeExpr n (.bv n)) :
    RangeDerivation (fun ρ => distance (d.eval ρ) (q.address.eval ρ) + q.width.bytes ≤ (len.eval ρ).toNat)
      (op.before q d len) (op.hit q d) :=
  .rule (.hit op q d len (fun _ h => rangeContains_of_guard _ _ _ _ h))

theorem symbolic_skip_derivation {n : Nat} (op : RangeAction n) (q : RangeRead n)
    (d len : RangeExpr n (.bv n)) :
    RangeDerivation (fun ρ => (len.eval ρ).toNat ≤ distance (d.eval ρ) (q.address.eval ρ) ∧
        q.width.bytes ≤ distance (q.address.eval ρ) (d.eval ρ))
      (op.before q d len) q.term :=
  .rule (.skip op q d len (fun _ h => rangeDisjoint_of_guard _ _ _ _ h.1 h.2))

theorem zero_derivation {n : Nat} (op : RangeAction n) (q : RangeRead n)
    (d : RangeExpr n (.bv n)) :
    RangeDerivation (fun _ => True) (op.before q d (.core (.bv 0))) q.term :=
  .rule (.skip op q d _ (fun _ _ => rangeDisjoint_zero _ _ _))

theorem fallback_derivation {n : Nat} (op : RangeAction n) (q : RangeRead n)
    (d len : RangeExpr n (.bv n)) :
    RangeDerivation (fun _ => True) (op.before q d len) (op.fallback q d len) :=
  .rule (.fallback op q d len)

/-- A fallback under a Boolean comparison reaches serialized target terms. -/
theorem fallback_compiled_context {n : Nat} (op : RangeAction n) (q : RangeRead n)
    (d len : RangeExpr n (.bv n)) (v : RangeExpr n (.bv (8*q.width.bytes))) (ρ : Env n) :
    (RangeExpr.eq (op.before q d len) v).lower.eval ρ =
      (RangeExpr.eq (op.fallback q d len) v).lower.eval ρ := by
  have h : RangeDerivation (fun _ => True)
      (.eq (op.before q d len) v) (.eq (op.fallback q d len) v) :=
    .eq (fallback_derivation op q d len) (.refl v)
  exact h.compiled _ _ rfl rfl ρ trivial

/-- Footprint hypotheses are satisfied with range length four and reader width two. -/
theorem objects_nonvacuous :
    RangeDisjoint (0 : Address 3) 4 4 w2.bytes := by
  apply rangeDisjoint_of_guard <;> decide
def objectA : Obj 3 := ⟨0, 4⟩
def objectB : Obj 3 := ⟨4, 4⟩
theorem registry_nonvacuous : RegistryDisjoint objectA objectB := by
  refine ⟨by unfold Obj.fits objectA; decide, by unfold Obj.fits objectB; decide, ?_⟩
  intro x ha hb
  change 0 ≤ x.toNat ∧ x.toNat < 4 at ha
  change 4 ≤ x.toNat ∧ x.toNat < 8 at hb
  omega

theorem complete_object_bridge : RangeDisjoint (0 : Address 3) 4 4 w2.bytes := by
  apply rangeDisjoint_of_production_bounds objectA objectB 0 4 4 w2 registry_nonvacuous
  · decide
  · change prodRangeLeaf objectA 0 4; unfold prodRangeLeaf objectA; decide
  · change rangeCond objectB.base 4 objectB.size w2.bytes; unfold rangeCond objectB w2; decide

/-- The positive object bridge produces a range-rule derivation, not just a value equality. -/
theorem object_skip_derivation (m : RangeExpr 3 .memory) (v : RangeExpr 3 (.bv 8)) :
    RangeDerivation (fun _ => True)
      ((RangeAction.set v).before ⟨w2, m, .core (.bv 4), 2⟩ (.core (.bv 0)) (.core (.bv 4)))
      (RangeRead.mk w2 m (.core (.bv 4)) 2).term :=
  .rule (.skip (.set v) _ _ _ (fun _ _ => complete_object_bridge))

/-- All three branch shapes occur; the symbolic length fact stays in the premise. -/
def mixedChoices (k : Nat) : ByteDecision :=
  if k = 0 then .hit else if k = 1 then .unknown else .skip

theorem mixed_conditional (m : RangeExpr 3 .memory) (v : RangeExpr 3 (.bv 8))
    (len : RangeExpr 3 (.bv 3)) :
    RangeDerivation (fun ρ => len.eval ρ = 1)
      ((RangeAction.set v).before ⟨w3,m,.core (.bv 0),1⟩ (.core (.bv 0)) len)
      ((RangeAction.set v).mixed ⟨w3,m,.core (.bv 0),1⟩ (.core (.bv 0)) len mixedChoices) := by
  apply RangeAction.mixed_derivation
  intro ρ hp k hk
  change k < 3 at hk
  have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases with rfl | rfl | rfl <;>
    simp [mixedChoices, ByteDecision.Valid, RangeExpr.eval, Expr.eval, hp, inRange, distance, offset]

theorem mixed_premise_nonvacuous (ρ : Env 3) :
    (RangeExpr.core (Expr.bv (1 : Address 3))).eval ρ = 1 := rfl

def circleChoices (k : Nat) : ByteDecision :=
  if k < 3 ∨ 6 ≤ k then .hit else .skip

theorem circular_production_shape (m : RangeExpr 3 .memory) :
    RangeDerivation (fun _ => True)
      ((RangeAction.set (.core (.bv 99))).before ⟨w8,m,.core (.bv 0),1⟩
        (.core (.bv 6)) (.core (.bv 5)))
      ((RangeAction.set (.core (.bv 99))).mixed ⟨w8,m,.core (.bv 0),1⟩
        (.core (.bv 6)) (.core (.bv 5)) circleChoices) := by
  apply RangeAction.mixed_derivation
  intro ρ hp k hk
  have h : ∀ i : Fin 8, (circleChoices i.val).Valid (6 : Address 3) 5 (offset 0 i.val) := by
    decide
  exact h ⟨k,hk⟩

theorem ainb_mixed (m : RangeExpr 3 .memory) (v : RangeExpr 3 (.bv 8)) :
    RangeDerivation (fun _ => True)
      ((RangeAction.set v).before ⟨w2,m,.core (.bv 4),2⟩ (.core (.bv 0)) (.core (.bv 4)))
      ((RangeAction.set v).mixed ⟨w2,m,.core (.bv 4),2⟩ (.core (.bv 0)) (.core (.bv 4))
        (fun k => if k = 0 then .skip else .unknown)) := by
  apply RangeAction.object_mixed_derivation _ _ _ _ objectA objectB registry_nonvacuous
  · decide
  · intro ρ hp; change prodRangeLeaf objectA 0 4; unfold prodRangeLeaf objectA; decide
  · intro ρ hp; change rangeCond objectB.base 4 objectB.size w2.bytes; unfold rangeCond objectB w2; decide
  · intro k hk; split <;> decide

theorem wide_ite_endpoint (m t : RangeExpr 3 .memory) (c : RangeExpr 3 .bool) :
    RangeDerivation (fun _ => True)
      (RangeRead.mk w8 (.ite c m t) (.core (.bv 7)) 1).term
      (.ite c (RangeRead.mk w8 m (.core (.bv 7)) 1).term
        (RangeRead.mk w8 t (.core (.bv 7)) 1).term) :=
  RangeDerivation.wide_ite ⟨w8,m,.core (.bv 7),1⟩ c m t

/-- The recognized decomposition wraps: base 6 + offset 3 is address 1. -/
theorem copy_numeral_endpoint (m ms : RangeExpr 3 .memory) :
    RangeDerivation (fun _ => True)
      ((RangeAction.copy ms (.core (.bv 2))).before ⟨w2,m,.core (.bv 1),1⟩
        (.core (.bv 7)) (.core (.bv 4)))
      (RangeRead.mk w2 ms (.add (.core (.bv 2)) (.core (.bv 2))) 1).term := by
  apply RangeDerivation.copy_numeral _ _ _ _ _ (.core (.bv 6)) (1 : Address 3) (3 : Address 3)
  · intro ρ hp; change (1 : Address 3) = 6+3; decide
  · intro ρ hp; change (7 : Address 3) = 6+1; decide
  · intro ρ hp; apply rangeContains_of_guard; change distance (7 : Address 3) 1 + 2 ≤ 4; decide

def alignedRead (m : RangeExpr 3 .memory) : RangeRead 3 := ⟨w2,m,.core (.bv 4),4⟩

theorem copy_promise_positive (m ms : RangeExpr 3 .memory) (ρ : Env 3) :
    (RangeAction.copyReader (alignedRead m) ms (.core (.bv 1)) (.core (.bv 4))).PromiseHolds ρ :=
  RangeAction.hitRead_promise (.copy ms (.core (.bv 1))) (alignedRead m) _
    (.core (.bv 4)) ρ (by change Aligned (4 : Address 3) 4; unfold Aligned; decide) rfl

/-- The actual hit descriptor is safe; restoring the old promise is false,
although its erased scalar term is definitionally unchanged. -/
theorem wrong_copy_reader_promise (m ms : RangeExpr 3 .memory) (ρ : Env 3) :
    let q := alignedRead m
    let r := RangeAction.copyReader q ms (.core (.bv 1)) (.core (.bv 4))
    q.PromiseHolds ρ ∧ ¬ ({r with alignment := q.alignment} : RangeRead 3).PromiseHolds ρ ∧
      r.term = ({r with alignment := q.alignment} : RangeRead 3).term := by
  dsimp [alignedRead, RangeAction.copyReader, RangeRead.PromiseHolds, RangeExpr.eval, Expr.eval]
  exact ⟨by unfold Aligned; decide, by unfold Aligned; decide, rfl⟩

theorem havoc_promise_positive (q : RangeRead 3) (H : RangeExpr 3 .memory) (ρ : Env 3)
    (hq : q.PromiseHolds ρ) : (RangeAction.havocReader q H).PromiseHolds ρ :=
  RangeAction.hitRead_promise (.havoc H) q _ q.address ρ hq rfl

theorem below_promise_positive (q : RangeRead 3) (m : RangeExpr 3 .memory) (ρ : Env 3)
    (hq : q.PromiseHolds ρ) : ({q with memory := m} : RangeRead 3).PromiseHolds ρ :=
  q.promise_with_memory m ρ hq

/-- `RangeAction.byte_unknown_at_sound` needs `k = a - d`: with the reversed
difference `d - a` the in-test `k <u len` is wrong. The read at `0` is outside
`[1, 1 + 2)`, but `1 - 0 = 1 <u 2`. -/
theorem guard_reversed_wrong :
    decide (((1 : Address 3) - 0).toNat < (2 : Address 3).toNat) ≠
      decide (inRange (1 : Address 3) 2 0) := by decide

end SeaM.WideMemOpsExamples
