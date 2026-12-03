-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.StoreMap.Recursive

/-! Survivor-first and sequential-versus-fused expansion identities.
These are identities within the modeled tree language, not C++ traversal proofs. -/
namespace SeaM

/-- Production-order dedup on source entries: forward scan with seen set, newest first. -/
def MapEntries.collectRaw {n : Nat} (seen : List (Address n)) :
    MapEntries n → List (Int × MapExpr n (.bv 8))
  | .nil => []
  | .cons off v es =>
    if BitVec.ofInt n off ∈ seen then collectRaw seen es
    else (off, v) :: collectRaw (BitVec.ofInt n off :: seen) es

/-- Difference 1: expanding raw values then deduplicating gives exactly
the survivors-first result (same list, hence same emitted stores, syntactically). -/
theorem collect_expand_eq {n : Nat} (es : MapEntries n) (seen : List (Address n)) :
    SMapList.collect seen es.expand =
      (es.collectRaw seen).map (fun p => (⟨p.1, p.2.expand⟩ : SMapEntry n)) := by
  match es with
  | .nil => rfl
  | .cons off v es =>
    simp only [MapEntries.expand, SMapList.collect, SMapEntry.key, MapEntries.collectRaw]
    by_cases h : BitVec.ofInt n off ∈ seen <;> simp [h, collect_expand_eq es]

theorem smap_expand_survivors_first {n : Nat} (m : MapExpr n .memory) (b : MapExpr n (.bv n))
    (es : MapEntries n) :
    (MapExpr.smap m b es).expand =
      (((es.collectRaw []).map (fun p => (⟨p.1, p.2.expand⟩ : SMapEntry n))).reverse).foldl
        (fun acc e => .store acc (e.address b.expand) e.value) m.expand := by
  simp only [MapExpr.expand, SMapList.expand, SMapList.entries, collect_expand_eq]

/-! Difference 2: a separate map-only pass (wide terms kept), followed by the
fused function used only as the wide pass on a map-free term, gives the
syntactically identical RangeExpr. -/
def mAddr {n : Nat} (b : MapExpr n (.bv n)) (off : Int) : MapExpr n (.bv n) :=
  if BitVec.ofInt n off = 0 then b else .add b (.core (.bv (BitVec.ofInt n off)))

mutual
def MapExpr.mapsOnly {n : Nat} : {s : Ty} → MapExpr n s → MapExpr n s
  | _, .core e => .core e
  | _, .ite c t e => .ite c.mapsOnly t.mapsOnly e.mapsOnly
  | _, .eq a b => .eq a.mapsOnly b.mapsOnly
  | _, .ult a b => .ult a.mapsOnly b.mapsOnly
  | _, .add a b => .add a.mapsOnly b.mapsOnly
  | _, .sub a b => .sub a.mapsOnly b.mapsOnly
  | _, .mul a b => .mul a.mapsOnly b.mapsOnly
  | _, .udiv a b => .udiv a.mapsOnly b.mapsOnly
  | _, .sdiv a b => .sdiv a.mapsOnly b.mapsOnly
  | _, .urem a b => .urem a.mapsOnly b.mapsOnly
  | _, .srem a b => .srem a.mapsOnly b.mapsOnly
  | _, .bvAnd a b => .bvAnd a.mapsOnly b.mapsOnly
  | _, .bvOr a b => .bvOr a.mapsOnly b.mapsOnly
  | _, .bvXor a b => .bvXor a.mapsOnly b.mapsOnly
  | _, .shl a b => .shl a.mapsOnly b.mapsOnly
  | _, .lshr a b => .lshr a.mapsOnly b.mapsOnly
  | _, .ashr a b => .ashr a.mapsOnly b.mapsOnly
  | _, .sext k v => .sext k v.mapsOnly
  | _, .zext k v => .zext k v.mapsOnly
  | _, .ne a b => .ne a.mapsOnly b.mapsOnly
  | _, .ule a b => .ule a.mapsOnly b.mapsOnly
  | _, .ugt a b => .ugt a.mapsOnly b.mapsOnly
  | _, .uge a b => .uge a.mapsOnly b.mapsOnly
  | _, .slt a b => .slt a.mapsOnly b.mapsOnly
  | _, .sle a b => .sle a.mapsOnly b.mapsOnly
  | _, .sgt a b => .sgt a.mapsOnly b.mapsOnly
  | _, .sge a b => .sge a.mapsOnly b.mapsOnly
  | _, .umulNoOverflow a b => .umulNoOverflow a.mapsOnly b.mapsOnly
  | _, .smulNoOverflow a b => .smulNoOverflow a.mapsOnly b.mapsOnly
  | _, .smulNoUnderflow a b => .smulNoUnderflow a.mapsOnly b.mapsOnly
  | _, .boolNot a => .boolNot a.mapsOnly
  | _, .boolAnd a b => .boolAnd a.mapsOnly b.mapsOnly
  | _, .boolOr a b => .boolOr a.mapsOnly b.mapsOnly
  | _, .boolImpl a b => .boolImpl a.mapsOnly b.mapsOnly
  | _, .boolEq a b => .boolEq a.mapsOnly b.mapsOnly
  | _, .boolNe a b => .boolNe a.mapsOnly b.mapsOnly
  | _, .extract s l v => .extract s l v.mapsOnly
  | _, .concat a b => .concat a.mapsOnly b.mapsOnly
  | _, .cast h v => .cast h v.mapsOnly
  | _, .constMem v => .constMem v.mapsOnly
  | _, .select m a => .select m.mapsOnly a.mapsOnly
  | _, .store m a v => .store m.mapsOnly a.mapsOnly v.mapsOnly
  | _, .mset m d l v => .mset m.mapsOnly d.mapsOnly l.mapsOnly v.mapsOnly
  | _, .mcopy md ms d s l => .mcopy md.mapsOnly ms.mapsOnly d.mapsOnly s.mapsOnly l.mapsOnly
  | _, .mhavoc m h d l => .mhavoc m.mapsOnly h.mapsOnly d.mapsOnly l.mapsOnly
  | _, .mfill m d data => .mfill m.mapsOnly d.mapsOnly data
  | _, .smap m b es =>
      ((es.mapsOnly.collectRaw []).reverse).foldl
        (fun acc p => .store acc (mAddr b.mapsOnly p.1) p.2) m.mapsOnly
  | _, .wselect w m a al => .wselect w m.mapsOnly a.mapsOnly al
  | _, .wstore w m a v al => .wstore w m.mapsOnly a.mapsOnly v.mapsOnly al
def MapEntries.mapsOnly {n : Nat} : MapEntries n → MapEntries n
  | .nil => .nil
  | .cons off v es => .cons off v.mapsOnly es.mapsOnly
end

theorem mAddr_expand {n : Nat} (b : MapExpr n (.bv n)) (off : Int) (v : RangeExpr n (.bv 8)) :
    (mAddr b off).expand = (⟨off, v⟩ : SMapEntry n).address b.expand := by
  simp only [mAddr, SMapEntry.address, SMapEntry.key]; split <;> simp_all [MapExpr.expand]

theorem foldl_expand {n : Nat} (b : MapExpr n (.bv n)) (L : List (Int × MapExpr n (.bv 8)))
    (m0 : MapExpr n .memory) :
    (L.foldl (fun acc p => MapExpr.store acc (mAddr b p.1) p.2) m0).expand =
      L.foldl (fun acc p => RangeExpr.store acc ((⟨p.1, p.2.expand⟩ : SMapEntry n).address b.expand)
        p.2.expand) m0.expand := by
  induction L generalizing m0 with
  | nil => rfl
  | cons p L ih => simp only [List.foldl, ih, MapExpr.expand, mAddr_expand b p.1 p.2.expand]

mutual
theorem MapExpr.mapsOnly_expand {n : Nat} {s : Ty} (e : MapExpr n s) :
    e.mapsOnly.expand = e.expand :=
  match e with
  | .core e => rfl
  | .ite c t e => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand c, MapExpr.mapsOnly_expand t, MapExpr.mapsOnly_expand e]
  | .eq a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .ult a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .add a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .sub a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .mul a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .udiv a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .sdiv a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .urem a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .srem a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .bvAnd a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .bvOr a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .bvXor a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .shl a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .lshr a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .ashr a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .sext k v => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand v]
  | .zext k v => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand v]
  | .ne a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .ule a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .ugt a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .uge a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .slt a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .sle a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .sgt a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .sge a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .umulNoOverflow a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .smulNoOverflow a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .smulNoUnderflow a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .boolNot a => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a]
  | .boolAnd a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .boolOr a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .boolImpl a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .boolEq a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .boolNe a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .extract _ _ v => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand v]
  | .concat a b => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand b]
  | .cast _ v => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand v]
  | .constMem v => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand v]
  | .select m a => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand m, MapExpr.mapsOnly_expand a]
  | .store m a v => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand m, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand v]
  | .mset m d l v => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand m, MapExpr.mapsOnly_expand d, MapExpr.mapsOnly_expand l, MapExpr.mapsOnly_expand v]
  | .mcopy md ms d s l => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand md, MapExpr.mapsOnly_expand ms, MapExpr.mapsOnly_expand d, MapExpr.mapsOnly_expand s, MapExpr.mapsOnly_expand l]
  | .mhavoc m h d l => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand m, MapExpr.mapsOnly_expand h, MapExpr.mapsOnly_expand d, MapExpr.mapsOnly_expand l]
  | .mfill m d data => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand m, MapExpr.mapsOnly_expand d]
  | .wselect w m a al => by simp only [MapExpr.mapsOnly, MapExpr.expand]; rw [MapExpr.mapsOnly_expand m, MapExpr.mapsOnly_expand a]
  | .wstore w m a v al => by simp only [MapExpr.mapsOnly, MapExpr.expand, MapExpr.mapsOnly_expand m, MapExpr.mapsOnly_expand a, MapExpr.mapsOnly_expand v]
  | .smap m b es => by
      have hm := MapExpr.mapsOnly_expand m
      have hb := MapExpr.mapsOnly_expand b
      have hl := MapEntries.collectRaw_mapsOnly es []
      simp only [MapExpr.mapsOnly, MapExpr.expand, SMapList.expand, SMapList.entries]
      rw [← hl, ← List.map_reverse, foldl_expand, List.foldl_map, hm, hb]
termination_by structural e
theorem MapEntries.collectRaw_mapsOnly {n : Nat} (es : MapEntries n) (seen : List (Address n)) :
    (es.mapsOnly.collectRaw seen).map (fun p => (⟨p.1, p.2.expand⟩ : SMapEntry n)) =
      SMapList.collect seen es.expand :=
  match es with
  | .nil => rfl
  | .cons off v es => by
    simp only [MapEntries.mapsOnly, MapEntries.expand, SMapList.collect, SMapEntry.key,
      MapEntries.collectRaw]
    by_cases h : BitVec.ofInt n off ∈ seen
    · simp only [h, ite_true]; exact MapEntries.collectRaw_mapsOnly es seen
    · simp only [h, ite_false, List.map_cons, MapEntries.collectRaw_mapsOnly es, MapExpr.mapsOnly_expand v]
termination_by structural es
end
end SeaM
