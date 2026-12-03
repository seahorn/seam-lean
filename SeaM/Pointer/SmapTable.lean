-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.LeafSplit

/-! # The store-map side table over `Term` entries (`hfound`)

C++ `StoreMapTable` (sea-mlir cfe9cc3, `include/sea/Expr/StoreMap.hh:98-183`)
answers `find(ocl, off)` from an ordered map offset -> latest value when the
list has one, else by scanning the list. `SeaM.SMapList` proves this for the
`RangeExpr` lists; this file restates it over the entries of a `Term` store-map
(`Entries`), whose meaning is `Entries.lookup`, and uses it to discharge the
`hfound` hypothesis of `Term.smap_leaf_word` (`wide.smap-hit`, `rowWideSmap`,
`SeaMRules.hh:2904-2931`).

The keys: C++ `smapOffsetKey` reduces an offset numeral mod `2^w`, and the
lookup key is `modPow2(o + k, nw)` with `o = numVal(off)`; both are residues, so
an address of `n` bits is the key (`BitVec.ofInt n off`, `BitVec.ofNat n (o + k)`).
All entry offsets are numerals, so the first entry the list scan meets with an
equal key is the answer: no entry is a "maybe" alias, and the table cannot
answer differently from the scan as long as it represents the list. -/
namespace SeaM.Pointer

/-- The syntactic scan (C++ `find` without a table, `smap.scan`): the value term
of the first entry whose key is `k`. -/
def Entries.find {n : Nat} (k : Address n) : Entries n → Option (Term n (.bv 8))
  | .nil => none
  | .cons off v es => if k = BitVec.ofInt n off then some v else es.find k

/-- The scan is the meaning: `Entries.lookup` evaluates what `find` selects. -/
theorem Entries.lookup_find {n : Nat} (ρ : Environment n) (k : Address n) :
    ∀ es : Entries n, es.lookup ρ k = (es.find k).map (fun t => t.eval ρ)
  | .nil => rfl
  | .cons off v es => by
    simp only [Entries.lookup, Entries.find]
    split
    · rfl
    · exact Entries.lookup_find ρ k es

/-- A table: key to the value term of the latest write. -/
abbrev TermTable (n : Nat) := Address n → Option (Term n (.bv 8))

/-- The table represents the list: it answers what the scan answers. -/
def TermTable.Represents {n : Nat} (t : TermTable n) (es : Entries n) : Prop :=
  ∀ k, t k = es.find k

/-- `m[smapOffsetKey(offset)] = value`. -/
def TermTable.write {n : Nat} (t : TermTable n) (off : Int) (v : Term n (.bv 8)) :
    TermTable n :=
  fun k => if k = BitVec.ofInt n off then some v else t k

/-- `insert` (`smap.move`): the new list takes the old table with the entry written. -/
theorem TermTable.insert_represents {n : Nat} {t : TermTable n} {es : Entries n}
    (h : t.Represents es) (off : Int) (v : Term n (.bv 8)) :
    (t.write off v).Represents (.cons off v es) := by
  intro k
  simp only [TermTable.write, Entries.find, h k]

/-- `make2` (SMAP-NEW): the two-entry list, `(o1, v1)` older. -/
theorem TermTable.make2_represents {n : Nat} (o1 o2 : Int) (v1 v2 : Term n (.bv 8)) :
    (TermTable.write (TermTable.write (fun _ => none) o1 v1) o2 v2).Represents
      (.cons o2 v2 (.cons o1 v1 .nil)) :=
  TermTable.insert_represents (TermTable.insert_represents (es := .nil) (fun _ => rfl) o1 v1) o2 v2

/-- The entries newest first, as a list. -/
def Entries.toList {n : Nat} : Entries n → List (Int × Term n (.bv 8))
  | .nil => []
  | .cons off v es => (off, v) :: es.toList

/-- `smapEntries`' forward scan with its seen set (`StoreMap.hh:85-93`). -/
def collectFirst {n : Nat} (seen : List (Address n)) :
    List (Int × Term n (.bv 8)) → List (Int × Term n (.bv 8))
  | [] => []
  | e :: es =>
    if BitVec.ofInt n e.1 ∈ seen then collectFirst seen es
    else e :: collectFirst (BitVec.ofInt n e.1 :: seen) es

/-- `build` (`smap.rebuild`, `StoreMap.hh:170-176`): the distinct entries,
oldest first, each written over the empty map. -/
def TermTable.build {n : Nat} (es : Entries n) : TermTable n :=
  (collectFirst [] es.toList).reverse.foldl (fun t e => t.write e.1 e.2) (fun _ => none)

/-- The scan of a newest-first list. -/
def findList {n : Nat} (k : Address n) : List (Int × Term n (.bv 8)) → Option (Term n (.bv 8))
  | [] => none
  | e :: es => if k = BitVec.ofInt n e.1 then some e.2 else findList k es

theorem findList_toList {n : Nat} (k : Address n) :
    ∀ es : Entries n, findList k es.toList = es.find k
  | .nil => rfl
  | .cons off v es => by
    simp only [Entries.toList, findList, Entries.find, findList_toList k es]

theorem findList_collect {n : Nat} (k : Address n) :
    ∀ (l : List (Int × Term n (.bv 8))) (seen : List (Address n)),
      findList k (collectFirst seen l) = if k ∈ seen then none else findList k l
  | [], seen => by simp [collectFirst, findList]
  | e :: es, seen => by
    simp only [collectFirst]
    by_cases he : BitVec.ofInt n e.1 ∈ seen
    · simp only [he, ↓reduceIte, findList_collect k es seen, findList]
      by_cases hk : k = BitVec.ofInt n e.1
      · subst hk; simp [he]
      · simp [hk]
    · simp only [he, ↓reduceIte, findList, findList_collect k es]
      by_cases hk : k = BitVec.ofInt n e.1
      · subst hk; simp [he]
      · simp [hk]

private theorem foldr_write {n : Nat} (k : Address n) :
    ∀ L : List (Int × Term n (.bv 8)),
      (L.foldr (fun e t => TermTable.write t e.1 e.2) (fun _ => none)) k = findList k L
  | [] => rfl
  | e :: L => by
    simp only [List.foldr_cons, TermTable.write, findList, foldr_write k L]

theorem TermTable.build_represents {n : Nat} (es : Entries n) :
    (TermTable.build es).Represents es := by
  intro k
  rw [TermTable.build, List.foldl_reverse, foldr_write, findList_collect, ← findList_toList]
  simp

/-- **`hfound` discharged** (`wide.smap-hit`, `wide.smap-leaf-hit`,
`wide.smap-miss`): with a table that represents the list (kept by `insert`,
`make2` and `build` above; a list without one is scanned, `Entries.find`), the
word read at the numeral offset `o` of the map's object is, byte `k`, the
table's entry at `o + k` (mod `2^n`) or else byte `k` of the read below. Exact,
no premise. -/
theorem Term.smap_leaf_word_table {n : Nat} (r : Width n) (m : Term n .memory)
    (b j lj : Term n .ptr) (es : Entries n) (al o : Nat) (t : TermTable n)
    (hrep : t.Represents es) :
    Term.ObsEquiv (fun ρ => j.eval ρ = lj.eval ρ ∧
        (lj.eval ρ).addr = (b.eval ρ).addr + BitVec.ofNat n o)
      (.wselect r (.smap m b es) j al)
      (Term.bytesWord (fun k => match t (BitVec.ofNat n (o + k)) with
        | some e => e
        | none => .extract (8 * k) 8 (.wselect r m j al)) r.bytes) :=
  Term.smap_leaf_word r m b j lj es al o (fun k => t (BitVec.ofNat n (o + k)))
    (fun ρ k _ => by rw [Entries.lookup_find, hrep])

end SeaM.Pointer
