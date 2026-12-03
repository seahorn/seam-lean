-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.StoreMap.Basic

/-! # The ordered-map side table of store-maps

C++ `StoreMapTable` (sea-mlir cfe9cc3, `include/sea/Expr/StoreMap.hh:98-183`)
keeps, per offset-value list, an ordered map offset -> latest value, so that a
lookup is logarithmic. The table is not part of the term: these theorems say
that every way it is used agrees with the list's latest-match `lookup`, the
meaning `SMapList.eval` gives the store-map.

* `smap.lookup` / `smap.scan` (`find`, `StoreMap.hh:105-118`): the table's
  answer when the list has a table (`find_table`), else the linear scan, which
  is `lookup` itself.
* `smap.move` (`insert`, `StoreMap.hh:124-140`): the new list takes the old
  list's table with the new entry written (`insert_represents`). The old list
  loses its table, so a later find on it scans: no stale table survives.
* `smap.rebuild` (`build`, `StoreMap.hh:170-176`): the table is built from the
  distinct entries, oldest first, each overwriting (`build_represents`).

Keys are the offsets reduced modulo `2^n` (`smapOffsetKey`, `StoreMap.hh:64-78`),
as `SMapEntry.key` is. `make2` (SMAP-NEW) builds the table of a two-entry list,
an instance of `build_represents`. `smap.expanded` (`StoreMapExpander`) is the
expansion of `SMapList.chain_correct` / `MapExpr.expand_correct`. -/
namespace SeaM.SMapList

/-- A table: offset key to the value of the latest write there. -/
abbrev Table (n : Nat) := Address n → Option (RangeExpr n (.bv 8))

/-- The table represents the list: it answers what the list's lookup answers. -/
def Represents {n : Nat} (t : Table n) (es : List (SMapEntry n)) : Prop :=
  ∀ k, t k = lookup k es

/-- `m[smapOffsetKey(offset)] = value`. -/
def Table.write {n : Nat} (t : Table n) (e : SMapEntry n) : Table n :=
  fun k => if k = e.key then some e.value else t k

/-- `build`: the empty map, then each distinct entry, oldest first. -/
def build {n : Nat} (es : List (SMapEntry n)) : Table n :=
  (entries es).foldl Table.write (fun _ => none)

theorem find_table {n : Nat} {t : Table n} {es : List (SMapEntry n)}
    (h : Represents t es) (k : Address n) : t k = lookup k es := h k

theorem insert_represents {n : Nat} {t : Table n} {es : List (SMapEntry n)}
    (h : Represents t es) (e : SMapEntry n) : Represents (t.write e) (e :: es) := by
  intro k
  simp only [Table.write, lookup, h k]

private theorem foldr_write {n : Nat} (L : List (SMapEntry n)) :
    Represents (L.foldr (fun e t => Table.write t e) (fun _ => none)) L := by
  induction L with
  | nil => intro k; rfl
  | cons e L ih => exact insert_represents ih e

theorem build_represents {n : Nat} (es : List (SMapEntry n)) :
    Represents (build es) es := by
  intro k
  rw [build, entries, List.foldl_reverse]
  rw [foldr_write (collect [] es) k, lookup_collect]
  simp

end SeaM.SMapList
