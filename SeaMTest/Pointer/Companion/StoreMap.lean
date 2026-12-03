-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Companion.StoreMap
import SeaMTest.Pointer.Companion.Access

namespace SeaM.Pointer.CompanionStoreMapExamples
open KeyedExamples CompanionLoadExamples CompanionAccessExamples
open CompanionExpr

def entries : StoreEntries 8 :=
  [(-1, .bvTerm (.bv 11)), (255, .bvTerm (.bv 22)), (2, .bvTerm (.bv 33))]
def mapped : CompanionExpr 8 .memory := storeMap data loaded entries

theorem modular_alias_newest :
    (select mapped (.pointer (addr 8))).eval scalarEnv cells = 11 := by decide

theorem later_entry_and_fallback :
    (select mapped (.pointer (addr 11))).eval scalarEnv cells = 33 ∧
    (select mapped (.pointer (addr 10))).eval scalarEnv cells = 42 := by decide

theorem reordering_changes_value :
    (select (storeMap data loaded [(255,.bvTerm (.bv 22)),(-1,.bvTerm (.bv 11))])
      (.pointer (addr 8))).eval scalarEnv cells ≠
    (select mapped (.pointer (addr 8))).eval scalarEnv cells := by decide

/-- An entry value may read a nested store map; no keyed operation takes a loaded key. -/
def nested : CompanionExpr 8 .memory :=
  storeMap data loaded [(3, .select mapped (.pointer (addr 8)))]

theorem nested_compiled :
    (select nested (.pointer (addr 12))).compile.eval (eraseEnv scalarEnv) (eraseKeyedEnv cells) = 11 := by
  rw [CompanionExpr.compile_correct _ scalarEnv _ (eraseEnv_related scalarEnv) cells]
  decide

theorem newest_via_rule :
    (select mapped (.pointer (addr 8))).eval scalarEnv cells = 11 := by
  exact storeMap_entry_hit data loaded (.pointer (addr 8)) (-1) (.bvTerm (.bv 11))
    [(255,.bvTerm (.bv 22)),(2,.bvTerm (.bv 33))] scalarEnv cells (by decide)

theorem storeMap_query_backward :
    ∃ ρ κ, (eq (.select mapped (.pointer (addr 8))) (.bvTerm (.bv 11))).eval ρ κ = true := by
  apply (CompanionExpr.sat_iff _).mpr
  refine ⟨eraseEnv scalarEnv, eraseKeyedEnv cells, ?_⟩
  rw [CompanionExpr.compile_correct _ scalarEnv _ (eraseEnv_related scalarEnv) cells]
  decide

end SeaM.Pointer.CompanionStoreMapExamples
