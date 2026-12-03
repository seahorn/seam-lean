-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.StoreMap.Recursive

namespace SeaM.RecursiveStoreMapExamples

def addr (v : Address 3) : MapExpr 3 (.bv 3) := .core (.bv v)
def val (v : Byte) : MapExpr 3 (.bv 8) := .core (.bv v)
def mem : MapExpr 3 .memory := .constMem (val 5)
def env : Env 3
  | .bool, _ => false
  | .bv _, _ => 0
  | .memory, _ => fun _ => 5

def one (off : Int) (v : MapExpr 3 (.bv 8)) : MapEntries 3 := .cons off v .nil
/-- Newest-first aliases cross the address-space boundary. -/
def inner : MapExpr 3 .memory := .smap mem (addr 6)
  (.cons (-1) (val 91) (.cons 9 (val 21) (.cons 7 (val 17) (one 1 (val 11)))))
/-- Base and read address are themselves reads from a recursive map. -/
def loadedAddr (v : Byte) : MapExpr 3 (.bv 3) :=
  .extract 0 3 (.select (.smap mem (addr 0) (one 0 (val v))) (addr 0))

def nested : MapExpr 3 .memory := .smap inner (loadedAddr 6)
  (one 2 (.select inner (loadedAddr 7)))
def query : MapExpr 3 (.bv 8) := .ite
  (.eq (.select inner (loadedAddr 5)) (val 91))
  (.select nested (loadedAddr 0)) (val 0)

theorem nested_value : query.eval env = 21 := by decide
theorem nested_expansion_value : query.expand.eval env = 21 := by decide
theorem nested_compile_value : query.expand.lower.eval env = 21 := by decide
/-- A general environment theorem, not just a concrete evaluation. -/
theorem nested_compilation (ρ : Env 3) : query.expand.lower.eval ρ = query.eval ρ :=
  query.compileObservation_correct _ rfl ρ

def innerDescriptor : StoreMap 3 := ⟨mem.expand, (addr 6).expand,
  [⟨-1, (val 91).expand⟩, ⟨9, (val 21).expand⟩,
   ⟨7, (val 17).expand⟩, ⟨1, (val 11).expand⟩]⟩
/-- Concrete endpoint links nested expansion to the per-node descriptor. -/
theorem nested_exact_endpoint : nested.expand =
    (StoreMap.mk innerDescriptor.expand (loadedAddr 6).expand
      [⟨2, .select innerDescriptor.expand (loadedAddr 7).expand⟩]).expand := rfl

theorem modular_latest : inner.eval env 5 = 91 ∧ inner.eval env 7 = 21 := by decide
/-- Using the older modular alias as the value would be wrong. -/
theorem older_alias_is_wrong : inner.eval env 5 ≠ 17 := by decide

def original : MapExpr 3 .memory := .smap mem (addr 0) (one 1 (val 17))
def changed : MapExpr 3 .memory := .smap original (addr 0) (one 1 (val 99))
def snapshot : MapExpr 3 .memory := .smap changed (addr 0)
  (one 2 (.select original (addr 1)))
def rebound : MapExpr 3 .memory := .smap changed (addr 0)
  (one 2 (.select changed (addr 1)))
theorem snapshot_values : snapshot.eval env 1 = 99 ∧ snapshot.eval env 2 = 17 := by decide
theorem rebinding_is_wrong : snapshot.eval env 2 ≠ rebound.eval env 2 := by decide

/-- Recursive maps in every range-operation operand category. -/
def copied : MapExpr 3 .memory := .mcopy nested inner (loadedAddr 2) (loadedAddr 5) (loadedAddr 3)
def filled : MapExpr 3 .memory := .mset copied (loadedAddr 7) (loadedAddr 2) (.select snapshot (loadedAddr 2))
def havocked : MapExpr 3 .memory := .mhavoc filled snapshot (loadedAddr 1) (loadedAddr 2)
theorem range_operands :
    copied.eval env 2 = 91 ∧ copied.eval env 4 = 21 ∧
    filled.eval env 0 = 17 ∧ havocked.eval env 1 = 99 ∧ havocked.eval env 2 = 17 := by decide

def width2 : Width 3 := ⟨2, by decide, by decide⟩
def wide : MapExpr 3 .memory := .wstore width2 nested (loadedAddr 7)
  (.concat (.select original (loadedAddr 1)) (.select inner (loadedAddr 5))) 1
def wideQuery : MapExpr 3 (.bv 16) := .wselect width2 wide (loadedAddr 7) 1
theorem wide_wrap : wide.eval env 7 = 91 ∧ wide.eval env 0 = 17 := by decide
theorem wide_nested_compilation : wideQuery.expand.lower.eval env = 4443 := by decide

def width8 : Width 3 := ⟨8, by decide, by decide⟩
def full : MapExpr 3 .memory := .wstore width8 inner (loadedAddr 3)
  (.core (.bv 0x0807060504030201)) 1
theorem full_circle : full.expand.eval env 3 = 1 ∧ full.expand.eval env 2 = 8 := by decide

def constFromMap : MapExpr 3 .memory := .constMem (.select snapshot (loadedAddr 2))
theorem const_read : (MapExpr.select constFromMap (loadedAddr 6)).expand.lower.eval env = 17 := by decide

/-- Existing rewrite rules operate on the exact expansion of a recursive read. -/
theorem recursive_hit_derivation : SMapDerivation (fun _ => True)
    (MapExpr.select inner (addr 5)).expand (val 91).expand :=
  .rule (.hit innerDescriptor (addr 5).expand 7 (val 91).expand
    (fun _ _ => by change (5 : Address 3) = 6 + 7; decide) rfl)
theorem recursive_hit_compiled (ρ : Env 3) :
    (MapExpr.select inner (addr 5)).expand.lower.eval ρ = (val 91).expand.lower.eval ρ :=
  MapExpr.rewrite_compiled _ _ recursive_hit_derivation _ _ rfl rfl ρ trivial

/-- A memory root still has no serialized target in the scalar-observation compiler. -/
theorem memory_boundary : nested.compileObservation = none := rfl
end SeaM.RecursiveStoreMapExamples
