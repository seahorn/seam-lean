-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.StoreMap.Rewrite

namespace SeaM.StoreMapExamples
def addr (v : Address 3) : RangeExpr 3 (.bv 3) := .core (.bv v)
def val (v : Byte) : RangeExpr 3 (.bv 8) := .core (.bv v)
def mem : RangeExpr 3 .memory := .constMem (val 5)
def entry (off : Int) (v : Byte) : SMapEntry 3 := ⟨off, val v⟩
def env : Env 3
  | .bool, _ => false
  | .bv _, _ => 0
  | .memory, _ => fun _ => 5

/-- -1 and 7 are one modular key; 9 and 1 are another. Newest wins. -/
def aliases : StoreMap 3 := ⟨mem, addr 6,
  [entry (-1) 91, entry 9 21, entry 7 17, entry 1 11, entry 2 32]⟩

theorem negative_and_oversized_keys :
    (entry (-1) 91).key = (entry 7 17).key ∧ (entry 9 21).key = (entry 1 11).key := by decide

theorem normalized_lookup :
    SMapList.lookup 7 aliases.ocl = some (val 91) ∧
    SMapList.lookup 1 aliases.ocl = some (val 21) := ⟨rfl, rfl⟩

/-- Exact production survivor order: oldest surviving insertion first. -/
theorem survivor_chronology :
    SMapList.entries aliases.ocl = [entry 2 32, entry 9 21, entry (-1) 91] := rfl

theorem wrapped_expansion_value : aliases.expand.eval env 5 = 91 := by decide
theorem wrapped_expansion_second : aliases.expand.eval env 7 = 21 := by decide
theorem missing_read_keeps_backing : aliases.expand.eval env 6 = 5 := by decide

/-- Writing the original newest-first list in forward order restores old values. -/
theorem forward_original_list_is_wrong :
    (aliases.ocl.foldl (fun m e => RangeExpr.store m (e.address aliases.base) e.value) aliases.memory).eval env 5 ≠
      aliases.expand.eval env 5 := by decide

/-- Dropping deduplication is not itself unsound if chronology remains correct;
deduplicating by raw integers is insufficient to claim distinct addresses. -/
theorem distinct_raw_offsets_do_alias :
    (-1 : Int) ≠ 7 ∧
    ((entry (-1) 91).address (addr 6)).eval env = ((entry 7 17).address (addr 6)).eval env := by decide

theorem hit_derivation : SMapDerivation (fun _ => True)
    (.select aliases.expand (addr 5)) (val 91) :=
  .rule (.hit aliases (addr 5) 7 (val 91) (fun _ _ => by change (5 : Address 3) = 6 + 7; decide) rfl)

theorem miss_derivation : SMapDerivation (fun _ => True)
    (.select aliases.expand (addr 6)) (.select aliases.memory (addr 6)) :=
  .rule (.miss aliases (addr 6) 0 (fun _ _ => rfl) rfl)

theorem insert_alias_derivation : SMapDerivation (fun _ => True)
    (.store aliases.expand ((entry 15 44).address aliases.base) (val 44))
    (aliases.insert (entry 15 44)).expand := .rule (.insert aliases (entry 15 44))

theorem insert_alias_newest : (aliases.insert (entry 15 44)).expand.eval env 5 = 44 := by decide

theorem noop_derivation : SMapDerivation (fun _ => True)
    (.store aliases.expand ((entry 15 91).address aliases.base) (val 91)) aliases.expand :=
  .rule (.noop aliases (entry 15 91) rfl)

/-- Both snapshot versions remain meaningful after extending one of them. -/
theorem persistent_versions : aliases.expand.eval env 5 = 91 ∧
    (aliases.insert (entry 15 44)).expand.eval env 5 = 44 := by decide

def two : StoreMap 3 := ⟨mem, addr 6, [entry 1 21, entry 2 32]⟩
def query : RangeExpr 3 (.bv 3) := .core (.var (.bv 3) 0)
def unknownThenHit : Nat → SMapDecision
  | 0 => .unknown
  | _ => .hit
def hitContext (ρ : Env 3) : Prop := query.eval ρ = 0

theorem mixed_valid (ρ : Env 3) (h : hitContext ρ) :
    two.DecisionsValid query unknownThenHit ρ := by
  change query.eval ρ = (6 : Address 3) + 2
  have hx : (6 : Address 3) + 2 = 0 := by decide
  rw [hx]
  exact h

/-- The newer unknown guard remains outside the older hit. -/
theorem mixed_exact_endpoint :
    two.abortRead query unknownThenHit =
      .ite (.eq ((entry 1 21).address two.base) query) (val 21) (val 32) := rfl

theorem mixed_derivation : SMapDerivation hitContext (.select two.expand query)
    (.ite (.eq ((entry 1 21).address two.base) query) (val 21) (val 32)) :=
  .rule (.abort two query unknownThenHit mixed_valid)

theorem mixed_context_satisfiable : hitContext env := rfl
theorem mixed_value : (two.abortRead query unknownThenHit).eval env = 32 := by decide

theorem retained_exact_endpoint : two.abortMemoryRead query unknownThenHit =
    .select (.store (.store mem query (val 32)) ((entry 1 21).address two.base) (val 21)) query := rfl

theorem retained_derivation : SMapDerivation hitContext (.select two.expand query)
    (.select (.store (.store mem query (val 32)) ((entry 1 21).address two.base) (val 21)) query) :=
  .rule (.abortOff two query unknownThenHit mixed_valid)

theorem wrong_hit_is_rejected :
    ¬ two.DecisionsValid (addr 7) unknownThenHit env := by
  change ¬ (7 : Address 3) = 6 + 2
  decide

/-- Here the older-hit premise is false; this is not a counterexample under valid decisions. -/
theorem unjustified_hit_cannot_drop_unknown :
    (two.abortRead (addr 7) unknownThenHit).eval env ≠ (val 32).eval env := by decide

def allUnknown : Nat → SMapDecision := fun _ => .unknown
theorem all_unknown_valid {n : Nat} (q : StoreMap n) (a : RangeExpr n (.bv n)) (ρ : Env n) :
    q.DecisionsValid a (fun _ => .unknown) ρ := by
  unfold StoreMap.DecisionsValid
  generalize SMapList.collect [] q.ocl = es
  generalize (0 : Nat) = k
  induction es generalizing k with
  | nil => trivial
  | cons e es ih => exact ih (k+1)

theorem unknown_derivation : SMapDerivation (fun _ => True)
    (.select aliases.expand query) (aliases.abortRead query allUnknown) :=
  .rule (.abort aliases query allUnknown (fun ρ _ => all_unknown_valid aliases query ρ))

/-- Rule composition under a Boolean observation, then the existing compiler. -/
theorem compiled_context (ρ : Env 3) :
    (RangeExpr.eq (.select aliases.expand (addr 5)) (val 91)).lower.eval ρ =
      (RangeExpr.eq (val 91) (val 91)).lower.eval ρ := by
  have h : SMapDerivation (fun _ => True)
      (.eq (.select aliases.expand (addr 5)) (val 91)) (.eq (val 91) (val 91)) :=
    .eq hit_derivation (.refl _)
  exact h.compiled _ _ rfl rfl ρ trivial

/-- Values are source expressions, not re-evaluated against intermediate writes. -/
def dependent : StoreMap 3 :=
  let source := RangeExpr.mset mem (addr 6) (addr 3) (val 77)
  ⟨source, addr 6, [⟨1, .select source (addr 0)⟩, entry 2 99]⟩
theorem dependent_value_snapshot : dependent.expand.eval env 7 = 77 := by decide
/-- Indirect witness: the final memory at the source address is 99, while
the captured source value stored at address 7 remains 77. -/
theorem updated_value_source_is_wrong :
    dependent.expand.eval env 7 ≠ dependent.expand.eval env 0 := by decide

def objectA : Obj 3 := ⟨0, 4⟩
def objectB : Obj 3 := ⟨4, 4⟩
def separateMap : StoreMap 3 := ⟨mem, addr 0, [entry 1 22, entry 0 11]⟩
def separateReader : RangeRead 3 := ⟨⟨2, by decide, by decide⟩, mem, addr 4, 4⟩

theorem registry_valid : RegistryDisjoint objectA objectB := by
  refine ⟨by unfold Obj.fits objectA; decide, by unfold Obj.fits objectB; decide, ?_⟩
  intro x ha hb
  change 0 ≤ x.toNat ∧ x.toNat < 4 at ha
  change 4 ≤ x.toNat ∧ x.toNat < 8 at hb
  omega

theorem map_bounds (ρ : Env 3) : ∀ e ∈ separateMap.ocl,
    rangeCond objectA.base (separateMap.base.eval ρ + e.key) objectA.size 1 := by
  intro e he
  simp [separateMap] at he
  rcases he with rfl | rfl
  all_goals
    dsimp [separateMap, addr, RangeExpr.eval, Expr.eval]
    unfold rangeCond
    decide

theorem reader_bounds (ρ : Env 3) :
    rangeCond objectB.base (separateReader.address.eval ρ) objectB.size separateReader.width.bytes := by
  change rangeCond (4 : Address 3) 4 4 2
  unfold rangeCond
  decide

theorem object_wide_derivation : SMapDerivation (fun _ => True)
    ({separateReader with memory := separateMap.expand} : RangeRead 3).term separateReader.term :=
  .rule (.wideSkip separateMap separateReader (fun ρ _ =>
    separateMap.object_separation separateReader objectA objectB ρ registry_valid (map_bounds ρ) (reader_bounds ρ)))

theorem object_wide_value :
    ({separateReader with memory := separateMap.expand} : RangeRead 3).term.eval env = 1285 := by decide

/-- One disjoint starting byte is insufficient for a multi-byte read. -/
theorem start_only_wide_skip_is_wrong :
    separateMap.expand.eval env 7 = mem.eval env 7 ∧
    readWide (separateMap.expand.eval env) 7 2 ≠ readWide (mem.eval env) 7 2 := by decide

/-- `SMapList.skip_entry_shadow` needs both offsets `0`: placed numerals
`0 ≠ 1` with offsets `1` and `0` give one address. -/
theorem shadow_offsets_needed :
    (0 : Address 3) ≠ 1 ∧ (0 : Address 3) + 1 = (1 : Address 3) + 0 := by decide

end SeaM.StoreMapExamples
