-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.InitialWords.Cache

namespace SeaM.InitialWords.Cache.Examples

def chosen (a : Nat) := a+100

theorem chosen_injective : Function.Injective chosen := by
  intro a b h
  unfold chosen at h
  omega

def requests : List Key := [(0,7),(1,7),(0,7)]

theorem distinct_arrays_and_reuse :
    (run chosen {} requests).1 = [⟨100,7⟩,⟨101,7⟩,⟨100,7⟩] := by decide

theorem metadata_both_arrays_once :
    (run chosen {} requests).2.recorded = [(1,7),(0,7)] := by decide

theorem batch_valid : Valid chosen (run chosen {} requests).2 :=
  (run_correct chosen {} requests (empty_valid chosen)).2

def first : State := (access chosen {} (0,7)).state

/-- The index-only mutation: return the first cached select with the same index,
without registering a second array. This is deliberately not the implementation. -/
def badAccess (s : State) (k : Key) : Result :=
  match s.memo.find? (fun e => e.1.2 == k.2) with
  | some (_,v) => ⟨v,s,false⟩
  | none => access chosen s k

theorem index_only_breaks_identity_and_metadata :
    (badAccess first (1,7)).value ≠ expected chosen (1,7) ∧
    (1,7) ∉ (badAccess first (1,7)).state.recorded := by decide

def arrays (name : Nat) : Words 8 2 := fun _ => if name = 100 then 17 else 99

theorem index_only_changes_value :
    (access chosen first (1,7)).value.eval (fun _ => 3) arrays = 99 ∧
    (badAccess first (1,7)).value.eval (fun _ => 3) arrays = 17 := by decide

theorem hit_preserves_state :
    (access chosen first (0,7)).state = first ∧
    (access chosen first (0,7)).fresh = false := by
  exact (access_hit chosen first (0,7) ⟨100,7⟩ (by decide)).2

/-- Reusing the cache under a different naming map invalidates the invariant. -/
theorem changing_names_invalid : ¬ Valid (fun a => a+200) first := by
  intro h
  have he := (h (0,7) ⟨100,7⟩ (by decide)).1
  have hn := congrArg WordSelect.arrayName he
  contradiction

/-- Colliding target names cannot represent arbitrary independent source arrays. -/
theorem colliding_names_cannot_install :
    ¬ ∃ env : Nat → Words 8 2,
      env 0 = (fun _ => 17) ∧ env 0 = (fun _ => 99) := by
  rintro ⟨env,h0,h1⟩
  have h := congrArg (fun m : Words 8 2 => m 0) (h0.symm.trans h1)
  contradiction

/-- A colliding naming map falsifies install_chosen's conclusion for independent
source arrays; this is array merging by naming rather than cache keying. -/
theorem collision_breaks_install :
    ¬ ∀ (words : Nat → Words 8 2) (a : Nat),
      install (fun _ => 0) words ((fun _ => 0) a) = words a := by
  intro h
  have h0 := h (fun a _ => if a = 0 then 17 else 99) 0
  have h1 := h (fun a _ => if a = 0 then 17 else 99) 1
  have he := congrFun (h0.symm.trans h1) 0
  revert he
  decide

/-- The index-only operation cannot satisfy the cache contract even from a
valid input state. It fails both identity and registration on the second array. -/
theorem index_only_contract_false :
    ¬ ∀ (s : State) (k : Key), Valid chosen s →
      (badAccess s k).value = expected chosen k ∧ k ∈ (badAccess s k).state.recorded := by
  intro h
  have hv : Valid chosen first := (access_correct chosen {} (0,7) (empty_valid _)).2.1
  exact index_only_breaks_identity_and_metadata.1 (h first (1,7) hv).1

/-- The evaluated per-array read contract fails for the same index-only mutation. -/
theorem index_only_bridge_false :
    ¬ ∀ (s : State) (k : Key), Valid chosen s →
      (badAccess s k).value.eval (fun _ => 3) arrays = arrays (chosen k.1) 3 := by
  intro h
  have hv : Valid chosen first := (access_correct chosen {} (0,7) (empty_valid _)).2.1
  have he := h first (1,7) hv
  revert he
  decide

end SeaM.InitialWords.Cache.Examples
