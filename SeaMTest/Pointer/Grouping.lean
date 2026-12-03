-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Grouping

namespace SeaM.Pointer.GroupingExamples

theorem two_stores {n : Nat} (m : Term n .memory) (p r q : Term n .ptr)
    (v : Term n (.bv 8)) :
    GroupedRead (fun _ => True) q v (.store (.store m r v) p v)
      [.unitOverlap p q, .unitOverlap r q] (.select m q) :=
  .keep p (.unitOverlap p q) (fun _ _ => rfl)
    (.keep r (.unitOverlap r q) (fun _ _ => rfl) (.stop m))

theorem two_stores_compiled {n : Nat} (m : Term n .memory)
    (p r q : Term n .ptr) (v : Term n (.bv 8)) (ρ : Environment n) :
    (Term.select (.store (.store m r v) p v) q).erase.expand.lower.eval (eraseEnv ρ) =
      (Term.ite (Term.anyGuard [.unitOverlap p q, .unitOverlap r q]) v
        (.select m q)).erase.expand.lower.eval (eraseEnv ρ) :=
  (two_stores m p r q v).sound.compiled _ _ rfl rfl ρ (eraseEnv ρ)
    (eraseEnv_related ρ) trivial

/-- An intervening write of another value can be crossed only with a skip fact. -/
theorem skip_between {n : Nat} (m : Term n .memory) (p r q s : Term n .ptr)
    (v u : Term n (.bv 8)) :
    GroupedRead (fun ρ => (s.eval ρ).addr ≠ (q.eval ρ).addr) q v
      (.store (.store (.store m r v) s u) p v)
      [.unitOverlap p q, .unitOverlap r q] (.select m q) :=
  .keep p (.unitOverlap p q) (fun _ _ => rfl)
    (.skip s u (fun _ h => h)
      (.keep r (.unitOverlap r q) (fun _ _ => rfl) (.stop m)))

theorem older_hit {n : Nat} (m : Term n .memory) (p q : Term n .ptr)
    (v : Term n (.bv 8)) :
    Term.ObsEquiv (fun _ => True) (.select (.store (.store m q v) p v) q) v := by
  have h : GroupedRead (fun _ => True) q v (.store (.store m q v) p v)
      [.unitOverlap p q] v :=
    .keep p (.unitOverlap p q) (fun _ _ => rfl) (.hit m q (fun _ _ => rfl))
  intro ρ hp
  exact (h.expand ρ hp).trans (Term.same_value_hit v _ ρ trivial)

/-- Repeated modular keys need no uniqueness premise when their values agree. -/
theorem wrapping_smap (m : Term 8 .memory) (b q : Term 8 .ptr)
    (v : Term 8 (.bv 8)) (tail : Entries 8) :
    Term.ObsEquiv (fun _ => True)
      (.select (.smap m b (Entries.prependSame v tail [1, 257, -255])) q)
      (.ite (Term.anyGuard (Term.offsetGuards b q [1, 257, -255])) v
        (.select (.smap m b tail) q)) :=
  Term.smap_same_group m b q v tail _

def env : Environment 8
  | .bool, _ => false
  | .bv w, _ => BitVec.ofNat w 0
  | .ptr, _ => fromRaw 0
  | .memory, _ => fun _ => 0

/-- Without a skip fact, crossing a different-value write loses newest-write priority. -/
theorem crossing_other_value_is_wrong :
    (Term.select
      (.store (.store (.store (.constMem (.bv 0)) (.fromBits (.bv 0)) (.bv 7))
        (.fromBits (.bv 0)) (.bv 9)) (.fromBits (.bv 1)) (.bv 7))
      (.fromBits (.bv 0)) : Term 8 (.bv 8)).eval env ≠ 7 := by decide

/-- Two equal guards with different results cannot be merged using the older value. -/
theorem unequal_results_cannot_group :
    (Term.ite (.bool true) (.bv 9) (.ite (.bool true) (.bv 7) (.bv 0)) :
      Term 8 (.bv 8)).eval env ≠
    (Term.ite (Term.anyGuard [.bool true, .bool true]) (.bv 7) (.bv 0) :
      Term 8 (.bv 8)).eval env := by decide

/-- No choice of guards certifies crossing the intervening write without premises. -/
theorem no_certificate_across_other_value (cs : List (Term 8 .bool)) :
    ¬ GroupedRead (fun _ => True) (.fromBits (.bv 0)) (.bv 7)
      (.store (.store (.store (.constMem (.bv 0)) (.fromBits (.bv 0)) (.bv 7))
        (.fromBits (.bv 0)) (.bv 9)) (.fromBits (.bv 1)) (.bv 7))
      cs (.select (.constMem (.bv 0)) (.fromBits (.bv 0))) := by
  intro h
  have he := h.sound env trivial
  simp only [observe] at he
  have hl : (Term.select
      (.store (.store (.store (.constMem (.bv 0)) (.fromBits (.bv 0)) (.bv 7))
        (.fromBits (.bv 0)) (.bv 9)) (.fromBits (.bv 1)) (.bv 7))
      (.fromBits (.bv 0)) : Term 8 (.bv 8)).eval env = 9 := by decide
  rw [hl] at he
  simp only [Term.eval] at he
  split at he <;> simp_all

/-- The same-value hypothesis cannot be dropped from the grouping law. -/
theorem no_two_value_grouping :
    ¬ (∀ (c d : Term 8 .bool) (v w z : Term 8 (.bv 8)),
      Term.ObsEquiv (fun _ => True) (.ite c v (.ite d w z))
        (.ite (Term.anyGuard [c, d]) w z)) := by
  intro h
  exact unequal_results_cannot_group
    (h (.bool true) (.bool true) (.bv 9) (.bv 7) (.bv 0) env trivial)

theorem wrapping_keys_coincide :
    BitVec.ofInt 8 257 = 1 ∧ BitVec.ofInt 8 (-255) = 1 := by decide

end SeaM.Pointer.GroupingExamples
