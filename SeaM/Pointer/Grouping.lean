-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Exact

namespace SeaM.Pointer

/-- Boolean disjunction as the importer reads an exported n-ary `or`: `boolOr`
folded from the left. The empty disjunction is `false`, a single guard itself. -/
def Term.anyGuard {n : Nat} : List (Term n .bool) → Term n .bool
  | [] => .bool false
  | c :: cs => cs.foldl .boolOr c

theorem Term.anyGuard_eval {n : Nat} (cs : List (Term n .bool)) (ρ : Environment n) :
    (anyGuard cs).eval ρ = cs.any (fun c => c.eval ρ) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
      simp only [anyGuard, List.any_cons]
      induction cs generalizing c with
      | nil => simp
      | cons d ds ih => simp only [List.foldl_cons, ih, Term.eval, List.any_cons, Bool.or_assoc]

/-- Newest-first read branches that all return the same value. -/
def Term.sameValueRun {n : Nat} {s : PTy} (v z : Term n s) :
    List (Term n .bool) → Term n s
  | [] => z
  | c :: cs => .ite c v (sameValueRun v z cs)

/-- Grouping changes only Boolean structure; guards may overlap arbitrarily. -/
theorem Term.same_value_group {n : Nat} {s : PTy} (v z : Term n s)
    (cs : List (Term n .bool)) :
    Term.ObsEquiv (fun _ => True) (sameValueRun v z cs) (.ite (anyGuard cs) v z) := by
  intro ρ _
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      cases hc : c.eval ρ <;> simp_all [sameValueRun, anyGuard_eval, Term.eval]

/-- A certificate for a grouped byte read. A skipped write must be disjoint
under P. A retained comparison must equal the actual address comparison under P.
All such premises cover the entire group, not just its newest write. -/
inductive GroupedRead {n : Nat} (P : Environment n → Prop)
    (q : Term n .ptr) (v : Term n (.bv 8)) :
    Term n .memory → List (Term n .bool) → Term n (.bv 8) → Prop where
  | stop (m) : GroupedRead P q v m [] (.select m q)
  | hit (m p) (h : ∀ ρ, P ρ → (p.eval ρ).addr = (q.eval ρ).addr) :
      GroupedRead P q v (.store m p v) [] v
  | keep {m cs z} (p c)
      (h : ∀ ρ, P ρ → c.eval ρ = Pointer.ptrEq (p.eval ρ) (q.eval ρ))
      (tail : GroupedRead P q v m cs z) :
      GroupedRead P q v (.store m p v) (c :: cs) z
  | skip {m cs z} (p u)
      (h : ∀ ρ, P ρ → (p.eval ρ).addr ≠ (q.eval ρ).addr)
      (tail : GroupedRead P q v m cs z) :
      GroupedRead P q v (.store m p u) cs z

/-- Read-over-write justifies the ungrouped chain before Boolean grouping. -/
theorem GroupedRead.expand {n : Nat} {P : Environment n → Prop}
    {q : Term n .ptr} {v z : Term n (.bv 8)} {m : Term n .memory}
    {cs : List (Term n .bool)} (h : GroupedRead P q v m cs z) :
    Term.ObsEquiv P (.select m q) (Term.sameValueRun v z cs) := by
  induction h with
  | stop m => exact Term.ObsEquiv.refl _ _
  | hit m p h =>
      intro ρ hp
      exact Term.row_hit m p q v ρ (h ρ hp)
  | @keep m cs z p c h tail ih =>
      intro ρ hp
      have row := Term.row m p q v ρ trivial
      have ht := ih ρ hp
      simp only [observe, Term.eval] at ht
      simpa only [Term.sameValueRun, observe, Term.eval, h ρ hp, ht] using row
  | @skip m cs z p u h tail ih =>
      intro ρ hp
      exact (Term.row_skip m p q u ρ (h ρ hp)).trans (ih ρ hp)

theorem GroupedRead.sound {n : Nat} {P : Environment n → Prop}
    {q : Term n .ptr} {v z : Term n (.bv 8)} {m : Term n .memory}
    {cs : List (Term n .bool)} (h : GroupedRead P q v m cs z) :
    Term.ObsEquiv P (.select m q) (.ite (Term.anyGuard cs) v z) := by
  intro ρ hp
  exact (h.expand ρ hp).trans (Term.same_value_group v z cs ρ trivial)

/-- A known same-value hit terminates a group independently of its guards. -/
theorem Term.same_value_hit {n : Nat} {s : PTy} (v : Term n s)
    (cs : List (Term n .bool)) :
    Term.ObsEquiv (fun _ => True) (sameValueRun v v cs) v := by
  intro ρ _
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      cases hc : c.eval ρ <;> simp_all [sameValueRun, Term.eval]

/-- Prepend a newest-first run of entries with one byte value. -/
def Entries.prependSame {n : Nat} (v : Term n (.bv 8)) (tail : Entries n) :
    List Int → Entries n
  | [] => tail
  | k :: ks => .cons k v (prependSame v tail ks)

/-- StoreMap uses modular offset keys, including duplicate keys after wrapping. -/
def Term.offsetGuards {n : Nat} (b q : Term n .ptr) (ks : List Int) :
    List (Term n .bool) :=
  ks.map (fun k => .eq (.sub (.addr q) (.addr b)) (.bv (BitVec.ofInt n k)))

theorem Term.smap_same_run {n : Nat} (m : Term n .memory) (b q : Term n .ptr)
    (v : Term n (.bv 8)) (tail : Entries n) (ks : List Int) :
    Term.ObsEquiv (fun _ => True)
      (.select (.smap m b (Entries.prependSame v tail ks)) q)
      (sameValueRun v (.select (.smap m b tail) q) (offsetGuards b q ks)) := by
  intro ρ _
  induction ks with
  | nil => rfl
  | cons k ks ih =>
      by_cases hk : (q.eval ρ).addr - (b.eval ρ).addr = BitVec.ofInt n k
      · simp [Entries.prependSame, offsetGuards, sameValueRun, observe,
          Term.eval, Entries.lookup, hk]
      · simpa [Entries.prependSame, offsetGuards, sameValueRun, observe,
          Term.eval, Entries.lookup, hk] using ih

theorem Term.smap_same_group {n : Nat} (m : Term n .memory) (b q : Term n .ptr)
    (v : Term n (.bv 8)) (tail : Entries n) (ks : List Int) :
    Term.ObsEquiv (fun _ => True)
      (.select (.smap m b (Entries.prependSame v tail ks)) q)
      (.ite (anyGuard (offsetGuards b q ks)) v (.select (.smap m b tail) q)) := by
  intro ρ _
  exact (smap_same_run m b q v tail ks ρ trivial).trans
    (same_value_group v _ _ ρ trivial)

end SeaM.Pointer
