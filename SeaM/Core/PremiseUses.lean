-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.PremisesFacts
import SeaM.Core.Rewrite

/-! # Program premises: the forms the rewrite rules use

The C++ rewriter (sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh`) records
A-SEP or A-NULL, not A-INB, for its cross-object and size-0 decisions:
`cmp.diff-base` (:3527-3534, :2318-2323, :5796-5799), `cmp.size0-vacuous`
(:3550-3557, :5786-5793), `distinctObjects` (:5244-5255) and `pruneSize0`
(:6189-6202, :6222-6271). This file gives the facts those rule theorems
consume. Each fact takes the premise over an access set `S` together with
`Covered` for the participating accesses. `Covered` ("the accesses are
executed with these provenances") is the remaining external obligation.

* `ASep.disjoint_spans`, `ASep.ne_of_covered`: two covered spans through
  different provenances, one of them covered by a write, share no cell.
* `ANull.covered_width_zero`, `ANull.not_covered`: a span covered through a
  provenance of size `0` is empty.
* `Derivation.skipSep`: W-SKIP in the core derivation layer under A-SEP. -/
namespace SeaM.Premises

/-- A-SEP: a span covered by a write and a span covered through another
provenance share no cell. -/
theorem ASep.disjoint_spans {n : Nat} {S : AccessSet n} (hsep : ASep S) {p q : Nat}
    {k : Option AccessKind} {x y : Address n} {w r : Nat}
    (hx : Covered S p (some .write) x w) (hy : Covered S q k y r) (hpq : p ≠ q) :
    ∀ z, Span x w z → Span y r z → False := by
  obtain ⟨a, ha, hap, hak, hac⟩ := hx
  obtain ⟨b, hb, hbq, _, hbc⟩ := hy
  have hwrite : a.kind = .write := by
    rcases hak with h | h
    · cases h
    · exact (Option.some.inj h).symm
  intro z hzx hzy
  exact hsep a b ha hb (by rw [hap, hbq]; exact hpq) (Or.inl hwrite) z (hac z hzx) (hbc z hzy)

/-- The start of a span of positive width is one of its cells. -/
theorem span_start {n : Nat} (x : Address n) {w : Nat} (hw : 0 < w) : Span x w x :=
  ⟨0, hw, by simp⟩

/-- A-SEP for two one-byte accesses: their addresses differ. -/
theorem ASep.ne_of_covered {n : Nat} {S : AccessSet n} (hsep : ASep S) {p q : Nat}
    {k : Option AccessKind} {x y : Address n}
    (hx : Covered S p (some .write) x 1) (hy : Covered S q k y 1) (hpq : p ≠ q) :
    x ≠ y := by
  intro he
  subst he
  exact hsep.disjoint_spans hx hy hpq x (span_start x (by decide)) (span_start x (by decide))

/-- A-NULL: a span covered through a provenance of size `0` is empty. -/
theorem ANull.covered_width_zero {n : Nat} {R : Registry n} {S : AccessSet n}
    (hnull : ANull R S) {p : Nat} {k : Option AccessKind} {x : Address n} {w : Nat}
    (hc : Covered S p k x w) (hs : (R p).size = 0) : w = 0 := by
  obtain ⟨a, ha, hap, _, hac⟩ := hc
  apply Nat.eq_zero_of_not_pos
  intro hw
  obtain ⟨j, hj, _⟩ := hac x (span_start x hw)
  have h0 := hnull a ha (by rw [hap]; exact hs)
  omega

/-- A-NULL: no span of positive width is covered through a provenance of size
`0`. -/
theorem ANull.not_covered {n : Nat} {R : Registry n} {S : AccessSet n}
    (hnull : ANull R S) {p : Nat} {k : Option AccessKind} {x : Address n} {w : Nat}
    (hc : Covered S p k x w) (hs : (R p).size = 0) (hw : 0 < w) : False := by
  have := hnull.covered_width_zero hc hs
  omega

end SeaM.Premises

namespace SeaM
open SeaM.Premises

/-- W-SKIP (C++ `wide.skip`, `row.store-skip` at width 1; `cmp.diff-base`,
sea-mlir cfe9cc3 `include/sea/Expr/SeaMRules.hh:2318-2323`, :3527-3534) under
A-SEP. The writer and the reader are covered with their whole spans through
the different provenances `p` and `q`; the writer by a write. `S ρ` is the
access set of the execution that `ρ` describes. -/
theorem Derivation.skipSep {n : Nat} (S : Env n → AccessSet n) (p q : Nat) (hpq : p ≠ q)
    (w r : Width n) (m : Expr n .memory) (a b : Expr n (.bv n))
    (v : Expr n (.bv (8 * w.bytes))) :
    Derivation n
      (fun ρ => ASep (S ρ) ∧ Covered (S ρ) p (some .write) (a.eval ρ) w.bytes ∧
        Covered (S ρ) q none (b.eval ρ) r.bytes)
      (.wselect r (.wstore w m a v) b) (.wselect r m b) := by
  apply Derivation.assuming (P := fun ρ =>
    inFootprint w a (fun ρ => Span (a.eval ρ) w.bytes) ρ ∧
    inFootprint r b (fun ρ => Span (b.eval ρ) r.bytes) ρ ∧
    (∀ x, Span (a.eval ρ) w.bytes x → Span (b.eval ρ) r.bytes x → False))
  · intro ρ h
    exact ⟨fun _ hx => hx, fun _ hx => hx, h.1.disjoint_spans h.2.1 h.2.2 hpq⟩
  · exact .rule (.skipObjects w r m a b v _ _)

end SeaM
