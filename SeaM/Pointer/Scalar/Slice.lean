-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Scalar.Bv

/-! Scalar extract/concat equations. Extraction is total and zero-padded in
the model, so collapsing a nested extraction needs containment in its input. -/
namespace SeaM.Pointer.Term

theorem slice_literal {n w : Nat} (x : BitVec w) (start len : Nat) :
    ObsEquiv (fun _ => True) (.extract start len (.bv x) : Term n (.bv len))
      (.bv (x.extractLsb' start len)) := by
  intro ρ _
  rfl

theorem slice_full {n w : Nat} (x : Term n (.bv w)) :
    ObsEquiv (fun _ => True) (.extract 0 w x) x := by
  intro ρ _
  simp [observe, Term.eval]

/-- Without this containment premise, the inner slice's padding is observable. -/
theorem slice_nested {n w : Nat} (x : Term n (.bv w))
    (base inner start len : Nat) (h : start + len ≤ inner) :
    ObsEquiv (fun _ => True) (.extract start len (.extract base inner x))
      (.extract (base + start) len x) := by
  intro ρ _
  change ((x.eval ρ).extractLsb' base inner).extractLsb' start len =
    (x.eval ρ).extractLsb' (base + start) len
  ext i hi
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
  simp [show start + i < inner by omega, Nat.add_assoc]

theorem slice_concat_low {n hi lo : Nat} (a : Term n (.bv hi)) (b : Term n (.bv lo))
    (start len : Nat) (h : start + len ≤ lo) :
    ObsEquiv (fun _ => True) (.extract start len (.concat a b))
      (.extract start len b) := by
  intro ρ _
  exact BitVec.extractLsb'_append_eq_of_add_le h

theorem slice_concat_high {n hi lo : Nat} (a : Term n (.bv hi)) (b : Term n (.bv lo))
    (start len : Nat) (h : lo ≤ start) :
    ObsEquiv (fun _ => True) (.extract start len (.concat a b))
      (.extract (start - lo) len a) := by
  intro ρ _
  exact BitVec.extractLsb'_append_eq_of_le h

/-- A slice crossing the join takes the low suffix and high prefix. -/
theorem slice_concat_cross {n hi lo : Nat} (a : Term n (.bv hi)) (b : Term n (.bv lo))
    (start len : Nat) (hs : start < lo) (hl : lo < start + len) :
    ObsEquiv (fun _ => True) (.extract start len (.concat a b))
      (.cast (by omega) (.concat (.extract 0 (len - (lo - start)) a)
        (.extract start (lo - start) b))) := by
  intro ρ _
  change (a.eval ρ ++ b.eval ρ).extractLsb' start len = _
  rw [BitVec.extractLsb'_append_eq_ite]
  simp [hs, show ¬ start + len ≤ lo by omega, show start - lo = 0 by omega,
    observe, Term.eval]

theorem concat_literal {n hi lo : Nat} (a : BitVec hi) (b : BitVec lo) :
    ObsEquiv (fun _ => True) (.concat (.bv a) (.bv b) : Term n (.bv (hi+lo)))
      (.bv (a ++ b)) := by
  intro ρ _
  rfl

theorem concat_associate {n a b c : Nat}
    (x : Term n (.bv a)) (y : Term n (.bv b)) (z : Term n (.bv c)) :
    ObsEquiv (fun _ => True) (.concat (.concat x y) z)
      (.cast (by omega) (.concat x (.concat y z))) := by
  intro ρ _
  exact BitVec.append_assoc

theorem concat_adjacent_slices {n w : Nat} (x : Term n (.bv w))
    (start lowLen highLen : Nat) :
    ObsEquiv (fun _ => True)
      (.concat (.extract (start + lowLen) highLen x) (.extract start lowLen x))
      (.extract start (highLen + lowLen) x) := by
  intro ρ _
  exact BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl

/-- Dropping nested containment would change a padded zero into an actual bit. -/
theorem nested_containment_needed :
    ¬ (∀ (x : BitVec 8), (x.extractLsb' 0 1).extractLsb' 1 1 = x.extractLsb' 1 1) := by
  intro h
  have he := h 2
  exact absurd he (by decide)

end SeaM.Pointer.Term
