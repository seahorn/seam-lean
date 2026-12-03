-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.PremisesFacts

/-! Negative controls for the program premises (`SeaM.Core.Premises`).
Each control is a concrete access set, checked by the kernel. -/
namespace SeaM.PremisesExamples

open SeaM.Premises

/-! ## (i) Padding: "no write lands in another object" is weaker than A-SEP

Two objects of 4 bytes at 0 and 8 (n = 4), with padding at 4..7. A write
through provenance 0 leaves its object into the padding cell 4, and a read
through provenance 1 leaves its object backwards into the same cell. No write
lands in another object, but A-SEP fails, and skipping the write for the read
(a cross-object skip) gives the wrong value. -/

def padR : Registry 4 := fun k => if k = 0 then ⟨0, 4⟩ else ⟨8, 4⟩
def padW : Access 4 := ⟨0, 4, 1, .write, 4⟩
def padRd : Access 4 := ⟨1, 4, 1, .read, -4⟩
def padS : AccessSet 4 := fun a => a = padW ∨ a = padRd

/-- The rejected reading "S1": no write touches a cell of an object other than
its own provenance's. -/
def NoWriteInOther {n : Nat} (R : Registry n) (S : AccessSet n) : Prop :=
  ∀ a, S a → a.kind = .write → ∀ x, a.cell x → ∀ k, k ≠ a.prov → ¬ (R k).contains x

theorem pad_decomposed : DecomposedSet padR padS := by
  rintro a (rfl | rfl) <;> (unfold Decomposed; decide)

theorem pad_noWriteInOther : NoWriteInOther padR padS := by
  rintro a (rfl | rfl) hk x hx k hne
  · obtain ⟨j, hj, rfl⟩ := hx
    have hj0 : j = 0 := by simp [padW] at hj; omega
    subst hj0
    have hR : padR k = ⟨8, 4⟩ := by simp [padR]; exact hne
    rw [hR]
    unfold Obj.contains; decide
  · cases hk

theorem pad_not_ASep : ¬ ASep padS := by
  intro h
  exact h padW padRd (Or.inl rfl) (Or.inr rfl) (by decide) (Or.inl rfl) 4
    ⟨0, by decide, by decide⟩ ⟨0, by decide, by decide⟩

/-- Skipping the write gives the old byte 0, but the read sees the written 1. -/
theorem pad_skip_wrong :
    readWide (writeWide (fun _ => (0 : Byte)) padW.addr (1 : BitVec (8 * 1))) padRd.addr 1 ≠
      readWide (fun _ => (0 : Byte)) padRd.addr 1 := by
  decide

/-! ## (ii) Two reads of one cell through different provenances satisfy A-SEP -/

def rrRd0 : Access 4 := ⟨0, 4, 1, .read, 4⟩
def rrS : AccessSet 4 := fun a => a = rrRd0 ∨ a = padRd

theorem rr_ASep : ASep rrS := by
  rintro a b (rfl | rfl) (rfl | rfl) _ hw <;> rcases hw with h | h <;> cases h

theorem rr_share_cell : rrRd0.cell 4 ∧ padRd.cell 4 ∧ rrRd0.prov ≠ padRd.prov :=
  ⟨⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩, by decide⟩

/-! ## (iii) F2: A-INB holds and A-NOWRAP fails

n = 8, base 0x10, size 0xE0 (larger than 2^(n-1)), integer offset -0x40. The
address 0xD0 is in bounds (bit-vector distance 0xC0), but base + off = -0x30
is negative. So `ANoWrap_of_AInb` needs its offset side condition. -/

def f2R : Registry 8 := fun _ => ⟨0x10, 0xE0⟩
def f2A : Access 8 := ⟨0, 0xD0, 1, .read, -0x40⟩
def f2S : AccessSet 8 := fun a => a = f2A

theorem f2_decomposed : DecomposedSet f2R f2S := by
  rintro a rfl; unfold Decomposed; decide

theorem f2_fits : (f2R 0).fits := by unfold Obj.fits; decide

theorem f2_AInb : AInb f2R f2S := by
  rintro a rfl; unfold rangeCond; decide

theorem f2_not_ANoWrap : ¬ ANoWrap f2R f2S := by
  intro h
  have := h f2A rfl (by decide)
  revert this; unfold NoWrap; decide

/-! ## (iv) The header's signed-bit-vector no-wrap holds; integer A-NOWRAP fails

An R-STRIDE wrong-unsat, confirmed by execution against sea-mlir 0997b89
(`include/sea/Expr/SeaMRules.hh:945-990`, `strideApartEntry`): n = 8, object
base b = 16 and size 16, node offset O = -16, program offset K = -120, so the
integer offset is O + K = -136. The read address is 16 + (-136 mod 256) = 136,
that is b + 120. The header reads the offset as the n-bit value 120 (signed:
120), and 16 + 120 = 136 < 256, so its premise holds. The integer reading
16 - 136 < 0 fails. A-SEP holds (one provenance). A-INB fails, because cell
136 is outside [16, 32). -/

/-- The header's reading (SeaMRules.hh, A-NOWRAP): the `n`-bit offset
`addr - base`, read as signed, added to the base, lies in `[0, 2^n)`. -/
def HeaderNoWrap {n : Nat} (R : Registry n) (a : Access n) : Prop :=
  0 ≤ ((R a.prov).base.toNat : Int) + (a.addr - (R a.prov).base).toInt ∧
    ((R a.prov).base.toNat : Int) + (a.addr - (R a.prov).base).toInt < 2 ^ n

def cxR : Registry 8 := fun _ => ⟨16, 16⟩
def cxA : Access 8 := ⟨0, 136, 1, .read, -16 + -120⟩
def cxS : AccessSet 8 := fun a => a = cxA

theorem cx_decomposed : DecomposedSet cxR cxS := by
  rintro a rfl; unfold Decomposed; decide

theorem cx_header : HeaderNoWrap cxR cxA := by
  unfold HeaderNoWrap; decide

theorem cx_ASep : ASep cxS := by
  rintro a b rfl rfl hne; exact absurd rfl hne

theorem cx_not_ANoWrap : ¬ ANoWrap cxR cxS := by
  intro h
  have := h cxA rfl (by decide)
  revert this; unfold NoWrap; decide

theorem cx_not_AInb : ¬ AInb cxR cxS := by
  intro h
  have := h cxA rfl
  revert this; unfold rangeCond; decide

/-- The same address decomposed with `off = 120` (the residue of -136) also
satisfies `Decomposed` and `NoWrap`. `Decomposed` fixes `off` only modulo
`2^n`, so A-NOWRAP depends on the builder's convention for `off` (stated on
`Access.off`: components summed in `ℤ`, here -16 + -120). -/
def cxAlt : Access 8 := ⟨0, 136, 1, .read, 120⟩

theorem cx_alt_decomposed : Decomposed cxR cxAlt := by
  unfold Decomposed; decide

theorem cx_alt : Decomposed cxR cxAlt ∧ NoWrap cxR cxAlt :=
  ⟨cx_alt_decomposed, by unfold NoWrap; decide⟩

/-! ## (v) The two readings are incomparable: integer A-NOWRAP and A-INB hold, the header's reading fails

n = 8, base 10, size 240 (it fits: 250 ≤ 256), integer offset 200. The access
at 210 is in bounds and does not wrap, but the n-bit offset 200 read as signed
is -56, and 10 - 56 < 0. -/

def bigR : Registry 8 := fun _ => ⟨10, 240⟩
def bigA : Access 8 := ⟨0, 210, 1, .read, 200⟩
def bigS : AccessSet 8 := fun a => a = bigA

theorem big_decomposed : DecomposedSet bigR bigS := by
  rintro a rfl; unfold Decomposed; decide

theorem big_AInb : AInb bigR bigS := by
  rintro a rfl; unfold rangeCond; decide

theorem big_ANoWrap : ANoWrap bigR bigS := by
  rintro a rfl _; unfold NoWrap; decide

theorem big_not_header : ¬ HeaderNoWrap bigR bigA := by
  unfold HeaderNoWrap; decide

/-! ## (vi) Start-only no-wrap does not cover the bytes of a wide access

n = 8, base 0xF0, integer offset 0xE, width 4: the start 0xFE does not wrap,
but the last byte, at integer 0x101, does. -/

def wideR : Registry 8 := fun _ => ⟨0xF0, 0x10⟩
def wideA : Access 8 := ⟨0, 0xFE, 4, .read, 0xE⟩

theorem wide_start_noWrap :
    0 ≤ ((wideR wideA.prov).base.toNat : Int) + wideA.off ∧
      ((wideR wideA.prov).base.toNat : Int) + wideA.off < 2 ^ 8 := by
  decide

theorem wide_not_NoWrap : ¬ NoWrap wideR wideA := by
  unfold NoWrap; decide

/-! ## (vii) `UsedDisjoint` constrains only the provenances that accesses use

Provenances 0 and 1 name disjoint objects, and the unused entries 2, 3, ...
overlap both. A-INB holds, so A-SEP follows by `ASep_of_AInb`. -/

def usedR : Registry 4 := fun k => if k = 0 then ⟨0, 4⟩ else if k = 1 then ⟨8, 4⟩ else ⟨0, 15⟩
def usedW : Access 4 := ⟨0, 1, 2, .write, 1⟩
def usedRd : Access 4 := ⟨1, 8, 4, .read, 0⟩
def usedS : AccessSet 4 := fun a => a = usedW ∨ a = usedRd

theorem used_disjoint01 : RegistryDisjoint (usedR 0) (usedR 1) := by
  refine ⟨by unfold Obj.fits; decide, by unfold Obj.fits; decide, ?_⟩
  intro x h0 h1
  simp only [Obj.linearContains, usedR] at h0 h1
  simp at h0 h1
  omega

theorem used_UsedDisjoint : UsedDisjoint usedR usedS := by
  rintro a b (rfl | rfl) (rfl | rfl) hne
  · exact absurd rfl hne
  · exact used_disjoint01
  · exact used_disjoint01.symm
  · exact absurd rfl hne

theorem used_unused_overlap : ¬ RegistryDisjoint (usedR 0) (usedR 2) := by
  intro h
  exact h.2.2 0 (by simp [Obj.linearContains, usedR]) (by simp [Obj.linearContains, usedR])

theorem used_AInb : AInb usedR usedS := by
  rintro a (rfl | rfl) <;> (unfold rangeCond; decide)

theorem used_ASep : ASep usedS := ASep_of_AInb used_AInb used_UsedDisjoint

/-- Non-vacuity: one access set satisfies all premises at once. -/
theorem used_all : ASep usedS ∧ ANull usedR usedS ∧ ANoWrap usedR usedS ∧
    DecomposedSet usedR usedS := by
  refine ⟨used_ASep, ANull_of_AInb used_AInb, ?_, ?_⟩
  · rintro a (rfl | rfl) _ <;> (unfold NoWrap; decide)
  · rintro a (rfl | rfl) <;> (unfold Decomposed; decide)

/-! ## (viii) A-OWN with A-INB for one read separates a read/read pair

The objects of (i): provenance 0 owns 0..3, provenance 1 owns 8..11, and 4..7
is padding. A read through provenance 0 stays in its object at cell 2. A read
through provenance 1 leaves its object backwards into the padding cell 5. A-SEP
exempts the pair because both are reads. A-OWN holds, and A-INB holds for the
first read only, which is enough for `AOwn.separate` to separate the two. -/

def ownIn : Access 4 := ⟨0, 2, 1, .read, 2⟩
def ownStray : Access 4 := ⟨1, 5, 1, .read, -3⟩
def ownS : AccessSet 4 := fun a => a = ownIn ∨ a = ownStray

theorem own_decomposed : DecomposedSet padR ownS := by
  rintro a (rfl | rfl) <;> (unfold Decomposed; decide)

theorem own_AOwn : AOwn padR ownS := by
  rintro a b (rfl | rfl) (rfl | rfl) hne x ⟨j, hj, rfl⟩ hc
  all_goals first
    | exact absurd rfl hne
    | (have hj0 : j = 0 := by simp [ownIn, ownStray] at hj; omega
       subst hj0; revert hc; unfold Obj.contains distance; decide)

theorem own_inb_first : rangeCond (padR ownIn.prov).base ownIn.addr (padR ownIn.prov).size
    ownIn.width := by
  unfold rangeCond; decide

theorem own_not_inb_second : ¬ rangeCond (padR ownStray.prov).base ownStray.addr
    (padR ownStray.prov).size ownStray.width := by
  unfold rangeCond; decide

/-- A-SEP does not constrain the pair: neither access is a write. -/
theorem own_ASep_exempt : ¬ (ownIn.kind = .write ∨ ownStray.kind = .write) := by
  decide

theorem own_separate : Separate ownIn.addr ownIn.width ownStray.addr ownStray.width :=
  own_AOwn.separate (Or.inl rfl) (Or.inr rfl) (by decide) own_inb_first

theorem own_addr_ne : ownIn.addr ≠ ownStray.addr :=
  own_AOwn.addr_ne (Or.inl rfl) (Or.inr rfl) (by decide) own_inb_first
    (by decide) (by decide)

/-! ## (ix) A-OWN alone does not separate two strays

The two reads of (ii) both leave their objects into the padding cell 4. Cell 4
lies in no object, so A-OWN holds, and A-SEP holds because both are reads. A-INB
fails for both reads, and the reads share cell 4. -/

theorem rr_AOwn : AOwn padR rrS := by
  rintro a b (rfl | rfl) (rfl | rfl) hne x ⟨j, hj, rfl⟩ hc
  all_goals first
    | exact absurd rfl hne
    | (have hj0 : j = 0 := by simp [rrRd0, padRd] at hj; omega
       subst hj0; revert hc; unfold Obj.contains distance; decide)

theorem rr_not_inb : ¬ rangeCond (padR rrRd0.prov).base rrRd0.addr (padR rrRd0.prov).size
      rrRd0.width ∧
    ¬ rangeCond (padR padRd.prov).base padRd.addr (padR padRd.prov).size padRd.width := by
  unfold rangeCond; decide

theorem rr_AOwn_meet : AOwn padR rrS ∧ ASep rrS ∧ rrRd0.prov ≠ padRd.prov ∧
    ∃ x, rrRd0.cell x ∧ padRd.cell x :=
  ⟨rr_AOwn, rr_ASep, by decide, 4, rr_share_cell.1, rr_share_cell.2.1⟩

/-! ## (x) A-SEP does not imply A-OWN

A read through provenance 1 strays into cell 2 of object 0, which a read
through provenance 0 also touches. Both are reads, so A-SEP holds; A-OWN
fails. -/

def intoRd : Access 4 := ⟨1, 2, 1, .read, -6⟩
def intoS : AccessSet 4 := fun a => a = ownIn ∨ a = intoRd

theorem into_decomposed : DecomposedSet padR intoS := by
  rintro a (rfl | rfl) <;> (unfold Decomposed; decide)

theorem into_ASep : ASep intoS := by
  rintro a b (rfl | rfl) (rfl | rfl) _ hw <;> rcases hw with h | h <;> cases h

theorem into_not_AOwn : ¬ AOwn padR intoS := by
  intro h
  exact h intoRd ownIn (Or.inr rfl) (Or.inl rfl) (by decide) 2
    ⟨0, by decide, by decide⟩ (by unfold Obj.contains distance; decide)

/-! ## (xi) The size test of the A-INB discharge job needs the header reading

`ANoWrap_of_AInb_small` assumes that each integer offset is the header's
reading, `addr - base` read as signed. F2 (iii) satisfies that reading, so it
shows the size test cannot be dropped. Here the object is small (16 units at
0x10, n = 8) and the integer offset is 0x100: its residue 0 is in bounds, but
base + off = 0x110 leaves `[0, 2^8)`. The header reading of the offset is 0,
so the theorem without it is wrong. -/

theorem f2_header : f2A.off = (f2A.addr - (f2R f2A.prov).base).toInt := by decide

def hdrR : Registry 8 := fun _ => ⟨0x10, 0x10⟩
def hdrA : Access 8 := ⟨0, 0x10, 1, .read, 0x100⟩
def hdrS : AccessSet 8 := fun a => a = hdrA

theorem hdr_decomposed : DecomposedSet hdrR hdrS := by
  rintro a rfl; unfold Decomposed; decide

theorem hdr_fits : (hdrR 0).fits := by unfold Obj.fits; decide

theorem hdr_small : (hdrR 0).size < 2 ^ (8 - 1) := by decide

theorem hdr_AInb : AInb hdrR hdrS := by
  rintro a rfl; unfold rangeCond; decide

theorem hdr_not_header : hdrA.off ≠ (hdrA.addr - (hdrR hdrA.prov).base).toInt := by decide

theorem hdr_not_ANoWrap : ¬ ANoWrap hdrR hdrS := by
  intro h
  have := h hdrA rfl (by decide)
  revert this; unfold NoWrap; decide

end SeaM.PremisesExamples
