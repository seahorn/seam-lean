-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.PremisesFacts

/-! # The companion mirror under A-SEP

A keyed (companion) access is not a program access: it states no A-INB
condition and is not counted (sea-mlir cfe9cc3, `lib/VC/OpSem.cpp:525-532`,
`companion.access`). The rules on the companion memory still separate two of
its addresses by object (`cmp.diff-base`, recording `PremASep`): the facts
are borrowed from the program access at the same address (the mirror check
`SeaOpSem::settleKeyed`, `lib/VC/OpSem.cpp:1200-1247`; an unmirrored keyed
access is counted as a program access instead, `companion.unmirrored`).

A-SEP (`SeaM.Premises.ASep`, the C++ header `SeaMRules.hh:24-27`) exempts
read/read pairs. So the borrowed fact holds only if the mirror has the
companion's KIND: a companion write must be mirrored by a data write (or the
other side by a data write). `keyed_apart_of_mirrors` states that. At
19a433a the C++ mirror check matches kinds: a keyed load by a data load, a
keyed store by a data store (`blockLoadAddrs`, `blockStoreAddrs`), a written
range by a written range and a memmove source by a source
(`blockWriteRanges`, `blockReadRanges`), which is the `Covered ... (some k)`
hypothesis. At sea-mlir 5d4c546 it compared the address term only;
`SeaMTest.Pointer.Companion.Mirror` has the counterexample to that
address-only mirror, the Lean form of the sea-vc repro in the report. -/
namespace SeaM.Premises

/-- Two accesses of positive width that A-SEP keeps apart start at different
addresses: each touches its own first cell. -/
theorem ASep.addr_ne {n : Nat} {S : AccessSet n} (hS : ASep S) {a b : Access n}
    (ha : S a) (hb : S b) (hprov : a.prov ≠ b.prov)
    (hkind : a.kind = .write ∨ b.kind = .write)
    (hwa : 0 < a.width) (hwb : 0 < b.width) : a.addr ≠ b.addr := by
  intro he
  apply hS a b ha hb hprov hkind a.addr
  · exact ⟨0, hwa, by simp [offset]⟩
  · exact ⟨0, hwb, by simp [offset, he]⟩

/-- The companion separation the C++ makes is sound when each keyed access is
covered by a program access of the SAME kind (`Covered` with `some k`) through
the same provenance, and one of the two keyed accesses is a write. A keyed
cell is one per address, so different start addresses are different cells. -/
theorem keyed_apart_of_mirrors {n : Nat} {S : AccessSet n} (hS : ASep S)
    {i j : Nat} {k₁ k₂ : AccessKind} {p q : Address n}
    (hp : Covered S i (some k₁) p 1) (hq : Covered S j (some k₂) q 1)
    (hprov : i ≠ j) (hkind : k₁ = .write ∨ k₂ = .write) : p ≠ q := by
  obtain ⟨a, ha, hai, hak, hacell⟩ := hp
  obtain ⟨b, hb, hbj, hbk, hbcell⟩ := hq
  have hka : a.kind = k₁ := by
    rcases hak with h | h
    · cases h
    · exact (Option.some.inj h).symm
  have hkb : b.kind = k₂ := by
    rcases hbk with h | h
    · cases h
    · exact (Option.some.inj h).symm
  intro he
  apply hS a b ha hb (by rw [hai, hbj]; exact hprov) (by rw [hka, hkb]; exact hkind) p
  · exact hacell p ⟨0, by decide, by simp [offset]⟩
  · exact hbcell p ⟨0, by decide, by simp [offset, he]⟩

end SeaM.Premises
