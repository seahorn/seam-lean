-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Core.Memory

/-! # sea-widen-memory: word cells for aligned word accesses

C++: sea-mlir 0997b89 `lib/Transforms/WidenMemory.cpp`. A byte memory whose
accesses are all whole `k`-byte words at `k`-aligned addresses becomes a
memory of `k`-byte cells keyed by address (`!sea.mem<I, i(8k), aligned>`).
Alignment is proved structurally or taken from the access's `align`
attribute (`aligned`, :96-100), LLVM's promise.

Model (word loads and stores, `k = 2^p`): the widened memory `W` maps an
address to a word; a store replaces `W a`, a load reads `W b`. It simulates
the byte memory `m` while `W b = readWide m b k` at every aligned `b`
(`WordRel`). `widen_store` and `widen_load`: aligned accesses keep the
relation and read the same value (from `read_write_aligned`).

`SeaMTest.Passes.WidenMemory.misaligned_store_differs` is the control: one
store whose `align` promise is broken (offset 1) makes the two models read
different words. The pass relies on the promise (A-ALIGN) without reporting
it; sea-mlir's design note says so (docs/design/SeaM-mixed-width.md:440-442)
and plans the report.

Not modelled: memset / memmove / memhavoc on words, the initial memory
(every word memory is the image of a byte memory and back), the class
analysis. -/
namespace SeaM.Passes

/-- The widened memory: one `2^p`-byte word per (aligned) address. -/
abbrev WordMemory (n p : Nat) := Address n → BitVec (8 * 2 ^ p)

def Aligned {n : Nat} (p : Nat) (a : Address n) : Prop := a.toNat % 2 ^ p = 0

/-- The word memory agrees with the byte memory on every aligned word. -/
def WordRel {n p : Nat} (W : WordMemory n p) (m : Memory n) : Prop :=
  ∀ b, Aligned p b → W b = readWide m b (2 ^ p)

def wordStore {n p : Nat} (W : WordMemory n p) (a : Address n) (v : BitVec (8 * 2 ^ p)) :
    WordMemory n p :=
  fun b => if b = a then v else W b

/-- An aligned store keeps the relation. -/
theorem widen_store {n p : Nat} (hp : p ≤ n) (W : WordMemory n p) (m : Memory n)
    (hrel : WordRel W m) (a : Address n) (ha : Aligned p a) (v : BitVec (8 * 2 ^ p)) :
    WordRel (wordStore W a v) (writeWide m a v) := by
  intro b hb
  rw [read_write_aligned m a b v hp ha hb]
  unfold wordStore
  by_cases he : b = a
  · subst he; simp
  · simp [he, Ne.symm he, hrel b hb]

/-- An aligned load reads the same word. -/
theorem widen_load {n p : Nat} (W : WordMemory n p) (m : Memory n) (hrel : WordRel W m)
    (b : Address n) (hb : Aligned p b) : W b = readWide m b (2 ^ p) :=
  hrel b hb

end SeaM.Passes
