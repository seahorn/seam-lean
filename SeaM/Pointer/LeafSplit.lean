-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Rules
import SeaM.MemOps.Wide

/-! Per-leaf splitting of reads at ite addresses (sea-mlir cfe9cc3,
include/sea/Expr/SeaMRules.hh): R-LEAVES and R-LEAVES-PARTIAL (`leafSplit`,
:3101-3299), the leaf-pair trees of W-ITE, the wide memop read and the wide
store-map read (`leafTree` :2529, `rowWideLeaves` :2605, `rowWideMemOp` :2780,
`rowWideSmap` :2904), and W-SPLICE (`splice` :2575).

The split itself is exact: no premise. Each leaf decision is used only on
the paths that select its leaf (pair); the theorems below take the leaf
equations under exactly that path condition, so a decision that holds only
for the leaf (an A-SEP fact of the leaf addresses, an alignment promise of
the whole access) is enough. -/
namespace SeaM

/-! ## W-SPLICE at the memory level -/

/-- The read bytes after the write's first byte: `distance a (offset b t)`
is `t - k` for `t ≥ k` and at least `w` for `t < k`. -/
theorem distance_offset_splice {n : Nat} (a b : Address n) (k w t : Nat)
    (hk : distance b a = k) (hkw : k + w ≤ 2 ^ n) (ht : t < 2 ^ n) :
    (k ≤ t → distance a (offset b t) = t - k) ∧
      (t < k → w ≤ distance a (offset b t)) := by
  rw [distance_offset]
  by_cases hab : a = b
  · subst hab
    have h0 : distance a a = 0 := by simp [distance]
    rw [h0] at hk ⊢
    subst hk
    refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
    rw [Nat.zero_add, Nat.mod_eq_of_lt ht, Nat.sub_zero]
  · have hsum := distance_reverse a b hab
    refine ⟨fun hle => ?_, fun hlt => ?_⟩
    · have he : distance a b + t = 2 ^ n + (t - k) := by omega
      rw [he, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega

/-- W-SPLICE (C++ `splice`, :2575): a w-byte write at byte k of an r-byte
read, k + w ≤ r, is the read below with the written bytes in place, little
endian: `concat(below[8r-1 : 8(k+w)], v, below[8k-1 : 0])`. The C++ leaves
out the empty parts (k = 0, k + w = r); here they are zero-width extracts,
which `++` absorbs. -/
theorem read_write_splice {n w r : Nat} (m : Memory n) (a b : Address n)
    (v : BitVec (8 * w)) (k : Nat) (hw : 0 < w) (hr : r ≤ 2 ^ n)
    (hk : distance b a = k) (hkw : k + w ≤ r) :
    readWide (writeWide m a v) b r =
      (((readWide m b r).extractLsb' (8 * (k + w)) (8 * (r - k - w)) ++
        (v ++ (readWide m b r).extractLsb' 0 (8 * k))).cast (by omega)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have ht : i / 8 < 2 ^ n := by omega
  have hd := distance_offset_splice a b k w (i / 8) hk (by omega) ht
  have hm : i % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [readWide, packLE_bit _ _ _ hi, writeWide, BitVec.getLsbD_cast,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases hlo : i < 8 * k
  · have hlt : i / 8 < k := by omega
    have hfar : ¬ distance a (offset b (i / 8)) < w := by have := hd.2 hlt; omega
    simp only [hfar, ↓reduceIte, hlo, decide_true, Bool.true_and, Nat.zero_add]
    have hlen : i < 8 * w + 8 * k := by omega
    simp only [hlen, ↓reduceIte, packLE_bit _ _ _ hi]
  · by_cases hmid : i < 8 * w + 8 * k
    · have hge : k ≤ i / 8 := by omega
      have hdist := hd.1 hge
      have hin : i / 8 - k < w := by omega
      simp only [hlo, hmid, hdist, hin, ↓reduceIte]
      have he : 8 * (i / 8 - k) + i % 8 = i - 8 * k := by omega
      simp only [byte, BitVec.getLsbD_extractLsb', hm, decide_true, Bool.true_and, he]
    · have hge : k + w ≤ i / 8 := by omega
      have hdist := hd.1 (by omega)
      have hfar : ¬ distance a (offset b (i / 8)) < w := by omega
      have hrange : i - (8 * w + 8 * k) < 8 * (r - k - w) := by omega
      simp only [hfar, ↓reduceIte, hmid, hrange, decide_true, Bool.true_and]
      have he : 8 * (k + w) + (i - (8 * w + 8 * k)) = i := by omega
      rw [he, packLE_bit _ _ _ hi]

end SeaM

namespace SeaM.Pointer

/-! ## Guarded ite congruence -/

/-- Each branch is rewritten under its own path condition. -/
theorem Term.ObsEquiv.ite_guarded {n : Nat} {s : PTy} {P : Environment n → Prop}
    {c : Term n .bool} {t t' e e' : Term n s}
    (ht : Term.ObsEquiv (fun ρ => P ρ ∧ c.eval ρ = true) t t')
    (he : Term.ObsEquiv (fun ρ => P ρ ∧ c.eval ρ = false) e e') :
    Term.ObsEquiv P (.ite c t e) (.ite c t' e') := by
  intro ρ h
  cases hc : c.eval ρ
  · simpa only [Term.eval, hc, Bool.false_eq_true, ↓reduceIte] using he ρ ⟨h, hc⟩
  · simpa only [Term.eval, hc, ↓reduceIte] using ht ρ ⟨h, hc⟩

/-! ## W-SPLICE as a term rewrite -/

/-- C++ `splice(below, v, k, w, r)` (:2575), zero-width parts kept. -/
def Term.splice {n w r : Nat} (below : Term n (.bv (8 * r))) (v : Term n (.bv (8 * w)))
    (k : Nat) (h : k + w ≤ r) : Term n (.bv (8 * r)) :=
  .cast (by omega) (.concat (.extract (8 * (k + w)) (8 * (r - k - w)) below)
    (.concat v (.extract 0 (8 * k) below)))

/-- W-SPLICE (`rowWide` Super, :2714; label wide.splice): the write lies
inside the read at byte k = distance j i, k + w ≤ r (wideRelation :2288,
:2308: same address with w < r, or same base with numeral offsets and
`back + w ≤ r`, back = x - y mod 2^n = distance j i). Exact, no premise. -/
theorem Term.wide_splice {n : Nat} (w r : Width n) (m : Term n .memory)
    (i j : Term n .ptr) (v : Term n (.bv (8 * w.bytes))) (al al' : Nat)
    (k : Nat) (hkw : k + w.bytes ≤ r.bytes) :
    Term.ObsEquiv (fun ρ => distance (j.eval ρ).addr (i.eval ρ).addr = k)
      (.wselect r (.wstore w m i v al) j al')
      (Term.splice (.wselect r m j al') v k hkw) := by
  intro ρ hk
  simp only [observe, Term.eval, Term.splice]
  rw [read_write_splice _ _ _ _ k w.positive r.bounded hk hkw]

/-! ## Address trees: R-LEAVES and R-LEAVES-PARTIAL -/

/-- The ite spine of a read address: the conditions and the leaves (a leaf
may be any pointer term, an ite that is a registered base included). -/
inductive ATree (n : Nat) where
  | leaf (a : Term n .ptr)
  | node (c : Term n .bool) (t e : ATree n)

namespace ATree

def toTerm {n : Nat} : ATree n → Term n .ptr
  | leaf a => a
  | node c t e => .ite c t.toTerm e.toTerm

/-- The leaf a path selects. -/
def sel {n : Nat} (ρ : Environment n) : ATree n → Term n .ptr
  | leaf a => a
  | node c t e => if c.eval ρ then t.sel ρ else e.sel ρ

/-- Some leaf is undecided (`u`) / decided (C++ `hasOf`, :3220). -/
def hasU {n : Nat} (u : Term n .ptr → Bool) : ATree n → Bool
  | leaf a => u a
  | node _ t e => t.hasU u || e.hasU u

def hasD {n : Nat} (u : Term n .ptr → Bool) : ATree n → Bool
  | leaf a => !u a
  | node _ t e => t.hasD u || e.hasD u

/-- The residual address: the ite pruned to its undecided leaves (C++
`pruned`, :3140; a sub-ite without undecided leaves is dropped for its
sibling). -/
def pruned {n : Nat} (u : Term n .ptr → Bool) : ATree n → ATree n
  | leaf a => leaf a
  | node c t e =>
    if t.hasU u && e.hasU u then node c (t.pruned u) (e.pruned u)
    else if t.hasU u then t.pruned u else e.pruned u

/-- The split read (C++ `val`, :3159): a decided leaf reads at its own
address (`rd`, the read context: a select, a wselect, a node over the
leaf), an undecided leaf and a sub-ite with no decided leaf are the
residual read `res`. -/
def split {n : Nat} {s : PTy} (u : Term n .ptr → Bool) (rd : Term n .ptr → Term n s)
    (res : Term n s) : ATree n → Term n s
  | leaf a => if u a then res else rd a
  | node c t e =>
    if (node c t e).hasD u then .ite c (t.split u rd res) (e.split u rd res) else res

theorem eval_toTerm {n : Nat} (ρ : Environment n) (t : ATree n) :
    t.toTerm.eval ρ = (t.sel ρ).eval ρ := by
  induction t with
  | leaf a => rfl
  | node c t e iht ihe =>
    simp only [toTerm, sel, Term.eval]
    cases c.eval ρ <;> simp [iht, ihe]

theorem hasU_of_sel {n : Nat} (u : Term n .ptr → Bool) (ρ : Environment n) (t : ATree n)
    (h : u (t.sel ρ) = true) : t.hasU u = true := by
  induction t with
  | leaf a => exact h
  | node c t e iht ihe =>
    simp only [sel] at h
    simp only [hasU, Bool.or_eq_true]
    cases hc : c.eval ρ
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; exact Or.inr (ihe h)
    · simp only [hc, ↓reduceIte] at h; exact Or.inl (iht h)

theorem sel_undecided {n : Nat} (u : Term n .ptr → Bool) (ρ : Environment n) (t : ATree n)
    (h : t.hasD u = false) : u (t.sel ρ) = true := by
  induction t with
  | leaf a => simpa [hasD, sel] using h
  | node c t e iht ihe =>
    simp only [hasD, Bool.or_eq_false_iff] at h
    simp only [sel]
    cases c.eval ρ <;> simp [iht h.1, ihe h.2]

/-- On a path that selects an undecided leaf, the pruned ite selects it too. -/
theorem sel_pruned {n : Nat} (u : Term n .ptr → Bool) (ρ : Environment n) (t : ATree n)
    (h : u (t.sel ρ) = true) : (t.pruned u).sel ρ = t.sel ρ := by
  induction t with
  | leaf a => rfl
  | node c t e iht ihe =>
    simp only [sel] at h ⊢
    cases hc : c.eval ρ
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hu := hasU_of_sel u ρ e h
      by_cases ht : t.hasU u = true
      · simp only [pruned, ht, hu, Bool.and_self, ↓reduceIte, sel, hc,
          Bool.false_eq_true, ihe h]
      · simp only [pruned, ht, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ihe h]
    · simp only [hc, ↓reduceIte] at h ⊢
      have hu := hasU_of_sel u ρ t h
      by_cases he : e.hasU u = true
      · simp only [pruned, hu, he, Bool.and_self, ↓reduceIte, sel, hc, iht h]
      · simp only [pruned, hu, he, Bool.and_false, Bool.false_eq_true, ↓reduceIte, iht h]

/-- The split evaluates to the read at the selected leaf, given a residual
that does so on the paths selecting an undecided leaf. -/
theorem eval_split {n : Nat} {s : PTy} (u : Term n .ptr → Bool) (rd : Term n .ptr → Term n s)
    (res : Term n s) (ρ : Environment n) (t : ATree n)
    (hres : u (t.sel ρ) = true → res.eval ρ = (rd (t.sel ρ)).eval ρ) :
    (t.split u rd res).eval ρ = (rd (t.sel ρ)).eval ρ := by
  induction t with
  | leaf a =>
    simp only [split, sel] at hres ⊢
    cases hu : u a
    · rfl
    · exact hres hu
  | node c t e iht ihe =>
    by_cases hd : (node c t e).hasD u = true
    · simp only [sel] at hres
      simp only [split, hd, ↓reduceIte, Term.eval, sel]
      cases hc : c.eval ρ
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hres ⊢; exact ihe hres
      · simp only [hc, ↓reduceIte] at hres ⊢; exact iht hres
    · have hd' : (node c t e).hasD u = false := by simpa using hd
      simp only [split, hd, Bool.false_eq_true, ↓reduceIte]
      exact hres (sel_undecided u ρ _ hd')

end ATree

/-- A read context: its value depends only on the value of the address. -/
def ReadContext {n : Nat} {s : PTy} (rd : Term n .ptr → Term n s) : Prop :=
  ∀ ρ a b, a.eval ρ = b.eval ρ → (rd a).eval ρ = (rd b).eval ρ

/-- R-LEAVES-PARTIAL (`leafSplit`, :2995; labels row.leaf-split,
row.leaf-split-partial, row.leaf-split-node): for any classification `u`
of the leaves into undecided and decided, the read at the ite is the split
with the residual read at the pruned ite. Exact, no premise, for every
tree: also when no leaf is undecided (R-LEAVES, the residual unused) and
when none is decided (the residual is the read at the pruned ite). -/
theorem ATree.split_sound {n : Nat} {s : PTy} (u : Term n .ptr → Bool)
    (rd : Term n .ptr → Term n s) (hrd : ReadContext rd) (t : ATree n) :
    Term.ObsEquiv (fun _ => True) (rd t.toTerm) (t.split u rd (rd (t.pruned u).toTerm)) := by
  intro ρ _
  congr 1
  rw [ATree.eval_split u rd _ ρ t, hrd ρ _ _ (ATree.eval_toTerm ρ t)]
  intro hu
  rw [hrd ρ _ _ (ATree.eval_toTerm ρ _), ATree.sel_pruned u ρ t hu]

theorem ReadContext.select {n : Nat} (m : Term n .memory) :
    ReadContext (fun a => Term.select m a) := by
  intro ρ a b h; simp only [Term.eval, h]

theorem ReadContext.wselect {n : Nat} (w : Width n) (m : Term n .memory) (al : Nat) :
    ReadContext (fun a => Term.wselect w m a al) := by
  intro ρ a b h; simp only [Term.eval, h]

/-- A node over the leaf (`leafAddr`, :3059: N(b_k, x...) for an address
N(ite(c, b1, b2), x...)), then a read context. -/
theorem ReadContext.node {n : Nat} {s : PTy} (rd : Term n .ptr → Term n s) (hrd : ReadContext rd)
    (xs : Indices n) (c k : Int) (f : IndexFlag) :
    ReadContext (fun a => rd (.index a xs c k f)) := by
  intro ρ a b h
  apply hrd
  simp only [Term.eval, h]

/-- R-LEAVES on one ite (the binary instance, select). -/
theorem Term.select_ite_address {n : Nat} (m : Term n .memory) (c : Term n .bool)
    (a b : Term n .ptr) :
    Term.ObsEquiv (fun _ => True) (.select m (.ite c a b))
      (.ite c (.select m a) (.select m b)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]

/-- R-LEAVES on one ite (the binary instance, wselect; the promise `al`
stays on each leaf read, used only on the leaf's path). -/
theorem Term.wselect_ite_address {n : Nat} (w : Width n) (m : Term n .memory)
    (c : Term n .bool) (a b : Term n .ptr) (al : Nat) :
    Term.ObsEquiv (fun _ => True) (.wselect w m (.ite c a b) al)
      (.ite c (.wselect w m a al) (.wselect w m b al)) := by
  intro ρ _
  cases hc : c.eval ρ <;> simp [observe, Term.eval, hc]

/-- R-LEAVES over a node: N(ite(c, b1, b2), x...) reads as the ite of the
reads at N(b1, x...) and N(b2, x...) (row.leaf-split-node). -/
theorem Term.select_node_ite_base {n : Nat} (m : Term n .memory) (cnd : Term n .bool)
    (b1 b2 : Term n .ptr) (xs : Indices n) (c k : Int) (f : IndexFlag) :
    Term.ObsEquiv (fun _ => True) (.select m (.index (.ite cnd b1 b2) xs c k f))
      (.ite cnd (.select m (.index b1 xs c k f)) (.select m (.index b2 xs c k f))) := by
  intro ρ _
  cases hc : cnd.eval ρ <;> simp [observe, Term.eval, hc]

/-! ## Leaf-pair trees: W-ITE, the wide memop read, the wide store-map read -/

/-- The tree `leafTree` builds (:2426): conditions at the nodes, a pair
(li, lj) of a write leaf and a read leaf at each leaf. -/
inductive PTree (n : Nat) where
  | leaf (li lj : Term n .ptr)
  | node (c : Term n .bool) (t e : PTree n)

/-- `leafTree`'s pairing of the write address i and the read address j:
both ites on one condition branch together, else the ite of i first, then
the ite of j. -/
inductive Pairs {n : Nat} : Term n .ptr → Term n .ptr → PTree n → Prop where
  | leaf (li lj : Term n .ptr) : Pairs li lj (.leaf li lj)
  | both (c : Term n .bool) {ti ei tj ej : Term n .ptr} {T E : PTree n} :
      Pairs ti tj T → Pairs ei ej E → Pairs (.ite c ti ei) (.ite c tj ej) (.node c T E)
  | left (c : Term n .bool) {ti ei j : Term n .ptr} {T E : PTree n} :
      Pairs ti j T → Pairs ei j E → Pairs (.ite c ti ei) j (.node c T E)
  | right (c : Term n .bool) {i tj ej : Term n .ptr} {T E : PTree n} :
      Pairs i tj T → Pairs i ej E → Pairs i (.ite c tj ej) (.node c T E)

namespace PTree

def Mem {n : Nat} (li lj : Term n .ptr) : PTree n → Prop
  | leaf a b => a = li ∧ b = lj
  | node _ t e => t.Mem li lj ∨ e.Mem li lj

def sel {n : Nat} (ρ : Environment n) : PTree n → Term n .ptr × Term n .ptr
  | leaf a b => (a, b)
  | node c t e => if c.eval ρ then t.sel ρ else e.sel ρ

/-- The ite of the leaf values (a leaf value of the pair (li, lj)). -/
def value {n : Nat} {s : PTy} (f : Term n .ptr → Term n .ptr → Term n s) : PTree n → Term n s
  | leaf a b => f a b
  | node c t e => .ite c (t.value f) (e.value f)

theorem sel_mem {n : Nat} (ρ : Environment n) (T : PTree n) :
    T.Mem (T.sel ρ).1 (T.sel ρ).2 := by
  induction T with
  | leaf a b => exact ⟨rfl, rfl⟩
  | node c t e iht ihe =>
    simp only [sel, Mem]
    cases c.eval ρ
    · exact Or.inr ihe
    · exact Or.inl iht

theorem eval_value {n : Nat} {s : PTy} (f : Term n .ptr → Term n .ptr → Term n s)
    (ρ : Environment n) (T : PTree n) :
    (T.value f).eval ρ = (f (T.sel ρ).1 (T.sel ρ).2).eval ρ := by
  induction T with
  | leaf a b => rfl
  | node c t e iht ihe =>
    simp only [value, sel, Term.eval]
    cases c.eval ρ <;> simp [iht, ihe]

end PTree

/-- On every path, the write and read addresses are the selected pair. -/
theorem Pairs.sel_eval {n : Nat} {i j : Term n .ptr} {T : PTree n} (h : Pairs i j T)
    (ρ : Environment n) :
    i.eval ρ = (T.sel ρ).1.eval ρ ∧ j.eval ρ = (T.sel ρ).2.eval ρ := by
  induction h with
  | leaf => exact ⟨rfl, rfl⟩
  | both c _ _ iht ihe =>
    simp only [PTree.sel, Term.eval]
    cases c.eval ρ <;> simp [iht, ihe]
  | left c _ _ iht ihe =>
    simp only [PTree.sel, Term.eval]
    cases hc : c.eval ρ
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihe
    · simp only [↓reduceIte]; exact iht
  | right c _ _ iht ihe =>
    simp only [PTree.sel, Term.eval]
    cases hc : c.eval ρ
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ihe
    · simp only [↓reduceIte]; exact iht

/-- The leaf-pair split (W-ITE wide.ite-split, wide.memop-split,
wide.smap-split): the read equals the ite of the leaf values when each
leaf value is the read on the paths that select its pair, that is under
the firing's premise P and i = li, j = lj. A leaf decision is never used
off its paths. -/
theorem PTree.leaves_sound {n : Nat} {s : PTy} {P : Environment n → Prop}
    {i j : Term n .ptr} {T : PTree n} (hT : Pairs i j T) (lhs : Term n s)
    (f : Term n .ptr → Term n .ptr → Term n s)
    (hleaf : ∀ li lj, T.Mem li lj →
      Term.ObsEquiv (fun ρ => P ρ ∧ i.eval ρ = li.eval ρ ∧ j.eval ρ = lj.eval ρ)
        lhs (f li lj)) :
    Term.ObsEquiv P lhs (T.value f) := by
  intro ρ hp
  rw [PTree.eval_value f ρ T]
  have hs := hT.sel_eval ρ
  exact hleaf _ _ (T.sel_mem ρ) ρ ⟨hp, hs.1, hs.2⟩

/-! ### W-ITE leaf values (`rowWideLeaves`, :2502). Each leaf fact is
about the leaf pair; on its path it is about the whole accesses. -/

theorem Term.wite_leaf_hit {n : Nat} (w : Width n) (m : Term n .memory)
    (i j li lj : Term n .ptr) (v : Term n (.bv (8 * w.bytes))) (al al' : Nat) :
    Term.ObsEquiv (fun ρ => i.eval ρ = li.eval ρ ∧ j.eval ρ = lj.eval ρ ∧
        (li.eval ρ).addr = (lj.eval ρ).addr)
      (.wselect w (.wstore w m i v al) j al') v := by
  intro ρ ⟨hi, hj, h⟩
  simp only [observe, Term.eval, hi, hj, h]
  exact read_write_hit _ _ _ w.bounded

theorem Term.wite_leaf_sub {n : Nat} (w r : Width n) (m : Term n .memory)
    (i j li lj : Term n .ptr) (v : Term n (.bv (8 * w.bytes))) (al al' k : Nat)
    (hkr : k + r.bytes ≤ w.bytes) :
    Term.ObsEquiv (fun ρ => i.eval ρ = li.eval ρ ∧ j.eval ρ = lj.eval ρ ∧
        distance (li.eval ρ).addr (lj.eval ρ).addr = k)
      (.wselect r (.wstore w m i v al) j al') (.extract (8 * k) (8 * r.bytes) v) := by
  intro ρ ⟨hi, hj, h⟩
  simp only [observe, Term.eval, hi, hj]
  rw [read_write_sub _ _ _ _ w.bounded (by omega), h]

theorem Term.wite_leaf_skip {n : Nat} (w r : Width n) (m : Term n .memory)
    (i j li lj : Term n .ptr) (v : Term n (.bv (8 * w.bytes))) (al al' : Nat) :
    Term.ObsEquiv (fun ρ => i.eval ρ = li.eval ρ ∧ j.eval ρ = lj.eval ρ ∧
        Separate (li.eval ρ).addr w.bytes (lj.eval ρ).addr r.bytes)
      (.wselect r (.wstore w m i v al) j al') (.wselect r m j al') := by
  intro ρ ⟨hi, hj, h⟩
  simp only [observe, Term.eval, hi, hj]
  exact read_write_separate _ _ _ _ h

/-- **A skip decided by the compare of the two starts** (`wideLeafRelation`,
`SeaMRules.hh:2489-2502`, and `rowEqWidth`, `SeaMRules.hh:2671-2688`). The write
and the read have one width `w`, `w` divides `2^n`, and the starts are congruent
modulo `w` (`congruentStarts`, or both `align` promises). Then the two spans
coincide or are disjoint, so different starts make them disjoint and the read
skips the write. Each route by which `decideEq` answers No gives the last
hypothesis:

* `cmp.congruence`: `incongruent_sound`, no premise;
* `shadow.distinct-base`: `Term.shadow_distinct_base`, from the layout
  equations;
* `cmp.layout`: `Term.cmp_layout`, from the layout equations;
* `cmp.diff-base`: `AliasCtx.ne_of_ASep`, under A-SEP;
* `cmp.size0-vacuous`: no execution reaches the pair under A-NULL
  (`AliasCtx.false_of_ANull_left`, `AliasCtx.false_of_ANull_right`),
  or A-SEP across two views on different bases (`AliasCtx.ne_of_ASep`);
* `arm.skip`: `Arm.disjoint_ne`;
* `cmp.bvnum`, `cmp.same-base`, `cmp.cancel`: a nonzero exact difference.

With `li = i` and `lj = j` this is the step of `rowEqWidth` on the whole
accesses. -/
theorem Term.wite_leaf_skip_congruent {n : Nat} (w : Width n) (hdw : w.bytes ∣ 2 ^ n)
    (m : Term n .memory) (i j li lj : Term n .ptr) (v : Term n (.bv (8 * w.bytes)))
    (al al' : Nat) :
    Term.ObsEquiv (fun ρ => i.eval ρ = li.eval ρ ∧ j.eval ρ = lj.eval ρ ∧
        (li.eval ρ).addr.toNat % w.bytes = (lj.eval ρ).addr.toNat % w.bytes ∧
        (li.eval ρ).addr ≠ (lj.eval ρ).addr)
      (.wselect w (.wstore w m i v al) j al') (.wselect w m j al') := by
  intro ρ ⟨hi, hj, hc, hne⟩
  refine Term.wite_leaf_skip w w m i j li lj v al al' ρ ⟨hi, hj, ?_⟩
  exact separate_of_circular_bounds _ _ _ _ w.positive
    (width_le_distance_of_congruent _ _ _ hdw hc hne)
    (width_le_distance_of_congruent _ _ _ hdw hc.symm (Ne.symm hne))

/-- The splice leaf reads below at the whole j (C++ `below`, :2512). -/
theorem Term.wite_leaf_splice {n : Nat} (w r : Width n) (m : Term n .memory)
    (i j li lj : Term n .ptr) (v : Term n (.bv (8 * w.bytes))) (al al' k : Nat)
    (hkw : k + w.bytes ≤ r.bytes) :
    Term.ObsEquiv (fun ρ => i.eval ρ = li.eval ρ ∧ j.eval ρ = lj.eval ρ ∧
        distance (lj.eval ρ).addr (li.eval ρ).addr = k)
      (.wselect r (.wstore w m i v al) j al') (Term.splice (.wselect r m j al') v k hkw) := by
  intro ρ ⟨hi, hj, h⟩
  exact Term.wide_splice w r m i j v al al' k hkw ρ (by show distance _ _ = k; rw [hi, hj]; exact h)

/-- An open leaf (--seam-wide-ite-open): the read at the leaf address,
exact where j is that leaf. -/
theorem Term.wite_leaf_open {n : Nat} {s : PTy} (rd : Term n .ptr → Term n s)
    (hrd : ReadContext rd) (j lj : Term n .ptr) :
    Term.ObsEquiv (fun ρ => j.eval ρ = lj.eval ρ) (rd j) (rd lj) := by
  intro ρ h
  rw [hrd ρ _ _ h]

/-! ### Wide memop leaf values (`rowWideMemOp`, :2677), decideInPair In/Out
on the leaf pair (d = ld, j = lj on the path). -/

theorem Term.memop_leaf_set_hit {n : Nat} (r : Width n) (m : Term n .memory)
    (d j ld lj : Term n .ptr) (len : Term n (.bv n)) (v : Term n (.bv 8)) (al : Nat) :
    Term.ObsEquiv (fun ρ => d.eval ρ = ld.eval ρ ∧ j.eval ρ = lj.eval ρ ∧
        RangeContains (ld.eval ρ).addr (len.eval ρ) (lj.eval ρ).addr r.bytes)
      (.wselect r (.mset m d len v) j al) (Term.repeatByte v r.bytes) := by
  intro ρ ⟨hd, hj, h⟩
  simp only [observe, Term.eval, Term.eval_repeatByte, hd, hj]
  exact wide_set_hit _ _ _ _ _ _ h

/-- The copy hit reads the source version at src + (lj - ld) (C++
`copySource(src, k)`, k = lj - ld, a numeral when decided exactly; align 1). -/
theorem Term.memop_leaf_copy_hit {n : Nat} (r : Width n) (md ms : Term n .memory)
    (d src j ld lj : Term n .ptr) (len : Term n (.bv n)) (al : Nat) :
    Term.ObsEquiv (fun ρ => d.eval ρ = ld.eval ρ ∧ j.eval ρ = lj.eval ρ ∧
        RangeContains (ld.eval ρ).addr (len.eval ρ) (lj.eval ρ).addr r.bytes)
      (.wselect r (.mcopy md ms d src len) j al)
      (.wselect r ms (.index src (.cons (.diff lj ld) 1 .nil) 0 0 .plain) 1) := by
  intro ρ ⟨hd, hj, h⟩
  simp only [observe, Term.eval, hd, hj, Indices.eval, Value.addr_add]
  rw [wide_copy_hit _ _ _ _ _ _ _ h]
  congr 1
  simp

/-- **The copy hit at a numeral offset** (`rowWideMemOp`, `SeaMRules.hh:2847-2851`).
When `decideInPair` finds the exact difference of the leaf pair, it returns its
numeral `kv` (`diff_point_numeral`), and the C++ reads the source version at
`copySource(src, kv)`, an `addressPlus` of `src` (`SeaMRules.hh:1089`). The term
`s'` stands for that address: `ViewRewrites.addressPlus_addr` gives `hs'`.
The read is the read of `Term.memop_leaf_copy_hit` with `lj - ld` replaced by
`kv`. -/
theorem Term.memop_leaf_copy_hit_numeral {n : Nat} (r : Width n) (md ms : Term n .memory)
    (d src j ld lj s' : Term n .ptr) (len : Term n (.bv n)) (al kv : Nat)
    (hs' : ∀ ρ, (s'.eval ρ).addr = (src.eval ρ).addr + BitVec.ofNat n kv) :
    Term.ObsEquiv (fun ρ => d.eval ρ = ld.eval ρ ∧ j.eval ρ = lj.eval ρ ∧
        RangeContains (ld.eval ρ).addr (len.eval ρ) (lj.eval ρ).addr r.bytes ∧
        (lj.eval ρ).addr - (ld.eval ρ).addr = BitVec.ofNat n kv)
      (.wselect r (.mcopy md ms d src len) j al) (.wselect r ms s' 1) := by
  intro ρ ⟨hd, hj, h, hk⟩
  simp only [observe, Term.eval, hd, hj]
  rw [wide_copy_hit _ _ _ _ _ _ _ h, hk, hs' ρ]

theorem Term.memop_leaf_havoc_hit {n : Nat} (r : Width n) (m H : Term n .memory)
    (d j ld lj : Term n .ptr) (len : Term n (.bv n)) (al : Nat) :
    Term.ObsEquiv (fun ρ => d.eval ρ = ld.eval ρ ∧ j.eval ρ = lj.eval ρ ∧
        RangeContains (ld.eval ρ).addr (len.eval ρ) (lj.eval ρ).addr r.bytes)
      (.wselect r (.mhavoc m H d len) j al) (.wselect r H j al) := by
  intro ρ ⟨hd, hj, h⟩
  simp only [observe, Term.eval, hd, hj]
  exact wide_havoc_hit _ _ _ _ _ _ h

theorem Term.memop_leaf_set_skip {n : Nat} (r : Width n) (m : Term n .memory)
    (d j ld lj : Term n .ptr) (len : Term n (.bv n)) (v : Term n (.bv 8)) (al : Nat) :
    Term.ObsEquiv (fun ρ => d.eval ρ = ld.eval ρ ∧ j.eval ρ = lj.eval ρ ∧
        RangeDisjoint (ld.eval ρ).addr (len.eval ρ) (lj.eval ρ).addr r.bytes)
      (.wselect r (.mset m d len v) j al) (.wselect r m j al) := by
  intro ρ ⟨hd, hj, h⟩
  simp only [observe, Term.eval, hd, hj]
  exact wide_set_skip _ _ _ _ _ _ h

theorem Term.memop_leaf_copy_skip {n : Nat} (r : Width n) (md ms : Term n .memory)
    (d src j ld lj : Term n .ptr) (len : Term n (.bv n)) (al : Nat) :
    Term.ObsEquiv (fun ρ => d.eval ρ = ld.eval ρ ∧ j.eval ρ = lj.eval ρ ∧
        RangeDisjoint (ld.eval ρ).addr (len.eval ρ) (lj.eval ρ).addr r.bytes)
      (.wselect r (.mcopy md ms d src len) j al) (.wselect r md j al) := by
  intro ρ ⟨hd, hj, h⟩
  simp only [observe, Term.eval, hd, hj]
  exact wide_copy_skip _ _ _ _ _ _ _ h

theorem Term.memop_leaf_havoc_skip {n : Nat} (r : Width n) (m H : Term n .memory)
    (d j ld lj : Term n .ptr) (len : Term n (.bv n)) (al : Nat) :
    Term.ObsEquiv (fun ρ => d.eval ρ = ld.eval ρ ∧ j.eval ρ = lj.eval ρ ∧
        RangeDisjoint (ld.eval ρ).addr (len.eval ρ) (lj.eval ρ).addr r.bytes)
      (.wselect r (.mhavoc m H d len) j al) (.wselect r m j al) := by
  intro ρ ⟨hd, hj, h⟩
  simp only [observe, Term.eval, hd, hj]
  exact wide_havoc_skip _ _ _ _ _ _ h

/-! ### Wide store-map leaf values (`rowWideSmap`, :2764) -/

/-- Little-endian assembly of r byte terms, byte 0 lowest (C++: res = byte
0, then concat(byte k, res) for k = 1 .. r - 1; here a zero-width end). -/
def Term.bytesWord {n : Nat} (f : Nat → Term n (.bv 8)) : (r : Nat) → Term n (.bv (8 * r))
  | 0 => .bv 0
  | r + 1 => .cast (by omega) (.concat (f r) (bytesWord f r))

theorem Term.eval_bytesWord {n : Nat} (ρ : Environment n) (f : Nat → Term n (.bv 8)) (r : Nat) :
    (Term.bytesWord f r).eval ρ = packLE (fun k => (f k).eval ρ) r := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Term.bytesWord, Term.eval, ih, packLE]

/-- The store-map word at a numeral offset o of the map's object (wide.smap-hit,
wide.smap-miss and their -leaf- forms): byte k is the entry at offset
o + k (mod 2^n) when there is one, else byte k of the word below at j.
`found` is the C++ table lookup `m_smaps.find(ocl, o + k mod 2^n)`; `hfound`
states that it is the newest entry at that offset (Entries.lookup). Exact,
no premise. The miss (no entry for any byte) is the instance whose word is
the read below. -/
theorem Term.smap_leaf_word {n : Nat} (r : Width n) (m : Term n .memory)
    (b j lj : Term n .ptr) (es : Entries n) (al o : Nat)
    (found : Nat → Option (Term n (.bv 8)))
    (hfound : ∀ ρ k, k < r.bytes →
      es.lookup ρ (BitVec.ofNat n (o + k)) = (found k).map (fun t => t.eval ρ)) :
    Term.ObsEquiv (fun ρ => j.eval ρ = lj.eval ρ ∧
        (lj.eval ρ).addr = (b.eval ρ).addr + BitVec.ofNat n o)
      (.wselect r (.smap m b es) j al)
      (Term.bytesWord (fun k => match found k with
        | some e => e
        | none => .extract (8 * k) 8 (.wselect r m j al)) r.bytes) := by
  intro ρ ⟨hj, ho⟩
  simp only [observe, Term.eval, Term.eval_bytesWord, readWide]
  apply packLE_congr
  intro k hk
  have haddr : SeaM.offset (j.eval ρ).addr k - (b.eval ρ).addr = BitVec.ofNat n (o + k) := by
    rw [hj, SeaM.offset, BitVec.ofNat_add, ho, BitVec.add_assoc, BitVec.add_comm,
      BitVec.add_sub_cancel]
  rw [haddr, hfound ρ k hk]
  cases found k with
  | some e => rfl
  | none =>
    simp only [Option.map_none, Term.eval]
    exact (byte_packLE (fun k => m.eval ρ (SeaM.offset (j.eval ρ).addr k)) r.bytes k hk).symm

/-- Another object (wide.smap-skip, -leaf-skip): no entry at any byte of
the read, the read moves below. The C++ decides it by decideInPair Out
(A-SEP across objects); the fact used here is its consequence for the
entries (StoreMap.object_separation discharges it from footprints). -/
theorem Term.smap_leaf_skip {n : Nat} (r : Width n) (m : Term n .memory)
    (b j : Term n .ptr) (es : Entries n) (al : Nat) :
    Term.ObsEquiv (fun ρ => ∀ k, k < r.bytes →
        es.lookup ρ (SeaM.offset (j.eval ρ).addr k - (b.eval ρ).addr) = none)
      (.wselect r (.smap m b es) j al) (.wselect r m j al) := by
  intro ρ h
  simp only [observe, Term.eval, readWide]
  apply packLE_congr
  intro k hk
  rw [h k hk]

end SeaM.Pointer
