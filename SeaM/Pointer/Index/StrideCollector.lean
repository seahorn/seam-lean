-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Index.StrideNoWrap
import SeaM.Pointer.LeafSplit

/-! # R-STRIDE's ite-leaf walk and gcd coefficient collector

C++ `Rules::strideApartEntry` (sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh:996-1041`)
walks the ite leaves of the read address (at most `maxDecideLeaves`); each leaf
must be a flagged node over the store-map's base `b` with an index. Per leaf it
collects the coefficient of each index term (`std::map<ENode *, mpz_class>`,
strides of one term summed), takes `g = gcd` of the coefficients (`mpz_gcd`,
nonnegative) and `d = o - c - K` (the stored integers), and fails if `g = 0`
or `g ∣ d`. A leaf with `K ≠ 0` must have `K` in the window `[kLo, kHi]` and
records A-NOWRAP.

This file models that walk as executable functions and proves that a success
discharges the external hypotheses of `index_ne_entry_cpp`: the selected leaf
is a node over `b`, `g ∣ integerSum` and `¬ g ∣ o - c - K`. The term identity of
the C++ map key is an abstract `key` whose equal keys have equal values
(`KeySound`: hash-consed terms); the base test is syntactic (`PtrEqSound`). -/
namespace SeaM.Pointer
open SeaM.Premises

/-- Equal keys are one term (C++: one `ENode *`), hence one value. -/
def KeySound {n : Nat} {κ : Type} (key : Term n (.bv n) → κ) : Prop :=
  ∀ x y, key x = key y → ∀ ρ, x.eval ρ = y.eval ρ

/-- The C++ base test `op::ptr::base(l) != b` (hash-consed: equal is identical). -/
def PtrEqSound {n : Nat} (beq : Term n .ptr → Term n .ptr → Bool) : Prop :=
  ∀ a b, beq a b = true → a = b

/-- `coef[x] += s`: a key's entry keeps its first term (any term of that key
has its value). -/
def addCoef {n : Nat} {κ : Type} [DecidableEq κ] (key : Term n (.bv n) → κ)
    (x : Term n (.bv n)) (s : Int) :
    List (κ × Term n (.bv n) × Int) → List (κ × Term n (.bv n) × Int)
  | [] => [(key x, x, s)]
  | (k, r, c) :: l => if key x = k then (k, r, c + s) :: l else (k, r, c) :: addCoef key x s l

/-- The coefficient map of a node's indices. -/
def collectCoef {n : Nat} {κ : Type} [DecidableEq κ] (key : Term n (.bv n) → κ) :
    Indices n → List (κ × Term n (.bv n) × Int)
  | .nil => []
  | .cons x s xs => addCoef key x s (collectCoef key xs)

/-- `mpz_gcd` over the coefficients, from `g = 0`. -/
def coefGcd {n : Nat} {κ : Type} (l : List (κ × Term n (.bv n) × Int)) : Nat :=
  l.foldr (fun e g => Nat.gcd e.2.2.natAbs g) 0

/-- The integer sum of the collected map under a flag's reading. -/
def coefSum {n : Nat} {κ : Type} (f : IndexFlag) (ρ : Environment n) :
    List (κ × Term n (.bv n) × Int) → Int
  | [] => 0
  | (_, r, c) :: l => indexInteger f (r.eval ρ) * c + coefSum f ρ l

/-- Entries keep their key: the stored term has the stored key. -/
def KeyedList {n : Nat} {κ : Type} (key : Term n (.bv n) → κ)
    (l : List (κ × Term n (.bv n) × Int)) : Prop :=
  ∀ e ∈ l, key e.2.1 = e.1

theorem addCoef_keyed {n : Nat} {κ : Type} [DecidableEq κ] (key : Term n (.bv n) → κ)
    (x : Term n (.bv n)) (s : Int) :
    ∀ l, KeyedList key l → KeyedList key (addCoef key x s l)
  | [], _ => by intro e he; simp [addCoef] at he; subst he; rfl
  | (k, r, c) :: l, h => by
    unfold addCoef
    split
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact h (k, r, c) (by simp)
      · exact h e (by simp [he])
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact h (k, r, c) (by simp)
      · exact addCoef_keyed key x s l (fun e he => h e (by simp [he])) e he

theorem collectCoef_keyed {n : Nat} {κ : Type} [DecidableEq κ] (key : Term n (.bv n) → κ) :
    ∀ xs, KeyedList key (collectCoef key xs)
  | .nil => by intro e he; simp [collectCoef] at he
  | .cons x s xs => addCoef_keyed key x s _ (collectCoef_keyed key xs)

theorem addCoef_sum {n : Nat} {κ : Type} [DecidableEq κ] {key : Term n (.bv n) → κ}
    (hk : KeySound key) (f : IndexFlag) (ρ : Environment n) (x : Term n (.bv n)) (s : Int) :
    ∀ l, KeyedList key l →
      coefSum f ρ (addCoef key x s l) = indexInteger f (x.eval ρ) * s + coefSum f ρ l
  | [], _ => by simp [addCoef, coefSum]
  | (k, r, c) :: l, h => by
    unfold addCoef
    split
    · rename_i hx
      have hr : key x = key r := by rw [hx]; exact (h (k, r, c) (by simp)).symm
      simp only [coefSum, hk x r hr ρ, Int.mul_add]
      omega
    · simp only [coefSum]
      rw [addCoef_sum hk f ρ x s l (fun e he => h e (by simp [he]))]
      omega

/-- The collected map has the node's integer index sum (any flag reading). -/
theorem collectCoef_sum {n : Nat} {κ : Type} [DecidableEq κ] {key : Term n (.bv n) → κ}
    (hk : KeySound key) (f : IndexFlag) (ρ : Environment n) :
    ∀ xs : Indices n, coefSum f ρ (collectCoef key xs) = xs.integerSum f ρ
  | .nil => rfl
  | .cons x s xs => by
    simp only [collectCoef, Indices.integerSum]
    rw [addCoef_sum hk f ρ x s _ (collectCoef_keyed key xs), collectCoef_sum hk f ρ xs]

/-- `g` divides every term of the collected sum. -/
theorem coefGcd_dvd_sum {n : Nat} {κ : Type} (f : IndexFlag) (ρ : Environment n) :
    ∀ l : List (κ × Term n (.bv n) × Int), ((coefGcd l : Nat) : Int) ∣ coefSum f ρ l
  | [] => by simp [coefSum]
  | (k, r, c) :: l => by
    simp only [coefGcd, List.foldr_cons, coefSum]
    apply Int.dvd_add
    · apply Int.dvd_mul_of_dvd_right
      exact Int.natAbs_dvd_natAbs.mp (by
        simpa using Nat.gcd_dvd_left c.natAbs (List.foldr (fun e g => Nat.gcd e.2.2.natAbs g) 0 l))
    · have := coefGcd_dvd_sum f ρ l
      exact Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)) this

/-- **The gcd collector is sound**: its `g` divides the node's integer index
sum, for every reading of the flag. -/
theorem collectCoef_gcd_dvd {n : Nat} {κ : Type} [DecidableEq κ] {key : Term n (.bv n) → κ}
    (hk : KeySound key) (f : IndexFlag) (ρ : Environment n) (xs : Indices n) :
    ((coefGcd (collectCoef key xs) : Nat) : Int) ∣ xs.integerSum f ρ := by
  rw [← collectCoef_sum hk f ρ xs]
  exact coefGcd_dvd_sum f ρ _

/-! ## The leaf test and the ite walk -/

/-- No index (C++ `numIndices(l) == 0`). -/
def Indices.isNil {n : Nat} : Indices n → Prop
  | .nil => True
  | .cons .. => False

instance {n : Nat} (xs : Indices n) : Decidable xs.isNil := by
  cases xs <;> simp only [Indices.isNil] <;> infer_instance

/-- One leaf of `strideApartEntry` (`SeaMRules.hh:1017-1036`): `some anoWrap` when it
passes, `anoWrap` iff `K ≠ 0` (it records PremANoWrap). -/
def strideLeaf {n : Nat} {κ : Type} [DecidableEq κ] (key : Term n (.bv n) → κ)
    (beq : Term n .ptr → Term n .ptr → Bool) (b : Term n .ptr) (o kLo kHi : Int) :
    Term n .ptr → Option Bool
  | .index b' xs c k f =>
    if f = .plain ∨ beq b' b = false ∨ xs.isNil then none
    else
      let g : Int := coefGcd (collectCoef key xs)
      let d := o - c - k
      if g = 0 ∨ d % g = 0 then none
      else if k ≠ 0 then
        (if 0 < kLo ∨ k < kLo ∨ kHi < k then none else some true)
      else some false
  | _ => none

/-- The leaves of the ite spine (C++: the stack walk over `ITE`). -/
def ATree.leaves {n : Nat} : ATree n → List (Term n .ptr)
  | .leaf a => [a]
  | .node _ t e => t.leaves ++ e.leaves

theorem ATree.sel_mem {n : Nat} (ρ : Environment n) (T : ATree n) : T.sel ρ ∈ T.leaves := by
  induction T with
  | leaf a => simp [ATree.sel, ATree.leaves]
  | node c t e iht ihe =>
    simp only [ATree.sel, ATree.leaves, List.mem_append]
    split
    · exact Or.inl iht
    · exact Or.inr ihe

/-- C++ `strideApartEntry`: the base's layout numeral `bv`, the object's size,
the entry offset `o` (`numVal`, so `0 ≤ o`); `some anoWrap` when it fires. -/
def strideApartEntry {n : Nat} {κ : Type} [DecidableEq κ] (key : Term n (.bv n) → κ)
    (beq : Term n .ptr → Term n .ptr → Bool) (maxLeaves : Nat) (assumePremises : Bool)
    (b : Term n .ptr) (bv size o : Int) (idx : ATree n) : Option Bool :=
  if bv + o ≥ 2 ^ n then none else
  let kLo := bv + size - 2 ^ n
  let kHi := bv
  let ls := idx.leaves
  if ls.length > maxLeaves then none else
  let rs := ls.map (strideLeaf key beq b o kLo kHi)
  if rs.all Option.isSome then
    let p := rs.any (· == some true)
    if p && !assumePremises then none else some p
  else none

theorem strideLeaf_spec {n : Nat} {κ : Type} [DecidableEq κ] {key : Term n (.bv n) → κ}
    {beq : Term n .ptr → Term n .ptr → Bool} (hk : KeySound key) (hb : PtrEqSound beq)
    {b : Term n .ptr} {o kLo kHi : Int} {l : Term n .ptr}
    (h : (strideLeaf key beq b o kLo kHi l).isSome) :
    ∃ xs c k f g, l = .index b xs c k f ∧ f ≠ .plain ∧ ¬ g ∣ o - c - k ∧
      ∀ ρ, g ∣ xs.integerSum f ρ := by
  unfold strideLeaf at h
  split at h
  · rename_i b' xs c k f
    split at h
    · simp at h
    · rename_i hc
      simp only [not_or, Bool.not_eq_false] at hc
      refine ⟨xs, c, k, f, (coefGcd (collectCoef key xs) : Int), ?_, hc.1, ?_, ?_⟩
      · rw [hb b' b hc.2.1]
      · dsimp only at h
        split at h
        · simp at h
        · rename_i hg
          intro hd
          exact hg (Or.inr (Int.emod_eq_zero_of_dvd hd))
      · intro ρ
        exact collectCoef_gcd_dvd hk f ρ xs
  · simp at h

/-- **R-STRIDE's walk is sound**: if `strideApartEntry` fires, the read address
on every path is not the entry `b + o`. The premises are those of the selected
leaf (the C++ path premise `accessPtrIndexPremise`: its promise P1-P3, and the
integer A-NOWRAP of the access when `K ≠ 0`), LAYOUT (`b`'s address is the
numeral `bv`) and `0 ≤ o` (`numVal`). The K window is not used. -/
theorem strideApartEntry_sound {n : Nat} {κ : Type} [DecidableEq κ]
    {key : Term n (.bv n) → κ} {beq : Term n .ptr → Term n .ptr → Bool}
    (hk : KeySound key) (hb : PtrEqSound beq) {maxLeaves : Nat} {ap : Bool}
    {b : Term n .ptr} {idx : ATree n} {bv size o : Int} {p : Bool}
    (h : strideApartEntry key beq maxLeaves ap b bv size o idx = some p)
    (ho : 0 ≤ o) (ρ : Environment n)
    (hlayout : ((b.eval ρ).addr.toNat : Int) = bv)
    (hprem : ∀ xs c k f, idx.sel ρ = .index b xs c k f →
      IndexPromise b xs c f ρ ∧
      (k ≠ 0 → ∃ (R : Registry n) (S : AccessSet n) (a : Access n),
        ANoWrap R S ∧ S a ∧ IndexAccess R b xs c k f ρ a)) :
    (idx.toTerm.eval ρ).addr ≠ (b.eval ρ).addr + BitVec.ofInt n o := by
  unfold strideApartEntry at h
  split at h
  · simp at h
  rename_i hbo
  dsimp only at h
  split at h
  · simp at h
  split at h
  · rename_i hall
    have hsel := ATree.sel_mem ρ idx
    have hsome := List.all_eq_true.mp hall _ (List.mem_map_of_mem hsel)
    obtain ⟨xs, c, k, f, g, hl, _, hd, hg⟩ := strideLeaf_spec hk hb hsome
    obtain ⟨hp, hnw⟩ := hprem xs c k f hl
    rw [ATree.eval_toTerm, hl]
    have hc : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by push_cast; rfl
    exact index_ne_entry_cpp b xs c k o g f ρ hp ⟨ho, by omega⟩ hnw (hg ρ) hd
  · simp at h

/-- `row.smap-abort-stride` with the walk: the entry `(o, v)` is skipped for the
read at the ite tree `idx` whenever `strideApartEntry` fires. -/
theorem Term.smap_stride_skip_walk {n : Nat} {κ : Type} [DecidableEq κ]
    {key : Term n (.bv n) → κ} {beq : Term n .ptr → Term n .ptr → Bool}
    (hk : KeySound key) (hb : PtrEqSound beq) {maxLeaves : Nat} {ap : Bool}
    (m : Term n .memory) (b : Term n .ptr) (idx : ATree n) {bv size o : Int} {p : Bool}
    (v : Term n (.bv 8)) (tail : Entries n)
    (h : strideApartEntry key beq maxLeaves ap b bv size o idx = some p) (ho : 0 ≤ o) :
    Term.ObsEquiv (fun ρ =>
      ((b.eval ρ).addr.toNat : Int) = bv ∧
      ∀ xs c k f, idx.sel ρ = .index b xs c k f →
        IndexPromise b xs c f ρ ∧
        (k ≠ 0 → ∃ (R : Registry n) (S : AccessSet n) (a : Access n),
          ANoWrap R S ∧ S a ∧ IndexAccess R b xs c k f ρ a))
      (.select (.smap m b (.cons o v tail)) idx.toTerm)
      (.select (.smap m b tail) idx.toTerm) := by
  intro ρ ⟨hl, hprem⟩
  have hne := strideApartEntry_sound hk hb h ho ρ hl hprem
  have hkey : (idx.toTerm.eval ρ).addr - (b.eval ρ).addr ≠ BitVec.ofInt n o := by
    intro hk'
    apply hne
    have h := BitVec.sub_eq_iff_eq_add.mp hk'
    simpa [BitVec.add_comm] using h
  simp [observe, Term.eval, Entries.lookup, hkey]

end SeaM.Pointer
