-- SPDX-FileCopyrightText: 2026 The seam-lean Authors
-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import SeaM.Pointer.Decide.Matchers
import SeaM.Pointer.Congruence

/-! # `sameAddr`: the canonical forms and the erased compare

C++ `Rules::sameAddr` (sea-mlir cfe9cc3, `include/sea/Expr/SeaMRules.hh:676-702`)
answers "same address" when

1. the two terms are one hash-consed node (`a == b`);
2. their canonical forms are one node (`canon(a) == canon(b)`, `:716-757`);
3. their erased forms are one node (`cmpErase(a) == cmpErase(b)`: the
   `PtrIndexExpander` expansion with its normalization, `:691-696`).

`canon` (`:716-757`) rebuilds a term bottom-up and replaces every node, at any
depth, by `canonNode` (`:802-827`), every bvadd by `canonSum` (`:766-793`).
`canonNode`, with the C++ integer arithmetic:

* `c = constant(e) + byteOffset(e)` (integers);
* a base that is a node (canonical: unflagged, `K = 0`) is merged: its pairs are
  taken, `c += constant(b)` (its `K` is not read), the base is its base;
* each index `x` with stride `s`: `st = s mod 2^n`; a numeral `x` adds
  `st * numVal(x)` (unsigned) to `c`; else the pair `(x, st)` is kept if `st != 0`;
* `c = c mod 2^n`; no pair and `c = 0`: the base; else the unflagged node with
  the pairs sorted by `(id(x), st)` and `K = 0`.

Modelled here: `canon` (`Term.canon`) with `canonNode`, proved value-preserving
on observations (`Term.canon_obs`); the C++ reliance on `K = 0` of a canonical
base is an invariant of `canon` (`Term.canon_canonical`), and the control
`SeaM.Pointer.CanonExamples.merge_needs_kzero` shows it is needed.

`canonSum` is not reachable on `Term`: it fires on a bvadd one of whose kids
is a registered base or a node, both pointers, and a `Term` bvadd has
bit-vector kids only (a pointer is observed through a marker, which canonSum
does not see through). The C++ builds such sums as the flat form of a node
(`flat`, `:638-650`), a pointer-valued bvadd that `Term` does not have; that
is outside this model, as in `SeaM.Pointer.cancelDiff`.

The equality tests are `DecidableEq` instances, taken as parameters (hash-consed
`Expr == Expr` is structural equality; `Term` has no derivable instance because
of `concat`'s width index). The normalizer that runs on the erased form is an
abstract value-preserving map (`NormSound`), the obligation of the bit-vector
rules it runs (`bv.ac`, `sumOf`). The C++ leaves a term without pointer
operators unerased (`PtrIndexExpander::has`, `ExprOpPtr.hh:642-657`); such a
term has no marker, so its erasure is the same term. -/
namespace SeaM.Pointer

/-! ## Index pairs as lists -/

/-- The pairs of an index list, in order. -/
def Indices.toList {n : Nat} : Indices n → List (Term n (.bv n) × Int)
  | .nil => []
  | .cons x s xs => (x, s) :: xs.toList

/-- An index list from pairs. -/
def Indices.ofList {n : Nat} : List (Term n (.bv n) × Int) → Indices n
  | [] => .nil
  | (x, s) :: l => .cons x s (Indices.ofList l)

/-- `Σ x * s` over pairs (mod `2^n`). -/
def pairSum {n : Nat} (ρ : Environment n) : List (Term n (.bv n) × Int) → Address n
  | [] => 0
  | (x, s) :: l => x.eval ρ * BitVec.ofInt n s + pairSum ρ l

theorem pairSum_toList {n : Nat} (ρ : Environment n) :
    ∀ xs : Indices n, pairSum ρ xs.toList = xs.eval ρ
  | .nil => rfl
  | .cons x s xs => by simp only [Indices.toList, pairSum, Indices.eval, pairSum_toList ρ xs]

theorem eval_ofList {n : Nat} (ρ : Environment n) :
    ∀ l : List (Term n (.bv n) × Int), (Indices.ofList l).eval ρ = pairSum ρ l
  | [] => rfl
  | (x, s) :: l => by simp only [Indices.ofList, pairSum, Indices.eval, eval_ofList ρ l]

theorem pairSum_append {n : Nat} (ρ : Environment n) (l r : List (Term n (.bv n) × Int)) :
    pairSum ρ (l ++ r) = pairSum ρ l + pairSum ρ r := by
  induction l with
  | nil => simp [pairSum]
  | cons p l ih =>
    obtain ⟨x, s⟩ := p
    simp only [List.cons_append, pairSum, ih, BitVec.add_assoc]

theorem pairSum_perm {n : Nat} (ρ : Environment n) {l l' : List (Term n (.bv n) × Int)}
    (h : l.Perm l') : pairSum ρ l = pairSum ρ l' := by
  induction h with
  | nil => rfl
  | cons p _ ih => obtain ⟨x, s⟩ := p; simp only [pairSum, ih]
  | swap p q l =>
    obtain ⟨x, s⟩ := p; obtain ⟨y, t⟩ := q
    simp only [pairSum]; ac_rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## `canonNode` -/

/-- The C++ pair order (`SeaMRules.hh:820-824`): by the index's node id, then by
the stride. `key` is the id (`Expr::getId`). -/
def pairLe {n : Nat} (key : Term n (.bv n) → Nat) (a b : Term n (.bv n) × Int) : Bool :=
  key a.1 < key b.1 || (key a.1 == key b.1 && decide (a.2 ≤ b.2))

/-- One index of `canonNode`'s loop (`SeaMRules.hh:809-817`): `st = s mod 2^n`; a
numeral index adds `st * numVal(x)` to `c`; another index is kept if `st != 0`. -/
def canonStep (n : Nat) (acc : List (Term n (.bv n) × Int) × Int)
    (p : Term n (.bv n) × Int) : List (Term n (.bv n) × Int) × Int :=
  let st := p.2 % 2 ^ n
  match numeralOf 0 p.1 with
  | some v => (acc.1, acc.2 + st * v)
  | none => if st = 0 then acc else (acc.1 ++ [(p.1, st)], acc.2)

/-- The base, the inherited pairs and the starting `c` (`SeaMRules.hh:802-808`):
`c = constant(e) + byteOffset(e)`; a node base gives its pairs and its constant
(not its `K`: zero on a canonical node) and its own base. -/
def canonStart {n : Nat} (b : Term n .ptr) (c k : Int) :
    Term n .ptr × List (Term n (.bv n) × Int) × Int :=
  match b with
  | .index b' ys c' _ _ => (b', ys.toList, c + k + c')
  | b => (b, [], c + k)

/-- C++ `canonNode` (`SeaMRules.hh:802-827`) on a node whose kids are canonical. -/
def canonNode {n : Nat} (key : Term n (.bv n) → Nat) (b : Term n .ptr) (xs : Indices n)
    (c k : Int) : Term n .ptr :=
  let s := canonStart b c k
  let r := xs.toList.foldl (canonStep n) (s.2.1, s.2.2)
  let c' := r.2 % 2 ^ n
  if r.1.isEmpty ∧ c' = 0 then s.1
  else .index s.1 (Indices.ofList (r.1.mergeSort (pairLe key))) c' 0 .plain

mutual
/-- C++ `canon` (`SeaMRules.hh:716-757`): every node, at any depth, by
`canonNode` over canonical kids; every other operator rebuilt over canonical
kids (a bvadd stays one: `canonSum` does not fire on a `Term`, see the header). -/
def Term.canon {n : Nat} (key : Term n (.bv n) → Nat) : {s : PTy} → Term n s → Term n s
  | _, .var s name => .var s name
  | _, .bool b => .bool b
  | _, .bv v => .bv v
  | _, .ite c t e => .ite (c.canon key) (t.canon key) (e.canon key)
  | _, .eq a b => .eq (a.canon key) (b.canon key)
  | _, .ult a b => .ult (a.canon key) (b.canon key)
  | _, .add a b => .add (a.canon key) (b.canon key)
  | _, .sub a b => .sub (a.canon key) (b.canon key)
  | _, .mul a b => .mul (a.canon key) (b.canon key)
  | _, .udiv a b => .udiv (a.canon key) (b.canon key)
  | _, .sdiv a b => .sdiv (a.canon key) (b.canon key)
  | _, .urem a b => .urem (a.canon key) (b.canon key)
  | _, .srem a b => .srem (a.canon key) (b.canon key)
  | _, .bvAnd a b => .bvAnd (a.canon key) (b.canon key)
  | _, .bvOr a b => .bvOr (a.canon key) (b.canon key)
  | _, .bvXor a b => .bvXor (a.canon key) (b.canon key)
  | _, .shl a b => .shl (a.canon key) (b.canon key)
  | _, .lshr a b => .lshr (a.canon key) (b.canon key)
  | _, .ashr a b => .ashr (a.canon key) (b.canon key)
  | _, .sext k v => .sext k (v.canon key)
  | _, .zext k v => .zext k (v.canon key)
  | _, .ne a b => .ne (a.canon key) (b.canon key)
  | _, .ule a b => .ule (a.canon key) (b.canon key)
  | _, .ugt a b => .ugt (a.canon key) (b.canon key)
  | _, .uge a b => .uge (a.canon key) (b.canon key)
  | _, .slt a b => .slt (a.canon key) (b.canon key)
  | _, .sle a b => .sle (a.canon key) (b.canon key)
  | _, .sgt a b => .sgt (a.canon key) (b.canon key)
  | _, .sge a b => .sge (a.canon key) (b.canon key)
  | _, .umulNoOverflow a b => .umulNoOverflow (a.canon key) (b.canon key)
  | _, .smulNoOverflow a b => .smulNoOverflow (a.canon key) (b.canon key)
  | _, .smulNoUnderflow a b => .smulNoUnderflow (a.canon key) (b.canon key)
  | _, .boolNot a => .boolNot (a.canon key)
  | _, .boolAnd a b => .boolAnd (a.canon key) (b.canon key)
  | _, .boolOr a b => .boolOr (a.canon key) (b.canon key)
  | _, .boolImpl a b => .boolImpl (a.canon key) (b.canon key)
  | _, .boolEq a b => .boolEq (a.canon key) (b.canon key)
  | _, .boolNe a b => .boolNe (a.canon key) (b.canon key)
  | _, .extract start len v => .extract start len (v.canon key)
  | _, .concat a b => .concat (a.canon key) (b.canon key)
  | _, .cast h v => .cast h (v.canon key)
  | _, .addr p => .addr (p.canon key)
  | _, .toInt p => .toInt (p.canon key)
  | _, .toBits p => .toBits (p.canon key)
  | _, .fromInt v => .fromInt (v.canon key)
  | _, .fromBits v => .fromBits (v.canon key)
  | _, .ptrEq p q => .ptrEq (p.canon key) (q.canon key)
  | _, .unitOverlap p q => .unitOverlap (p.canon key) (q.canon key)
  | _, .diff p q => .diff (p.canon key) (q.canon key)
  | _, .index b xs c k _ => canonNode key (b.canon key) (xs.canon key) c k
  | _, .offset xs c k => .offset (xs.canon key) c k
  | _, .constMem v => .constMem (v.canon key)
  | _, .select m a => .select (m.canon key) (a.canon key)
  | _, .store m a v => .store (m.canon key) (a.canon key) (v.canon key)
  | _, .mset m d l v => .mset (m.canon key) (d.canon key) (l.canon key) (v.canon key)
  | _, .mcopy md ms d src l =>
      .mcopy (md.canon key) (ms.canon key) (d.canon key) (src.canon key) (l.canon key)
  | _, .mhavoc m h d l => .mhavoc (m.canon key) (h.canon key) (d.canon key) (l.canon key)
  | _, .mfill m d data => .mfill (m.canon key) (d.canon key) data
  | _, .smap m b es => .smap (m.canon key) (b.canon key) (es.canon key)
  | _, .wselect w m a al => .wselect w (m.canon key) (a.canon key) al
  | _, .wstore w m a v al => .wstore w (m.canon key) (a.canon key) (v.canon key) al
/-- `canon` over the entries of a store map. -/
def Entries.canon {n : Nat} (key : Term n (.bv n) → Nat) : Entries n → Entries n
  | .nil => .nil
  | .cons off v es => .cons off (v.canon key) (es.canon key)
/-- `canon` over an index list (the strides are terminals). -/
def Indices.canon {n : Nat} (key : Term n (.bv n) → Nat) : Indices n → Indices n
  | .nil => .nil
  | .cons x s xs => .cons (x.canon key) s (xs.canon key)
end

/-! ## The invariant: canonical nodes have `K = 0` and a base that is no node -/

/-- What `canonNode` relies on of its base (`SeaMRules.hh:804`, "canonical:
unflagged, K = 0"): a node has `K = 0` and a base that is not a node. -/
def Canonical {n : Nat} : Term n .ptr → Prop
  | .index b _ _ k _ => k = 0 ∧ b.isNode = false
  | _ => True

theorem canonStart_base {n : Nat} {b : Term n .ptr} (hb : Canonical b) (c k : Int) :
    (canonStart b c k).1.isNode = false := by
  cases b <;> simp_all [canonStart, Canonical, Term.isNode]

theorem canonStart_canonical {n : Nat} {b : Term n .ptr} (hb : Canonical b) (c k : Int) :
    Canonical (canonStart b c k).1 := by
  have h := canonStart_base hb c k
  revert h
  generalize (canonStart b c k).1 = t
  intro h
  cases t <;> simp_all [Canonical, Term.isNode]

theorem canonNode_canonical {n : Nat} (key : Term n (.bv n) → Nat) {b : Term n .ptr}
    (hb : Canonical b) (xs : Indices n) (c k : Int) : Canonical (canonNode key b xs c k) := by
  unfold canonNode
  dsimp only
  split
  · exact canonStart_canonical hb c k
  · exact ⟨rfl, canonStart_base hb c k⟩

/-- **The output of `canon` is canonical** (what `canonNode` assumes of a node base). -/
theorem Term.canon_canonical {n : Nat} (key : Term n (.bv n) → Nat) :
    ∀ t : Term n .ptr, Canonical (t.canon key)
  | .index b xs c k _ => by
      simp only [Term.canon]
      exact canonNode_canonical key (Term.canon_canonical key b) _ c k
  | .var _ _ | .ite _ _ _ | .fromInt _ | .fromBits _ => by simp [Term.canon, Canonical]

/-! ## `canonNode` preserves the address -/

theorem numeral_index_eval {n : Nat} (ρ : Environment n) {x : Term n (.bv n)} {v : Nat}
    (h : numeralOf 0 x = some v) : x.eval ρ = BitVec.ofNat n v := by
  have := numeralOf_sound ρ 0 x h
  simpa [addrOf, BitVec.setWidth_eq] using this

theorem canonStep_one {n : Nat} (ρ : Environment n) (acc : List (Term n (.bv n) × Int) × Int)
    (p : Term n (.bv n) × Int) :
    pairSum ρ (canonStep n acc p).1 + BitVec.ofInt n (canonStep n acc p).2 =
      pairSum ρ acc.1 + BitVec.ofInt n acc.2 + p.1.eval ρ * BitVec.ofInt n p.2 := by
  obtain ⟨ps, c⟩ := acc
  obtain ⟨x, s⟩ := p
  unfold canonStep
  dsimp only
  split
  · rename_i v hv
    simp only [numeral_index_eval ρ hv, BitVec.ofInt_add, BitVec.ofInt_mul,
      ofInt_emod_pow2, BitVec.ofInt_natCast]
    rw [BitVec.mul_comm (BitVec.ofInt n s)]
    ac_rfl
  · split
    · rename_i hs
      have h0 : x.eval ρ * BitVec.ofInt n s = 0 := by
        rw [← ofInt_emod_pow2 s, hs]; simp
      simp [h0]
    · simp only [pairSum_append, pairSum, ofInt_emod_pow2]
      ac_rfl

theorem canonStep_sum {n : Nat} (ρ : Environment n) :
    ∀ (l : List (Term n (.bv n) × Int)) (acc : List (Term n (.bv n) × Int) × Int),
      pairSum ρ (l.foldl (canonStep n) acc).1 + BitVec.ofInt n (l.foldl (canonStep n) acc).2 =
        pairSum ρ acc.1 + BitVec.ofInt n acc.2 + pairSum ρ l
  | [], acc => by simp [pairSum]
  | (x, s) :: l, acc => by
    simp only [List.foldl_cons]
    rw [canonStep_sum ρ l _, canonStep_one]
    simp only [pairSum]
    ac_rfl

theorem canonStart_addr {n : Nat} (ρ : Environment n) {b : Term n .ptr} (hb : Canonical b)
    (c k : Int) :
    ((canonStart b c k).1.eval ρ).addr + pairSum ρ (canonStart b c k).2.1 +
        BitVec.ofInt n (canonStart b c k).2.2 =
      (b.eval ρ).addr + BitVec.ofInt n c + BitVec.ofInt n k := by
  unfold canonStart
  split
  · rename_i b' ys c' k' fl
    obtain ⟨hk, _⟩ := hb
    subst hk
    simp only [Term.eval, Value.addr_add, pairSum_toList, BitVec.ofInt_add]
    simp only [BitVec.ofInt_ofNat, BitVec.add_zero]
    ac_rfl
  · simp [pairSum, BitVec.ofInt_add, BitVec.add_assoc]

/-- **`canonNode` has the node's address** when its base is canonical. -/
theorem canonNode_addr {n : Nat} (key : Term n (.bv n) → Nat) (ρ : Environment n)
    {b : Term n .ptr} (hb : Canonical b) (xs : Indices n) (c k : Int) :
    ((canonNode key b xs c k).eval ρ).addr =
      (b.eval ρ).addr + (xs.eval ρ + BitVec.ofInt n c + BitVec.ofInt n k) := by
  have hs := canonStep_sum ρ xs.toList ((canonStart b c k).2.1, (canonStart b c k).2.2)
  rw [pairSum_toList] at hs
  have hst := canonStart_addr ρ hb c k
  unfold canonNode
  dsimp only
  generalize (canonStart b c k) = S at hs hst
  obtain ⟨b0, ps, c0⟩ := S
  dsimp only at hs hst ⊢
  generalize xs.toList.foldl (canonStep n) (ps, c0) = R at hs ⊢
  obtain ⟨qs, c1⟩ := R
  dsimp only at hs ⊢
  have total : (b0.eval ρ).addr + (pairSum ρ qs + BitVec.ofInt n (c1 % 2 ^ n)) =
      (b.eval ρ).addr + (xs.eval ρ + BitVec.ofInt n c + BitVec.ofInt n k) := by
    rw [ofInt_emod_pow2, hs]
    have e1 : (b0.eval ρ).addr + (pairSum ρ ps + BitVec.ofInt n c0 + xs.eval ρ) =
        ((b0.eval ρ).addr + pairSum ρ ps + BitVec.ofInt n c0) + xs.eval ρ := by ac_rfl
    rw [e1, hst]
    ac_rfl
  split
  · rename_i h
    obtain ⟨he, hc⟩ := h
    rw [← total, List.isEmpty_iff.mp he, hc]
    simp [pairSum]
  · simp only [Term.eval, Value.addr_add, eval_ofList, BitVec.ofInt_ofNat, BitVec.add_zero]
    rw [← total, pairSum_perm ρ (List.mergeSort_perm _ _)]

/-! ## `canon` preserves observations -/

theorem canonNode_obs {n : Nat} (key : Term n (.bv n) → Nat) {b b' : Term n .ptr}
    {xs xs' : Indices n} (hb' : Canonical b') (hb : Term.ObsEquiv (fun _ => True) b' b)
    (hxs : Indices.ObsEquiv (fun _ => True) xs' xs) (c k : Int) (fl : IndexFlag) :
    Term.ObsEquiv (fun _ => True) (canonNode key b' xs' c k) (.index b xs c k fl) := by
  intro ρ _
  have h1 := hb ρ trivial
  simp only [observe] at h1
  simp only [observe, canonNode_addr key ρ hb' xs' c k, Term.eval, Value.addr_add, h1,
    hxs ρ trivial]

mutual
/-- **`canon` preserves every observation** (the address of a pointer, the
value of any other sort). -/
theorem Term.canon_obs {n : Nat} (key : Term n (.bv n) → Nat) :
    {s : PTy} → (t : Term n s) → Term.ObsEquiv (fun _ => True) (t.canon key) t
  | _, .var _ _ => Term.ObsEquiv.refl _ _
  | _, .bool _ => Term.ObsEquiv.refl _ _
  | _, .bv _ => Term.ObsEquiv.refl _ _
  | _, .ite c t e => Term.ObsEquiv.ite_congr (Term.canon_obs key c) (Term.canon_obs key t)
      (Term.canon_obs key e)
  | _, .eq a b => Term.ObsEquiv.eq_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .ult a b => Term.ObsEquiv.ult_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .add a b => Term.ObsEquiv.add_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .sub a b => Term.ObsEquiv.sub_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .mul a b => Term.ObsEquiv.mul_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .udiv a b => Term.ObsEquiv.udiv_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .sdiv a b => Term.ObsEquiv.sdiv_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .urem a b => Term.ObsEquiv.urem_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .srem a b => Term.ObsEquiv.srem_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .bvAnd a b => Term.ObsEquiv.bvAnd_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .bvOr a b => Term.ObsEquiv.bvOr_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .bvXor a b => Term.ObsEquiv.bvXor_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .shl a b => Term.ObsEquiv.shl_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .lshr a b => Term.ObsEquiv.lshr_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .ashr a b => Term.ObsEquiv.ashr_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .sext k v => Term.ObsEquiv.sext_congr k (Term.canon_obs key v)
  | _, .zext k v => Term.ObsEquiv.zext_congr k (Term.canon_obs key v)
  | _, .ne a b => Term.ObsEquiv.ne_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .ule a b => Term.ObsEquiv.ule_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .ugt a b => Term.ObsEquiv.ugt_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .uge a b => Term.ObsEquiv.uge_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .slt a b => Term.ObsEquiv.slt_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .sle a b => Term.ObsEquiv.sle_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .sgt a b => Term.ObsEquiv.sgt_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .sge a b => Term.ObsEquiv.sge_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .umulNoOverflow a b => Term.ObsEquiv.umulNoOverflow_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .smulNoOverflow a b => Term.ObsEquiv.smulNoOverflow_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .smulNoUnderflow a b => Term.ObsEquiv.smulNoUnderflow_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .boolNot a => Term.ObsEquiv.boolNot_congr (Term.canon_obs key a)
  | _, .boolAnd a b => Term.ObsEquiv.boolAnd_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .boolOr a b => Term.ObsEquiv.boolOr_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .boolImpl a b => Term.ObsEquiv.boolImpl_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .boolEq a b => Term.ObsEquiv.boolEq_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .boolNe a b => Term.ObsEquiv.boolNe_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .extract start len v => Term.ObsEquiv.extract_congr start len (Term.canon_obs key v)
  | _, .concat a b => Term.ObsEquiv.concat_congr (Term.canon_obs key a) (Term.canon_obs key b)
  | _, .cast h v => Term.ObsEquiv.cast_congr h (Term.canon_obs key v)
  | _, .addr p => Term.ObsEquiv.addr_congr (Term.canon_obs key p)
  | _, .toInt p => Term.ObsEquiv.toInt_congr (Term.canon_obs key p)
  | _, .toBits p => Term.ObsEquiv.toBits_congr (Term.canon_obs key p)
  | _, .fromInt v => Term.ObsEquiv.fromInt_congr (Term.canon_obs key v)
  | _, .fromBits v => Term.ObsEquiv.fromBits_congr (Term.canon_obs key v)
  | _, .ptrEq p q => Term.ObsEquiv.ptrEq_congr (Term.canon_obs key p) (Term.canon_obs key q)
  | _, .unitOverlap p q =>
      Term.ObsEquiv.unitOverlap_congr (Term.canon_obs key p) (Term.canon_obs key q)
  | _, .diff p q => Term.ObsEquiv.diff_congr (Term.canon_obs key p) (Term.canon_obs key q)
  | _, .index b xs c k fl =>
      canonNode_obs key (Term.canon_canonical key b) (Term.canon_obs key b)
        (Indices.canon_obs key xs) c k fl
  | _, .offset xs c k => Term.ObsEquiv.offset_congr c k (Indices.canon_obs key xs)
  | _, .constMem v => Term.ObsEquiv.constMem_congr (Term.canon_obs key v)
  | _, .select m a => Term.ObsEquiv.select_congr (Term.canon_obs key m) (Term.canon_obs key a)
  | _, .store m a v => Term.ObsEquiv.store_congr (Term.canon_obs key m) (Term.canon_obs key a)
      (Term.canon_obs key v)
  | _, .mset m d l v => Term.ObsEquiv.mset_congr (Term.canon_obs key m) (Term.canon_obs key d)
      (Term.canon_obs key l) (Term.canon_obs key v)
  | _, .mcopy md ms d src l => Term.ObsEquiv.mcopy_congr (Term.canon_obs key md)
      (Term.canon_obs key ms) (Term.canon_obs key d) (Term.canon_obs key src)
      (Term.canon_obs key l)
  | _, .mhavoc m h d l => Term.ObsEquiv.mhavoc_congr (Term.canon_obs key m)
      (Term.canon_obs key h) (Term.canon_obs key d) (Term.canon_obs key l)
  | _, .mfill m d data => Term.ObsEquiv.mfill_congr (Term.canon_obs key m)
      (Term.canon_obs key d) data
  | _, .smap m b es => Term.ObsEquiv.smap_congr (Term.canon_obs key m) (Term.canon_obs key b)
      (Entries.canon_obs key es)
  | _, .wselect w m a al => Term.ObsEquiv.wselect_congr w al (Term.canon_obs key m)
      (Term.canon_obs key a)
  | _, .wstore w m a v al => Term.ObsEquiv.wstore_congr w al (Term.canon_obs key m)
      (Term.canon_obs key a) (Term.canon_obs key v)
theorem Entries.canon_obs {n : Nat} (key : Term n (.bv n) → Nat) :
    (es : Entries n) → Entries.ObsEquiv (fun _ => True) (es.canon key) es
  | .nil => Entries.ObsEquiv.nil _
  | .cons off v es => Entries.ObsEquiv.cons off (Term.canon_obs key v) (Entries.canon_obs key es)
theorem Indices.canon_obs {n : Nat} (key : Term n (.bv n) → Nat) :
    (xs : Indices n) → Indices.ObsEquiv (fun _ => True) (xs.canon key) xs
  | .nil => Indices.ObsEquiv.nil _
  | .cons x s xs => Indices.ObsEquiv.cons s (Term.canon_obs key x) (Indices.canon_obs key xs)
end

/-! ## `sameAddr` -/

/-- The normalizer run on the erased forms preserves values (`bv.ac`, `sumOf`). -/
def NormSound {n : Nat} (norm : MapExpr n (.bv n) → MapExpr n (.bv n)) : Prop :=
  ∀ e σ, (norm e).eval σ = e.eval σ

/-- C++ `sameAddr` (`SeaMRules.hh:676-702`): the same term, the same canonical
form, or the same normalized erased form. -/
def sameAddr {n : Nat} [∀ s, DecidableEq (Term n s)] [DecidableEq (MapExpr n (.bv n))]
    (key : Term n (.bv n) → Nat) (norm : MapExpr n (.bv n) → MapExpr n (.bv n))
    (a b : Term n .ptr) : Bool :=
  decide (a = b) || decide (a.canon key = b.canon key) || decide (norm a.erase = norm b.erase)

/-- **`SameSound` is discharged**: `sameAddr` answers "same" only for equal
addresses, given a value-preserving normalizer of the erased forms. -/
theorem sameAddr_sound {n : Nat} [∀ s, DecidableEq (Term n s)] [DecidableEq (MapExpr n (.bv n))]
    (key : Term n (.bv n) → Nat) {norm : MapExpr n (.bv n) → MapExpr n (.bv n)}
    (hn : NormSound norm) : SameSound (sameAddr key norm) := by
  intro a b h ρ
  simp only [sameAddr, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · rw [h]
  · have ha := Term.canon_obs key a ρ trivial
    have hb := Term.canon_obs key b ρ trivial
    simp only [observe] at ha hb
    rw [← ha, ← hb, h]
  · have ha := Term.erase_correct a ρ (eraseEnv ρ) (eraseEnv_related ρ)
    have hb := Term.erase_correct b ρ (eraseEnv ρ) (eraseEnv_related ρ)
    simp only [observe] at ha hb
    rw [← ha, ← hb, ← hn a.erase, ← hn b.erase, h]

/-- `mem.in-exact` with the modelled `sameAddr`: no `SameSound` hypothesis. -/
theorem offsetDiffExact_sameAddr_sound {n : Nat} [∀ s, DecidableEq (Term n s)]
    [DecidableEq (MapExpr n (.bv n))] {key : Term n (.bv n) → Nat}
    {norm : MapExpr n (.bv n) → MapExpr n (.bv n)} (hn : NormSound norm)
    {beq : Atom n → Atom n → Bool} {ac : Term n (.bv n) → Term n (.bv n)}
    (hb : AtomEq beq) (hac : ValuePreserving ac) {fuel : Nat} {j d : Term n .ptr} {k : Int}
    (h : offsetDiffExact (sameAddr key norm) beq ac fuel j d = some k) (ρ : Environment n) :
    (j.eval ρ).addr - (d.eval ρ).addr = BitVec.ofInt n k :=
  offsetDiffExact_sound (sameAddr_sound key hn) hb hac h ρ

/-- `mem.in-exact`, In, with the modelled `sameAddr`. -/
theorem decideIn_exact_in_sameAddr {n : Nat} [∀ s, DecidableEq (Term n s)]
    [DecidableEq (MapExpr n (.bv n))] {key : Term n (.bv n) → Nat}
    {norm : MapExpr n (.bv n) → MapExpr n (.bv n)} (hn : NormSound norm)
    {beq : Atom n → Atom n → Bool} {ac : Term n (.bv n) → Term n (.bv n)}
    (hb : AtomEq beq) (hac : ValuePreserving ac) {fuel : Nat}
    {j d : Term n .ptr} {len : Term n (.bv n)} {k nlo nhi : Int} {span : Nat}
    (h : offsetDiffExact (sameAddr key norm) beq ac fuel j d = some k)
    (hc : circular k (k + (span - 1 : Nat)) nlo nhi n = 1) (ρ : Environment n)
    (hlen : nlo ≤ ((len.eval ρ).toNat : Int) ∧ ((len.eval ρ).toNat : Int) ≤ nhi)
    (t : Nat) (ht : t < span) :
    inRange (d.eval ρ).addr (len.eval ρ) ((j.eval ρ).addr + BitVec.ofNat n t) :=
  decideIn_exact_in (sameAddr_sound key hn) hb hac h hc ρ hlen t ht

/-- `mem.in-exact`, Out, with the modelled `sameAddr`. -/
theorem decideIn_exact_out_sameAddr {n : Nat} [∀ s, DecidableEq (Term n s)]
    [DecidableEq (MapExpr n (.bv n))] {key : Term n (.bv n) → Nat}
    {norm : MapExpr n (.bv n) → MapExpr n (.bv n)} (hn : NormSound norm)
    {beq : Atom n → Atom n → Bool} {ac : Term n (.bv n) → Term n (.bv n)}
    (hb : AtomEq beq) (hac : ValuePreserving ac) {fuel : Nat}
    {j d : Term n .ptr} {len : Term n (.bv n)} {k nlo nhi : Int} {span : Nat}
    (h : offsetDiffExact (sameAddr key norm) beq ac fuel j d = some k)
    (hc : circular k (k + (span - 1 : Nat)) nlo nhi n = 2) (ρ : Environment n)
    (hlen : nlo ≤ ((len.eval ρ).toNat : Int) ∧ ((len.eval ρ).toNat : Int) ≤ nhi)
    (t : Nat) (ht : t < span) :
    ¬ inRange (d.eval ρ).addr (len.eval ρ) ((j.eval ρ).addr + BitVec.ofNat n t) :=
  decideIn_exact_out (sameAddr_sound key hn) hb hac h hc ρ hlen t ht

/-- `cmp.refl` / `cmp.refl-erase` on a program or ROW compare: `sameAddr` says
same, so `ptr.eq` is true. -/
theorem Term.ptrEq_sameAddr {n : Nat} [∀ s, DecidableEq (Term n s)]
    [DecidableEq (MapExpr n (.bv n))] (key : Term n (.bv n) → Nat)
    {norm : MapExpr n (.bv n) → MapExpr n (.bv n)} (hn : NormSound norm)
    {a b : Term n .ptr} (h : sameAddr key norm a b = true) :
    Term.ObsEquiv (fun _ => True) (.ptrEq a b) (.bool true) := by
  intro ρ _
  simp [observe, Term.eval, Pointer.ptrEq, sameAddr_sound key hn a b h ρ]

end SeaM.Pointer
