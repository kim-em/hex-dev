/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Install.Order

@[expose] public section

/-! The installation plan as two folds, its word encoding, and the scan.

`planWith_eq` rewrites the valid-geometry plan as a fold of `scanStep` over the
positions followed by a fold of `groupStep` over the sorted distinct LCMs.
`read_encode` reads u32 words back through `Packed.read`. `scanInv_fold` gives
the scan's outputs: per-position flags, increasing product positions, the LCM
slot table, distinct LCMs in first-occurrence order, their representatives
(first product pair, else first position), whether each group has a product
pair, the duplicate count and the first retiring position. -/

open Hex.Groebner.Native.Install

namespace HexGroebnerTheory.Refines.Install

/-! The plan as two folds. -/

/-- Exponent row of an arena identifier, as the plan reads it. -/
def row (arena : ByteArray) (width arity id : Nat) : Array Nat :=
  (Array.range arity).map fun i => exponent arena width arity id i

/-- Componentwise maximum of two exponent rows. -/
def lcmVec (arity : Nat) (a b : Array Nat) : Array Nat :=
  (Array.range arity).map fun i => max a[i]! b[i]!

/-- Disjoint supports. -/
def coprime (arity : Nat) (a b : Array Nat) : Bool :=
  (Array.range arity).all fun i => a[i]! == 0 || b[i]! == 0

/-- Scan state: flags, products, LCM slots, distinct LCMs, representatives,
representative product bits, duplicate count, first retirement. -/
abbrev Scan := ByteArray × ByteArray × Std.HashMap (Array Nat) Nat × Array (Array Nat) ×
  Array Nat × Array Bool × Nat × Nat

/-- One position of the scan. -/
def scanStep (n p : Nat) (lcm : Array Nat) (product divided : Bool) (s : Scan) : Scan :=
  let retire := if (divided && s.2.2.2.2.2.2.2 == n) = true then p else s.2.2.2.2.2.2.2
  let products := if product = true then push32 s.2.1 p else s.2.1
  let flag : Nat := (if product = true then 1 else 0) + if divided = true then 4 else 0
  match s.2.2.1[lcm]? with
  | none => (s.1.push flag.toUInt8, products, s.2.2.1.insert lcm s.2.2.2.2.1.size,
      s.2.2.2.1.push lcm, s.2.2.2.2.1.push p, s.2.2.2.2.2.1.push product, s.2.2.2.2.2.2.1, retire)
  | some g =>
    let old := s.2.2.2.2.2.1[g]!
    let dup := (!product || !old) = true
    let flag := if dup then flag + 2 else flag
    let reps := if (product && !old) = true then s.2.2.2.2.1.set! g p else s.2.2.2.2.1
    let repProduct := if (product && !old) = true then s.2.2.2.2.2.1.set! g true else s.2.2.2.2.2.1
    (s.1.push flag.toUInt8, products, s.2.2.1, s.2.2.2.1, reps, repProduct,
      if dup then s.2.2.2.2.2.2.1 + 1 else s.2.2.2.2.2.2.1, retire)

/-- One distinct LCM of the group pass: state is the minimal list and the groups. -/
def groupStep (vectors : Array (Array Nat)) (reps : Array Nat) (repProduct : Array Bool) (g : Nat)
    (s : Array Nat × ByteArray) : Array Nat × ByteArray :=
  let tested := (s.1.findIdx? fun h => divides vectors[h]! vectors[g]!).getD s.1.size
  let dominated := tested < s.1.size
  (if (!decide dominated) = true then s.1.push g else s.1,
    push32 (push32 (push32 s.2 reps[g]!) tested)
      ((if repProduct[g]! = true then 1 else 0) + if dominated then 2 else 0))

theorem forIn_eq_foldl {α β : Type} (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (g : α → β → β) (h : ∀ a b, f a b = pure (.yield (g a b))) :
    forIn l init f = pure (l.foldl (fun b a => g a b) init) := by
  rw [show f = fun a b => pure (.yield (g a b)) from funext fun a => funext fun b => h a b]
  exact List.forIn_pure_yield_eq_foldl _ _

/-- Valid plan geometry: the condition under which `planWith` has status 1. -/
def Valid (width arity count new : Nat) (arena : ByteArray) (leads : Array Nat) : Prop :=
  (width = 1 ∨ width = 2 ∨ width = 4) ∧ arena.size = count * arity * width ∧ new < count ∧
    ∀ x ∈ leads, x < count

/-- Under valid geometry, `planWith` is the position scan followed by the group pass. -/
theorem planWith_eq (less : Array Nat → Array Nat → Bool) (width arity count new : Nat)
    (arena : ByteArray) (leads : Array Nat) (hv : Valid width arity count new arena leads) :
    planWith less width arity count new arena leads =
      let b := row arena width arity new
      let s := (List.range leads.size).foldl (fun s p =>
        let a := row arena width arity leads[p]!
        scanStep leads.size p (lcmVec arity a b) (coprime arity a b) (lcmVec arity a b == a) s)
        (ByteArray.emptyWithCapacity leads.size, ByteArray.empty, {}, #[], #[], #[], 0, leads.size)
      let sorted := (List.range s.2.2.2.2.1.size).mergeSort fun g h =>
        !less s.2.2.2.1[h]! s.2.2.2.1[g]!
      let t := sorted.foldl (fun t g => groupStep s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 g t)
        (#[], ByteArray.empty)
      { flags := s.1, groups := t.2, products := s.2.1, duplicates := s.2.2.2.2.2.2.1,
        retire := s.2.2.2.2.2.2.2 } := by
  obtain ⟨hw, ha, hn, hl⟩ := hv
  have hc : (width != 1 && width != 2 && width != 4 || arena.size != count * arity * width ||
      decide (new ≥ count) || leads.any fun x => decide (x ≥ count)) = false := by
    have : (leads.any fun x => decide (x ≥ count)) = false := by
      rw [Array.any_eq_false]; intro i hi; have := hl _ (Array.getElem_mem hi); simp; omega
    simp only [this, ha, bne_self_eq_false, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by rcases hw with rfl | rfl | rfl <;> rfl, by omega⟩
  unfold planWith
  simp only [hc, Bool.false_eq_true, ite_false]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [forIn_eq_foldl _ _ _ (fun p s => scanStep leads.size p
    (lcmVec arity (row arena width arity leads[p]!) (row arena width arity new))
    (coprime arity (row arena width arity leads[p]!) (row arena width arity new))
    (lcmVec arity (row arena width arity leads[p]!) (row arena width arity new) ==
      row arena width arity leads[p]!) s)]
  · simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
      ← List.range_eq_range', Id.run, pure_bind]
    rw [forIn_eq_foldl _ _ _ (fun g t => groupStep _ _ _ g t)]
    · rfl
    · intro g t
      unfold groupStep
      split <;> rename_i h <;> simp only [h, ite_true, Bool.false_eq_true, ite_false]
  · intro p s
    unfold scanStep row lcmVec coprime
    split <;> split <;> split <;> (try split) <;> (try split) <;> simp_all

theorem getElem!_data (b : ByteArray) (i : Nat) : b[i]! = b.data[i]! := by
  rw [getElem!_def, getElem!_def]
  rcases b with ⟨d⟩
  by_cases h : i < d.size
  · rw [getElem?_pos (⟨d⟩ : ByteArray) i h, getElem?_pos d i h]; rfl
  · rw [getElem?_neg (⟨d⟩ : ByteArray) i h, getElem?_neg d i h]

/-- Little-endian u32 words of a list. -/
def encode (l : List Nat) : ByteArray := l.foldl push32 .empty

theorem encode_append (l : List Nat) (v : Nat) : encode (l ++ [v]) = push32 (encode l) v := by
  simp [encode, List.foldl_append]

theorem size_push32 (bs : ByteArray) (v : Nat) : (push32 bs v).size = bs.size + 4 := by
  simp [push32]

theorem push_get_lt (bs : ByteArray) (x : UInt8) {i : Nat} (hi : i < bs.size) :
    (bs.push x)[i]! = bs[i]! := by
  rw [getElem!_data, getElem!_data, show (bs.push x).data = bs.data.push x from rfl,
    getElem!_pos (bs.data.push x) i (by simp; omega),
    getElem!_pos bs.data i hi, Array.getElem_push_lt]

theorem push_get_eq (bs : ByteArray) (x : UInt8) : (bs.push x)[bs.size]! = x := by
  rw [getElem!_data, show (bs.push x).data = bs.data.push x from rfl,
    getElem!_pos (bs.data.push x) bs.size (by simp)]
  exact Array.getElem_push_eq

theorem push32_get_lt (bs : ByteArray) (v : Nat) {i : Nat} (hi : i < bs.size) :
    (push32 bs v)[i]! = bs[i]! := by
  unfold push32
  rw [push_get_lt _ _ (by simp; omega), push_get_lt _ _ (by simp; omega),
    push_get_lt _ _ (by simp; omega), push_get_lt _ _ hi]

private theorem or_shift (x y i : Nat) (hx : x < 2 ^ i) : x ||| y <<< i = y * 2 ^ i + x := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]

theorem read_push32 (bs : ByteArray) (v k : Nat) (hk : bs.size = 4 * k) (hv : v < 2 ^ 32) :
    (Hex.Groebner.Packed.read .u32 (push32 bs v) k).toNat = v := by
  have h0 : (push32 bs v)[k * 4]! = UInt8.ofNat v := by
    unfold push32
    rw [push_get_lt _ _ (by simp; omega), push_get_lt _ _ (by simp; omega),
      push_get_lt _ _ (by simp; omega), show k * 4 = bs.size by omega, push_get_eq]
  have h1 : (push32 bs v)[k * 4 + 1]! = UInt8.ofNat (v / 256) := by
    unfold push32
    rw [push_get_lt _ _ (by simp; omega), push_get_lt _ _ (by simp; omega),
      show k * 4 + 1 = (bs.push (UInt8.ofNat v)).size by simp; omega, push_get_eq]
  have h2 : (push32 bs v)[k * 4 + 2]! = UInt8.ofNat (v / 65536) := by
    unfold push32
    rw [push_get_lt _ _ (by simp; omega),
      show k * 4 + 2 = ((bs.push (UInt8.ofNat v)).push (UInt8.ofNat (v / 256))).size by simp; omega,
      push_get_eq]
  have h3 : (push32 bs v)[k * 4 + 3]! = UInt8.ofNat (v / 16777216) := by
    unfold push32
    rw [show k * 4 + 3 = (((bs.push (UInt8.ofNat v)).push (UInt8.ofNat (v / 256))).push
      (UInt8.ofNat (v / 65536))).size by simp; omega, push_get_eq]
  simp only [Hex.Groebner.Packed.read, Hex.Groebner.Width.bytes, h0, h1, h2, h3]
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt8.toNat_ofNat',
    show (2 : Nat) ^ 8 = 256 from rfl]
  have e1 : (UInt64.toNat 8) % 64 = 8 := rfl
  have e2 : (UInt64.toNat 16) % 64 = 16 := rfl
  have e3 : (UInt64.toNat 24) % 64 = 24 := rfl
  rw [e1, e2, e3]
  have a1 : ((v / 256 % 256) <<< 8) % 2 ^ 64 = (v / 256 % 256) <<< 8 := Nat.mod_eq_of_lt (by
    rw [Nat.shiftLeft_eq]; omega)
  have a2 : ((v / 65536 % 256) <<< 16) % 2 ^ 64 = (v / 65536 % 256) <<< 16 := Nat.mod_eq_of_lt (by
    rw [Nat.shiftLeft_eq]; omega)
  have a3 : ((v / 16777216 % 256) <<< 24) % 2 ^ 64 = (v / 16777216 % 256) <<< 24 := Nat.mod_eq_of_lt (by
    rw [Nat.shiftLeft_eq]; omega)
  rw [a1, a2, a3, or_shift _ _ 8 (by omega), or_shift _ _ 16 (by omega), or_shift _ _ 24 (by omega)]
  omega

theorem size_encode (l : List Nat) : (encode l).size = 4 * l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l v ih => simp [encode_append, size_push32, ih]; omega

/-- Reading back an encoded word list. -/
theorem read_encode (l : List Nat) (hl : ∀ v ∈ l, v < 2 ^ 32) (k : Nat) (hk : k < l.length) :
    (Hex.Groebner.Packed.read .u32 (encode l) k).toNat = l[k] := by
  induction l using List.reverseRecOn generalizing k with
  | nil => simp at hk
  | append_singleton l v ih =>
    rw [encode_append]
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge k l.length with h | h
    · rw [List.getElem_append_left h, ← ih (fun w hw => hl w (by simp [hw])) k h]
      simp only [Hex.Groebner.Packed.read, Hex.Groebner.Width.bytes]
      have := size_encode l
      rw [push32_get_lt _ _ (by omega), push32_get_lt _ _ (by omega),
        push32_get_lt _ _ (by omega), push32_get_lt _ _ (by omega)]
    · have hk' : k = l.length := by omega
      subst hk'
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
      exact read_push32 _ _ _ (size_encode l) (hl v (by simp))

/-! Scan semantics. -/

section Scan
variable (n : Nat) (L : Nat → Array Nat) (P D : Nat → Bool)

/-- An earlier position has the same LCM. -/
def seen (p : Nat) : Bool := (List.range p).any fun q => L q == L p

/-- Some position before `k` with the LCM of `f` is a product pair. -/
def productIn (k f : Nat) : Bool := (List.range k).any fun q => L q == L f && P q

/-- The scan counts `p` as an equal-LCM duplicate: an earlier position has its
LCM, and `p` is not a product pair or no earlier product pair has its LCM. -/
def dup (p : Nat) : Bool := seen L p && (!P p || !productIn L P p p)

/-- Flag value of a position. -/
def flagOf (p : Nat) : Nat :=
  (if P p then 1 else 0) + (if D p then 4 else 0) + (if dup L P p then 2 else 0)

/-- First positions of the distinct LCMs among positions below `k`, increasing. -/
def firsts (k : Nat) : List Nat := (List.range k).filter fun p => !seen L p

/-- Representative after scanning `k` positions of the group of `f`: its first
product pair, else `f`. -/
def repOf (k f : Nat) : Nat := ((List.range k).find? fun q => L q == L f && P q).getD f

/-- Initial scan state. -/
def scanInit : Scan := (ByteArray.emptyWithCapacity n, ByteArray.empty, {}, #[], #[], #[], 0, n)

/-- Scan invariant after `k` positions. -/
structure ScanInv (k : Nat) (s : Scan) : Prop where
  flags : s.1.data.toList = (List.range k).map fun p => (flagOf L P D p).toUInt8
  products : s.2.1 = encode ((List.range k).filter P)
  slots : ∀ v, s.2.2.1[v]? = (firsts L k).findIdx? fun f => L f == v
  vectors : s.2.2.2.1.toList = (firsts L k).map L
  reps : s.2.2.2.2.1.toList = (firsts L k).map (repOf L P k)
  repProduct : s.2.2.2.2.2.1.toList = (firsts L k).map (productIn L P k)
  duplicates : s.2.2.2.2.2.2.1 = ((List.range k).filter (dup L P)).length
  retire : s.2.2.2.2.2.2.2 = ((List.range k).find? D).getD n

theorem seen_eq_true {p : Nat} : seen L p = true ↔ ∃ q < p, L q = L p := by
  simp [seen]

theorem mem_firsts {k f : Nat} : f ∈ firsts L k ↔ f < k ∧ seen L f = false := by
  simp [firsts]

theorem exists_first {k q : Nat} (hq : q < k) : ∃ f ∈ firsts L k, L f = L q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    cases h : seen L q
    · exact ⟨q, (mem_firsts L).2 ⟨hq, h⟩, rfl⟩
    · obtain ⟨q', hq', he⟩ := (seen_eq_true L).1 h
      obtain ⟨f, hf, hfe⟩ := ih q' hq' (by omega)
      exact ⟨f, hf, hfe.trans he⟩

theorem seen_iff {k : Nat} : seen L k = true ↔ ∃ f ∈ firsts L k, L f = L k := by
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := (seen_eq_true L).1 h
    obtain ⟨f, hf, hfe⟩ := exists_first L hq
    exact ⟨f, hf, hfe.trans he⟩
  · rintro ⟨f, hf, he⟩
    exact (seen_eq_true L).2 ⟨f, ((mem_firsts L).1 hf).1, he⟩

theorem firsts_inj {k f g : Nat} (hf : f ∈ firsts L k) (hg : g ∈ firsts L k) (he : L f = L g) :
    f = g := by
  have hf' := (mem_firsts L).1 hf
  have hg' := (mem_firsts L).1 hg
  rcases Nat.lt_trichotomy f g with h | h | h
  · have := (seen_eq_true L).2 ⟨f, h, he⟩; simp_all
  · exact h
  · have := (seen_eq_true L).2 ⟨g, h, he.symm⟩; simp_all

theorem firsts_nodup (k : Nat) : (firsts L k).Nodup :=
  (List.nodup_range).filter _

theorem firsts_succ (k : Nat) :
    firsts L (k + 1) = firsts L k ++ if seen L k then [] else [k] := by
  simp only [firsts, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
  cases seen L k <;> rfl

theorem productIn_succ (k f : Nat) :
    productIn L P (k + 1) f = (productIn L P k f || (L k == L f && P k)) := by
  simp [productIn, List.range_succ, List.any_append]

theorem repOf_succ (k f : Nat) :
    repOf L P (k + 1) f =
      if (!productIn L P k f && (L k == L f && P k)) = true then k else repOf L P k f := by
  simp only [repOf, productIn, List.range_succ, List.find?_append, List.find?_cons, List.find?_nil]
  cases h : List.find? (fun q => L q == L f && P q) (List.range k) with
  | some q =>
    have : ((List.range k).any fun q => L q == L f && P q) = true := by
      rw [List.any_eq_true]
      exact ⟨q, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
    simp [this]
  | none =>
    have : ((List.range k).any fun q => L q == L f && P q) = false := by
      rw [List.any_eq_false]
      intro q hq
      simpa using List.find?_eq_none.1 h q hq
    simp only [this, Option.none_or]
    cases (L k == L f && P k) <;> rfl

theorem productIn_congr {k f g : Nat} (h : L f = L g) : productIn L P k f = productIn L P k g := by
  simp [productIn, h]

theorem repOf_congr {k f g : Nat} (h : L f = L g) :
    ((List.range k).find? fun q => L q == L f && P q) = (List.range k).find? fun q => L q == L g && P q := by
  simp [h]

theorem repOf_spec (k f : Nat) :
    (productIn L P k f = true ∧ repOf L P k f < k ∧ L (repOf L P k f) = L f ∧
        P (repOf L P k f) = true ∧
        ∀ q < repOf L P k f, L q = L f → P q = false) ∨
      (productIn L P k f = false ∧ repOf L P k f = f ∧ ∀ q < k, L q = L f → P q = false) := by
  unfold repOf productIn
  cases h : (List.range k).find? (fun q => L q == L f && P q) with
  | some q =>
    left
    rw [List.range_eq_range', List.find?_range'_eq_some] at h
    obtain ⟨hq, hmem, hmin⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    refine ⟨?_, ?_, hq.1, hq.2, ?_⟩
    · rw [List.any_eq_true]; exact ⟨q, by simpa [List.range_eq_range'] using hmem, by simp [hq.1, hq.2]⟩
    · have : q ∈ List.range k := by rw [List.range_eq_range']; exact hmem
      exact List.mem_range.1 this
    · intro r hr he
      have := hmin r (Nat.zero_le _) hr
      simpa [he] using this
  | none =>
    right
    have hall := List.find?_eq_none.1 h
    refine ⟨?_, rfl, ?_⟩
    · rw [List.any_eq_false]; intro q hq; simpa using hall q hq
    · intro q hq he
      simpa [he] using hall q (List.mem_range.2 hq)

theorem scanInv_init : ScanInv n L P D 0 (scanInit n) := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro v
  simp [scanInit, firsts]

theorem scanInv_step {k : Nat} {s : Scan} (hk : k < n) (hs : ScanInv n L P D k s) :
    ScanInv n L P D (k + 1) (scanStep n k (L k) (P k) (D k) s) := by
  have hretire : (if (D k && s.2.2.2.2.2.2.2 == n) = true then k else s.2.2.2.2.2.2.2) =
      ((List.range (k + 1)).find? D).getD n := by
    rw [hs.retire, List.range_succ, List.find?_append]
    cases h : (List.range k).find? D with
    | some q =>
      have : q < k := List.mem_range.1 (List.mem_of_find?_eq_some h)
      simp [show q ≠ n by omega]
    | none => cases hD : D k <;> simp [hD]
  have hproducts : (if P k = true then push32 s.2.1 k else s.2.1) =
      encode ((List.range (k + 1)).filter P) := by
    rw [hs.products, List.range_succ, List.filter_append]
    cases hP : P k <;> simp [hP, encode_append]
  have hreps := congrArg List.length hs.reps
  have hvec := congrArg List.length hs.vectors
  have hrp := congrArg List.length hs.repProduct
  simp only [Array.length_toList, List.length_map] at hreps hvec hrp
  unfold scanStep
  rw [hs.slots (L k)]
  cases hfi : (firsts L k).findIdx? fun f => L f == L k with
  | none =>
    have hne : ∀ f ∈ firsts L k, L f ≠ L k := by
      intro f hf he
      have := List.findIdx?_eq_none_iff.1 hfi f hf
      simp [he] at this
    have hseen : seen L k = false := by
      cases h : seen L k
      · rfl
      · obtain ⟨f, hf, he⟩ := (seen_iff L).1 h
        exact absurd he (hne f hf)
    have hpk : productIn L P k k = false := by
      cases h : productIn L P k k
      · rfl
      · simp only [productIn, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.mem_range] at h
        obtain ⟨q, hq, he, -⟩ := h
        have := (seen_eq_true L).2 ⟨q, hq, he⟩
        simp_all
    have hfs := firsts_succ L k
    rw [hseen] at hfs
    simp only [Bool.false_eq_true, ite_false] at hfs
    refine ⟨?_, hproducts, ?_, ?_, ?_, ?_, ?_, hretire⟩
    · simp [hs.flags, List.range_succ, flagOf, dup, hseen]
    · intro v
      rw [Std.HashMap.getElem?_insert, hfs, List.findIdx?_append]
      by_cases hv : L k = v
      · subst hv
        simp [hfi, hreps]
      · simp [hv, hs.slots v]
    · simp [hs.vectors, hfs]
    · rw [Array.toList_push, hs.reps, hfs, List.map_append]
      congr 1
      · apply List.map_congr_left
        intro f hf
        rw [repOf_succ]
        simp [Ne.symm (hne f hf)]
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        rw [repOf_succ, hpk]
        cases hP : P k
        · simp only [Bool.and_false, ite_false, Bool.false_eq_true]
          rw [repOf]
          have : ((List.range k).find? fun q => L q == L k && P q) = none := by
            rw [List.find?_eq_none]
            intro q hq
            have := (List.mem_range.1 hq)
            simp only [productIn, List.any_eq_false, List.mem_range] at hpk
            exact hpk q this
          simp [this]
        · simp
    · rw [Array.toList_push, hs.repProduct, hfs, List.map_append]
      congr 1
      · apply List.map_congr_left
        intro f hf
        rw [productIn_succ]
        simp [Ne.symm (hne f hf)]
      · simp [productIn_succ, hpk]
    · simp [hs.duplicates, List.range_succ, List.filter_append, dup, hseen]
  | some g =>
    obtain ⟨hg, hgL, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hfi
    have hgL : L (firsts L k)[g] = L k := by simpa using hgL
    have hseen : seen L k = true := (seen_iff L).2 ⟨_, List.getElem_mem hg, hgL⟩
    have hfs := firsts_succ L k
    rw [hseen] at hfs
    simp only [ite_true, List.append_nil] at hfs
    have hold : s.2.2.2.2.2.1[g]! = productIn L P k k := by
      rw [← Array.getElem!_toList, hs.repProduct, getElem!_pos _ g (by simpa using hg)]
      simp [productIn_congr L P hgL]
    have hother : ∀ i (hi : i < (firsts L k).length), i ≠ g → L (firsts L k)[i] ≠ L k := by
      intro i hi hig he
      have := firsts_inj L (List.getElem_mem hi) (List.getElem_mem hg) (he.trans hgL.symm)
      exact hig ((List.Nodup.getElem_inj_iff (firsts_nodup L k)).1 this)
    dsimp only
    rw [hold]
    refine ⟨?_, hproducts, ?_, ?_, ?_, ?_, ?_, hretire⟩
    · simp only [hs.flags, List.range_succ, List.map_append, ByteArray.push, Array.toList_push,
        List.map_cons, List.map_nil, flagOf, dup, hseen, Bool.true_and]
      congr 3
      cases (!P k || !productIn L P k k) <;> simp
    · intro v; rw [hfs, hs.slots v]
    · rw [hs.vectors, hfs]
    · rw [hfs]
      have hpt : ∀ i (hi : i < (firsts L k).length), repOf L P (k + 1) (firsts L k)[i] =
          if i = g ∧ (P k && !productIn L P k k) = true then k else repOf L P k (firsts L k)[i] := by
        intro i hi
        rw [repOf_succ]
        by_cases hig : i = g
        · subst hig
          rw [productIn_congr L P hgL, hgL]
          cases P k <;> cases productIn L P k k <;> simp
        · simp [hig, Ne.symm (hother i hi hig)]
      dsimp only
      by_cases hc : (P k && !productIn L P k k) = true
      · rw [ite_eq_left hc, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, hs.reps]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp only [List.getElem_map, List.getElem_set]
        rw [hpt i (by simpa using h2)]
        by_cases hig : i = g
        · subst hig; simp [hc]
        · simp [hig, Ne.symm hig]
      · rw [ite_eq_right hc, hs.reps]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp only [List.getElem_map]
        rw [hpt i (by simpa using h2)]
        simp [hc]
    · rw [hfs]
      have hpt : ∀ i (hi : i < (firsts L k).length), productIn L P (k + 1) (firsts L k)[i] =
          if i = g ∧ (P k && !productIn L P k k) = true then true
          else productIn L P k (firsts L k)[i] := by
        intro i hi
        rw [productIn_succ]
        by_cases hig : i = g
        · subst hig
          rw [productIn_congr L P hgL, hgL]
          cases P k <;> cases productIn L P k k <;> simp
        · simp [hig, Ne.symm (hother i hi hig)]
      dsimp only
      by_cases hc : (P k && !productIn L P k k) = true
      · rw [ite_eq_left hc, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, hs.repProduct]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp only [List.getElem_map, List.getElem_set]
        rw [hpt i (by simpa using h2)]
        by_cases hig : i = g
        · subst hig; simp [hc]
        · simp [hig, Ne.symm hig]
      · rw [ite_eq_right hc, hs.repProduct]
        apply List.ext_getElem (by simp)
        intro i h1 h2
        simp only [List.getElem_map]
        rw [hpt i (by simpa using h2)]
        simp [hc]
    · rw [hs.duplicates, List.range_succ, List.filter_append]
      simp only [dup, hseen, Bool.true_and, List.filter_cons, List.filter_nil]
      split <;> simp_all


/-- The scan invariant holds after every prefix of the positions. -/
theorem scanInv_fold {k : Nat} (hk : k ≤ n) :
    ScanInv n L P D k ((List.range k).foldl (fun s p => scanStep n p (L p) (P p) (D p) s)
      (scanInit n)) := by
  induction k with
  | zero => exact scanInv_init n L P D
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact scanInv_step n L P D (by omega) (ih (by omega))

end Scan

end HexGroebnerTheory.Refines.Install
