/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Install.Order
public import HexGroebnerTheory.Refines.Install.Bits

@[expose] public section

/-! The installation plan's word encoding and its position scan.

`read_encode` reads u32 words back through `Packed.read`. `scanInv_fold` gives
the scan's outputs: per-position flags, the product row and count, the LCM slot
table, the distinct non-product LCMs in first-occurrence order, their first
positions, the duplicate count and the first retiring and redundant
positions. Product positions form no group. -/

open Hex.Groebner.Native.Install

namespace HexGroebnerTheory.Refines.Install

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
variable (n : Nat) (L : Nat → Array Nat) (P D R : Nat → Bool) (I : Nat → Nat)

/-- An earlier non-product position has the same LCM. -/
def seen (p : Nat) : Bool := (List.range p).any fun q => !P q && L q == L p

/-- First positions of the distinct non-product LCMs among positions below `k`,
increasing. -/
def firsts (k : Nat) : List Nat := (List.range k).filter fun p => !P p && !seen L P p

/-- The scan counts `p` as an equal-LCM duplicate: a non-product position with
the LCM of an earlier non-product position. -/
def dup (p : Nat) : Bool := !P p && seen L P p

/-- Flag value of a position. -/
def flagOf (p : Nat) : Nat :=
  (if P p then 1 else 0) + (if D p then 4 else 0) + (if R p then 8 else 0) +
    (if dup L P p then 2 else 0)

/-- Scan invariant after `k` positions. -/
structure ScanInv (k : Nat) (s : Scan) : Prop where
  flags : s.flags.data.toList = (List.range k).map fun p => (flagOf L P D R p).toUInt8
  row : ∀ i, bit s.row i = true ↔ ∃ p < k, P p = true ∧ I p = i
  products : s.products = ((List.range k).filter P).length
  slots : ∀ v, s.slots[v]? = (firsts L P k).findIdx? fun f => L f == v
  vectors : s.vectors.toList = (firsts L P k).map L
  reps : s.reps.toList = firsts L P k
  duplicates : s.duplicates = ((List.range k).filter (dup L P)).length
  retire : s.retire = ((List.range k).find? D).getD n
  redundant : s.redundant = ((List.range k).find? R).getD n

theorem seen_eq_true {p : Nat} : seen L P p = true ↔ ∃ q < p, P q = false ∧ L q = L p := by
  simp [seen]

theorem mem_firsts {k f : Nat} : f ∈ firsts L P k ↔ f < k ∧ P f = false ∧ seen L P f = false := by
  simp [firsts]

/-- Every non-product position shares its LCM with a first position. -/
theorem exists_first {k q : Nat} (hq : q < k) (hP : P q = false) :
    ∃ f ∈ firsts L P k, L f = L q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    cases h : seen L P q
    · exact ⟨q, (mem_firsts L P).2 ⟨hq, hP, h⟩, rfl⟩
    · obtain ⟨q', hq', hP', he⟩ := (seen_eq_true L P).1 h
      obtain ⟨f, hf, hfe⟩ := ih q' hq' (by omega) hP'
      exact ⟨f, hf, hfe.trans he⟩

theorem seen_iff {k : Nat} : seen L P k = true ↔ ∃ f ∈ firsts L P k, L f = L k := by
  constructor
  · intro h
    obtain ⟨q, hq, hP, he⟩ := (seen_eq_true L P).1 h
    obtain ⟨f, hf, hfe⟩ := exists_first L P hq hP
    exact ⟨f, hf, hfe.trans he⟩
  · rintro ⟨f, hf, he⟩
    have := (mem_firsts L P).1 hf
    exact (seen_eq_true L P).2 ⟨f, this.1, this.2.1, he⟩

theorem firsts_inj {k f g : Nat} (hf : f ∈ firsts L P k) (hg : g ∈ firsts L P k) (he : L f = L g) :
    f = g := by
  have hf' := (mem_firsts L P).1 hf
  have hg' := (mem_firsts L P).1 hg
  rcases Nat.lt_trichotomy f g with h | h | h
  · have := (seen_eq_true L P).2 ⟨f, h, hf'.2.1, he⟩; simp_all
  · exact h
  · have := (seen_eq_true L P).2 ⟨g, h, hg'.2.1, he.symm⟩; simp_all

theorem firsts_nodup (k : Nat) : (firsts L P k).Nodup :=
  (List.nodup_range).filter _

theorem firsts_succ (k : Nat) :
    firsts L P (k + 1) = firsts L P k ++ if (!P k && !seen L P k) = true then [k] else [] := by
  simp only [firsts, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]

theorem scanInv_init : ScanInv n L P D R I 0 (Scan.init n) := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · intro i; simp [Scan.init]
  · intro v; simp [Scan.init, firsts]

private theorem first_step (k : Nat) (D : Nat → Bool) (r : Nat) (hr : r = ((List.range k).find? D).getD n)
    (hk : k < n) :
    (if (D k && r == n) = true then k else r) = ((List.range (k + 1)).find? D).getD n := by
  subst hr
  rw [List.range_succ, List.find?_append]
  cases h : (List.range k).find? D with
  | some q =>
    have : q < k := List.mem_range.1 (List.mem_of_find?_eq_some h)
    simp [show q ≠ n by omega]
  | none => cases hD : D k <;> simp [hD]

theorem scanInv_step {k : Nat} {s : Scan} (hk : k < n) (hs : ScanInv n L P D R I k s) :
    ScanInv n L P D R I (k + 1) (scanStep n k (I k) (L k) (P k) (D k) (R k) s) := by
  have hretire := first_step n k D s.retire hs.retire hk
  have hredundant := first_step n k R s.redundant hs.redundant hk
  have hreps := congrArg List.length hs.reps
  simp only [Array.length_toList] at hreps
  unfold scanStep
  cases hP : P k
  · simp only [Bool.false_eq_true, ite_false]
    rw [hs.slots (L k)]
    have hrow : ∀ i, bit s.row i = true ↔ ∃ p < k + 1, P p = true ∧ I p = i := by
      intro i
      rw [hs.row i]
      constructor
      · rintro ⟨p, hp, h⟩; exact ⟨p, by omega, h⟩
      · rintro ⟨p, hp, h1, h2⟩
        refine ⟨p, ?_, h1, h2⟩
        rcases Nat.lt_or_ge p k with h | h
        · exact h
        · have : p = k := by omega
          subst this; simp_all
    have hprod : s.products = ((List.range (k + 1)).filter P).length := by
      simp [hs.products, List.range_succ, List.filter_append, hP]
    cases hfi : (firsts L P k).findIdx? fun f => L f == L k with
    | none =>
      have hne : ∀ f ∈ firsts L P k, L f ≠ L k := by
        intro f hf he
        have := List.findIdx?_eq_none_iff.1 hfi f hf
        simp [he] at this
      have hseen : seen L P k = false := by
        cases h : seen L P k
        · rfl
        · obtain ⟨f, hf, he⟩ := (seen_iff L P).1 h
          exact absurd he (hne f hf)
      have hfs := firsts_succ L P k
      simp only [hP, hseen, Bool.not_false, Bool.and_self, ite_true] at hfs
      refine ⟨?_, hrow, hprod, ?_, ?_, ?_, ?_, hretire, hredundant⟩
      · simp [hs.flags, List.range_succ, flagOf, dup, hseen, hP]
      · intro v
        rw [Std.HashMap.getElem?_insert, hfs, List.findIdx?_append]
        by_cases hv : L k = v
        · subst hv
          simp [hfi, hreps]
        · simp [hv, hs.slots v]
      · simp [hs.vectors, hfs]
      · simp [hs.reps, hfs]
      · simp [hs.duplicates, List.range_succ, List.filter_append, dup, hseen]
    | some g =>
      obtain ⟨hg, hgL, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hfi
      have hgL : L (firsts L P k)[g] = L k := by simpa using hgL
      have hseen : seen L P k = true := (seen_iff L P).2 ⟨_, List.getElem_mem hg, hgL⟩
      have hfs := firsts_succ L P k
      simp only [hseen, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
        List.append_nil] at hfs
      refine ⟨?_, hrow, hprod, ?_, ?_, ?_, ?_, hretire, hredundant⟩
      · simp only [hs.flags, List.range_succ, List.map_append, ByteArray.push, Array.toList_push,
          List.map_cons, List.map_nil, flagOf, dup, hseen, hP]
        congr 3
      · intro v; rw [hfs, hs.slots v]
      · rw [hs.vectors, hfs]
      · rw [hs.reps, hfs]
      · simp [hs.duplicates, List.range_succ, List.filter_append, dup, hseen, hP]
  · simp only [ite_true]
    have hfs := firsts_succ L P k
    simp only [hP, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
      List.append_nil] at hfs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hretire, hredundant⟩
    · simp [hs.flags, List.range_succ, flagOf, dup, hP]
    · intro i
      rw [bit_mark, Bool.or_eq_true, hs.row i]
      constructor
      · rintro (h | ⟨p, hp, h⟩)
        · exact ⟨k, by omega, hP, (beq_iff_eq.1 h).symm⟩
        · exact ⟨p, by omega, h⟩
      · rintro ⟨p, hp, h1, h2⟩
        rcases Nat.lt_or_ge p k with h | h
        · exact Or.inr ⟨p, h, h1, h2⟩
        · have : p = k := by omega
          subst this; left; simp [h2]
    · simp [hs.products, List.range_succ, List.filter_append, hP]
    · intro v; rw [hfs, hs.slots v]
    · rw [hs.vectors, hfs]
    · rw [hs.reps, hfs]
    · simp [hs.duplicates, List.range_succ, List.filter_append, dup, hP]

/-- The scan invariant holds after every prefix of the positions. -/
theorem scanInv_fold {k : Nat} (hk : k ≤ n) :
    ScanInv n L P D R I k ((List.range k).foldl
      (fun s p => scanStep n p (I p) (L p) (P p) (D p) (R p) s) (Scan.init n)) := by
  induction k with
  | zero => exact scanInv_init n L P D R I
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact scanInv_step n L P D R I (by omega) (ih (by omega))

end Scan

end HexGroebnerTheory.Refines.Install
