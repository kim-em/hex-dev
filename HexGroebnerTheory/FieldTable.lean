/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.FieldTable
public import HexGroebnerTheory.Presentation

public section

/-! Validated exponential, logarithm and Zech tables present the same fields as
the arithmetic they were built from.

Write `g` for the field element of the generator code. The exponential table
holds the codes of `gⁱ` by construction; `Table.valid` supplies a logarithm
below `q - 1` for every nonzero code and `g^(q-1) = 1`. Every nonzero element
is then a power of `g` with a recorded exponent, and products, Zech sums and
negations by `-1 = g^(log (-1))` are exactly the field operations. -/

namespace HexGroebnerTheory

open Hex.Groebner
open Hex.Groebner.Coefficients

universe u

namespace Presentation

theorem length_iterates (f : Nat → Nat) (x n : Nat) : (Table.iterates f x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [Table.iterates, ih]

theorem getElem_iterates (f : Nat → Nat) (x n i : Nat) (h : i < n) :
    (Table.iterates f x n)[i]'(by rw [length_iterates]; exact h) = f^[i] x := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [Table.iterates, List.getElem_cons_succ]
      rw [ih (f x) i (by omega), Function.iterate_succ_apply]

private theorem getD_toArray {l : List Nat} {i : Nat} (h : i < l.length) :
    l.toArray.getD i 0 = l[i] := by
  simp [Array.getD, h]

private theorem getD_ofFn {m : Nat} (f : Fin m → Nat) {i : Nat} (h : i < m) (d : Nat) :
    (Array.ofFn f).getD i d = f ⟨i, h⟩ := by
  simp [Array.getD, h]

variable {C : Coefficients} {K : Type u} [Field K] (L : Presentation C K) {g : Nat}

section Table

variable (hv : Table.valid C g (Table.build C g) = true)
include hv

private theorem valid_parts :
    2 ≤ C.size ∧ g < C.size ∧ (Table.build C g).exp.getD (C.size - 1) 0 = 1 ∧
      ∀ i < C.size - 1, (Table.build C g).log.getD (i + 1) 0 < C.size - 1 ∧
        (Table.build C g).exp.getD ((Table.build C g).log.getD (i + 1) 0) 0 = i + 1 := by
  unfold Table.valid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hv
  exact ⟨hv.1.1.1, hv.1.1.2, hv.1.2, hv.2⟩

/-- The exponential table holds the codes of the powers of the generator. -/
theorem exp_getD {i : Nat} (hi : i < 2 * (C.size - 1)) :
    (Table.build C g).exp.getD i 0 = L.encode (L.decode g ^ i) := by
  have hg := (valid_parts hv).2.1
  have hlen : i < (Table.iterates (fun x => C.mul x g) 1 (2 * (C.size - 1))).length := by
    rw [length_iterates]; exact hi
  show (Table.iterates (fun x => C.mul x g) 1 (2 * (C.size - 1))).toArray.getD i 0 = _
  rw [getD_toArray hlen, getElem_iterates _ _ _ _ hi]
  clear hi hlen
  induction i with
  | zero => rw [Function.iterate_zero_apply, pow_zero, L.encode_one]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, ← L.encode_decode g hg, ← L.encode_mul,
      L.decode_encode, pow_succ]

/-- The generator has order dividing `q - 1`. -/
theorem pow_size_sub_one : L.decode g ^ (C.size - 1) = 1 := by
  obtain ⟨h2, -, hm, -⟩ := valid_parts hv
  rw [exp_getD L hv (by omega)] at hm
  exact L.encode_injective (hm.trans L.encode_one.symm)

/-- Every nonzero element is the power of the generator at its tabulated
logarithm, which lies below `q - 1`. -/
theorem log_spec {x : K} (hx : x ≠ 0) :
    (Table.build C g).log.getD (L.encode x) 0 < C.size - 1 ∧
      x = L.decode g ^ (Table.build C g).log.getD (L.encode x) 0 := by
  obtain ⟨-, -, -, hlog⟩ := valid_parts hv
  have hne : L.encode x ≠ 0 := fun h => hx (L.encode_eq_zero.mp h)
  have hlt := L.encode_lt x
  obtain ⟨hl, he⟩ := hlog (L.encode x - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hl he
  refine ⟨hl, ?_⟩
  rw [exp_getD L hv (by omega)] at he
  exact (L.encode_injective he).symm

theorem table_mul (x y : K) :
    L.encode (x * y) = (Table.build C g).mul (L.encode x) (L.encode y) := by
  by_cases hx : x = 0
  · simp [Table.mul, hx, L.encode_zero]
  by_cases hy : y = 0
  · simp [Table.mul, hy, L.encode_zero]
  have hx0 : L.encode x ≠ 0 := fun h => hx (L.encode_eq_zero.mp h)
  have hy0 : L.encode y ≠ 0 := fun h => hy (L.encode_eq_zero.mp h)
  obtain ⟨hlx, ex⟩ := log_spec L hv hx
  obtain ⟨hly, ey⟩ := log_spec L hv hy
  unfold Table.mul
  rw [ite_eq_right (by simp [hx0, hy0]), exp_getD L hv (by omega), pow_add, ← ex, ← ey]

theorem table_add (x y : K) :
    L.encode (x + y) = (Table.build C g).add (L.encode x) (L.encode y) := by
  by_cases hx : x = 0
  · simp [Table.add, hx, L.encode_zero]
  have hx0 : L.encode x ≠ 0 := fun h => hx (L.encode_eq_zero.mp h)
  by_cases hy : y = 0
  · simp [Table.add, hy, L.encode_zero, hx0]
  have hy0 : L.encode y ≠ 0 := fun h => hy (L.encode_eq_zero.mp h)
  obtain ⟨h2, -, -, -⟩ := valid_parts hv
  obtain ⟨hlx, ex⟩ := log_spec L hv hx
  obtain ⟨hly, ey⟩ := log_spec L hv hy
  have hper := pow_size_sub_one L hv
  have hsize : (Table.build C g).size = C.size := rfl
  unfold Table.add
  rw [ite_eq_right (by simpa using hx0), ite_eq_right (by simpa using hy0), hsize]
  dsimp only
  generalize (Table.build C g).log.getD (L.encode x) 0 = la at hlx ex ⊢
  generalize (Table.build C g).log.getD (L.encode y) 0 = lb at hly ey ⊢
  generalize hd : (if la ≤ lb then lb - la else lb + (C.size - 1) - la) = d
  have hdm : d < C.size - 1 := by rw [← hd]; split <;> omega
  have hshift : L.decode g ^ la * L.decode g ^ d = L.decode g ^ lb := by
    rw [← pow_add, ← hd]
    split
    · congr 1; omega
    · rw [show la + (lb + (C.size - 1) - la) = lb + (C.size - 1) by omega, pow_add, hper,
        mul_one]
  have hsum : x + y = L.decode g ^ la * (1 + L.decode g ^ d) := by
    rw [mul_add, mul_one, hshift, ex, ey]
  have hs : C.add 1 ((Table.build C g).exp.getD d 0) = L.encode (1 + L.decode g ^ d) := by
    rw [exp_getD L hv (by omega), ← L.encode_one, ← L.encode_add]
  have hzech : (Table.build C g).zech.getD d (C.size - 1) =
      if L.encode (1 + L.decode g ^ d) == 0 then C.size - 1
      else (Table.build C g).log.getD (L.encode (1 + L.decode g ^ d)) 0 := by
    show (Array.ofFn (n := C.size - 1) fun d =>
        let s := C.add 1 ((Table.build C g).exp.getD d.1 0)
        if s == 0 then C.size - 1 else (Table.build C g).log.getD s 0).getD d (C.size - 1) = _
    rw [getD_ofFn _ hdm]
    dsimp only
    rw [hs]
  rw [hzech]
  by_cases h0 : 1 + L.decode g ^ d = 0
  · simp [h0, L.encode_zero, hsum]
  have he0 : L.encode (1 + L.decode g ^ d) ≠ 0 := fun h => h0 (L.encode_eq_zero.mp h)
  obtain ⟨hlz, ez⟩ := log_spec L hv h0
  have hz : (if L.encode (1 + L.decode g ^ d) == 0 then C.size - 1
      else (Table.build C g).log.getD (L.encode (1 + L.decode g ^ d)) 0) =
      (Table.build C g).log.getD (L.encode (1 + L.decode g ^ d)) 0 :=
    ite_eq_right (by simpa using he0)
  rw [hz, ite_eq_right (by simpa using Nat.ne_of_lt hlz), exp_getD L hv (by omega), pow_add, ← ez,
    hsum]

theorem table_neg (x : K) :
    L.encode (-x) = (Table.build C g).neg (L.encode x) := by
  by_cases hx : x = 0
  · simp [Table.neg, hx, L.encode_zero]
  have hx0 : L.encode x ≠ 0 := fun h => hx (L.encode_eq_zero.mp h)
  obtain ⟨hlx, ex⟩ := log_spec L hv hx
  have hn : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  obtain ⟨hln, en⟩ := log_spec L hv hn
  have hneg : (Table.build C g).negOne = (Table.build C g).log.getD (L.encode (-1)) 0 := by
    show (Table.build C g).log.getD (C.neg 1) 0 = _
    rw [← L.encode_one, ← L.encode_neg]
  unfold Table.neg
  rw [ite_eq_right (by simpa using hx0), hneg, exp_getD L hv (by omega), pow_add, ← ex, ← en,
    mul_neg_one]

/-- Validated tables present every field that `C` presents, with the same
encoding. -/
@[expose] noncomputable def table : Presentation (Table.build C g).coefficients K where
  encode := L.encode
  decode := L.decode
  encode_lt := L.encode_lt
  decode_encode := L.decode_encode
  encode_decode := L.encode_decode
  encode_zero := L.encode_zero
  encode_one := L.encode_one
  encode_add := table_add L hv
  encode_mul := table_mul L hv
  encode_neg := table_neg L hv

end Table

/-- Tabulating keeps the number of codes. -/
theorem size_tabulate (C : Coefficients) (bound : Nat := Coefficients.Table.limit) :
    (Coefficients.tabulate C bound).size = C.size := by
  unfold Coefficients.tabulate
  split
  · rename_i T _
    obtain ⟨T, g, rfl, _⟩ := T
    rfl
  · rfl

/-- Tabulated sums, products and negations are the field operations. -/
theorem tabulate_laws (bound : Nat := Coefficients.Table.limit) :
    (∀ x y, L.encode (x + y) = (Coefficients.tabulate C bound).add (L.encode x) (L.encode y)) ∧
    (∀ x y, L.encode (x * y) = (Coefficients.tabulate C bound).mul (L.encode x) (L.encode y)) ∧
    (∀ x, L.encode (-x) = (Coefficients.tabulate C bound).neg (L.encode x)) := by
  unfold Coefficients.tabulate
  split
  · rename_i T _
    obtain ⟨T, g, rfl, hv⟩ := T
    exact ⟨table_add L hv, table_mul L hv, table_neg L hv⟩
  · exact ⟨L.encode_add, L.encode_mul, L.encode_neg⟩

/-- `Coefficients.tabulate C` presents every field that `C` presents, with the
same encoding. -/
@[expose] noncomputable def tabulate (bound : Nat := Coefficients.Table.limit) :
    Presentation (Coefficients.tabulate C bound) K where
  encode := L.encode
  decode := L.decode
  encode_lt x := by
    rw [size_tabulate C bound]
    exact L.encode_lt x
  decode_encode := L.decode_encode
  encode_decode a ha := L.encode_decode a (by rwa [size_tabulate C bound] at ha)
  encode_zero := L.encode_zero
  encode_one := L.encode_one
  encode_add := (tabulate_laws L bound).1
  encode_mul := (tabulate_laws L bound).2.1
  encode_neg := (tabulate_laws L bound).2.2

end Presentation
end HexGroebnerTheory
