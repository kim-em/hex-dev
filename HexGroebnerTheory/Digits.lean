/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.FieldTable
public import HexGroebnerTheory.FieldTable
public import HexGFqTheory.Basic

public section

/-! Digitwise sums of base-`p` codes.

`digitAddPortable p k a b` is the code below `p ^ k` whose `i`-th base-`p` digit
is the sum modulo `p` of the `i`-th digits of `a` and `b`. A presentation whose
encoding carries field addition to this sum presents the field through
`Coefficients.digits` as well, keeping its products and negations, and through
`Coefficients.digitCodes` on its validated tables. -/

namespace HexGroebnerTheory

open Hex.Groebner

universe u

theorem digitAddPortable_lt {p : Nat} (hp : 0 < p) :
    ∀ k a b, digitAddPortable p k a b < p ^ k
  | 0, _, _ => by simp [digitAddPortable]
  | k + 1, a, b => by
    have hd : (a % p + b % p) % p < p := Nat.mod_lt _ hp
    have ih := digitAddPortable_lt hp k (a / p) (b / p)
    rw [digitAddPortable, pow_succ']
    calc (a % p + b % p) % p + p * digitAddPortable p k (a / p) (b / p)
        < p + p * digitAddPortable p k (a / p) (b / p) := by omega
      _ = p * (digitAddPortable p k (a / p) (b / p) + 1) := by ring
      _ ≤ p * p ^ k := Nat.mul_le_mul_left _ ih

/-- Digit `i` of a digitwise sum is the sum of the digits modulo `p`. -/
theorem digitAddPortable_digit {p : Nat} (hp : 0 < p) :
    ∀ k a b i, i < k →
      digitAddPortable p k a b / p ^ i % p = (a / p ^ i % p + b / p ^ i % p) % p
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, a, b, 0, _ => by
    rw [digitAddPortable, pow_zero, Nat.div_one, Nat.div_one, Nat.div_one,
      Nat.add_mul_mod_self_left, Nat.mod_mod]
  | k + 1, a, b, i + 1, h => by
    have hd : (a % p + b % p) % p < p := Nat.mod_lt _ hp
    rw [digitAddPortable, pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hd, Nat.zero_add]
    exact digitAddPortable_digit hp k (a / p) (b / p) i (by omega)

/-- Codes below `p ^ k` are determined by their `k` base-`p` digits. -/
theorem eq_of_digits {p k m n : Nat} (hp : 0 < p) (hm : m < p ^ k) (hn : n < p ^ k)
    (h : ∀ i, i < k → m / p ^ i % p = n / p ^ i % p) : m = n := by
  rw [← HexGFqTheory.FpPoly.ofDigits_range_map_div_pow_mod hp k m hm,
    ← HexGFqTheory.FpPoly.ofDigits_range_map_div_pow_mod hp k n hn]
  congr 1
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

/-- Exclusive or is the digitwise sum of binary codes. -/
theorem digitAddPortable_two {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    digitAddPortable 2 n a b = a ^^^ b := by
  apply eq_of_digits (by decide) (digitAddPortable_lt (by decide) n a b) (Nat.xor_lt_two_pow ha hb)
  intro i hi
  rw [digitAddPortable_digit (by decide) n a b i hi, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib,
    Nat.xor_mod_two_eq, ← Nat.add_mod]

namespace Presentation

variable {C : Coefficients} {K : Type u} [Field K]

/-- A presentation whose encoding carries addition to the digitwise sum presents
the field through `Coefficients.digits`, with the same products and negations. -/
@[expose] def digits (L : Presentation C K) (p k : Nat) (hsize : C.size = p ^ k)
    (hadd : ∀ x y, L.encode (x + y) = digitAddPortable p k (L.encode x) (L.encode y)) :
    Presentation (.digits p k C.mul C.neg) K where
  encode := L.encode
  decode := L.decode
  encode_lt x := by
    show L.encode x < p ^ k
    exact hsize ▸ L.encode_lt x
  decode_encode := L.decode_encode
  encode_decode a ha := L.encode_decode a (by
    change a < p ^ k at ha
    omega)
  encode_zero := L.encode_zero
  encode_one := L.encode_one
  encode_add := hadd
  encode_mul := L.encode_mul
  encode_neg := L.encode_neg

/-- A presentation transfers to code arithmetic with the same size, sums,
products and negations. -/
@[expose] def congr (L : Presentation C K) {D : Coefficients} (hsize : D.size = C.size)
    (hadd : ∀ a b, D.add a b = C.add a b) (hmul : ∀ a b, D.mul a b = C.mul a b)
    (hneg : ∀ a, D.neg a = C.neg a) : Presentation D K where
  encode := L.encode
  decode := L.decode
  encode_lt x := hsize ▸ L.encode_lt x
  decode_encode := L.decode_encode
  encode_decode a ha := L.encode_decode a (hsize ▸ ha)
  encode_zero := L.encode_zero
  encode_one := L.encode_one
  encode_add x y := (L.encode_add x y).trans (hadd _ _).symm
  encode_mul x y := (L.encode_mul x y).trans (hmul _ _).symm
  encode_neg x := (L.encode_neg x).trans (hneg _).symm

/-- `digitCodes` on the validated tables of `C` has the size, sums, products and
negations of digit codes with `C`'s tabulated products and negations. -/
theorem digitCodes_ops (p k : Nat) (C : Coefficients) (bound : Nat := Coefficients.Table.limit) :
    let D := Coefficients.digitCodes p k C ((Coefficients.Table.of? C bound).map (·.1))
    let E := Coefficients.digits p k (Coefficients.tabulate C bound).mul
      (Coefficients.tabulate C bound).neg
    D.size = E.size ∧ (∀ a b, D.add a b = E.add a b) ∧ (∀ a b, D.mul a b = E.mul a b) ∧
      ∀ a, D.neg a = E.neg a := by
  unfold Coefficients.tabulate
  cases Coefficients.Table.of? C bound <;> exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- A presentation whose encoding carries addition to the digitwise sum presents
the field through `Coefficients.digitCodes` on its own validated tables. -/
@[expose] noncomputable def digitCodes (L : Presentation C K) (p k : Nat) (hsize : C.size = p ^ k)
    (hadd : ∀ x y, L.encode (x + y) = digitAddPortable p k (L.encode x) (L.encode y))
    (bound : Nat := Coefficients.Table.limit) :
    Presentation (Coefficients.digitCodes p k C ((Coefficients.Table.of? C bound).map (·.1))) K :=
  let h := digitCodes_ops p k C bound
  ((L.tabulate bound).digits p k (by rw [size_tabulate C bound]; exact hsize) hadd).congr
    h.1 h.2.1 h.2.2.1 h.2.2.2

end Presentation

end HexGroebnerTheory
