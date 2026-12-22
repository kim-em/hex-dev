/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGFqField.Operations
public import HexGF2.Field

@[expose] public section

/-! Code arithmetic of the extension-field adapters.

The adapters present a field by natural codes: `HexGFqField` quotient fields by
the base-`p` digits of the reduced representative, packed `HexGF2` fields by the
bit pattern of the word, and arbitrary-degree `GF2nPoly` fields by the bit
pattern of the reduced representative. The code operations below are those
field operations read through the encoding. Each portable definition is the reference; the
`@[extern]` operations compute the same function natively on a bounded fast
range and call the exported portable definition everywhere else, so their Lean
bodies are the portable ones and every theorem about them is a theorem about
the field operations.

Native fast range (`HexGroebner/ffi/field_codes.c`):

- quotient fields: `p < 2^31`, positive degree `k`, `p^k < 2^32`, and codes
  that are scalar naturals below `p^k`. Digits are extracted by division,
  multiplied by schoolbook convolution with every product reduced below `p`,
  and reduced by the defining polynomial using the inverse of its leading
  coefficient modulo the prime `p`.
- packed fields: degree `1 ≤ n < 64` and codes that are scalar naturals. The
  word is the code modulo `2^n`, the product is a carry-less multiplication
  reduced by `x^n + (irr mod 2^n)`: for `n ≤ 32` and `irr mod 2^n` of degree
  below `n / 2` by replacing the part `h x^n` above degree `n - 1` with
  `h (irr mod 2^n)` at most twice, otherwise one bit at a time.

`GF2nPoly` fields have no native fast range: their code operations are the
field operations themselves.

The native code reads the defining polynomial's coefficient array and retains
no pointer; on the fast range it allocates only for a result beyond the
runtime's scalar naturals, which happens only on 32-bit builds. Agreement with the portable definitions is the audited native
obligation, exercised by `ExtensionConformance` against the portable
definitions on every code pair of small fields. -/

namespace Hex.Groebner.Adapter

section GFq

variable {p : Nat} [ZMod64.Bounds p]

/-- Base-`p` code of the first `degree` coefficients. -/
def digits (degree : Nat) (g : FpPoly p) : Nat :=
  (List.range degree).foldl (fun acc i => acc + (g.coeff i).toNat * p ^ i) 0

/-- Polynomial with the base-`p` digits of `index` as its first `degree`
coefficients. -/
def undigits (degree index : Nat) : FpPoly p :=
  FpPoly.ofCoeffs <| ((List.range degree).map fun i => ZMod64.ofNat p (index / p ^ i)).toArray

variable (f : FpPoly p) (hf : 0 < FpPoly.degree f) (hp : Hex.Nat.Prime p)
  (hirr : FpPoly.Irreducible f)

/-- Code of a quotient-field element: the digits of its reduced representative. -/
def gfqEncode (x : GFqField.FiniteField f hf hp hirr) : Nat :=
  digits (FpPoly.degree f) (GFqField.repr x)

/-- Quotient-field element of a code. -/
def gfqDecode (c : Nat) : GFqField.FiniteField f hf hp hirr :=
  GFqField.ofPoly f hf hp hirr (undigits (FpPoly.degree f) c)

/-- Portable code sum of the quotient field. -/
@[export lean_hex_groebner_gfq_add_portable]
def gfqAddPortable (a b : Nat) : Nat :=
  gfqEncode f hf hp hirr (gfqDecode f hf hp hirr a + gfqDecode f hf hp hirr b)

/-- Portable code product of the quotient field. -/
@[export lean_hex_groebner_gfq_mul_portable]
def gfqMulPortable (a b : Nat) : Nat :=
  gfqEncode f hf hp hirr (gfqDecode f hf hp hirr a * gfqDecode f hf hp hirr b)

/-- Portable code negation of the quotient field. -/
@[export lean_hex_groebner_gfq_neg_portable]
def gfqNegPortable (a : Nat) : Nat :=
  gfqEncode f hf hp hirr (-gfqDecode f hf hp hirr a)

/-- Code sum of the quotient field: digitwise addition modulo `p` on the native
fast range, `gfqAddPortable` elsewhere. -/
@[extern "lean_hex_groebner_gfq_add"]
def gfqAdd (a b : Nat) : Nat := gfqAddPortable f hf hp hirr a b

/-- Code product of the quotient field: reduced convolution on the native fast
range, `gfqMulPortable` elsewhere. -/
@[extern "lean_hex_groebner_gfq_mul"]
def gfqMul (a b : Nat) : Nat := gfqMulPortable f hf hp hirr a b

/-- Code negation of the quotient field: digitwise negation modulo `p` on the
native fast range, `gfqNegPortable` elsewhere. -/
@[extern "lean_hex_groebner_gfq_neg"]
def gfqNeg (a : Nat) : Nat := gfqNegPortable f hf hp hirr a

end GFq

section GF2n

/-- Read a code as a packed word below `2^n`. -/
def word (n : Nat) (_hn64 : n < 64) (c : Nat) : UInt64 := (c % 2 ^ n).toUInt64

theorem word_lt (n : Nat) (hn64 : n < 64) (c : Nat) : (word n hn64 c).toNat < 2 ^ n := by
  have h : c % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  have h64 : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn64
  unfold word
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans h h64)]
  exact h

variable (n : Nat) (irr : UInt64) (hn : 0 < n) (hn64 : n < 64)
  (hirr : GF2Poly.Irreducible (GF2Poly.ofUInt64Monic irr n))

/-- Packed field element of a code. -/
def gf2nDecode (c : Nat) : GF2n n irr hn hn64 hirr := ⟨word n hn64 c, word_lt n hn64 c⟩

/-- Portable code sum of the packed field. -/
@[export lean_hex_groebner_gf2n_add_portable]
def gf2nAddPortable (a b : Nat) : Nat :=
  (gf2nDecode n irr hn hn64 hirr a + gf2nDecode n irr hn hn64 hirr b).val.toNat

/-- Portable code product of the packed field. -/
@[export lean_hex_groebner_gf2n_mul_portable]
def gf2nMulPortable (a b : Nat) : Nat :=
  (gf2nDecode n irr hn hn64 hirr a * gf2nDecode n irr hn hn64 hirr b).val.toNat

/-- Portable code negation of the packed field. -/
@[export lean_hex_groebner_gf2n_neg_portable]
def gf2nNegPortable (a : Nat) : Nat :=
  (-gf2nDecode n irr hn hn64 hirr a).val.toNat

/-- Code sum of the packed field: exclusive or of the words on the native fast
range, `gf2nAddPortable` elsewhere. -/
@[extern "lean_hex_groebner_gf2n_add"]
def gf2nAdd (a b : Nat) : Nat := gf2nAddPortable n irr hn hn64 hirr a b

/-- Code product of the packed field: reduced carry-less product on the native
fast range, `gf2nMulPortable` elsewhere. -/
@[extern "lean_hex_groebner_gf2n_mul"]
def gf2nMul (a b : Nat) : Nat := gf2nMulPortable n irr hn hn64 hirr a b

/-- Code negation of the packed field: the word itself on the native fast
range, `gf2nNegPortable` elsewhere. -/
@[extern "lean_hex_groebner_gf2n_neg"]
def gf2nNeg (a : Nat) : Nat := gf2nNegPortable n irr hn hn64 hirr a

end GF2n

section GF2nPoly

/-- Bit-pattern code of a packed polynomial: bit `i` of the code is the
coefficient of `x^i`, read one 64-bit word at a time. -/
def polyCode (g : GF2Poly) : Nat :=
  g.words.foldr (fun w acc => 2 ^ 64 * acc + w.toNat) 0

/-- Packed polynomial whose first `64 * words` coefficients are the bits of
`c`. -/
def polyOfCode (words c : Nat) : GF2Poly :=
  GF2Poly.ofWords (Array.ofFn (n := words) fun i => (c >>> (64 * i.val)).toUInt64)

/-- A packed coefficient is the corresponding bit of its machine word. -/
theorem coeffWords_eq_testBit (ws : Array UInt64) (i : Nat) :
    GF2Poly.coeffWords ws i = (ws[i / 64]?.getD 0).toNat.testBit (i % 64) := by
  have h := GF2Poly.coeff_ofUInt64_eq_testBit (ws[i / 64]?.getD 0) (Nat.mod_lt i (by decide))
  rw [GF2Poly.ofUInt64, GF2Poly.coeff_ofWords] at h
  rw [← h]
  simp [GF2Poly.coeffWords, Nat.div_eq_of_lt (Nat.mod_lt i (by decide : 64 > 0))]

/-- Below `2^(64 * words)`, the coefficients of `polyOfCode words c` are the
bits of `c`. -/
theorem coeff_polyOfCode {words c : Nat} (hc : c < 2 ^ (64 * words)) (i : Nat) :
    (polyOfCode words c).coeff i = c.testBit i := by
  rw [polyOfCode, GF2Poly.coeff_ofWords, coeffWords_eq_testBit]
  by_cases hi : i / 64 < words
  · simp only [Array.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
    rw [decide_eq_true (Nat.mod_lt i (by decide)), Bool.true_and, Nat.div_add_mod]
  · simp only [Array.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_none, UInt64.toNat_zero, Nat.zero_testBit]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

variable (f : GF2Poly) (hirr : GF2Poly.Irreducible f)

/-- Number of words holding a code below `2^(natDegree f)`. -/
def polyWords : Nat := (f.natDegree + 63) / 64

theorem lt_polyWords (c : Nat) : c % 2 ^ f.natDegree < 2 ^ (64 * polyWords f) :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (by unfold polyWords; omega))

/-- A packed polynomial with no coefficient at or above `x^n` is zero or of
degree below `n`. -/
theorem reduced_of_coeff {g : GF2Poly} {n : Nat} (h : ∀ i, n ≤ i → g.coeff i = false) :
    g.IsZero ∨ g.natDegree < n := by
  cases hz : g.isZero
  · right
    obtain ⟨d, hd⟩ := GF2Poly.degree?_isSome_of_isZero_false hz
    rw [GF2Poly.natDegree_eq_of_degree?_eq_some hd]
    have htrue := GF2Poly.coeff_eq_true_of_degree?_eq_some hd
    refine Nat.lt_of_not_le fun hle => ?_
    rw [h d hle] at htrue
    exact Bool.noConfusion htrue
  · exact Or.inl hz

/-- The polynomial read from a code below `2^(natDegree f)` is reduced modulo
`f`. -/
theorem polyOfCode_reduced (c : Nat) :
    (polyOfCode (polyWords f) (c % 2 ^ f.natDegree)).IsZero ∨
      (polyOfCode (polyWords f) (c % 2 ^ f.natDegree)).natDegree < f.natDegree :=
  reduced_of_coeff fun i hi => by
    rw [coeff_polyOfCode (lt_polyWords f c), Nat.testBit_mod_two_pow,
      decide_eq_false (Nat.not_lt.mpr hi), Bool.false_and]

/-- Packed field element of a code: the polynomial of its low `natDegree f`
bits. -/
def gf2nPolyDecode (c : Nat) : GF2nPoly f hirr :=
  ⟨polyOfCode (polyWords f) (c % 2 ^ f.natDegree), polyOfCode_reduced f c⟩

/-- Code of a packed field element: the bit pattern of its reduced
representative. -/
def gf2nPolyEncode (x : GF2nPoly f hirr) : Nat := polyCode x.val

/-- Code sum of the arbitrary-degree packed field. -/
def gf2nPolyAdd (a b : Nat) : Nat :=
  gf2nPolyEncode f hirr (gf2nPolyDecode f hirr a + gf2nPolyDecode f hirr b)

/-- Code product of the arbitrary-degree packed field. -/
def gf2nPolyMul (a b : Nat) : Nat :=
  gf2nPolyEncode f hirr (gf2nPolyDecode f hirr a * gf2nPolyDecode f hirr b)

/-- Code negation of the arbitrary-degree packed field. -/
def gf2nPolyNeg (a : Nat) : Nat :=
  gf2nPolyEncode f hirr (-gf2nPolyDecode f hirr a)

end GF2nPoly

end Hex.Groebner.Adapter
