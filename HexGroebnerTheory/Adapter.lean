/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Extension
public import HexGroebnerTheory.CertificateNormalForm
public import HexGroebnerTheory.Member
public import HexGroebnerTheory.FieldTable
public import HexGroebnerTheory.Digits
public import HexGFqTheory.Basic
public import HexGF2Theory.Algebra

public section

/-! Presentations of the finite-field adapters.

Each adapter's codes present a Mathlib field: `Adapter.primeOf` (and so
`Adapter.prime`) presents `ZMod p` for every prime `p`, without a word bound,
`Adapter.gfq` the `HexGFqField` quotient field through its base-`p` digit
encoding, `Adapter.gf2n` the packed field `HexGF2.GF2n` through its
bit pattern, and `Adapter.gf2nPoly` the arbitrary-degree packed field
`HexGF2.GF2nPoly` through the bit pattern of its reduced representative. With
a presentation, every successful generic-route result is
sound: certified bases are reduced Gröbner bases of the original ideal,
accepted divisions are standard representations, remainders are normal forms
and membership classifications are correct. These theorems use only the
independent checkers' acceptance, never the producer. -/

namespace HexGroebnerTheory

open Hex Hex.Groebner

namespace Presentation

/-- A presentation by an encoding with a two-sided inverse on codes. The field
operations become the code operations of `Adapter.codec` by construction. -/
@[expose] def codec {K : Type} [Field K] (size : Nat) (encode : K → Nat) (decode : Nat → K)
    (encode_lt : ∀ x, encode x < size) (decode_encode : ∀ x, decode (encode x) = x)
    (encode_decode : ∀ a, a < size → encode (decode a) = a)
    (encode_zero : encode 0 = 0) (encode_one : encode 1 = 1) :
    Presentation (Adapter.codec size encode decode) K where
  encode := encode
  decode := decode
  encode_lt := encode_lt
  decode_encode := decode_encode
  encode_decode := encode_decode
  encode_zero := encode_zero
  encode_one := encode_one
  encode_add x y := by
    show encode (x + y) = encode (decode (encode x) + decode (encode y))
    rw [decode_encode, decode_encode]
  encode_mul x y := by
    show encode (x * y) = encode (decode (encode x) * decode (encode y))
    rw [decode_encode, decode_encode]
  encode_neg x := by
    show encode (-x) = encode (-decode (encode x))
    rw [decode_encode]

/-- `Adapter.primeOf p hp` presents `ZMod p` for every prime `p`, with no bound
on `p`: its codes are the least natural representatives (`Presentation.prime`). -/
@[expose] def primeOf (p : Nat) (hp : Hex.Nat.Prime p) :
    letI : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
    Presentation (Adapter.primeOf p hp).coefficients (ZMod p) :=
  letI : Fact p.Prime := ⟨Nat.prime_def.mpr hp⟩
  Presentation.prime p

section GFq

variable {p : Nat} [ZMod64.Bounds p]

private theorem coeffIndex_zero (k : Nat) :
    HexGFqTheory.FpPoly.coeffIndex k (0 : FpPoly p) = 0 := by
  induction k with
  | zero => simp [HexGFqTheory.FpPoly.coeffIndex_eq_ofDigits]
  | succ d ih =>
    rw [HexGFqTheory.FpPoly.coeffIndex_succ, ih, DensePoly.coeff_zero, Nat.zero_add]
    exact Nat.mul_eq_zero.mpr (Or.inl ZMod64.toNat_zero)

private theorem coeffIndex_one (hp : Hex.Nat.Prime p) (k : Nat) (hk : 0 < k) :
    HexGFqTheory.FpPoly.coeffIndex k (1 : FpPoly p) = 1 := by
  have h1 : 1 < p := hp.1
  have coeff (i : Nat) : ((1 : FpPoly p).coeff i).toNat = if i = 0 then 1 else 0 := by
    change ((FpPoly.C 1).coeff i).toNat = _
    rw [FpPoly.coeff_C]
    split
    · exact (ZMod64.toNat_one).trans (Nat.mod_eq_of_lt h1)
    · exact ZMod64.toNat_zero
  induction k with
  | zero => omega
  | succ d ih =>
    rw [HexGFqTheory.FpPoly.coeffIndex_succ, coeff]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [HexGFqTheory.FpPoly.coeffIndex_eq_ofDigits]
    · rw [ih hd]
      simp [show d ≠ 0 by omega]

/-- The adapter's digit code is the `HexGFqTheory` coefficient index. -/
theorem digits_eq (k : Nat) (g : FpPoly p) :
    Adapter.digits k g = HexGFqTheory.FpPoly.coeffIndex k g := by
  induction k with
  | zero => simp [Adapter.digits, HexGFqTheory.FpPoly.coeffIndex_eq_ofDigits]
  | succ d ih =>
    rw [HexGFqTheory.FpPoly.coeffIndex_succ, ← ih]
    simp [Adapter.digits, List.range_succ, List.foldl_append]

/-- The adapter's digit decoder is the `HexGFqTheory` index decoder. -/
theorem undigits_eq (k c : Nat) :
    (Adapter.undigits k c : FpPoly p) = HexGFqTheory.FpPoly.ofIndexBelowDegree k c := by
  apply DensePoly.ext_coeff
  intro i
  rcases Nat.lt_or_ge i k with hi | hi
  · rw [HexGFqTheory.FpPoly.coeff_ofIndexBelowDegree_of_lt k c i hi]
    unfold Adapter.undigits FpPoly.ofCoeffs
    rw [DensePoly.coeff_ofCoeffs]
    simp [Array.getD_eq_getD_getElem?, List.getElem?_range hi]
  · rw [HexGFqTheory.FpPoly.coeff_ofIndexBelowDegree_of_ge k c i hi]
    apply DensePoly.coeff_eq_zero_of_size_le
    unfold Adapter.undigits FpPoly.ofCoeffs
    calc (DensePoly.ofCoeffs
            ((List.range k).map (fun i => ZMod64.ofNat p (c / p ^ i))).toArray).size
        ≤ _ := DensePoly.size_ofCoeffs_le _
      _ = k := by simp
      _ ≤ i := hi

private theorem coeffIndex_digit (k : Nat) (g : FpPoly p) {i : Nat} (hi : i < k) :
    HexGFqTheory.FpPoly.coeffIndex k g / p ^ i % p = (g.coeff i).toNat := by
  rw [HexGFqTheory.FpPoly.coeffIndex_eq_ofDigits,
    HexGFqTheory.FpPoly.ofDigits_div_pow_mod ZMod64.Bounds.pPos _
      (by simp only [List.mem_map]; rintro _ ⟨j, _, rfl⟩; exact ZMod64.toNat_lt _) i
      (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_range hi]

/-- Polynomial sums add the coefficient indices digitwise. -/
theorem coeffIndex_add (k : Nat) (a b : FpPoly p) :
    HexGFqTheory.FpPoly.coeffIndex k (a + b) =
      digitAddPortable p k (HexGFqTheory.FpPoly.coeffIndex k a)
        (HexGFqTheory.FpPoly.coeffIndex k b) := by
  apply eq_of_digits ZMod64.Bounds.pPos (HexGFqTheory.FpPoly.coeffIndex_lt _ _)
    (digitAddPortable_lt ZMod64.Bounds.pPos _ _ _)
  intro i hi
  rw [digitAddPortable_digit ZMod64.Bounds.pPos _ _ _ _ hi, coeffIndex_digit _ _ hi,
    coeffIndex_digit _ _ hi, coeffIndex_digit _ _ hi, DensePoly.coeff_add_semiring]
  exact ZMod64.toNat_add _ _

private theorem size_add_le {k : Nat} {a b : FpPoly p} (ha : a.size ≤ k) (hb : b.size ≤ k) :
    (a + b).size ≤ k := by
  by_cases hle : (a + b).size ≤ k
  · exact hle
  · exfalso
    have hpos : 0 < (a + b).size := by omega
    apply DensePoly.coeff_last_ne_zero_of_pos_size (a + b) hpos
    rw [DensePoly.coeff_add_semiring, DensePoly.coeff_eq_zero_of_size_le a (by omega),
      DensePoly.coeff_eq_zero_of_size_le b (by omega)]
    exact DensePoly.AddZeroLaw.add_zero_zero

variable [ZMod64.PrimeModulus p]

/-- Base-`p` digits of reduced representatives present the `HexGFqField`
quotient field. -/
@[expose] noncomputable def gfq (f : FpPoly p) (hf : 0 < FpPoly.degree f) (hp : Hex.Nat.Prime p)
    (hirr : FpPoly.Irreducible f) :
    Presentation (Adapter.gfq f hf hp hirr).coefficients (GFqField.FiniteField f hf hp hirr) :=
  digitCodes (p := p) (k := FpPoly.degree f) (hsize := rfl) (hadd := fun x y => by
      show Adapter.digits _ (GFqField.repr (x + y)) =
        digitAddPortable p _ (Adapter.digits _ (GFqField.repr x)) (Adapter.digits _ (GFqField.repr y))
      have hx := HexGFqTheory.FpPoly.size_le_degree_succ (GFqField.repr x)
      have hy := HexGFqTheory.FpPoly.size_le_degree_succ (GFqField.repr y)
      have dx := GFqField.degree_repr_lt_degree x
      have dy := GFqField.degree_repr_lt_degree y
      rw [GFqField.repr_add, GFqRing.reduceMod_eq_self_of_degree_lt f _
          (HexGFqTheory.FpPoly.degree_lt_of_size_le _ _ (size_add_le (by omega) (by omega)) hf),
        digits_eq, digits_eq, digits_eq, coeffIndex_add]) <|
  codec (K := GFqField.FiniteField f hf hp hirr) (p ^ FpPoly.degree f)
    (fun x => Adapter.digits (FpPoly.degree f) (GFqField.repr x))
    (fun c => GFqField.ofPoly f hf hp hirr (Adapter.undigits (FpPoly.degree f) c))
    (fun x => by
      rw [digits_eq]
      exact HexGFqTheory.FpPoly.coeffIndex_lt _ _)
    (fun x => by
      rw [digits_eq, undigits_eq,
        HexGFqTheory.FpPoly.ofIndexBelowDegree_coeffIndex (GFqField.degree_repr_lt_degree x)]
      apply GFqField.ext
      apply GFqRing.ext
      simp [GFqField.ofPoly, GFqField.repr])
    (fun a ha => by
      rw [GFqField.repr_ofPoly, undigits_eq,
        GFqRing.reduceMod_eq_self_of_degree_lt f _
          (HexGFqTheory.FpPoly.ofIndexBelowDegree_degree_lt _ a hf), digits_eq]
      exact HexGFqTheory.FpPoly.coeffIndex_ofIndexBelowDegree _ ⟨a, ha⟩)
    (by
      show Adapter.digits _ (GFqRing.reduceMod f 0) = 0
      rw [GFqRing.reduceMod_eq_self_of_degree_lt f 0 (lt_of_eq_of_lt rfl hf), digits_eq,
        coeffIndex_zero])
    (by
      show Adapter.digits _ (GFqRing.reduceMod f 1) = 1
      have h1 : FpPoly.degree (1 : FpPoly p) = 0 := by
        change FpPoly.degree (FpPoly.C 1) = 0
        simp
      rw [GFqRing.reduceMod_eq_self_of_degree_lt f 1 (by omega), digits_eq,
        coeffIndex_one hp _ hf])

end GFq

section GF2n

variable {n : Nat} {irr : UInt64} {hn : 0 < n} {hn64 : n < 64}
  {hirr : GF2Poly.Irreducible (GF2Poly.ofUInt64Monic irr n)}

private theorem gf2n_ext {a b : GF2n n irr hn hn64 hirr} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  cases h
  rfl

private theorem reduced_of_lt {w : UInt64} (hw : w.toNat < 2 ^ n) :
    (GF2Poly.ofUInt64 w).isZero = true ∨ (GF2Poly.ofUInt64 w).natDegree < n := by
  by_cases hzero : (GF2Poly.ofUInt64 w).isZero = true
  · exact Or.inl hzero
  · right
    have hzeroFalse : (GF2Poly.ofUInt64 w).isZero = false := by
      cases h : (GF2Poly.ofUInt64 w).isZero <;> simp [h] at hzero ⊢
    obtain ⟨d, hd⟩ := GF2Poly.degree?_isSome_of_isZero_false hzeroFalse
    rw [GF2Poly.natDegree_eq_of_degree?_eq_some hd]
    by_cases hdn : d < n
    · exact hdn
    · have hnd : n ≤ d := Nat.le_of_not_gt hdn
      have htrue := GF2Poly.coeff_eq_true_of_degree?_eq_some hd
      have hfalse : (GF2Poly.ofUInt64 w).coeff d = false := by
        by_cases hd64 : d < 64
        · rw [GF2Poly.coeff_ofUInt64_eq_testBit w hd64]
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hnd))
        · exact GF2Poly.coeff_ofUInt64_eq_false_of_ge_64 w (Nat.le_of_not_lt hd64)
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse

/-- Reducing a word that is already below `2^n` leaves it unchanged. -/
private theorem reduce_val {w : UInt64} (hw : w.toNat < 2 ^ n) :
    (GF2n.reduce (n := n) (irr := irr) (hn := hn) (hn64 := hn64) (hirr := hirr) w).val = w := by
  apply GF2Poly.ofUInt64_injective
  change GF2Poly.ofUInt64 (GF2Poly.canonicalWordLT n hn64
    (GF2Poly.packedReduceWord n irr (GF2Poly.ofUInt64 w))) = _
  have hcanonical : GF2Poly.canonicalWordLT n hn64
      (GF2Poly.packedReduceWord n irr (GF2Poly.ofUInt64 w)) =
        GF2Poly.packedReduceWord n irr (GF2Poly.ofUInt64 w) := by
    apply UInt64.toNat_inj.mp
    simp [GF2Poly.canonicalWordLT,
      Nat.mod_eq_of_lt (GF2Poly.packedReduceWord_toNat_lt hn64 _)]
  have hred := GF2Poly.mod_degree_lt (GF2Poly.ofUInt64 w) (GF2Poly.ofUInt64Monic irr n) hirr.1
  rw [GF2Poly.natDegree_ofUInt64Monic_of_lt_64 irr hn64] at hred
  rw [hcanonical, GF2Poly.ofUInt64_packedReduceWord_eq_of_degree_lt hn64 _ hred,
    GF2Poly.mod_eq_self_of_reduced]
  rw [GF2Poly.natDegree_ofUInt64Monic_of_lt_64 irr hn64]
  exact reduced_of_lt hw

private theorem one_val : (1 : GF2n n irr hn hn64 hirr).val = 1 :=
  reduce_val (by
    show 1 < 2 ^ n
    exact Nat.one_lt_two_pow (by omega))

private theorem add_val (x y : GF2n n irr hn hn64 hirr) : (x + y).val = x.val ^^^ y.val :=
  reduce_val (by
    rw [UInt64.toNat_xor]
    exact Nat.xor_lt_two_pow x.val_lt y.val_lt)

/-- Bit patterns of packed words present the single-word field `GF2n`. -/
@[expose] noncomputable def gf2n (n : Nat) (irr : UInt64) (hn : 0 < n) (hn64 : n < 64)
    (hirr : GF2Poly.Irreducible (GF2Poly.ofUInt64Monic irr n)) :
    Presentation (Adapter.gf2n n irr hn hn64 hirr).coefficients (GF2n n irr hn hn64 hirr) :=
  digitCodes (p := 2) (k := n) (hsize := rfl) (bound := Coefficients.Table.binaryLimit) (hadd := fun x y => by
      show (x + y).val.toNat = digitAddPortable 2 n x.val.toNat y.val.toNat
      rw [digitAddPortable_two x.val_lt y.val_lt, add_val, UInt64.toNat_xor]) <|
  codec (K := GF2n n irr hn hn64 hirr) (2 ^ n) (fun x => x.val.toNat) (fun c => ⟨Adapter.word n hn64 c, Adapter.word_lt n hn64 c⟩)
    (fun x => x.val_lt)
    (fun x => by
      apply gf2n_ext
      apply UInt64.toNat_inj.mp
      show (Adapter.word n hn64 x.val.toNat).toNat = x.val.toNat
      have h := Adapter.word_lt n hn64 x.val.toNat
      unfold Adapter.word at h ⊢
      rw [Nat.mod_eq_of_lt x.val_lt] at h ⊢
      simp)
    (fun a ha => by
      show (Adapter.word n hn64 a).toNat = a
      have h64 : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn64
      unfold Adapter.word
      rw [Nat.mod_eq_of_lt ha, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans ha h64)])
    rfl
    (by
      show (1 : GF2n n irr hn hn64 hirr).val.toNat = 1
      rw [one_val]
      rfl)

end GF2n

section GF2nPoly

private theorem testBit_foldr (ws : List UInt64) (i : Nat) :
    (ws.foldr (fun (w : UInt64) (acc : Nat) => 2 ^ 64 * acc + w.toNat) 0).testBit i =
      (ws[i / 64]?.getD 0).toNat.testBit (i % 64) := by
  induction ws generalizing i with
  | nil => simp
  | cons w ws ih =>
    rw [List.foldr_cons, Nat.testBit_two_pow_mul_add _ (UInt64.toNat_lt_size w)]
    by_cases hi : i < 64
    · simp only [hi, ↓reduceIte]
      rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      rfl
    · simp only [hi, ↓reduceIte]
      rw [ih]
      have hdiv : i / 64 = (i - 64) / 64 + 1 := by omega
      have hmod : i % 64 = (i - 64) % 64 := by omega
      rw [hdiv, hmod, List.getElem?_cons_succ]

/-- Bit `i` of a polynomial's code is its coefficient of `x^i`. -/
theorem testBit_polyCode (g : GF2Poly) (i : Nat) :
    (Adapter.polyCode g).testBit i = g.coeff i := by
  rw [Adapter.polyCode, ← Array.foldr_toList, testBit_foldr, GF2Poly.coeff,
    Adapter.coeffWords_eq_testBit, Array.getElem?_toList]

variable {f : GF2Poly} {hirr : GF2Poly.Irreducible f}

/-- The code of a reduced representative is below `2^(natDegree f)`. -/
theorem polyCode_lt (x : GF2nPoly f hirr) : Adapter.polyCode x.val < 2 ^ f.natDegree :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [testBit_polyCode]
    exact GF2Poly.coeff_eq_false_of_reduced_bound_le x.val_reduced hi

/-- The sum of reduced representatives is already reduced. -/
theorem val_add (x y : GF2nPoly f hirr) : (x + y).val = x.val + y.val := by
  rw [GF2nPoly.add_val]
  apply GF2Poly.mod_eq_self_of_reduced
  apply Adapter.reduced_of_coeff
  intro i hi
  rw [GF2Poly.coeff_add_eq_bne, GF2Poly.coeff_eq_false_of_reduced_bound_le x.val_reduced hi,
    GF2Poly.coeff_eq_false_of_reduced_bound_le y.val_reduced hi]
  rfl

/-- Bit patterns of reduced representatives present the arbitrary-degree packed
field `GF2nPoly`, with the field structure of the positive-degree proof. -/
@[expose] noncomputable def gf2nPoly (f : GF2Poly) (hirr : GF2Poly.Irreducible f)
    (hdeg : 0 < f.natDegree) :
    letI : Fact (0 < f.natDegree) := ⟨hdeg⟩
    Presentation (Adapter.gf2nPoly f hirr hdeg).coefficients (GF2nPoly f hirr) :=
  letI : Fact (0 < f.natDegree) := ⟨hdeg⟩
  digitCodes (p := 2) (k := f.natDegree) (hsize := rfl) (bound := Coefficients.Table.binaryLimit)
    (hadd := fun x y => by
      show Adapter.polyCode (x + y).val =
        digitAddPortable 2 _ (Adapter.polyCode x.val) (Adapter.polyCode y.val)
      rw [digitAddPortable_two (polyCode_lt x) (polyCode_lt y)]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [testBit_polyCode, val_add, GF2Poly.coeff_add_eq_bne, Nat.testBit_xor,
        testBit_polyCode, testBit_polyCode]) <|
  codec (K := GF2nPoly f hirr) (2 ^ f.natDegree) (Adapter.gf2nPolyEncode f hirr)
    (Adapter.gf2nPolyDecode f hirr)
    polyCode_lt
    (fun x => by
      apply GF2nPoly.eq_of_val_eq
      apply GF2Poly.ext_coeff
      intro i
      show (Adapter.polyOfCode _ (Adapter.polyCode x.val % 2 ^ f.natDegree)).coeff i = _
      rw [Adapter.coeff_polyOfCode (Adapter.lt_polyWords f _), Nat.mod_eq_of_lt (polyCode_lt x),
        testBit_polyCode])
    (fun a ha => by
      apply Nat.eq_of_testBit_eq
      intro i
      show (Adapter.polyCode (Adapter.polyOfCode _ _)).testBit i = _
      rw [testBit_polyCode, Adapter.coeff_polyOfCode (Adapter.lt_polyWords f _),
        Nat.mod_eq_of_lt ha])
    (by
      show Adapter.polyCode (0 : GF2nPoly f hirr).val = 0
      rw [GF2nPoly.zero_val]
      rfl)
    (by
      show Adapter.polyCode (1 : GF2nPoly f hirr).val = 1
      rw [GF2nPoly.one_val, GF2Poly.mod_eq_self_of_reduced _ _
        (Or.inr (by rw [GF2Poly.natDegree_one]; exact hdeg))]
      rfl)

end GF2nPoly

end Presentation

namespace Adapter

variable {K : Type} [Field K] [DecidableEq K]
variable {A : Hex.Groebner.Adapter} {n : Nat} {order : TermOrder}

/-- A certified generic-route basis is the reduced Gröbner basis of the original
ideal in every field presented by the adapter's codes. -/
theorem Basis.sound {generators : Array Certificate.Polynomial}
    (basis : A.Basis n order generators) (L : Presentation A.coefficients K) :
    Setting.IsReducedBasis (A.setting n order) L generators basis.polynomials :=
  Setting.checkBasis_sound (A.setting n order) L generators basis.polynomials
    basis.certificate basis.accepted

/-- Successful generic computation returns the reduced Gröbner basis. -/
theorem basisWith_sound (limits : Extension.Limits) {generators : Array Certificate.Polynomial}
    {basis : A.Basis n order generators} {work : Nat}
    (_h : A.basisWith n order limits generators = .success basis work)
    (L : Presentation A.coefficients K) :
    Setting.IsReducedBasis (A.setting n order) L generators basis.polynomials :=
  Setting.checkBasis_sound (A.setting n order) L generators basis.polynomials
    basis.certificate basis.accepted

/-- Accepted certification proves the supplied candidate is the reduced
Gröbner basis of the original ideal. -/
theorem certifyWith_sound (limits : Extension.Limits)
    {generators candidate : Array Certificate.Polynomial}
    {basis : A.Basis n order generators} {work : Nat}
    (h : A.certifyWith n order limits generators candidate = .success basis work)
    (L : Presentation A.coefficients K) :
    Setting.IsReducedBasis (A.setting n order) L generators candidate := by
  rw [← Hex.Groebner.Adapter.certifyWith_candidate A n order limits h]
  exact Setting.checkBasis_sound (A.setting n order) L generators basis.polynomials
    basis.certificate basis.accepted

/-- An accepted generic division reconstructs the dividend with a standard
irreducible remainder. -/
theorem Division.sound {divisors : Array Certificate.Polynomial}
    {dividend : Certificate.Polynomial} (division : A.Division n order divisors dividend)
    (L : Presentation A.coefficients K) :
    let d := L.denote (n := n) (cmp := order.cmp n)
    division.value.quotients.size = divisors.size ∧
      d dividend = (∑ i : Fin divisors.size,
        d (division.value.quotients[i.val]?.getD []) * d divisors[i]) +
          d division.value.remainder ∧
      (toMonomialOrder (order.cmp n)).IsRemainder (d dividend)
        (Set.range fun i : Fin divisors.size => d divisors[i]) (d division.value.remainder) :=
  let h := Certificate.checkDivision_sound L order divisors dividend division.value
    division.accepted
  ⟨h.2.2.1, h.2.2.2⟩

/-- Division by a certified basis yields the unique normal form modulo the
original ideal. -/
theorem divideWith_sound (limits : Extension.Limits) {generators : Array Certificate.Polynomial}
    (basis : A.Basis n order generators) {dividend : Certificate.Polynomial}
    {division : A.Division n order basis.polynomials dividend}
    (_h : A.divideWith n order limits basis dividend = .ok division)
    (L : Presentation A.coefficients K) :
    Setting.IsNormalForm (A.setting n order) L generators basis.polynomials dividend
        (Setting.denote (A.setting n order) L division.value.remainder) ∧
      ∀ r, Setting.IsNormalForm (A.setting n order) L generators basis.polynomials dividend r →
        r = Setting.denote (A.setting n order) L division.value.remainder :=
  Setting.normalForm_spec (A.setting n order) L generators basis.polynomials basis.certificate
    dividend division.value basis.accepted division.accepted

/-- The adapter normal form is the unique normal form modulo the original ideal. -/
theorem normalFormWith_sound (limits : Extension.Limits) {generators : Array Certificate.Polynomial}
    (basis : A.Basis n order generators) {target : Certificate.Polynomial}
    {division : A.Division n order basis.polynomials target}
    (h : A.normalFormWith n order limits basis target = .ok division)
    (L : Presentation A.coefficients K) :
    Setting.IsNormalForm (A.setting n order) L generators basis.polynomials target
        (Setting.denote (A.setting n order) L division.value.remainder) ∧
      ∀ r, Setting.IsNormalForm (A.setting n order) L generators basis.polynomials target r →
        r = Setting.denote (A.setting n order) L division.value.remainder :=
  divideWith_sound limits basis h L

/-- Both membership classifications are correct for the original ideal. -/
theorem memberWith_sound (limits : Extension.Limits) {generators : Array Certificate.Polynomial}
    (basis : A.Basis n order generators) {target : Certificate.Polynomial}
    {result : A.Membership n order generators target}
    (_h : A.memberWith n order limits basis target = .ok result)
    (L : Presentation A.coefficients K) :
    match result with
    | .member .. => Setting.denote (A.setting n order) L target ∈ Ideal.span
        (Set.range fun i : Fin generators.size => Setting.denote (A.setting n order) L generators[i])
    | .nonmember .. => Setting.denote (A.setting n order) L target ∉ Ideal.span
        (Set.range fun i : Fin generators.size =>
          Setting.denote (A.setting n order) L generators[i]) := by
  cases result with
  | member witness accepted =>
    exact Setting.checkMember_sound (A.setting n order) L generators target witness accepted
  | nonmember witness accepted =>
    exact Setting.checkNonmember_sound (A.setting n order) L generators target witness accepted

/-- The generic soundness theorems apply to the arbitrary-degree packed field
through `Presentation.gf2nPoly`. -/
example (f : GF2Poly) (hirr : GF2Poly.Irreducible f) (hdeg : 0 < f.natDegree)
    (limits : Extension.Limits) {generators : Array Certificate.Polynomial}
    {basis : (Hex.Groebner.Adapter.gf2nPoly f hirr hdeg).Basis n order generators} {work : Nat}
    (h : (Hex.Groebner.Adapter.gf2nPoly f hirr hdeg).basisWith n order limits generators =
      .success basis work) :
    letI : Fact (0 < f.natDegree) := ⟨hdeg⟩
    Setting.IsReducedBasis ((Hex.Groebner.Adapter.gf2nPoly f hirr hdeg).setting n order)
      (Presentation.gf2nPoly f hirr hdeg) generators basis.polynomials :=
  letI : Fact (0 < f.natDegree) := ⟨hdeg⟩
  basisWith_sound limits h _

end Adapter

end HexGroebnerTheory
