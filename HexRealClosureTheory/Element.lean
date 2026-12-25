/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.Canonical
public import HexRealClosure.Element
public import HexRealAlgebraicTheory.Laws

public section

/-!
# Semantics of packed selected-root elements

Interprets `Element d`, a packed rational polynomial at a checked rational selected root `d`, by
its canonical real algebraic value `Element.value`. Packing, which reduces modulo the defining
polynomial when that is monic with integer coefficients, preserves the value
(`Element.packedPoly_value`) and integer coefficients (`Element.clean_mod_monic`,
`Element.packedPoly_clean`). `Element.eq_zero_iff`, the `value_*`
lemmas and `Element.inverse?_sound` show that zero tests, ring operations, inversion, division,
signs (`Element.sign_sound`) and equality tests (`Element.equal_iff`) are exact, and that
`transport`, `rebind` and `refine` preserve values.

`valueField d` is the subfield of `Hex.RealAlgebraicNumber` of these values, and `Value d` is the
resulting ordered field; `Element.toValue` is a surjection onto it compatible with all operations.
`Root.Handle.Value.toValue` and its lemmas give the same interpretation for cached coefficients of a
`Root.Handle`.
-/

namespace Hex.RealClosure

/-- The zero test `isZero d p` succeeds exactly when `p` evaluates to zero at the selected
canonical root. -/
theorem isZero_iff {context : Nat} (d : Root context) (p : DensePoly Rat) :
    isZero d p = true ↔ evalCanonical p d.toCanonical = 0 :=
  Hex.RealAlgebraicNumber.Laws.beq_iff _ _

/-- The zero polynomial evaluates to zero at every real algebraic number. -/
theorem evalCanonical_zero (x : Hex.RealAlgebraicNumber) :
    evalCanonical (0 : DensePoly Rat) x = 0 := by
  apply Hex.RealAlgebraicNumber.toReal_injective
  rw [evalCanonical_real]
  simp [realPoly]

/-- Reducing modulo the defining polynomial `d.raw.head` does not change the value at the
selected root, since that root is a zero of the defining polynomial. -/
theorem evalCanonical_mod {context : Nat} (d : Root context) (p : DensePoly Rat) :
    evalCanonical (p % d.raw.head) d.toCanonical =
      evalCanonical p d.toCanonical := by
  apply Hex.RealAlgebraicNumber.toReal_injective
  rw [evalCanonical_real, evalCanonical_real, d.toCanonical_real]
  have hspec := DensePoly.divMod_spec p d.raw.head
  have hroot : (realPoly d.raw.head).eval d.real = 0 := by
    simpa using Expression.denote_head (d := d)
  have heval := congrArg (fun f : DensePoly Rat => (realPoly f).eval d.real) hspec
  rw [realPoly_add, Polynomial.eval_add, realPoly_mul,
    Polynomial.eval_mul, hroot, mul_zero, zero_add] at heval
  rw [DensePoly.mod_eq_divMod]
  exact heval

/-- Packing a polynomial preserves its value at the selected root. -/
theorem Element.packedPoly_value {context : Nat} (d : Root context)
    (p : DensePoly Rat) :
    evalCanonical (packedPoly d p) d.toCanonical =
      evalCanonical p d.toCanonical := by
  unfold packedPoly
  split
  · exact evalCanonical_mod d p
  · rfl

/-- `clean p` holds exactly when every coefficient of `p` has denominator one, i.e. `p` has
integer coefficients. -/
theorem Element.clean_iff_coeff (p : DensePoly Rat) :
    clean p = true ↔ ∀ i, (p.coeff i).den = 1 := by
  constructor
  · intro h i
    by_cases hi : i < p.toArray.size
    · have hc := (Array.all_eq_true.mp h) i hi
      have hcoeff : p.toArray[i] = p.coeff i := by
        rw [← DensePoly.toArray_getD p i]
        have hip : i < p.size := by simpa using hi
        simp [Array.getD, hip]
      simpa [clean, hcoeff] using hc
    · have hc : p.coeff i = 0 := by
        apply DensePoly.coeff_eq_zero_of_size_le
        simpa [DensePoly.toArray_size] using Nat.le_of_not_gt hi
      simp [hc]
  · intro h
    apply Array.all_eq_true.mpr
    intro i hi
    have hc := h i
    have hcoeff : p.toArray[i] = p.coeff i := by
      rw [← DensePoly.toArray_getD p i]
      have hip : i < p.size := by simpa using hi
      simp [Array.getD, hip]
    simpa [clean, hcoeff] using hc

/-- The integer polynomial whose coefficients are the numerators of the stored coefficients of
`p`. -/
private noncomputable def integerPoly (p : DensePoly Rat) : Polynomial Int :=
  HexPolyTheory.toPolynomial (DensePoly.ofCoeffs (p.toArray.map Rat.num))

/-- If `Element.clean p = true`, then mapping `integerPoly p` along the cast `Int → Rat` gives
`HexPolyTheory.toPolynomial p`. -/
private theorem integerPoly_map (p : DensePoly Rat) (hp : Element.clean p = true) :
    (integerPoly p).map (Int.castRingHom Rat) = HexPolyTheory.toPolynomial p := by
  ext i
  simp only [Polynomial.coeff_map, integerPoly, HexPolyTheory.coeff_toPolynomial,
    DensePoly.coeff_ofCoeffs]
  by_cases hi : i < p.toArray.size
  · have hcoeff : p.toArray[i] = p.coeff i := by
      rw [← DensePoly.toArray_getD p i]
      have hip : i < p.size := by simpa using hi
      simp [Array.getD, hip]
    have hden := (Element.clean_iff_coeff p).mp hp i
    have hip : i < p.size := by simpa using hi
    simp [Array.getD, hip, hcoeff, Rat.intCast_num_of_den_eq_one hden]
  · have hzero : p.coeff i = 0 := by
      apply DensePoly.coeff_eq_zero_of_size_le
      simpa using Nat.le_of_not_gt hi
    have hip : ¬ i < p.size := by simpa using hi
    simp [Array.getD, hip, hzero]
    rfl

/-- If `Element.clean p = true` and `p.leadingCoeff = 1`, then `integerPoly p` is monic, since
mapping it along the injective cast `Int → Rat` gives `HexPolyTheory.toPolynomial p`. -/
private theorem integerPoly_monic (p : DensePoly Rat)
    (hp : Element.clean p = true) (hm : p.leadingCoeff = 1) :
    (integerPoly p).Monic := by
  apply Polynomial.monic_of_injective
    (f := Int.castRingHom Rat) (by
      intro a b h
      have hc : (a : Rat) = (b : Rat) := h
      exact Int.cast_injective hc)
  rw [integerPoly_map p hp]
  change (HexPolyTheory.toPolynomial p).leadingCoeff = 1
  simpa using hm

/-- The remainder of a polynomial with integer coefficients modulo a monic polynomial with
integer coefficients again has integer coefficients. -/
theorem Element.clean_mod_monic (p q : DensePoly Rat)
    (hp : clean p = true) (hq : clean q = true)
    (hm : q.leadingCoeff = 1) : clean (p % q) = true := by
  let P := integerPoly p
  let Q := integerPoly q
  let f := Int.castRingHom Rat
  have hmonic : Q.Monic := integerPoly_monic q hq hm
  have hmap : HexPolyTheory.toPolynomial (p % q) = (P %ₘ Q).map f := by
    calc
      HexPolyTheory.toPolynomial (p % q) =
          HexPolyTheory.toPolynomial p % HexPolyTheory.toPolynomial q :=
        HexPolyTheory.toPolynomial_mod p q
      _ = P.map f % Q.map f := by rw [integerPoly_map p hp, integerPoly_map q hq]
      _ = P.map f %ₘ Q.map f := by
        rw [Polynomial.modByMonic_eq_mod (P.map f) (hmonic.map f)]
      _ = (P %ₘ Q).map f := (Polynomial.map_modByMonic f hmonic).symm
  apply (clean_iff_coeff (p % q)).2
  intro i
  have hc := congrArg (fun s : Polynomial Rat => s.coeff i) hmap
  have hcoeff : (p % q).coeff i = (((P %ₘ Q).coeff i : Int) : Rat) := by
    simpa [HexPolyTheory.coeff_toPolynomial] using hc
  rw [hcoeff]
  simp

/-- Packing preserves integer coefficients: reduction happens only modulo a monic defining
polynomial with integer coefficients. -/
theorem Element.packedPoly_clean {context : Nat} (d : Root context)
    (p : DensePoly Rat) (hp : clean p = true) :
    clean (packedPoly d p) = true := by
  unfold packedPoly
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact clean_mod_monic p d.raw.head hp h.2 h.1
  · exact hp

namespace Element

/-- The element packed from `p` has the value of `p` at the selected root. -/
theorem ofPoly_value {context : Nat} {d : Root context} (p : DensePoly Rat) :
    (ofPoly p : Element d).value = evalCanonical p d.toCanonical := by
  let stored := packedPoly d p
  have hp := packedPoly_value d p
  by_cases h : isZero d stored = false
  · simp [ofPoly, stored, h, value, hp]
  · have ht : isZero d stored = true := Bool.eq_true_of_ne_false h
    have hz := (isZero_iff d stored).mp ht
    have hzero : evalCanonical p d.toCanonical = 0 := by
      rw [← hp]
      exact hz
    simp [ofPoly, stored, h, value, hzero]

/-- Packing a polynomial with integer coefficients stores a polynomial with integer
coefficients. -/
theorem ofPoly_clean {context : Nat} {d : Root context}
    (p : DensePoly Rat) (hp : clean p = true) :
    clean (ofPoly p : Element d).polynomial = true := by
  let stored := packedPoly d p
  have hclean := packedPoly_clean d p hp
  by_cases h : isZero d stored = false
  · simpa [ofPoly, polynomial, stored, h] using hclean
  · have hzero : clean (0 : DensePoly Rat) = true := by
      apply (clean_iff_coeff 0).2
      intro i
      simp
    simpa [ofPoly, polynomial, stored, h] using hzero

/-- The value of an element is its stored polynomial evaluated at the selected root. -/
theorem value_eq_eval {context : Nat} {d : Root context} (a : Element d) :
    a.value = evalCanonical a.polynomial d.toCanonical := by
  cases a with
  | none => simp [value, polynomial, evalCanonical_zero]
  | some v => rfl

/-- The real value of an element equals the real denotation of its expression. -/
theorem value_eq_denote {context : Nat} {d : Root context} (a : Element d) :
    a.value.toReal = a.toExpression.denote := by
  rw [value_eq_eval, evalCanonical_real, d.toCanonical_real]
  rfl

/-- An element is the zero representative exactly when its value is zero, so zero has a
unique representation. -/
theorem eq_zero_iff {context : Nat} {d : Root context} (a : Element d) :
    a = 0 ↔ a.value = 0 := by
  cases a with
  | none =>
    change (none : Element d) = none ↔ (0 : Hex.RealAlgebraicNumber) = 0
    simp
  | some v =>
    have hne : isZero d v.1 = false := v.2
    have hv : evalCanonical v.1 d.toCanonical ≠ 0 := by
      intro hz
      have hb := (isZero_iff d v.1).mpr hz
      simp [hne] at hb
    simp [value, hv]

/-- Packing `p` gives zero exactly when `p` vanishes at the selected root. -/
theorem ofPoly_eq_zero_iff {context : Nat} {d : Root context} (p : DensePoly Rat) :
    (ofPoly p : Element d) = 0 ↔ evalCanonical p d.toCanonical = 0 := by
  rw [eq_zero_iff, ofPoly_value]

/-- Addition of elements adds values. -/
theorem value_add {context : Nat} {d : Root context} (a b : Element d) :
    (add a b).value = a.value + b.value := by
  have h := Expression.toCanonical_add a.toExpression b.toExpression
  rw [add, ofPoly_value, value_eq_eval a, value_eq_eval b]
  simpa [Expression.toCanonical, Expression.add, toExpression] using h

/-- Multiplication of elements multiplies values. -/
theorem value_mul {context : Nat} {d : Root context} (a b : Element d) :
    (mul a b).value = a.value * b.value := by
  have h := Expression.toCanonical_mul a.toExpression b.toExpression
  rw [mul, ofPoly_value, value_eq_eval a, value_eq_eval b]
  simpa [Expression.toCanonical, Expression.mul, toExpression] using h

/-- Negation of an element negates its value. -/
theorem value_neg {context : Nat} {d : Root context} (a : Element d) :
    (neg a).value = -a.value := by
  cases a with
  | none => simp [neg, value]
  | some v =>
    rw [neg, ofPoly_value]
    apply Hex.RealAlgebraicNumber.toReal_injective
    rw [evalCanonical_real, d.toCanonical_real,
      Hex.RealAlgebraicNumber.neg_toReal, value_eq_denote]
    exact Expression.denote_neg (⟨v.1⟩ : Expression d)

/-- Subtraction of elements subtracts values. -/
theorem value_sub {context : Nat} {d : Root context} (a b : Element d) :
    (sub a b).value = a.value - b.value := by
  rw [sub, ofPoly_value]
  apply Hex.RealAlgebraicNumber.toReal_injective
  rw [evalCanonical_real, d.toCanonical_real,
    Hex.RealAlgebraicNumber.sub_toReal,
    value_eq_denote, value_eq_denote]
  exact Expression.denote_sub a.toExpression b.toExpression

/-- The zero element has value zero. -/
theorem value_zero {context : Nat} {d : Root context} :
    (0 : Element d).value = 0 := rfl

/-- The element one has value one. -/
theorem value_one {context : Nat} {d : Root context} :
    (1 : Element d).value = 1 := by
  change (ofPoly (1 : DensePoly Rat) : Element d).value = 1
  rw [ofPoly_value]
  apply Hex.RealAlgebraicNumber.toReal_injective
  rw [evalCanonical_real, d.toCanonical_real,
    Hex.RealAlgebraicNumber.one_toReal]
  simpa [Expression.denote, Expression.one] using Expression.denote_one (d := d)

/-- For an expression with nonzero denotation, the packed inverse candidate has the inverse of
the expression's canonical value. -/
theorem candidate_value {context : Nat} {d : Root context} (e : Expression d)
    (ha : e.denote ≠ 0) :
    (ofPoly e.inverseCandidate.polynomial : Element d).value =
      e.toCanonical⁻¹ := by
  rw [ofPoly_value]
  apply Hex.RealAlgebraicNumber.toReal_injective
  rw [evalCanonical_real, d.toCanonical_real,
    Hex.RealAlgebraicNumber.inv_toReal, Expression.toCanonical_real]
  exact eq_inv_of_mul_eq_one_right
    (Expression.candidate_mul_eq_one_of_nonzero e ha)

/-- Inversion of elements inverts values, with the inverse of zero equal to zero. -/
theorem value_inv {context : Nat} {d : Root context} (a : Element d) :
    (inv a).value = a.value⁻¹ := by
  cases a with
  | none =>
    change (0 : Hex.RealAlgebraicNumber) = (0 : Hex.RealAlgebraicNumber)⁻¹
    exact Hex.RealAlgebraicNumber.Laws.inv_zero.symm
  | some v =>
    let e : Expression d := ⟨v.1⟩
    have ha : e.denote ≠ 0 := by
      intro hz
      have hr : (evalCanonical v.1 d.toCanonical).toReal = 0 := by
        rw [evalCanonical_real, d.toCanonical_real]
        exact hz
      have he : evalCanonical v.1 d.toCanonical = 0 :=
        Hex.RealAlgebraicNumber.toReal_injective (by simpa using hr)
      have hb := (isZero_iff d v.1).mpr he
      simp [v.2] at hb
    simpa only [inv, value, Expression.toCanonical, e] using
      candidate_value e ha

/-- `inverse?` fails exactly on the zero element. -/
theorem inverse?_none_iff {context : Nat} {d : Root context} (a : Element d) :
    a.inverse? = none ↔ a = 0 := by
  cases a with
  | none =>
    change (none : Option (Element d)) = none ↔ (none : Element d) = none
    simp
  | some v => simp [inverse?]

/-- On a nonzero element, `inverse?` returns `inv a`. -/
theorem inverse?_eq_some_inv {context : Nat} {d : Root context} (a : Element d)
    (ha : a ≠ 0) : a.inverse? = some (inv a) := by
  cases a with
  | none => contradiction
  | some v => rfl

/-- An inverse returned by `inverse?` is a multiplicative inverse of the value. -/
theorem inverse?_sound {context : Nat} {d : Root context} (a b : Element d)
    (h : a.inverse? = some b) : a.value * b.value = 1 := by
  have ha : a ≠ 0 := by
    intro hz
    have hn := (inverse?_none_iff a).mpr hz
    simp [hn] at h
  rw [inverse?_eq_some_inv a ha] at h
  cases Option.some.inj h
  rw [value_inv]
  apply Hex.RealAlgebraicNumber.Laws.mul_inv_cancel
  intro hv
  exact ha ((eq_zero_iff a).mpr hv)

/-- Element division divides values. -/
theorem value_div {context : Nat} {d : Root context} (a b : Element d) :
    (a / b).value = a.value / b.value := by
  change (mul a (inv b)).value = a.value / b.value
  rw [value_mul, value_inv]
  exact (Hex.RealAlgebraicNumber.Laws.div_eq_mul_inv _ _).symm

/-- The element cast from a natural number `n` has value `n`. -/
theorem value_natCast {context : Nat} {d : Root context} (n : Nat) :
    (n : Element d).value = (n : Hex.RealAlgebraicNumber) := by
  change (ofPoly (DensePoly.C (n : Rat)) : Element d).value =
    Hex.RealAlgebraicNumber.ofRat n
  rw [ofPoly_value]
  apply Hex.RealAlgebraicNumber.toReal_injective
  rw [evalCanonical_real, d.toCanonical_real,
    Hex.RealAlgebraicNumber.ofRat_toReal]
  simp [realPoly, HexPolyTheory.Interpret.interpret_C, ratCast]

/-- The computed sign of an element is the sign of the real number its expression denotes. -/
theorem sign_sound {context : Nat} {d : Root context} (a : Element d) :
    a.sign = (SignType.sign a.toExpression.denote : Int) := by
  rw [sign, Hex.RealAlgebraicNumber.sign_eq, value_eq_denote]
  by_cases hn : a.toExpression.denote < 0
  · simp [hn, sign_eq_neg_one_iff.mpr hn]
  · by_cases hz : a.toExpression.denote = 0
    · simp [hz]
    · have hp : 0 < a.toExpression.denote :=
        lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz)
      simp [hn, hz, sign_eq_one_iff.mpr hp]

/-- The computed sign of an element is `0` exactly when the element is zero. -/
theorem sign_zero_iff {context : Nat} {d : Root context} (a : Element d) :
    a.sign = 0 ↔ a = 0 := by
  rw [sign, Hex.RealAlgebraicNumber.sign_eq]
  have hreal : a.value.toReal = 0 ↔ a.value = 0 := by
    constructor
    · intro h
      apply Hex.RealAlgebraicNumber.toReal_injective
      simpa using h
    · intro h
      simp [h]
  rw [eq_zero_iff, ← hreal]
  by_cases hn : a.value.toReal < 0
  · simp [hn, ne_of_lt hn]
  · by_cases hz : a.value.toReal = 0
    · simp [hz]
    · simp [hn, hz]

/-- The equality test `equal a b` succeeds exactly when `a` and `b` have the same value, even
when their stored polynomials differ. -/
theorem equal_iff {context : Nat} {d : Root context} (a b : Element d) :
    equal a b = true ↔ a.value = b.value := by
  rw [equal, Option.isNone_iff_eq_none]
  change sub a b = (0 : Element d) ↔ a.value = b.value
  rw [eq_zero_iff, value_sub]
  exact sub_eq_zero

/-- Transporting an element along a checked re-encoding of the selected root preserves its
value. -/
theorem value_transport {context : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : SignDet.Reencoding d head lower upper) (a : Element d) :
    (transport r a).value = a.value := by
  cases a with
  | none => rfl
  | some v =>
    rw [transport, ofPoly_value]
    apply Hex.RealAlgebraicNumber.toReal_injective
    rw [evalCanonical_real, Root.toCanonical_real r.target, value_eq_denote]
    exact Expression.denote_transport r (⟨v.1⟩ : Expression d)

/-- Rebinding an element to the context version specified by `r` preserves its value. -/
theorem value_rebind {context version : Nat} {d : Root context}
    (r : Rebinding d version) (a : Element d) :
    (rebind r a).value = a.value := by
  cases a with
  | none => rfl
  | some v =>
    rw [rebind, ofPoly_value]
    apply Hex.RealAlgebraicNumber.toReal_injective
    rw [evalCanonical_real, Root.toCanonical_real r.target, value_eq_denote]
    exact Expression.denote_rebind r (⟨v.1⟩ : Expression d)

/-- Repacking an element in the target of a checked root re-encoding and context
rebinding preserves its value. -/
theorem value_refine {context version : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : Refinement d head lower upper version) (a : Element d) :
    (refine r a).value = a.value := by
  cases a with
  | none => rfl
  | some v =>
    rw [refine, ofPoly_value, value_eq_eval (some v : Element d)]
    simpa [Expression.toCanonical, Expression.refine, Expression.rebind,
      Expression.transport, toExpression, polynomial] using
      Expression.toCanonical_refine r (⟨v.1⟩ : Expression d)

/-- Transport sends exactly the zero element to zero. -/
theorem transport_zero_iff {context : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : SignDet.Reencoding d head lower upper) (a : Element d) :
    transport r a = 0 ↔ a = 0 := by
  rw [eq_zero_iff (transport r a), eq_zero_iff a, value_transport]

/-- Rebinding sends exactly the zero element to zero. -/
theorem rebind_zero_iff {context version : Nat} {d : Root context}
    (r : Rebinding d version) (a : Element d) :
    rebind r a = 0 ↔ a = 0 := by
  rw [eq_zero_iff (rebind r a), eq_zero_iff a, value_rebind]

/-- Refinement sends exactly the zero element to zero. -/
theorem refine_zero_iff {context version : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : Refinement d head lower upper version) (a : Element d) :
    refine r a = 0 ↔ a = 0 := by
  rw [eq_zero_iff (refine r a), eq_zero_iff a, value_refine]

end Element

/-- The values of packed rational selected-root expressions form a subfield
of the canonical real algebraic numbers. -/
def valueField {context : Nat} (d : Root context) :
    Subfield Hex.RealAlgebraicNumber where
  carrier := {x | ∃ a : Element d, a.value = x}
  zero_mem' := ⟨0, Element.value_zero⟩
  one_mem' := ⟨1, Element.value_one⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, Element.value_add a b⟩
  neg_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, Element.value_neg a⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, Element.value_mul a b⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, Element.value_inv a⟩

/-- The lawful semantic field of a checked rational selected root. -/
abbrev Value {context : Nat} (d : Root context) := valueField d

/-- Forget the stored polynomial while retaining its exact selected value. -/
def Element.toValue {context : Nat} {d : Root context} (a : Element d) : Value d :=
  ⟨a.value, by
    change ∃ b : Element d, b.value = a.value
    exact ⟨a, rfl⟩⟩

/-- The underlying real algebraic number of `a.toValue` is `a.value`. -/
theorem Element.toValue_val {context : Nat} {d : Root context}
    (a : Element d) : a.toValue.val = a.value := by
  simp [Element.toValue]

/-- `toValue` identifies two elements exactly when the equality test `Element.equal` succeeds. -/
theorem Element.toValue_eq_iff {context : Nat} {d : Root context}
    (a b : Element d) : a.toValue = b.toValue ↔ Element.equal a b = true := by
  rw [Element.equal_iff]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

/-- Every member of `Value d` is the value of some element. -/
theorem Element.toValue_surjective {context : Nat} {d : Root context} :
    Function.Surjective (Element.toValue (d := d)) := by
  intro x
  obtain ⟨a, ha⟩ := x.property
  refine ⟨a, ?_⟩
  exact Subtype.ext ha

/-- `toValue` sends the zero element to zero. -/
theorem Element.toValue_zero {context : Nat} {d : Root context} :
    (0 : Element d).toValue = 0 :=
  Subtype.ext (Element.value_zero (d := d))

/-- `toValue` sends an element to zero exactly when it is the zero element. -/
theorem Element.toValue_eq_zero_iff {context : Nat} {d : Root context}
    (a : Element d) : a.toValue = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply (Element.eq_zero_iff a).mpr
    have hv := congrArg Subtype.val h
    simpa [Element.toValue] using hv
  · intro h
    subst a
    exact Element.toValue_zero (d := d)

/-- `toValue` sends the unit element to one. -/
theorem Element.toValue_one {context : Nat} {d : Root context} :
    (1 : Element d).toValue = 1 := by
  apply Subtype.ext
  simpa only [Element.toValue, OneMemClass.coe_one] using
    Element.value_one (d := d)

/-- `toValue` commutes with addition. -/
theorem Element.toValue_add {context : Nat} {d : Root context}
    (a b : Element d) : (a + b).toValue = a.toValue + b.toValue :=
  Subtype.ext (Element.value_add a b)

/-- `toValue` commutes with negation. -/
theorem Element.toValue_neg {context : Nat} {d : Root context}
    (a : Element d) : (-a).toValue = -a.toValue :=
  Subtype.ext (Element.value_neg a)

/-- `toValue` commutes with subtraction. -/
theorem Element.toValue_sub {context : Nat} {d : Root context}
    (a b : Element d) : (a - b).toValue = a.toValue - b.toValue :=
  Subtype.ext (Element.value_sub a b)

/-- `toValue` commutes with multiplication. -/
theorem Element.toValue_mul {context : Nat} {d : Root context}
    (a b : Element d) : (a * b).toValue = a.toValue * b.toValue :=
  Subtype.ext (Element.value_mul a b)

/-- `toValue` commutes with inversion. -/
theorem Element.toValue_inv {context : Nat} {d : Root context}
    (a : Element d) : a⁻¹.toValue = a.toValue⁻¹ :=
  Subtype.ext (Element.value_inv a)

/-- `toValue` commutes with division. -/
theorem Element.toValue_div {context : Nat} {d : Root context}
    (a b : Element d) : (a / b).toValue = a.toValue / b.toValue :=
  Subtype.ext (Element.value_div a b)

/-- `toValue` commutes with the natural-number cast. -/
theorem Element.toValue_natCast {context : Nat} {d : Root context} (n : Nat) :
    (n : Element d).toValue = (n : Value d) :=
  Subtype.ext (Element.value_natCast (d := d) n)

example {context : Nat} (d : Root context) : Field (Value d) := inferInstance
example {context : Nat} (d : Root context) : LinearOrder (Value d) := inferInstance
example {context : Nat} (d : Root context) : IsStrictOrderedRing (Value d) := inferInstance

namespace Root.Handle.Value

/-- The lawful selected-root value of a cached packed coefficient. This map
need not be injective on nonzero stored representatives. -/
noncomputable def toValue {context : Nat} {d : Root context}
    {h : Root.Handle d} (a : Root.Handle.Value h) : Hex.RealClosure.Value d :=
  a.stored.toValue

/-- The underlying real algebraic number of a cached coefficient's `toValue` is its value. -/
theorem toValue_val {context : Nat} {d : Root context}
    {h : Root.Handle d} (a : Root.Handle.Value h) :
    a.toValue.val = a.value := by
  rw [toValue, Element.toValue_val, Root.Handle.Value.value_eq]

/-- A cached coefficient is zero exactly when its value is zero. -/
theorem eq_zero_iff {context : Nat} {d : Root context}
    {h : Root.Handle d} (a : Root.Handle.Value h) :
    a = 0 ↔ a.value = 0 := by
  cases a with
  | mk stored =>
    constructor
    · intro ha
      have hs : stored = 0 := congrArg
        (fun x : Root.Handle.Value h => x.stored) ha
      simpa [Root.Handle.Value.value_eq] using
        (Element.eq_zero_iff stored).mp hs
    · intro hv
      have hs : stored = 0 := (Element.eq_zero_iff stored).mpr
        (by simpa [Root.Handle.Value.value_eq] using hv)
      cases hs
      rfl

/-- Addition of cached coefficients adds values. -/
theorem value_add {context : Nat} {d : Root context}
    {h : Root.Handle d} (a b : Root.Handle.Value h) :
    (a + b).value = a.value + b.value := by
  have hv := Element.value_add a.stored b.stored
  change (a.stored + b.stored).value = _ at hv
  simpa only [Root.Handle.Value.value_eq, Root.Handle.Value.stored_add] using
    hv

/-- The zero cached coefficient has value zero. -/
theorem value_zero {context : Nat} {d : Root context}
    {h : Root.Handle d} :
    (0 : Root.Handle.Value h).value = 0 := by
  rw [Root.Handle.Value.value_eq, Root.Handle.Value.stored_zero]
  exact Element.value_zero

/-- The unit cached coefficient has value one. -/
theorem value_one {context : Nat} {d : Root context}
    {h : Root.Handle d} :
    (1 : Root.Handle.Value h).value = 1 := by
  rw [Root.Handle.Value.value_eq, Root.Handle.Value.stored_one]
  exact Element.value_one

/-- Negation of cached coefficients negates values. -/
theorem value_neg {context : Nat} {d : Root context}
    {h : Root.Handle d} (a : Root.Handle.Value h) :
    (-a).value = -a.value := by
  have hv := Element.value_neg a.stored
  change (-a.stored).value = _ at hv
  simpa only [Root.Handle.Value.value_eq, Root.Handle.Value.stored_neg] using
    hv

/-- Multiplication of cached coefficients multiplies values. -/
theorem value_mul {context : Nat} {d : Root context}
    {h : Root.Handle d} (a b : Root.Handle.Value h) :
    (a * b).value = a.value * b.value := by
  have hv := Element.value_mul a.stored b.stored
  change (a.stored * b.stored).value = _ at hv
  simpa only [Root.Handle.Value.value_eq, Root.Handle.Value.stored_mul] using
    hv

/-- Subtraction of cached coefficients subtracts values. -/
theorem value_sub {context : Nat} {d : Root context}
    {h : Root.Handle d} (a b : Root.Handle.Value h) :
    (a - b).value = a.value - b.value := by
  have hv := Element.value_sub a.stored b.stored
  change (a.stored - b.stored).value = _ at hv
  simpa only [Root.Handle.Value.value_eq, Root.Handle.Value.stored_sub] using
    hv

/-- Inversion of cached coefficients inverts values, with the inverse of zero equal to zero. -/
theorem value_inv {context : Nat} {d : Root context}
    {h : Root.Handle d} (a : Root.Handle.Value h) :
    (a⁻¹).value = a.value⁻¹ := by
  have hv := Element.value_inv a.stored
  change (a.stored⁻¹).value = _ at hv
  simpa only [Root.Handle.Value.value_eq, Root.Handle.Value.stored_inv] using
    hv

/-- Division of cached coefficients divides values. -/
theorem value_div {context : Nat} {d : Root context}
    {h : Root.Handle d} (a b : Root.Handle.Value h) :
    (a / b).value = a.value / b.value := by
  have hv := Element.value_div a.stored b.stored
  simpa only [Root.Handle.Value.value_eq, Root.Handle.Value.stored_div] using
    hv

/-- The cached coefficient cast from a natural number `n` has value `n`. -/
theorem value_natCast {context : Nat} {d : Root context}
    {h : Root.Handle d} (n : Nat) :
    (n : Root.Handle.Value h).value = (n : Hex.RealAlgebraicNumber) := by
  rw [Root.Handle.Value.value_eq, Root.Handle.Value.stored_natCast]
  exact Element.value_natCast n

/-- `toValue` on cached coefficients commutes with addition. -/
theorem toValue_add {context : Nat} {d : Root context}
    {h : Root.Handle d} (a b : Root.Handle.Value h) :
    (a + b).toValue = a.toValue + b.toValue := by
  change (a + b).stored.toValue =
    a.stored.toValue + b.stored.toValue
  rw [Root.Handle.Value.stored_add]
  exact Element.toValue_add a.stored b.stored

/-- `toValue` on cached coefficients commutes with multiplication. -/
theorem toValue_mul {context : Nat} {d : Root context}
    {h : Root.Handle d} (a b : Root.Handle.Value h) :
    (a * b).toValue = a.toValue * b.toValue := by
  change (a * b).stored.toValue =
    a.stored.toValue * b.stored.toValue
  rw [Root.Handle.Value.stored_mul]
  exact Element.toValue_mul a.stored b.stored

/-- The sign of a cached coefficient is the sign of the real number denoted by its stored
element's expression. -/
theorem sign_sound {context : Nat} {d : Root context}
    {h : Root.Handle d} (a : Root.Handle.Value h) :
    a.sign = (SignType.sign a.stored.toExpression.denote : Int) := by
  rw [Root.Handle.Value.sign_eq]
  exact Element.sign_sound a.stored

end Root.Handle.Value

end Hex.RealClosure

/-- info: 'Hex.RealClosure.Element.eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Element.eq_zero_iff
/-- info: 'Hex.RealClosure.Element.value_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Element.value_inv
/-- info: 'Hex.RealClosure.Element.equal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Element.equal_iff
/-- info: 'Hex.RealClosure.Element.value_refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Element.value_refine
/-- info: 'Hex.RealClosure.Root.Handle.Value.value_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Root.Handle.Value.value_inv
