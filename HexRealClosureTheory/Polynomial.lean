/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.Element
public import HexPolyTheory.Interpret

public section

/-!
# Interpreting polynomials over a selected-root extension

For a `Root` `d`, `polyValue` maps a dense polynomial over `Element d` coefficientwise to a
Mathlib polynomial over the value field `Value d`, and `polyDenote` maps it into polynomials over
`Hex.RealAlgebraicNumber`, giving polynomials from different contexts a common target
(`polyDenote_eq_map` relates the two). `polyStored` forgets cached handles, and `polyCachedValue`
interprets polynomials with cached coefficients. The `polyValue_*` lemmas show that `polyValue`
preserves degree, leading coefficient, ring operations, scaling, evaluation, derivative and
division with remainder, sends gcds to associates of the gcd, and preserves Bézout identities.
The `Element.transportPoly_*`, `Element.rebindPoly_*` and `Element.refinePoly_*` lemmas and
`polyDenote_transport`, `polyDenote_rebind` and `polyDenote_refine` show that moving a polynomial
along a re-encoding, rebinding or refinement of the root preserves its coefficients' values.
-/

namespace Hex.RealClosure

/-- Coefficientwise interpretation into the lawful selected-root value field.
It preserves degree even though the raw coefficient map is not injective. -/
noncomputable def polyValue {context : Nat} {d : Root context}
    (p : DensePoly (Element d)) : Polynomial (Value d) :=
  HexPolyTheory.Interpret.interpret Element.toValue
    (fun a => Element.toValue_eq_zero_iff a) p

/-- Each coefficient of `polyValue p` is the value of the corresponding coefficient of `p`. -/
theorem polyValue_coeff {context : Nat} {d : Root context}
    (p : DensePoly (Element d)) (i : Nat) :
    (polyValue p).coeff i = (p.coeff i).toValue := by
  simp [polyValue]

/-- Interpret every coefficient in the shared canonical real-algebraic field,
so polynomials from different checked contexts have a common target. -/
noncomputable def polyDenote {context : Nat} {d : Root context}
    (p : DensePoly (Element d)) : Polynomial Hex.RealAlgebraicNumber :=
  HexPolyTheory.Interpret.interpret Element.value
    (fun a => (Element.eq_zero_iff a).symm) p

/-- Each coefficient of `polyDenote p` is the real algebraic number denoted by the
corresponding coefficient of `p`. -/
theorem polyDenote_coeff {context : Nat} {d : Root context}
    (p : DensePoly (Element d)) (i : Nat) :
    (polyDenote p).coeff i = (p.coeff i).value := by
  simp [polyDenote]

/-- `polyDenote` is `polyValue` followed by the inclusion of the value field into
`Hex.RealAlgebraicNumber`. -/
theorem polyDenote_eq_map {context : Nat} {d : Root context}
    (p : DensePoly (Element d)) :
    polyDenote p = (polyValue p).map (valueField d).subtype := by
  ext i
  rw [polyDenote_coeff, Polynomial.coeff_map, polyValue_coeff]
  exact congrArg Hex.RealAlgebraicNumber.toAlgebraic
    (Element.toValue_val (p.coeff i)).symm

/-- Forget the cached handle coefficientwise. Its unique stored zero keeps
the dense polynomial's degree and leading coefficient unchanged. -/
def polyStored {context : Nat} {d : Root context} {h : Root.Handle d}
    (p : DensePoly (Root.Handle.Value h)) : DensePoly (Element d) :=
  DensePoly.Interpret.map (fun a => a.stored)
    (fun a => Root.Handle.Value.stored_eq_zero a) p

/-- Each coefficient of `polyStored p` is the stored element of the corresponding coefficient
of `p`. -/
theorem polyStored_coeff {context : Nat} {d : Root context}
    {h : Root.Handle d} (p : DensePoly (Root.Handle.Value h)) (i : Nat) :
    (polyStored p).coeff i = (p.coeff i).stored := by
  simp [polyStored]

/-- `polyStored` commutes with division with remainder: forgetting the cached handles of the
quotient and remainder of `p` by `q` gives the quotient and remainder of `polyStored p` by
`polyStored q`. -/
theorem polyStored_divMod {context : Nat} {d : Root context}
    {h : Root.Handle d} (p q : DensePoly (Root.Handle.Value h)) :
    let r := DensePoly.divMod p q
    (polyStored r.1, polyStored r.2) =
      DensePoly.divMod (polyStored p) (polyStored q) := by
  exact DensePoly.Interpret.map_divMod
    (fun a : Root.Handle.Value h => a.stored)
    (fun a => Root.Handle.Value.stored_eq_zero a)
    (fun a b => Root.Handle.Value.stored_sub a b)
    (fun a b => Root.Handle.Value.stored_mul a b)
    (fun a b => Root.Handle.Value.stored_div a b) p q

/-- Interpret cached coefficients in the same lawful selected-root field as
ordinary packed coefficients. -/
noncomputable def polyCachedValue {context : Nat} {d : Root context}
    {h : Root.Handle d} (p : DensePoly (Root.Handle.Value h)) :
    Polynomial (Value d) := polyValue (polyStored p)

/-- Each coefficient of `polyCachedValue p` is the value of the stored element of the
corresponding coefficient of `p`. -/
theorem polyCachedValue_coeff {context : Nat} {d : Root context}
    {h : Root.Handle d} (p : DensePoly (Root.Handle.Value h)) (i : Nat) :
    (polyCachedValue p).coeff i = (p.coeff i).stored.toValue := by
  rw [polyCachedValue, polyValue_coeff, polyStored_coeff]

/-- `polyValue` sends a constant polynomial to the constant polynomial of its value. -/
theorem polyValue_C {context : Nat} {d : Root context} (a : Element d) :
    polyValue (DensePoly.C a) = Polynomial.C a.toValue := by
  exact HexPolyTheory.Interpret.interpret_C
    Element.toValue (fun x => Element.toValue_eq_zero_iff x) a

/-- `polyValue` sends `1` to `1`. -/
theorem polyValue_one {context : Nat} {d : Root context} :
    polyValue (1 : DensePoly (Element d)) = 1 := by
  exact HexPolyTheory.Interpret.interpret_one
    Element.toValue (fun x => Element.toValue_eq_zero_iff x)
    (Element.toValue_one (d := d))

/-- `polyValue p` is zero exactly when `p` is zero. -/
theorem polyValue_eq_zero {context : Nat} {d : Root context}
    (p : DensePoly (Element d)) : polyValue p = 0 ↔ p = 0 := by
  exact HexPolyTheory.Interpret.interpret_eq_zero
    Element.toValue (fun a => Element.toValue_eq_zero_iff a) p

/-- `polyValue` preserves the natural degree. -/
theorem polyValue_degree {context : Nat} {d : Root context}
    (p : DensePoly (Element d)) :
    (polyValue p).natDegree = p.natDegree := by
  exact HexPolyTheory.Interpret.natDegree_interpret
    Element.toValue (fun a => Element.toValue_eq_zero_iff a) p

/-- The leading coefficient of `polyValue p` is the value of the leading coefficient of `p`. -/
theorem polyValue_leading {context : Nat} {d : Root context}
    (p : DensePoly (Element d)) :
    (polyValue p).leadingCoeff = p.leadingCoeff.toValue := by
  exact HexPolyTheory.Interpret.leadingCoeff_interpret
    Element.toValue (fun a => Element.toValue_eq_zero_iff a) p

/-- `polyValue` preserves addition. -/
theorem polyValue_add {context : Nat} {d : Root context}
    (p q : DensePoly (Element d)) :
    polyValue (p + q) = polyValue p + polyValue q := by
  exact HexPolyTheory.Interpret.interpret_add
    Element.toValue (fun a => Element.toValue_eq_zero_iff a)
    (fun a b => Element.toValue_add a b) p q

/-- `polyValue` preserves subtraction. -/
theorem polyValue_sub {context : Nat} {d : Root context}
    (p q : DensePoly (Element d)) :
    polyValue (p - q) = polyValue p - polyValue q := by
  exact HexPolyTheory.Interpret.interpret_sub
    Element.toValue (fun a => Element.toValue_eq_zero_iff a)
    (fun a b => Element.toValue_sub a b) p q

/-- `polyValue` preserves negation. -/
theorem polyValue_neg {context : Nat} {d : Root context}
    (p : DensePoly (Element d)) : polyValue (-p) = -polyValue p := by
  exact HexPolyTheory.Interpret.interpret_neg
    Element.toValue (fun a => Element.toValue_eq_zero_iff a)
    (fun a b => Element.toValue_sub a b) p

/-- The native zero test of `p - q` succeeds exactly when `p` and `q` have the same
interpretation. -/
theorem polyValue_sub_isZero {context : Nat} {d : Root context}
    (p q : DensePoly (Element d)) :
    (p - q).isZero = true ↔ polyValue p = polyValue q := by
  exact HexPolyTheory.Interpret.sub_isZero
    Element.toValue (fun a => Element.toValue_eq_zero_iff a)
    (fun a b => Element.toValue_sub a b) p q

/-- `polyValue` preserves multiplication. -/
theorem polyValue_mul {context : Nat} {d : Root context}
    (p q : DensePoly (Element d)) :
    polyValue (p * q) = polyValue p * polyValue q := by
  exact HexPolyTheory.Interpret.interpret_mul
    Element.toValue (fun a => Element.toValue_eq_zero_iff a)
    (fun a b => Element.toValue_add a b)
    (fun a b => Element.toValue_mul a b) p q

/-- `polyValue` sends scaling by `c` to multiplication by the constant polynomial of the value
of `c`. -/
theorem polyValue_scale {context : Nat} {d : Root context}
    (c : Element d) (p : DensePoly (Element d)) :
    polyValue (DensePoly.scale c p) =
      Polynomial.C c.toValue * polyValue p := by
  exact HexPolyTheory.Interpret.interpret_scale
    Element.toValue (fun a => Element.toValue_eq_zero_iff a)
    (fun a b => Element.toValue_mul a b) c p

/-- For nonzero `p`, the interpretation of `DensePoly.monicize p` is monic. -/
theorem polyValue_monicize_leading {context : Nat} {d : Root context}
    (p : DensePoly (Element d)) (hp : p ≠ 0) :
    (polyValue (DensePoly.monicize p)).leadingCoeff = 1 := by
  exact HexPolyTheory.Interpret.monicize_leading
    Element.toValue (fun a => Element.toValue_eq_zero_iff a)
    (fun a b => Element.toValue_mul a b)
    (fun a => Element.toValue_inv a) p hp

/-- Evaluating `polyValue p` at the value of `x` gives the value of the native evaluation of `p`
at `x`. -/
theorem polyValue_eval {context : Nat} {d : Root context}
    (p : DensePoly (Element d)) (x : Element d) :
    (polyValue p).eval x.toValue = (p.eval x).toValue := by
  exact HexPolyTheory.Interpret.eval_interpret
    Element.toValue (fun a => Element.toValue_eq_zero_iff a)
    (fun a b => Element.toValue_add a b)
    (fun a b => Element.toValue_mul a b) p x

/-- `polyValue` commutes with the formal derivative. -/
theorem polyValue_derivative {context : Nat} {d : Root context}
    (p : DensePoly (Element d)) :
    polyValue p.derivative = (polyValue p).derivative := by
  exact HexPolyTheory.Interpret.interpret_derivative
    Element.toValue (fun a => Element.toValue_eq_zero_iff a)
    (fun n => Element.toValue_natCast (d := d) n)
    (fun a b => Element.toValue_mul a b) p

/-- `polyValue` sends the native quotient and remainder of `p` by `q` to the quotient and
remainder of `polyValue p` by `polyValue q` in `Polynomial (Value d)`. -/
theorem polyValue_divMod {context : Nat} {d : Root context}
    (p q : DensePoly (Element d)) :
    (polyValue (DensePoly.divMod p q).1,
      polyValue (DensePoly.divMod p q).2) =
      (polyValue p / polyValue q, polyValue p % polyValue q) := by
  exact HexPolyTheory.Interpret.interpret_divMod
    Element.toValue (fun a => Element.toValue_eq_zero_iff a)
    (fun a b => Element.toValue_sub a b)
    (fun a b => Element.toValue_mul a b)
    (fun a b => Element.toValue_div a b) p q

/-- `polyCachedValue` sends the native quotient and remainder of `p` by `q` to the quotient and
remainder of `polyCachedValue p` by `polyCachedValue q`. -/
theorem polyCachedValue_divMod {context : Nat} {d : Root context}
    {h : Root.Handle d} (p q : DensePoly (Root.Handle.Value h)) :
    (polyCachedValue (DensePoly.divMod p q).1,
      polyCachedValue (DensePoly.divMod p q).2) =
      (polyCachedValue p / polyCachedValue q,
        polyCachedValue p % polyCachedValue q) := by
  have hs := polyStored_divMod p q
  have hv := congrArg
    (fun r : DensePoly (Element d) × DensePoly (Element d) =>
      (polyValue r.1, polyValue r.2)) hs
  simpa only [polyCachedValue] using
    hv.trans (polyValue_divMod (polyStored p) (polyStored q))

/-- `polyValue` preserves polynomial division. -/
theorem polyValue_div {context : Nat} {d : Root context}
    (p q : DensePoly (Element d)) :
    polyValue (p / q) = polyValue p / polyValue q := by
  have h := congrArg Prod.fst (polyValue_divMod p q)
  exact h

/-- `polyValue` preserves polynomial remainder. -/
theorem polyValue_mod {context : Nat} {d : Root context}
    (p q : DensePoly (Element d)) :
    polyValue (p % q) = polyValue p % polyValue q := by
  have h := congrArg Prod.snd (polyValue_divMod p q)
  exact h

/-- The interpretation of the native gcd of `p` and `q` is associated to the gcd of their
interpretations. -/
theorem polyValue_gcd {context : Nat} {d : Root context}
    (p q : DensePoly (Element d)) :
    Associated (polyValue (DensePoly.gcd p q))
      (EuclideanDomain.gcd (polyValue p) (polyValue q)) := by
  exact HexPolyTheory.Interpret.interpret_gcd
    Element.toValue (fun a => Element.toValue_eq_zero_iff a)
    (fun a b => Element.toValue_sub a b)
    (fun a b => Element.toValue_mul a b)
    (fun a b => Element.toValue_div a b) p q

/-- The interpretation of the gcd computed by `DensePoly.xgcd p q` is associated to the gcd of
the interpretations of `p` and `q`. -/
theorem polyValue_xgcd {context : Nat} {d : Root context}
    (p q : DensePoly (Element d)) :
    Associated (polyValue (DensePoly.xgcd p q).gcd)
      (EuclideanDomain.gcd (polyValue p) (polyValue q)) := by
  rw [DensePoly.xgcd_gcd_eq_gcd]
  exact polyValue_gcd p q

/-- The Bézout coefficients computed by `DensePoly.xgcd p q` satisfy the Bézout identity after
interpretation: `polyValue left * polyValue p + polyValue right * polyValue q` is the
interpretation of the computed gcd. -/
theorem polyValue_bezout {context : Nat} {d : Root context}
    (p q : DensePoly (Element d)) :
    polyValue (DensePoly.xgcd p q).left * polyValue p +
      polyValue (DensePoly.xgcd p q).right * polyValue q =
        polyValue (DensePoly.xgcd p q).gcd := by
  exact HexPolyTheory.Interpret.interpret_bezout
    Element.toValue (fun a => Element.toValue_eq_zero_iff a)
    (fun a b => Element.toValue_sub a b)
    (fun a b => Element.toValue_mul a b)
    (fun a b => Element.toValue_div a b)
    (fun a b => Element.toValue_add a b)
    (Element.toValue_one (d := d)) p q

private theorem polyMap_eq {E F : Type*} [Zero E] [DecidableEq E]
    [Zero F] [DecidableEq F] (f : E → F)
    (hz : ∀ a, f a = 0 ↔ a = 0) (p : DensePoly E) :
    DensePoly.ofCoeffs (p.toArray.map f) =
      DensePoly.Interpret.map f hz p := by
  rw [← DensePoly.Interpret.map_ofCoeffs f hz p.toArray,
    DensePoly.ofCoeffs_toArray]

/-- `transportPoly r` is the coefficientwise map of `transport r`. -/
theorem Element.transportPoly_eq_map {context : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : SignDet.Reencoding d head lower upper)
    (p : DensePoly (Element d)) :
    transportPoly r p = DensePoly.Interpret.map (transport r)
      (transport_zero_iff r) p :=
  polyMap_eq (transport r) (transport_zero_iff r) p

/-- `rebindPoly r` is the coefficientwise map of `rebind r`. -/
theorem Element.rebindPoly_eq_map {context version : Nat} {d : Root context}
    (r : Rebinding d version) (p : DensePoly (Element d)) :
    rebindPoly r p = DensePoly.Interpret.map (rebind r)
      (rebind_zero_iff r) p :=
  polyMap_eq (rebind r) (rebind_zero_iff r) p

/-- `refinePoly r` is the coefficientwise map of `refine r`. -/
theorem Element.refinePoly_eq_map {context version : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : Refinement d head lower upper version)
    (p : DensePoly (Element d)) :
    refinePoly r p = DensePoly.Interpret.map (refine r)
      (refine_zero_iff r) p :=
  polyMap_eq (refine r) (refine_zero_iff r) p

/-- Transporting a polynomial along a re-encoding of the root gives zero exactly when the
polynomial is zero. -/
theorem Element.transportPoly_eq_zero {context : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : SignDet.Reencoding d head lower upper)
    (p : DensePoly (Element d)) :
    transportPoly r p = 0 ↔ p = 0 := by
  rw [transportPoly_eq_map]
  exact DensePoly.Interpret.map_eq_zero (transport r) (transport_zero_iff r) p

/-- Rebinding a polynomial to the context version specified by `r` gives zero exactly when the
polynomial is zero. -/
theorem Element.rebindPoly_eq_zero {context version : Nat} {d : Root context}
    (r : Rebinding d version) (p : DensePoly (Element d)) :
    rebindPoly r p = 0 ↔ p = 0 := by
  rw [rebindPoly_eq_map]
  exact DensePoly.Interpret.map_eq_zero (rebind r) (rebind_zero_iff r) p

/-- Moving a polynomial to a refinement of the root gives zero exactly when the polynomial is
zero. -/
theorem Element.refinePoly_eq_zero {context version : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : Refinement d head lower upper version)
    (p : DensePoly (Element d)) :
    refinePoly r p = 0 ↔ p = 0 := by
  rw [refinePoly_eq_map]
  exact DensePoly.Interpret.map_eq_zero (refine r) (refine_zero_iff r) p

/-- Transporting a polynomial along a re-encoding of the root preserves its natural degree. -/
theorem Element.transportPoly_degree {context : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : SignDet.Reencoding d head lower upper)
    (p : DensePoly (Element d)) :
    (transportPoly r p).natDegree = p.natDegree := by
  rw [transportPoly_eq_map]
  exact DensePoly.Interpret.map_degree (transport r) (transport_zero_iff r) p

/-- Rebinding a polynomial to the context version specified by `r` preserves its natural degree. -/
theorem Element.rebindPoly_degree {context version : Nat} {d : Root context}
    (r : Rebinding d version) (p : DensePoly (Element d)) :
    (rebindPoly r p).natDegree = p.natDegree := by
  rw [rebindPoly_eq_map]
  exact DensePoly.Interpret.map_degree (rebind r) (rebind_zero_iff r) p

/-- Moving a polynomial to a refinement of the root preserves its natural degree. -/
theorem Element.refinePoly_degree {context version : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : Refinement d head lower upper version)
    (p : DensePoly (Element d)) :
    (refinePoly r p).natDegree = p.natDegree := by
  rw [refinePoly_eq_map]
  exact DensePoly.Interpret.map_degree (refine r) (refine_zero_iff r) p

/-- Transporting a polynomial along a re-encoding of the root preserves the value of
every coefficient. -/
theorem Element.transportPoly_coeff {context : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : SignDet.Reencoding d head lower upper)
    (p : DensePoly (Element d)) (i : Nat) :
    ((transportPoly r p).coeff i).value = (p.coeff i).value := by
  rw [transportPoly_eq_map, DensePoly.Interpret.map_coeff]
  exact value_transport r (p.coeff i)

/-- Rebinding a polynomial to the context version specified by `r` preserves the value of
every coefficient. -/
theorem Element.rebindPoly_coeff {context version : Nat} {d : Root context}
    (r : Rebinding d version) (p : DensePoly (Element d)) (i : Nat) :
    ((rebindPoly r p).coeff i).value = (p.coeff i).value := by
  rw [rebindPoly_eq_map, DensePoly.Interpret.map_coeff]
  exact value_rebind r (p.coeff i)

/-- Moving a polynomial to a refinement of the root preserves the value of every
coefficient. -/
theorem Element.refinePoly_coeff {context version : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : Refinement d head lower upper version)
    (p : DensePoly (Element d)) (i : Nat) :
    ((refinePoly r p).coeff i).value = (p.coeff i).value := by
  rw [refinePoly_eq_map, DensePoly.Interpret.map_coeff]
  exact value_refine r (p.coeff i)

/-- Transporting along a re-encoding of the root does not change the denoted polynomial
over `Hex.RealAlgebraicNumber`. -/
theorem polyDenote_transport {context : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : SignDet.Reencoding d head lower upper)
    (p : DensePoly (Element d)) :
    polyDenote (Element.transportPoly r p) = polyDenote p := by
  ext i
  rw [polyDenote_coeff, polyDenote_coeff, Element.transportPoly_coeff]

/-- Rebinding to the context version specified by `r` does not change the denoted
polynomial over `Hex.RealAlgebraicNumber`. -/
theorem polyDenote_rebind {context version : Nat} {d : Root context}
    (r : Rebinding d version) (p : DensePoly (Element d)) :
    polyDenote (Element.rebindPoly r p) = polyDenote p := by
  ext i
  rw [polyDenote_coeff, polyDenote_coeff, Element.rebindPoly_coeff]

/-- Moving to a refinement of the root does not change the denoted polynomial over
`Hex.RealAlgebraicNumber`. -/
theorem polyDenote_refine {context version : Nat} {d : Root context}
    {head : DensePoly Rat} {lower upper : Endpoint Rat}
    (r : Refinement d head lower upper version)
    (p : DensePoly (Element d)) :
    polyDenote (Element.refinePoly r p) = polyDenote p := by
  ext i
  rw [polyDenote_coeff, polyDenote_coeff, Element.refinePoly_coeff]

end Hex.RealClosure

/-- info: 'Hex.RealClosure.polyValue_divMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.polyValue_divMod
/-- info: 'Hex.RealClosure.polyValue_bezout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.polyValue_bezout
/-- info: 'Hex.RealClosure.polyValue_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.polyValue_derivative
-- Polynomial transport preserves the same axiom boundary.
/-- info: 'Hex.RealClosure.polyDenote_refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.polyDenote_refine
/-- info: 'Hex.RealClosure.polyCachedValue_divMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.polyCachedValue_divMod
