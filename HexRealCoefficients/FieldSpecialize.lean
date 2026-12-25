/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.Field
public import HexRealFormulaTheory.Semantics
public import HexPolyTheory.GrindTransport
public import HexPolyTheory.PolynomialEquivalence

public section

/-! Interpret shared polynomial syntax in a fixed real coefficient ring. -/

namespace Hex.RCF.RealCoefficients.FieldSpecialize

open Hex.RealFormula
open scoped HexMvPolyTheory

-- Mathlib's ring dictionary is used only for the correspondence proof; the
-- literal compiler below continues to use the native dense operations.
attribute [local instance 2500] Semiring.toGrindSemiring

section Generic

variable {D : Type u} [CommRing D] [DecidableEq D]

/-- The Mathlib ring structure on dense polynomials over `D`. -/
local instance instCommRingDensePoly : CommRing (DensePoly D) := HexPolyTheory.denseCommRing

/-- Substitute fixed coefficients while retaining the last coordinate as the
polynomial variable. -/
@[expose] def coordinate (values : Fin n → D) (i : Fin (n + 1)) : DensePoly D :=
  if h : i.val < n then DensePoly.C (values ⟨i.val, h⟩)
  else DensePoly.monomial 1 1

/-- Evaluate the shared syntax in the existing executable dense-polynomial ring. -/
@[expose] def polynomial (values : Fin n → D)
    (p : RealFormula.Poly (n + 1)) : DensePoly D :=
  MvPoly.eval₂ (Int.castRingHom (DensePoly D)) (coordinate values) p

/-- Interpret a specialized polynomial at a real argument. -/
@[expose] noncomputable def evaluate (f : D →+* ℝ) (x : ℝ) : DensePoly D →+* ℝ :=
  (Polynomial.eval₂RingHom f x).comp HexPolyTheory.equiv.toRingHom

/-- Evaluating a substituted coordinate at `x` gives the corresponding entry of the real
assignment `append (fun j => f (values j)) x`. -/
theorem evaluate_coordinate (f : D →+* ℝ) (values : Fin n → D)
    (x : ℝ) (i : Fin (n + 1)) :
    evaluate f x (coordinate values i) = append (fun j => f (values j)) x i := by
  simp only [coordinate, append]
  split <;> simp [evaluate, HexPolyTheory.toPolynomial_C,
    HexPolyTheory.toPolynomial_monomial]

/-- Executable specialization has exactly the value of the source polynomial. -/
theorem polynomial_eval (f : D →+* ℝ) (values : Fin n → D)
    (p : RealFormula.Poly (n + 1)) (x : ℝ) :
    evaluate f x (polynomial values p) =
      p.eval (append (fun j => f (values j)) x) := by
  unfold polynomial RealFormula.Poly.eval
  rw [← HexMvPolyTheory.eval₂_toMvPolynomial,
    ← HexMvPolyTheory.eval₂_toMvPolynomial]
  rw [MvPolynomial.eval₂_comp_left]
  have hc : (evaluate f x).comp (Int.castRingHom (DensePoly D)) =
      Int.castRingHom ℝ := by ext; simp
  rw [hc]
  congr 1
  funext i
  exact evaluate_coordinate f values x i

omit [DecidableEq D] in
private theorem injective (f : D →+* ℝ) (hz : ∀ a, f a = 0 ↔ a = 0) :
    Function.Injective f := by
  intro a b hab
  apply sub_eq_zero.mp
  apply (hz (a - b)).mp
  simp [hab]

/-- Semantic degree after fixed coefficient specialization, including cancellation. -/
theorem degree (f : D →+* ℝ) (hz : ∀ a, f a = 0 ↔ a = 0)
    (values : Fin n → D) (p : Hex.RealFormula.Poly (n + 1)) :
    ((HexPolyTheory.toPolynomial (polynomial values p)).map f).natDegree =
      (polynomial values p).natDegree := by
  rw [Polynomial.natDegree_map_eq_of_injective (injective f hz),
    HexPolyTheory.natDegree_toPolynomial]

/-- The interpreted leading coefficient belongs to the same fixed real embedding. -/
theorem leading (f : D →+* ℝ) (hz : ∀ a, f a = 0 ↔ a = 0)
    (values : Fin n → D) (p : Hex.RealFormula.Poly (n + 1)) :
    ((HexPolyTheory.toPolynomial (polynomial values p)).map f).leadingCoeff =
      f (polynomial values p).leadingCoeff := by
  rw [Polynomial.leadingCoeff_map_of_injective (injective f hz),
    HexPolyTheory.leadingCoeff_toPolynomial]

end Generic

variable {p : ZPoly} {root : SimpleRoot p} [ZPoly.CheckedIrreducible p]

/-- Compile substitution using only the fixed field's ordinary total
coefficient operations. No proof-bearing field instance is evaluated. -/
@[expose] def literalCoordinate (values : Fin n → PolyQuot p root)
    (i : Fin (n + 1)) : DensePoly (PolyQuot p root) :=
  if h : i.val < n then DensePoly.C (values ⟨i.val, h⟩)
  else DensePoly.monomial 1 1

/-- Specialize a formula polynomial at the fixed coefficients `values`, summing its terms
with `literalCoordinate` and the native dense operations. -/
@[expose] def literalPolynomial (values : Fin n → PolyQuot p root)
    (q : RealFormula.Poly (n + 1)) : DensePoly (PolyQuot p root) :=
  q.foldTerms (fun acc m (c : Int) =>
    acc + DensePoly.C (Int.cast c : PolyQuot p root) *
      Mono.prod (literalCoordinate values) m) 0

/-- Specialize every original shared atom in traversal order. Repeated and
zero atoms are retained, including the atoms expressing domain guards. -/
@[expose] def prepare (values : Fin n → PolyQuot p root)
    (formula : RealFormula.QF (n + 1)) : List (DensePoly (PolyQuot p root)) :=
  formula.polys.map (literalPolynomial values)

/-- The field structure of the quotient by the irreducible defining polynomial. -/
noncomputable local instance instFieldPolyQuot : Field (PolyQuot p root) :=
  Hex.PolyQuot.field p root
/-- The Mathlib ring structure on dense polynomials over the quotient field. -/
noncomputable local instance instCommRingDensePolyPolyQuot :
    CommRing (DensePoly (PolyQuot p root)) :=
  HexPolyTheory.denseCommRing

omit [ZPoly.CheckedIrreducible p] in
/-- Rational sample points retain their ordinary real value. -/
theorem value_ofRat (rep : RefinedIsolation p)
    (hrep : SimpleRoot.mk rep = root) (hr : rep.root.im = 0) (q : Rat) :
    Field.value rep (PolyQuot.ofRat q : PolyQuot p root) = (q : ℝ) := by
  apply Complex.ofReal_injective
  rw [Field.value_complex rep hrep hr]
  change PolyQuot.toComplex (q • (1 : PolyQuot p root)) rep hrep = _
  rw [PolyQuot.map_smul, PolyQuot.map_one, mul_one]
  norm_cast

/-- `literalPolynomial` agrees with the ring-theoretic specialization `polynomial`. -/
theorem literalPolynomial_eq (values : Fin n → PolyQuot p root)
    (q : RealFormula.Poly (n + 1)) :
    literalPolynomial values q = polynomial values q := by
  unfold literalPolynomial polynomial MvPoly.eval₂
  congr 1
  funext acc m c
  have hcoord : literalCoordinate values = coordinate values := rfl
  rw [hcoord]
  have hcast : DensePoly.C (Int.cast c : PolyQuot p root) =
      (Int.cast c : DensePoly (PolyQuot p root)) := by
    apply HexPolyTheory.equiv.injective
    simp
  rw [hcast]
  rfl

/-- The selected fixed-field interpretation as a ring map. Its operation
proofs come from the existing coordinate-field embedding. -/
@[expose] noncomputable def realHom (rep : RefinedIsolation p)
    (hrep : SimpleRoot.mk rep = root) (hr : rep.root.im = 0) :
    PolyQuot p root →+* ℝ where
  toFun := Field.value rep
  map_zero' := Field.value_zero rep hrep hr
  map_one' := Field.value_one rep hrep hr
  map_add' := Field.value_add rep hrep hr
  map_mul' := Field.value_mul rep hrep hr

/-- A source formula with literal field coefficients evaluates at precisely
the real embedding named by the selected root. -/
theorem polynomial_real (rep : RefinedIsolation p)
    (hrep : SimpleRoot.mk rep = root) (hr : rep.root.im = 0)
    (values : Fin n → PolyQuot p root)
    (q : RealFormula.Poly (n + 1)) (x : ℝ) :
    evaluate (realHom rep hrep hr) x (polynomial values q) =
      q.eval (append (fun j => Field.value rep (values j)) x) := by
  exact polynomial_eval (realHom rep hrep hr) values q x

/-- The compiled substitution has the same source interpretation. -/
theorem literalPolynomial_real (rep : RefinedIsolation p)
    (hrep : SimpleRoot.mk rep = root) (hr : rep.root.im = 0)
    (values : Fin n → PolyQuot p root)
    (q : RealFormula.Poly (n + 1)) (x : ℝ) :
    evaluate (realHom rep hrep hr) x (literalPolynomial values q) =
      q.eval (append (fun j => Field.value rep (values j)) x) := by
  rw [literalPolynomial_eq]
  exact polynomial_real rep hrep hr values q x

/-- The actual literal compiler retains degree at the chosen real embedding. -/
theorem literal_degree (rep : RefinedIsolation p)
    (hrep : SimpleRoot.mk rep = root) (hr : rep.root.im = 0)
    (values : Fin n → PolyQuot p root) (q : RealFormula.Poly (n + 1)) :
    ((HexPolyTheory.toPolynomial (literalPolynomial values q)).map
      (realHom rep hrep hr)).natDegree = (literalPolynomial values q).natDegree := by
  rw [literalPolynomial_eq]
  exact degree (realHom rep hrep hr) (Field.value_eq_zero rep hrep hr) values q

/-- The literal compiler's leading coefficient has the same real embedding. -/
theorem literal_leading (rep : RefinedIsolation p)
    (hrep : SimpleRoot.mk rep = root) (hr : rep.root.im = 0)
    (values : Fin n → PolyQuot p root) (q : RealFormula.Poly (n + 1)) :
    ((HexPolyTheory.toPolynomial (literalPolynomial values q)).map
      (realHom rep hrep hr)).leadingCoeff =
      Field.value rep (literalPolynomial values q).leadingCoeff := by
  rw [literalPolynomial_eq]
  exact leading (realHom rep hrep hr) (Field.value_eq_zero rep hrep hr) values q

/-- All prepared atoms have their source values at the same selected
embedding and real argument, in the original shared traversal order. -/
theorem prepare_eval (rep : RefinedIsolation p)
    (hrep : SimpleRoot.mk rep = root) (hr : rep.root.im = 0)
    (values : Fin n → PolyQuot p root) (formula : RealFormula.QF (n + 1)) (x : ℝ) :
    (prepare values formula).map (evaluate (realHom rep hrep hr) x) =
      formula.polys.map (fun q => q.eval (append (fun j => Field.value rep (values j)) x)) := by
  unfold prepare
  rw [List.map_map]
  apply List.map_congr_left
  intro q _
  exact literalPolynomial_real rep hrep hr values q x

/-- Prepared semantic degrees include all zero atoms and leading cancellations. -/
theorem prepare_degrees (rep : RefinedIsolation p)
    (hrep : SimpleRoot.mk rep = root) (hr : rep.root.im = 0)
    (values : Fin n → PolyQuot p root) (formula : RealFormula.QF (n + 1)) :
    (prepare values formula).map (fun q =>
      ((HexPolyTheory.toPolynomial q).map (realHom rep hrep hr)).natDegree) =
      (prepare values formula).map DensePoly.natDegree := by
  unfold prepare
  simp only [List.map_map]
  apply List.map_congr_left
  intro q _
  exact literal_degree rep hrep hr values q

end Hex.RCF.RealCoefficients.FieldSpecialize
