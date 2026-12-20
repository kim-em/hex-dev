/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexMvGcd.Gcd
public meta import HexMvGcd.Prs
public meta import HexMvGcd.Squarefree
public meta import HexMvGcd.Squarefree.Int
public meta import HexMvPoly.Ring
public import HexMvGcd.Squarefree
import all HexMvGcd.Squarefree
import all HexMvGcd.Squarefree.Int
import all HexMvPoly.Structural
import all HexMvPoly.Basic
import all HexMvPoly.Ring
import all HexMvPoly.Query

public section

/-! Squarefree decisions and coefficient-cast coherence regressions. -/

namespace Hex.MvPoly

/-- The word bounds of the modulus `3`. -/
private theorem boundsThree : ZMod64.Bounds 3 :=
  ⟨by decide, by decide⟩
attribute [local instance] boundsThree

/-- The primality of the modulus `3`. -/
private theorem primeThree : ZMod64.PrimeModulus 3 :=
  ZMod64.primeModulusOfPrime (by decide)
attribute [local instance] primeThree

/-- Polynomials in one variable over the field with three elements. -/
private abbrev F3P1 := MvPoly 1 (ZMod64 3) Mono.lex
/-- Polynomials in two variables over the field with three elements. -/
private abbrev F3P2 := MvPoly 2 (ZMod64 3) Mono.lex

example : Hex.Fraction.NonzeroOne (ZMod64 3) := inferInstance
example : PerfectFrac (ZMod64 3) := inferInstance

example (p : F3P1) : isSquarefree p = true ↔ Squarefree p :=
  isSquarefree_iff p

#guard
  let x : F3P1 := X 0
  isSquarefree (x * (x + 1))

-- One partial derivative vanishes, while the other witnesses squarefreeness.
#guard
  let x : F3P2 := X 0
  let y : F3P2 := X 1
  isSquarefree (x ^ 3 + y)

#guard
  let x : F3P1 := X 0
  !isSquarefree ((x + 1) ^ 2)

#guard
  let x : F3P2 := X 0
  let y : F3P2 := X 1
  !isSquarefree ((x ^ 3 + y) ^ 2)

#guard !isSquarefree (0 : F3P1)

-- In characteristic three this is `(x + 1)^3`, and its derivative vanishes.
#guard
  let x : F3P1 := X 0
  !isSquarefree (x ^ 3 + 1)

namespace CastTests

section Generic

variable {R : Type u} [Lean.Grind.CommRing R] [DecidableEq R]
  [BEq R] [LawfulBEq R] [Dvd R] [BezoutOps R] [GcdProducer R]
  {n : Nat} {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]

omit [BEq R] [LawfulBEq R] [Dvd R] [BezoutOps R] [GcdProducer R] in
/-- An unrelated cast in the caller's scope cannot change differentiation. -/
theorem derivatives_cast (cast : NatCast R) (p : MvPoly n R cmp) :
    (letI : NatCast R := cast; derivatives p) = derivatives p := by
  rfl

/-- An unrelated cast cannot change the decision, radical, or decomposition. -/
theorem squarefree_cast [NatNoZero R] (cast : NatCast R) (p : MvPoly n R cmp) :
    (letI : NatCast R := cast; (isSquarefree p, radical p, sqfDecomp p)) =
      (isSquarefree p, radical p, sqfDecomp p) := by
  rfl

omit [DecidableEq R] [BEq R] [LawfulBEq R] [Dvd R] [BezoutOps R]
    [GcdProducer R] in
/-- Characteristic zero refers to the ring's cast even under local shadowing. -/
theorem characteristic_cast [NatNoZero R] (cast : NatCast R) :
    letI : NatCast R := cast
    NatNoZero R := by
  infer_instance

end Generic

/- The shadowing casts below are deliberately inert for the squarefree API.
These checks must keep compiling and evaluating identically with them in scope. -/
/-- A shadowing `NatCast Int` that sends every natural number to `1`. -/
@[expose, instance_reducible] def badIntCast : NatCast Int := ⟨fun _ => 1⟩
/-- A shadowing `NatCast Rat` that sends every natural number to `1`. -/
@[expose, instance_reducible] def badRatCast : NatCast Rat := ⟨fun _ => 1⟩

/-- The univariate integer polynomial ring used by these tests. -/
abbrev P := MvPoly 1 Int Mono.lex
/-- The univariate rational polynomial ring used by these tests. -/
abbrev Q := MvPoly 1 Rat Mono.lex

/-- The square `(x + 1) * (x + 1)`, which is not squarefree. -/
@[expose] def repeated : P := (X 0 + 1) * (X 0 + 1)

/-- The low-level derivative accepts a caller-selected cast. -/
theorem explicit_derivative :
    (letI : NatCast Int := badIntCast; derivative 0 repeated) = (X 0 + C 2 : P) := by
  decide +kernel

/-- Squarefree replay fixes the derivative's cast to the ring operations. -/
theorem ring_derivatives :
    (letI : NatCast Int := badIntCast; derivatives repeated) =
      [C 2 * X 0 + C 2] := by
  decide +kernel

/-- The repeated nonconstant divisor witnesses semantic failure of squarefreeness. -/
theorem not_squarefree : ¬ Squarefree repeated := by
  intro h
  have hd : (X 0 + 1 : P) * (X 0 + 1) ∣ repeated :=
    ⟨1, by simp only [repeated, one_mul]⟩
  have hc := h.2 (X 0 + 1) hd
  have hn : ¬ IsConst (X 0 + 1 : P) := by
    change (X 0 + 1 : P).vars ≠ []
    decide +kernel
  exact hn hc

#guard
  letI : NatCast Int := badIntCast
  !isSquarefree repeated && radical repeated == (X 0 + 1 : P)

#guard
  letI : NatCast Int := badIntCast
  let decomp := sqfDecomp repeated
  decomp.content == 1 && decomp.factors.length == 1 &&
    decomp.factors.all (fun f => f.factor == (X 0 + 1 : P) && f.multiplicity == 2)

#guard
  letI : NatCast Rat := badRatCast
  let p : Q := C (3 / 2) * ((X 0 + 1 : Q) ^ 3)
  let decomp := sqfDecomp p
  !isSquarefree p && radical p == (X 0 + 1 : Q) &&
    decomp.content == 3 / 2 && decomp.factors.length == 1 &&
    decomp.factors.all (fun f => f.factor == (X 0 + 1 : Q) && f.multiplicity == 3)

#guard
  letI : NatCast Int := badIntCast
  !isSquarefree (0 : P) && radical (0 : P) == 0 &&
    isSquarefree (C 6 : P) && radical (C 6 : P) == 1 &&
    (sqfDecomp (C 6 : P)).content == 6 && (sqfDecomp (C 6 : P)).factors.isEmpty

#guard
  letI : NatCast (ZMod64 3) := ⟨fun _ => 1⟩
  let x : F3P1 := X 0
  !isSquarefree (x ^ 3 + 1) && isSquarefree (x * (x + 1))

/-- A nonzero but unrelated cast cannot certify characteristic zero in F₃. -/
theorem no_characteristic_zero [ZMod64.Bounds 3] [ZMod64.PrimeModulus 3] :
    letI : NatCast (ZMod64 3) := ⟨fun _ => 1⟩
    ¬ NatNoZero (ZMod64 3) := by
  intro h
  have hn := h.natCast_ne_zero 3 (by decide)
  exact hn (ZMod64.natCast_self (p := 3))

-- Direct decomposition helpers also reject positive characteristic, even
-- when an unrelated cast sends every natural to a nonzero coefficient.
example : True := by
  letI : NatCast (ZMod64 3) := ⟨fun _ => 1⟩
  fail_if_success have _ := sqfOps (R := ZMod64 3) 1
  fail_if_success have _ := sqfStep (R := ZMod64 3) sqfBase
  fail_if_success have _ := yunLoop (R := ZMod64 3) (cmp := Mono.lex) (n := 1) 0 1 1 1 0 []
  trivial

/-- info: 'Hex.MvPoly.CastTests.squarefree_cast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms squarefree_cast

/-- info: 'Hex.MvPoly.CastTests.ring_derivatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ring_derivatives

/-- info: 'Hex.MvPoly.CastTests.not_squarefree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms not_squarefree

/-- info: 'Hex.MvPoly.CastTests.no_characteristic_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_characteristic_zero

end CastTests

namespace OrderRegression

/-- Trivariate integer polynomials under the graded lexicographic order. -/
abbrev P := MvPoly 3 Int Mono.grlex

/-- Recursive content normalization and the caller's monomial order may choose
different leading coefficients. The main-part unit must remain in the scalar
output so exact replay retains its sign. -/
def input : P :=
  let x : P := X 0
  let y : P := X 1
  let z : P := X 2
  polyNormalize ((y - z ^ 2) * (x + 1))

#guard
  let decomp := sqfDecomp input
  decomp.content == -1 &&
    decomp.factors.length == 1 &&
    decomp.factors.all (fun factor => factor.multiplicity == 1)

/-- Recursive content has multiplicity two and is inserted after the
main-variable factor. -/
def contentAfter : P :=
  let x : P := X 0
  let y : P := X 1
  let z : P := X 2
  (y - z ^ 2) ^ 2 * (x + 1)

#guard
  (sqfDecomp contentAfter).factors.map (·.multiplicity) == [1, 2]

/-- Recursive content has multiplicity one and is inserted before the
main-variable factor. -/
def contentBefore : P :=
  let x : P := X 0
  let y : P := X 1
  let z : P := X 2
  (y - z ^ 2) * (x + 1) ^ 2

#guard
  (sqfDecomp contentBefore).factors.map (·.multiplicity) == [1, 2]

end OrderRegression

/- Kronecker digits split in halves still read back every coefficient: a
   sign-mixed polynomial with 4 · 5 · 6 = 120 slots, at an odd base above
   twice its norm, and the derivative-sized value of a larger one. -/
#guard
  let x : Fin 3 → MvPoly 3 Int Mono.lex := fun i => X i
  let p := C 7 * x 0 ^ 3 * x 2 ^ 5 - C 9 * x 1 ^ 4 + x 0 * x 1 * x 2 - C 4 * x 2 + C 3
  let degrees := p.degrees
  [19, 21, 101].all fun base =>
    heuristicReconstruct degrees base (heuristicEval degrees base p) == p
#guard
  let x : Fin 3 → MvPoly 3 Int Mono.lex := fun i => X i
  let p := (x 0 - C 2 * x 1 + x 2 + C 1) ^ 6
  let degrees := p.degrees
  let base := 2 * heuristicCoeffNorm p + 1
  heuristicReconstruct degrees base (heuristicEval degrees base p) == p &&
    heuristicReconstruct degrees base (-heuristicEval degrees base p) == -p

/- Splitting agrees with reading one digit at a time, at odd bases where it
   is used and at an even base where it is not (`4 ^ 15 + 43690` would gain a
   carry from a split at `4 ^ 8`). -/
#guard
  let values : List Int := [3 ^ 40 + 17, -(7 ^ 33) + 5 * 7 ^ 20 - 1, 4 ^ 15 + 43690, -1]
  [3, 4, 7, 9, 2].all fun base =>
    values.all fun v => heuristicDigits base v 0 60 == heuristicDigitsLoop base v 0 60

/- On this squarefree quintic the heuristic candidate at the first base has
   degree 6. The cofactors read off its Kronecker images are arbitrary, and
   the coprimality search on them does not finish, so they must fail the
   product identities first. -/
#guard
  let x : Fin 12 → MvPoly 12 Int Mono.lex := fun i => X i
  let f :=
      x 5*x 7*x 8*x 9*x 10 - x 5 ^ 2*x 7*x 8*x 10 - x 3*x 6*x 7*x 9*x 10 + x 3*x
      5*x 8*x 11 + x 3*x 5*x 6*x 7*x 10 - x 3*x 4*x 6*x 11 - x 2*x 7*x 9 ^ 2*x
      10 + x 2*x 5 ^ 2*x 7*x 10 - x 2*x 4*x 9*x 11 + x 2*x 4 ^ 2*x 5*x 7 - x 2*x
      3*x 5*x 11 - x 2*x 3*x 4*x 5*x 7 + x 1*x 8*x 9*x 11 - x 1*x 4*x 5*x 7*x 8
      + x 1*x 3*x 6*x 11 + x 1*x 3*x 5*x 7*x 8 - x 1*x 2*x 4*x 7*x 9 - x 1*x 2*x
      3*x 5*x 7 + x 1 ^ 2*x 7*x 8*x 9 + x 1 ^ 2*x 3*x 6*x 7 + x 0*x 5*x 8*x 9 -
      x 0*x 5 ^ 2*x 8 - x 0*x 3*x 6*x 9 + x 0*x 3*x 5*x 6 - x 0*x 2*x 9 ^ 2 + x
      0*x 2*x 5 ^ 2
  let h := derivative 0 f
  (kroneckerGuess f h 3).1.totalDegree == 6 && (wordGcdCert? f h).all (checkGcd f h ·)

/-- info: 'Hex.MvPoly.isSquarefree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isSquarefree_iff

/-- info: 'Hex.MvPoly.radical_squarefree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms radical_squarefree

/-- info: 'Hex.MvPoly.sqfDecomp_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqfDecomp_prod

/-- info: 'Hex.MvPoly.sqfDecomp_squarefree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqfDecomp_squarefree

/-- info: 'Hex.MvPoly.sqfDecomp_primitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqfDecomp_primitive

/-- info: 'Hex.MvPoly.sqfDecomp_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqfDecomp_coprime

/-- info: 'Hex.MvPoly.sqfDecomp_nonconstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqfDecomp_nonconstant

end Hex.MvPoly
