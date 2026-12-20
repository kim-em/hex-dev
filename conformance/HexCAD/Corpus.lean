/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCAD

@[expose] public section

/-!
Committed quantifier-elimination inputs: the standard small CAD examples
(Collins' circle and parabola, Kahan's ellipse in the unit circle, the
Davenport–Heintz formula), textbook eliminations with known answers and
sentences with quantifier alternation. Shared by the conformance checks,
the fixture emitter and the benchmarks.
-/

namespace Hex.CAD.Corpus

open Hex Hex.RealFormula

/-- A named prenex formula with `free` free coordinates. -/
structure Case where
  name : String
  free : Nat
  formula : Prenex free

/-- Coordinate `i` of `ℝᴺ`. -/
def X {N : Nat} (i : Nat) (h : i < N := by decide) : RealFormula.Poly N := MvPoly.X ⟨i, h⟩
/-- An integer constant. -/
def K {N : Nat} (c : Int) : RealFormula.Poly N := MvPoly.C c

def at' {N : Nat} (p : RealFormula.Poly N) (r : Cmp) : QF N := .atom ⟨p, r⟩

/-- Right-nested conjunction. -/
def conj {N : Nat} : List (QF N) → QF N
  | [] => .tt
  | [p] => p
  | p :: ps => .and p (conj ps)

/-- `∃` and `∀` prefixes. -/
def E := Quantifier.existsReal
def A := Quantifier.forallReal

/-- A prenex formula from a quantifier prefix and its matrix. -/
def pre (n : Nat) (qs : List Quantifier) (m : QF (n + qs.length)) : Prenex n :=
  Prenex.ofPrefix qs m

/-! # Two variables -/

/-- `∃ y. x² + y² < 1`, which is `-1 < x < 1`. -/
def disc : Case :=
  ⟨"disc", 1, pre 1 [E] (at' (X 0 * X 0 + X 1 * X 1 - K 1) .lt)⟩

/-- Collins' circle and parabola: `∃ y. x² + y² = 1 ∧ y = x²`. -/
def circleParabola : Case :=
  ⟨"circle-parabola", 1, pre 1 [E] (conj [
    at' (X 0 * X 0 + X 1 * X 1 - K 1) .eq, at' (X 1 - X 0 * X 0) .eq])⟩

/-- The sentence `∃ x ∃ y. x² + y² = 1 ∧ y = x² ∧ x > 0`. -/
def circleParabolaSentence : Case :=
  ⟨"circle-parabola-sentence", 0, pre 0 [E, E] (conj [
    at' (X 0 * X 0 + X 1 * X 1 - K 1) .eq, at' (X 1 - X 0 * X 0) .eq, at' (X 0) .gt])⟩

/-- `∀ x. x² + b x + 1 ≥ 0`, which is `-2 ≤ b ≤ 2`. -/
def quadraticNonneg : Case :=
  ⟨"quadratic-nonneg", 1, pre 1 [A] (at' (X 1 * X 1 + X 0 * X 1 + K 1) .ge)⟩

/-- `∀ x ∃ y. y² = x ∨ x < 0`: every nonnegative real has a square root. -/
def sqrtExists : Case :=
  ⟨"sqrt-exists", 0, pre 0 [A, E] (.or (at' (X 1 * X 1 - X 0) .eq) (at' (X 0) .lt))⟩

/-- `∀ x ∃ y. x y = 1`, false at `x = 0`. -/
def inverseExists : Case :=
  ⟨"inverse-exists", 0, pre 0 [A, E] (at' (X 0 * X 1 - K 1) .eq)⟩

/-- `∃ x ∀ y. x ≤ y²`, true at `x = 0`. -/
def lowerBound : Case :=
  ⟨"lower-bound", 0, pre 0 [E, A] (at' (X 0 - X 1 * X 1) .le)⟩

/-- `∀ x ∃ y. y > x ∧ y² < 2`, false for `x ≥ √2`. -/
def boundedAbove : Case :=
  ⟨"bounded-above", 0, pre 0 [A, E] (conj [at' (X 1 - X 0) .gt, at' (X 1 * X 1 - K 2) .lt])⟩

/-- `∃ y. x y = 1`, which is `x ≠ 0`. -/
def invertible : Case :=
  ⟨"invertible", 1, pre 1 [E] (at' (X 0 * X 1 - K 1) .eq)⟩

/-- `∃ y. y² = x ∧ y < 0`, which is `x > 0`; the defining polynomial has a
nullified leading coefficient nowhere and a section at `x = 0`. -/
def negativeRoot : Case :=
  ⟨"negative-root", 1, pre 1 [E] (conj [at' (X 1 * X 1 - X 0) .eq, at' (X 1) .lt])⟩

/-- Kahan's ellipse with fixed axes: `∀ x ∀ y. 16 (x - c)² + 64 y² ≤ 1 → x² + y² ≤ 1`,
the ellipse with centre `(c, 0)` and semi-axes `1/4`, `1/8`. -/
def kahanCentre : Case :=
  ⟨"kahan-centre", 1, pre 1 [A, A] (.or
    (at' (K 16 * (X 1 - X 0) * (X 1 - X 0) + K 64 * X 2 * X 2 - K 1) .gt)
    (at' (X 1 * X 1 + X 2 * X 2 - K 1) .le))⟩

/-- `∀ x ∃ y. x y = a`, which is `a = 0`. Coordinates: `a, x, y`. -/
def productValue : Case :=
  ⟨"product-value", 1, pre 1 [A, E] (at' (X 1 * X 2 - X 0) .eq)⟩

/-- `∃ x ∀ y. y² - x y + a ≥ 0`, which is `a ≥ 0`. Coordinates: `a, x, y`. -/
def discriminantWitness : Case :=
  ⟨"discriminant-witness", 1, pre 1 [E, A] (at' (X 2 * X 2 - X 1 * X 2 + X 0) .ge)⟩

/-! # Three and more variables -/

/-- `∃ x. a x² + b x + c = 0`. -/
def quadraticRoot : Case :=
  ⟨"quadratic-root", 3, pre 3 [E]
    (at' (X 0 * X 3 * X 3 + X 1 * X 3 + X 2) .eq)⟩

/-- The Davenport–Heintz formula
`∃ c ∀ b ∀ a. (a = d ∧ b = c) ∨ (a = c ∧ b = 1) → a² = b`, which is
`d = 1 ∨ d = -1`. Coordinates: `d, c, b, a`. -/
def davenportHeintz : Case :=
  ⟨"davenport-heintz", 1, pre 1 [E, A, A] (.or
    (.not (.or (conj [at' (X 3 - X 0) .eq, at' (X 2 - X 1) .eq])
      (conj [at' (X 3 - X 1) .eq, at' (X 2 - K 1) .eq])))
    (at' (X 3 * X 3 - X 2) .eq))⟩

/-- Kahan's ellipse in the unit circle with free centre `c` and free axis `b`:
`∀ x ∀ y. 4 b² (x - c)² + 16 y² ≤ b² → x² + y² ≤ 1`, the ellipse with
semi-axes `1/2` and `b/4` when `b ≠ 0`. Coordinates: `b, c, x, y`. A stress
case outside `all`: its decomposition exceeds the conformance time budget. -/
def kahanAxis : Case :=
  ⟨"kahan-axis", 2, pre 2 [A, A] (.or
    (at' (K 4 * X 0 * X 0 * (X 2 - X 1) * (X 2 - X 1) + K 16 * X 3 * X 3 - X 0 * X 0) .gt)
    (at' (X 2 * X 2 + X 3 * X 3 - K 1) .le))⟩

/-- Sentences decided by full decomposition with alternation. -/
def sentences : List Case :=
  [circleParabolaSentence, sqrtExists, inverseExists, lowerBound, boundedAbove]

/-- Eliminations with free coordinates. -/
def eliminations : List Case :=
  [disc, circleParabola, quadraticNonneg, invertible, negativeRoot, kahanCentre,
    productValue, discriminantWitness, quadraticRoot, davenportHeintz]

/-- The committed sentence and elimination cases; `biconditionals` are emitted separately. -/
def all : List Case := sentences ++ eliminations

/-- `∀ x ∀ y. x = 0 ∨ y = 0 ∨ (x > 0 ↔ (y > 0 ↔ x y > 0))`, the sign rule of a product: true. -/
def signRule : Case :=
  ⟨"iff-sign-rule", 0, pre 0 [A, A] (.or (.or (at' (X 0) .eq) (at' (X 1) .eq))
    (.iff (at' (X 0) .gt) (.iff (at' (X 1) .gt) (at' (X 0 * X 1) .gt))))⟩

/-- `∃ y. (y > 0 ↔ x > 0) ∧ y² = x`, which is `x ≥ 0`. -/
def rootSign : Case :=
  ⟨"iff-root-sign", 1, pre 1 [E] (conj [.iff (at' (X 1) .gt) (at' (X 0) .gt),
    at' (X 1 * X 1 - X 0) .eq])⟩

/-- Biconditional cases, kept out of `all` so that the benchmarks iterating it are
unchanged; the fixtures emit them after `all` under each operator. -/
def biconditionals : List Case := [signRule, rootSign]

end Hex.CAD.Corpus
