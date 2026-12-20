/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings

public section

/-!
Committed coverings inputs: the sample corpus of `HexCoverings/SPEC/hex-coverings.md`
and `reports/cad-sample-costs.md`, small classical instances, and a seeded
family of random formulas. Shared by the conformance checks, the fixture
emitter and the benchmarks.
-/

namespace Hex.Coverings.Corpus

open Hex Hex.RealFormula

/-- A named formula of fixed arity. -/
structure Case where
  name : String
  /-- The verdict derived by hand for a named case (`true` satisfiable, `false`
  unsatisfiable); `none` for a random case. -/
  sat : Option Bool
  arity : Nat
  formula : QF arity

private def v2 (i : Fin 2) : RealFormula.Poly 2 := MvPoly.X i
private def v3 (i : Fin 3) : RealFormula.Poly 3 := MvPoly.X i
private def c2 (c : Int) : RealFormula.Poly 2 := MvPoly.C c
private def c3 (c : Int) : RealFormula.Poly 3 := MvPoly.C c
private def x := v2 0
private def y := v2 1
private def a := v3 0
private def b := v3 1
private def c := v3 2

private def conj {n : Nat} : List (QF n) → QF n
  | [] => .tt
  | [p] => p
  | p :: ps => .and p (conj ps)

private def at2 (p : RealFormula.Poly 2) (r : Cmp) : QF 2 := .atom ⟨p, r⟩
private def at3 (p : RealFormula.Poly 3) (r : Cmp) : QF 3 := .atom ⟨p, r⟩

/-- The unit circle `x² + y² - 1`. -/
def circle : RealFormula.Poly 2 := x * x + y * y - 1

/-- The unit sphere `x² + y² + z² - 1`. -/
def sphere : RealFormula.Poly 3 := a * a + b * b + c * c - 1

/-- The unit circle centred at `(1, 0)`. -/
def shiftedCircle : RealFormula.Poly 2 := (x - 1) * (x - 1) + y * y - 1

/-- The forced covering of the SPEC: `(x - y)² < 0`. -/
def squareNegative : QF 2 := at2 ((x - y) * (x - y)) .lt

/-- A derivative at the head's scale: `2x² = 1 ∧ (y + x²)² < 0`, unsatisfiable. -/
def derivativeScale : QF 2 :=
  conj [at2 (c2 2 * x * x - 1) .eq, at2 ((y + x * x) * (y + x * x)) .lt]

/-- `x² + y² < 0`. -/
def sumSquares : QF 2 := at2 (x * x + y * y) .lt

/-! Each satisfiable variant below shares the constraints of its unsatisfiable twin. -/

/-- Circle, parabola, `x > 0` and `y ≥ x`. -/
private def circleParabolaAtoms : List (QF 2) :=
  [at2 circle .eq, at2 (y - x * x) .eq, at2 x .gt, at2 (y - x) .ge]

/-- Circle and parabola with `x > 0`. -/
private def circleParabolaBase : List (QF 2) := circleParabolaAtoms.take 3

/-- Circle and parabola with `x > 0`, `y ≥ x`: unsatisfiable. -/
def circleParabola : QF 2 := conj circleParabolaAtoms

/-- `circleParabola` with its first two atoms exchanged. -/
def circleParabolaSwapped : QF 2 := match circleParabolaAtoms with
  | a :: b :: rest => conj (b :: a :: rest)
  | atoms => conj atoms

/-- Unit circles centred at `(0,0)` and `(1,0)` with `y > 0`. -/
private def twoCirclesBase : List (QF 2) := [at2 circle .eq, at2 shiftedCircle .eq, at2 y .gt]

/-- Unit circles centred at `(0,0)` and `(1,0)` with `y > 0`: the point `(1/2, √3/2)`. -/
def twoCirclesModel : QF 2 := conj twoCirclesBase

/-- Kahan's ellipse with fixed parameters. -/
private def kahanEllipse : RealFormula.Poly 2 := c2 16 * x * x - c2 8 * x + c2 64 * y * y - 3

/-- The tower `x² = 2`, `y² = x` with `x, y > 0`. -/
private def tower4Base : List (QF 2) :=
  [at2 (x * x - 2) .eq, at2 (y * y - x) .eq, at2 x .gt, at2 y .gt]

/-- `x⁸ = 2`, `y = x²`. -/
private def octicBase : List (QF 2) :=
  [at2 (x * x * x * x * x * x * x * x - 2) .eq, at2 (y - x * x) .eq]

/-- `y⁴ = x`, `x = 2`. -/
private def quarticBase : List (QF 2) := [at2 (y * y * y * y - x) .eq, at2 (x - 2) .eq]

/-- `y¹² = x`, `x = 2`. -/
private def fibreDodecicBase : List (QF 2) :=
  [at2 ((List.replicate 12 y).foldl (· * ·) 1 - x) .eq, at2 (x - 2) .eq]

/-- Named instances with hand-checked verdicts. -/
def named : List Case := [
  ⟨"square-negative", some false, 2, squareNegative⟩,
  ⟨"sum-squares-negative", some false, 2, sumSquares⟩,
  ⟨"hyperbola-quadrant", some false, 2, conj [at2 (x * y - 1) .gt, at2 (x + y) .lt, at2 x .gt]⟩,
  -- Jovanović–de Moura, Example 5.
  ⟨"nlsat-example5", some true, 2, conj [at2 circle .lt,
    at2 (c2 (-4) * x * y - c2 4 * x + y - 1) .gt,
    at2 (x * x * x + c2 2 * x * x + c2 3 * y * y - 5) .lt]⟩,
  -- Circle and parabola with `x > 0`, `y ≥ x`.
  ⟨"circle-parabola", some false, 2, circleParabola⟩,
  ⟨"circle-parabola-model", some true, 2, conj circleParabolaBase⟩,
  -- Unit circles centred at `(0,0)` and `(1,0)`, `y > 0`, `y ≤ x`.
  ⟨"two-circles", some false, 2, conj (twoCirclesBase ++ [at2 (y - x) .le])⟩,
  ⟨"two-circles-model", some true, 2, twoCirclesModel⟩,
  -- Kahan's ellipse with fixed parameters, outside or on the unit circle.
  ⟨"kahan-specialization", some false, 2, conj [at2 kahanEllipse .eq, at2 circle .ge]⟩,
  ⟨"kahan-specialization-model", some true, 2, conj [at2 kahanEllipse .eq, at2 x .gt, at2 y .gt]⟩,
  -- Towers `x² = 2`, `y² = x` and `x⁴ = 2`, `y² = x`, with `y ≥ x`.
  ⟨"tower4", some false, 2, conj (tower4Base ++ [at2 (y - x) .ge])⟩,
  ⟨"tower4-model", some true, 2, conj tower4Base⟩,
  ⟨"tower8", some false, 2, conj [at2 (x * x * x * x - 2) .eq, at2 (y * y - x) .eq, at2 x .gt,
    at2 y .gt, at2 (y - x) .ge]⟩,
  ⟨"disjunction", some true, 2, .or (at2 (x * x + y * y + 1) .le)
    (conj [at2 (x * y - 2) .ge, at2 (x + y - 2) .le])⟩,
  ⟨"negated-implication", some false, 2, .not (.or (.not (at2 (x * x - y) .lt)) (at2 y .gt))⟩,
  -- Sphere section of the sample corpus and an unsatisfiable sphere bound.
  ⟨"sphere-section", some true, 3, conj [at3 sphere .eq,
    at3 (c3 2 * a * a - 1) .eq, at3 (c3 3 * b * b - 1) .eq, at3 c .gt]⟩,
  ⟨"sphere-product", some false, 3, conj [at3 sphere .lt,
    at3 (a * b * c - 1) .gt]⟩,
  ⟨"constant-false", some false, 2, at2 (c2 3) .lt⟩,
  ⟨"constant-true", some true, 2, at2 (c2 0) .eq⟩,
  -- A conjunct whose factor `x - 1` has lower level than the atom.
  ⟨"lower-factor", some true, 2, conj [at2 ((x - 1) * y) .eq, at2 y .gt]⟩,
  -- A gap whose simplest rational needs a long continued fraction.
  ⟨"narrow-gap", some true, 1,
    .and (.atom ⟨MvPoly.C 17167680177565 * MvPoly.X 0 - MvPoly.C 27777890035288, .gt⟩)
    (.atom ⟨MvPoly.C 27777890035288 * MvPoly.X 0 - MvPoly.C 44945570212853, .lt⟩)⟩,
  -- An atom of degree eight in `x`, whose family is never projected: `x⁸ = 2`, `y = x²`
  -- gives `y = 2^(1/4)`, so `y² = √2 < 2`.
  ⟨"octic", some false, 2, conj (octicBase ++ [at2 (y * y - 2) .gt])⟩,
  ⟨"octic-model", some true, 2, conj (octicBase ++ [at2 x .gt])⟩,
  -- An atom of degree four in the projected `y`: `y⁴ = x = 2` gives `y = ±2^(1/4) < 2`.
  ⟨"quartic", some false, 2, conj (quarticBase ++ [at2 (y - 2) .gt])⟩,
  ⟨"quartic-model", some true, 2, conj (quarticBase ++ [at2 y .gt])⟩,
  -- An atom of degree twelve in the projected `y`: `y¹² = x = 2` gives `y = ±2^(1/12) < 2`.
  ⟨"fibre-dodecic", some false, 2, conj (fibreDodecicBase ++ [at2 (y - 2) .gt])⟩,
  ⟨"fibre-dodecic-model", some true, 2, conj (fibreDodecicBase ++ [at2 y .gt])⟩]

/-! # Seeded random formulas -/

private def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

private def draw (s : Nat) (k : Nat) : Nat × Nat :=
  let s' := lcg s
  ((s' / 2 ^ 33) % k, s')

private def randPoly (nv deg : Nat) (s : Nat) : RealFormula.Poly nv × Nat := Id.run do
  let mut s := s
  let mut terms : List (Mono nv × Int) := []
  let (count, s1) := draw s 3
  s := s1
  for _ in [0:count + 2] do
    let mut e : Array Nat := Array.replicate nv 0
    let mut left := deg
    for i in [0:nv] do
      let (k, s2) := draw s (left + 1)
      s := s2
      e := e.set! i k
      left := left - k
    let (cf, s3) := draw s 7
    s := s3
    let cfz : Int := (cf : Int) - 3
    if h : e.size = nv then
      terms := (⟨e, h⟩, cfz) :: terms
  return (MvPoly.ofTerms terms, s)

private def cmps : Array Cmp := #[.eq, .ne, .lt, .le, .gt, .ge]

private def randFormula (nv deg atoms : Nat) (s : Nat) : QF nv × Nat := Id.run do
  let mut s := s
  let mut fs : List (QF nv) := []
  for _ in [0:atoms] do
    let (p, s1) := randPoly nv deg s
    let (r, s2) := draw s1 6
    s := s2
    fs := .atom ⟨p, cmps.getD r .lt⟩ :: fs
  let (shape, s3) := draw s 4
  s := s3
  let φ := match shape, fs with
    | 0, p :: q :: rest => QF.and (.or p q) (conj rest)
    | 1, p :: rest => QF.and (.not p) (conj rest)
    | _, _ => conj fs
  return (φ, s)

/-- Seeded random two- and three-variable formulas, with three atoms of total degree at most 2
and coefficients in `[-3, 3]`. The search projects with Collins' projection. The discriminant
of a member of total degree `d` has degree up to `d (d - 1)` in the remaining coordinates and
a resultant of members of degrees `d` and `e` up to `d e` (Bézout), so the degrees compound
from level to level, and with them the size of the exported certificates that the fixtures
carry and the oracles check. The seeded shard keeps every formula small; the named cases carry
the larger sizes: an atom of degree 8 in `x₀` (`octic`) and one of degree 12 in a projected
coordinate (`fibre-dodecic`), samples of degree 8 (`tower8`, `octic`) and 12
(`fibre-dodecic-model`), and 45-bit coefficients (`narrow-gap`). -/
def random : List Case := Id.run do
  let mut s := 20261211
  let mut out : List Case := []
  for i in [0:24] do
    let (φ, s') := randFormula 2 2 3 s
    s := s'
    out := ⟨s!"random2-{i}", none, 2, φ⟩ :: out
  for i in [0:8] do
    let (φ, s') := randFormula 3 2 3 s
    s := s'
    out := ⟨s!"random3-{i}", none, 3, φ⟩ :: out
  return out.reverse

/-- The named and random cases, which the coverings fixtures and the coverage and
rational-sample timing reports (`CoverTime.lean`, `RatTime.lean`) iterate. -/
def all : List Case := named ++ random

/-- Unsatisfiable cases for which `Covering.refutationAuto` falls back to Collins'
projection. Over `a = b = 0`, `a c + b` vanishes identically in `c`, so the McCallum
certificate is rejected. In `quintic-line` and `quintic-squares` the constant coefficient in
`y` has degree 5 in `x`, above the replay's degree bound, so McCallum's projection refuses the
member; in `quintic-line`, `x⁵ < 1 < x + 1` on `(0, 1)`. Kept out of `all`, so the timing
reports that iterate it are unchanged, and skipped by the determinant benchmark
(`DetBench.lean`); the coverings fixtures emit them after it, and the coverings sweep, which
reads `search.jsonl`, includes them. -/
def fallback : List Case :=
  let x5 := x * x * x * x * x
  [⟨"nullified-plane", some false, 3,
    conj [at3 (a * c + b) .gt, at3 a .eq, at3 b .eq, at3 (c - 1) .lt]⟩,
  ⟨"quintic-line", some false, 2,
    conj [at2 (y - x5) .eq, at2 (y - x - 1) .gt, at2 x .gt, at2 (x - 1) .lt]⟩,
  ⟨"quintic-squares", some false, 2, conj [at2 (y * y - x5 - 1) .eq, at2 (y * y - x5 - 2) .gt]⟩]

/-- Biconditional cases. Away from the axes, `x > 0 ↔ (y > 0 ↔ x y > 0)` holds by the sign
rule of a product, so its negation there is unsatisfiable. Kept out of `all`, so the timing
reports that iterate it are unchanged; the coverings fixtures emit them after `fallback`. -/
def biconditionals : List Case :=
  let signRule := QF.iff (at2 x .gt) (.iff (at2 y .gt) (at2 (x * y) .gt))
  [⟨"iff-contradiction", some false, 2, .iff (at2 x .gt) (at2 x .le)⟩,
  ⟨"iff-negated-tautology", some false, 2,
    .not (.iff (at2 (x * y) .lt) (.not (at2 (x * y) .ge)))⟩,
  ⟨"iff-hyperbola", some true, 2, .iff (at2 (x * y - 1) .gt) (at2 (x + y) .lt)⟩,
  ⟨"iff-sign-rule", some false, 2, conj [.not signRule, at2 x .ne, at2 y .ne]⟩,
  ⟨"iff-sign-rule-axis", some true, 2, conj [.not signRule, at2 x .ne]⟩,
  ⟨"iff-sphere", some true, 3, .iff (at3 sphere .lt) (.iff (at3 a .gt) (at3 b .gt))⟩]

end Hex.Coverings.Corpus
