/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
import HexCAD
import HexCADTheory

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexCAD: cylindrical algebraic decomposition and quantifier elimination" =>
%%%
tag := "hex-cad"
%%%

`cad` decides first-order formulas over `ℝ` built from polynomial equations
and inequalities, with any alternation of quantifiers and with parameters. It
also checks quantifier elimination statements: you state a quantifier-free
answer, and `cad` checks that it is equivalent to the quantified formula. It
does not print an answer. It is the most general method of
{ref "hex-real-tactic"}[`rcf`], and usually the most expensive. The tactic
lives in `HexCADTheory`. The decomposition and the elimination it runs are
compiled code in `HexCAD`, which can also be called directly
(see {ref "hex-cad-api"}[quantifier elimination in compiled code]).

# What `cad` can establish
%%%
tag := "hex-cad-examples"
%%%

Alternating quantifiers. The parabola `x = y ^ 2` has points above every
`x ≥ 0` and none above `x < 0`:

```lean
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by
  cad
```

An existential statement over a parameter, using a hypothesis. This is the
shape that {ref "hex-coverings"}[`nra`] refuses:

```lean
example (x : ℝ) (h : 0 < x) : ∃ y : ℝ, x * y = 1 := by
  cad
```

A quantifier elimination statement. For some `x`, the quadratic
`y ^ 2 - x * y + a` is nonnegative for every `y` exactly when `a ≥ 0`:

```lean
example (a : ℝ) :
    (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by
  cad
```

A wrong answer. With `a > 0` the statement fails at `a = 0`, where the left
side holds (take `x = 0`):

```lean
/--
error: cad: the stated answer disagrees with the elimination
-/
#guard_msgs in
example (a : ℝ) :
    (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a > 0 := by
  cad
```

A correct answer outside the projection. Since `a ^ 2 + 1 > 0`, the answer
`a * (a ^ 2 + 1) ≥ 0` is equivalent to `a ≥ 0`, which is right. But the
decomposition of the left side does not compute `a ^ 2 + 1`, so `cad` cannot
certify the answer as its elimination. It proves the equivalence as a sentence
over `a` instead, decomposing the polynomials of both sides:

```lean
example (a : ℝ) :
    (∃ y : ℝ, y * y = a) ↔ a * (a ^ 2 + 1) ≥ 0 := by
  cad
```

Stated as `a ≥ 0`, the same answer is certified as the elimination, whose
decomposition is smaller:

```lean
example (a : ℝ) : (∃ y : ℝ, y * y = a) ↔ a ≥ 0 := by
  cad
```

# Using `cad`
%%%
tag := "hex-cad-usage"
%%%

## Goals and parameters
%%%
tag := "hex-cad-goals"
%%%

`cad` accepts any formula of {ref "hex-real-tactic-language"}[the formula
language]. Real variables of the local context are parameters, and
hypotheses about them that are quantifier-free polynomial formulas are
assumptions. A goal that fails for some value of the parameters is reported
as false:

```lean
/--
error: cad: the goal is false for some value of the
  parameters
-/
#guard_msgs (whitespace := lax) in
example (x : ℝ) : ∃ y : ℝ, x * y = 1 := by
  cad
```

Here no `y` satisfies `0 * y = 1`. As for every method, a false verdict is a
diagnostic and not a proof of the negation, and it is reported only when no
hypothesis was dropped.

## Checking a stated answer
%%%
tag := "hex-cad-iff"
%%%

A top-level goal `P ↔ R` with `R` quantifier-free is read as a quantifier
elimination statement. `cad` checks that `R` is equivalent to `P` for every
value of the free variables that satisfies the hypotheses it uses. An
equivalence whose right-hand side is quantified is proved as an ordinary
sentence instead.

To be certified, the atoms of `R` must compare products of *projection
factors* of `P` with zero, up to constant factors: the factors, in the free
variables, of the polynomials that the decomposition of `P` actually uses. In
practice, state `R` with the polynomials that occur in `P` and
in its natural case distinctions (leading coefficients, discriminants,
resultants), and remove factors that are known to be positive, as in the
example above. When `R` is not of this form, `cad` proves `P ↔ R` as a
sentence over the free variables instead, which decomposes the polynomials of
both sides. That decomposition is usually larger, and restating `R` in terms of
the polynomials of `P` keeps the elimination.

## Options and tracing
%%%
tag := "hex-cad-options"
%%%

`cad` tries Lazard's projection operator first. `(operator := .mcCallum)` or
`(operator := .collins)` chooses the operator tried first, and Collins' is
always the fallback:

```lean
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  cad (operator := .mcCallum)

example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  cad (operator := .collins)
```

`set_option trace.cad true` shows which operator certified the result:

```lean
/--
trace: [cad] certified under Hex.CAD.Operator.lazard
-/
#guard_msgs in
set_option trace.cad true in
example (a : ℝ) : (∃ y : ℝ, y * y = a) ↔ a ≥ 0 := by
  cad
```

The tactic's default operator is Lazard's. The library's own
`Hex.CAD.Options` default to Collins' operator.

# Results and limits
%%%
tag := "hex-cad-limits"
%%%

`cad` ends in one of these ways:

* the goal is proved;
* `the goal is false`, `the goal is false for some value of the
  parameters`, or `the stated answer disagrees with the elimination`;
* `could not decide the goal`, when a false verdict was reached without a
  hypothesis it could not read;
* `certificate export failed`, when the decomposition finished but its
  certificate could not be built, for example at an export guard; the message
  says why. A stated answer outside the projection does not fail this way
  (see {ref "hex-cad-iff"}[checking a stated answer]);
* `stopped at maxHeartbeats`.

The number of cells of a CAD is in the worst case doubly exponential in the
number of variables (Davenport and Heintz), and the degrees of the projection
polynomials grow with each elimination. `cad` has no cell budget: a long
decomposition runs until it finishes or reaches `maxHeartbeats` (see
{ref "hex-real-tactic-hard-goals"}[hard goals]). Two guards on certificate
export remain, each bounding one compiled step that cannot be interrupted:

* `exportDegree` (default 64) bounds the degree of the number field a
  sample with an irrational coordinate is exported in. It bounds the
  largest degree of a sample's coordinates and, unless the others are found
  in the field of that coordinate, the product of their degrees, which
  bounds the degree of a field containing them all. When the product exceeds
  the guard, export looks for them there only when that coordinate has
  degree at most 16 (`towerDegree`);
* `exportFuel` (default 12) bounds the number of refinements of a sample's
  isolating interval, each doubling its precision.

A decline names the guard and its value, and, when it differs from the one
requested, the operator the run fell back to:

```lean
/--
error: cad: certificate export failed: sample field
  degree (uninterruptible-evaluation guard)
  exportDegree = 64 exceeded: no sample coordinate's
  field contains the others, and their degrees have
  product 72 (under Collins' operator, the fallback
  from Lazard's)
-/
#guard_msgs (whitespace := lax) in
example : ∃ x y : ℝ, x ^ 9 = 2 ∧ y ^ 8 = 3 := by
  cad
```

The operator can also change. When a projection level is not accepted by
the certified McCallum or Lazard check (see
{ref "hex-cad-operators"}[projection operators]), the whole run is repeated
with Collins' operator. So is a McCallum or Lazard run whose certificate
fails to export, for example because its answer cannot be stated in its
projection factors, or is rejected by the compiled checker. A certificate
uses a single operator, and `trace.cad` shows which. A failure in the
kernel's own check does not cause a retry.

# How a decomposition decides a formula
%%%
tag := "hex-cad-method"
%%%

*Quantifier elimination* over the reals asks, for a formula
`Q₁ y₁ … Qₘ yₘ, φ(x, y)` with free variables `x`, for a quantifier-free
formula `ψ(x)` equivalent to it for every `x`. Tarski proved that such a `ψ`
always exists, and Collins' cylindrical algebraic decomposition (CAD)
computes one. With no free variables, `ψ` is `True` or `False`, and the
formula is decided.

Order the variables with the free ones first and the bound ones in
quantifier order. A CAD of `ℝⁿ` for a family of polynomials is a partition
of `ℝⁿ` into connected *cells* on which every polynomial has constant sign,
arranged in cylinders. Over each cell of `ℝᵏ⁻¹`, the cells of `ℝᵏ` above it
are the graphs of finitely many continuous root functions (*sections*) and
the regions between them (*sectors*): a *stack*.

For `y ^ 2 - x` in the plane, with `x` first, the line of `x` splits into the
cells `x < 0`, `x = 0` and `x > 0`. Above `x < 0` the polynomial has no root
in `y`, and the stack is one sector. Above `x = 0` it has the one root
`y = 0`. Above `x > 0` it has the two roots `y = ±√x`, and the stack has two
sections and three sectors. To decide `∀ x, ∃ y, y * y = x ∨ x < 0`, it is
enough to look at one sample point of each cell.

The decomposition is built in three phases.

* *Projection* eliminates the variables from the innermost outwards. As the
  other coordinates vary, the real roots of a polynomial in `xₖ` can change
  only where a leading coefficient vanishes, where two roots meet (a zero of
  a discriminant), or where the roots of two polynomials meet (a zero of a
  resultant). Projection replaces the polynomials in `xₖ` by polynomials in
  `x₁ … xₖ₋₁` that detect these events. Over a connected cell on which all
  of them have constant sign, each polynomial in `xₖ` either vanishes
  identically or has a constant number of distinct real roots, given by
  continuous functions that do not cross (*delineability*).
* *Lifting* builds the cells from the bottom up. Over each cell it isolates
  the real roots of the polynomials at a sample point of the cell, giving the
  stack's sections and sectors, each with an exact sample point.
* *Evaluation* reads off the truth value of the quantifier-free matrix on
  each cell of the full space at its sample point, and folds the quantifiers
  over stacks: an `∃` cell is true when some cell of its stack is, a `∀` cell
  when every cell is. Partial CAD (Collins and Hong) does not lift a cell
  whose truth value the signs known so far already fix, and stops a stack at
  the first true cell under `∃` or false cell under `∀`. The free variables
  are always lifted completely.

The *solution formula* describes the true cells of the free variables by
sign conditions on projection polynomials. The available projection
polynomials may not distinguish a true cell from a false one; the projection
is then enlarged with derivatives (Hong's augmented projection) and the
construction retried, and it can still fail.

## Projection operators
%%%
tag := "hex-cad-operators"
%%%

*Collins' operator* takes the coefficients of the polynomials and the
principal subresultant coefficients of their reducta, among them
discriminants and resultants. It is valid without conditions, and large.

*McCallum's operator* keeps the discriminant of each factor, the resultants
of pairs of factors, and the coefficients in the main variable. It needs a
squarefree basis that is well-oriented: no factor may vanish identically
over a cell of positive dimension. The implementation is stricter and
refuses any factor that vanishes identically over a sample.

*Lazard's operator* keeps the discriminants, the resultants, and the leading
and trailing coefficients. It needs only a squarefree basis, and handles a
factor that vanishes identically over a sample by evaluating it at the sample
in a way that keeps the lowest nonvanishing term (*Lazard evaluation*). Its
validity was proved by McCallum, Parusiński and Paunescu.

The certified McCallum and Lazard checks also need a certificate that each
factor is primitive, with coefficients small enough for the kernel to replay,
so a basis that is mathematically suitable can still fall back to Collins'
operator.

# Quantifier elimination in compiled code
%%%
tag := "hex-cad-api"
%%%

`HexCAD` works on the formulas of
{ref "hex-real-formula"}[HexRealFormula]: a `Prenex n` has `n` free
coordinates, numbered first, and a quantifier prefix over the coordinates
after them. Its answers are `QF n` formulas in the free coordinates. The
library builds no proof, and it does not use Mathlib.

{docstring Hex.CAD.qe}

Eliminate `y` from `∃ y, y * y = a`, with `a` the free coordinate `0` and
`y` the bound coordinate `1`, and evaluate the answer at three rational
values of `a`:

```lean
open Hex Hex.RealFormula Hex.CAD

def square : Prenex 1 :=
  .quant .existsReal (.matrix (.atom
    ⟨MvPoly.X 1 * MvPoly.X 1 - MvPoly.X 0, .eq⟩))

#guard match qe square with
  | .ok r => [-1, 0, 2].map (fun q : Rat =>
      r.formula.evalRat fun _ => q) ==
    [false, true, true]
  | .error _ => false
```

The run is controlled by its options, and returns the answer with data of
the run:

{docstring Hex.CAD.Options}

{docstring Hex.CAD.Result}

A sentence has no free coordinates, and its answer is a truth value:

{docstring Hex.CAD.truthValue}

```lean
open Hex Hex.RealFormula Hex.CAD

def parabola : Sentence :=
  .quant .forallReal (.quant .existsReal
    (.matrix (.or
      (.atom ⟨MvPoly.X 1 * MvPoly.X 1 -
        MvPoly.X 0, .eq⟩)
      (.atom ⟨MvPoly.X 0, .lt⟩))))

#guard match truthValue parabola with
  | .ok b => b
  | .error _ => false
```

The decomposition itself is available for a family of polynomials, without
a formula:

{docstring Hex.CAD.decompose}

{docstring Hex.CAD.Decomposition}

{docstring Hex.CAD.Decomposition.samples}

The unit circle `x² + y² - 1` projects to `x² - 1`, whose roots `±1` split
the line into five cells. Above the two sectors outside `[-1, 1]` the circle
has no point, above `x = ±1` it has one and above the open interval two, so
the plane has `1 + 3 + 5 + 3 + 1 = 13` cells:

```lean
open Hex Hex.RealFormula Hex.CAD

#guard match decompose ([MvPoly.X 0 * MvPoly.X 0 +
    MvPoly.X 1 * MvPoly.X 1 - MvPoly.C 1] :
    List (RealFormula.Poly 2)) with
  | .ok D => D.stats.cells == #[5, 13]
  | .error _ => false
```

The projection is {name}`Hex.CAD.Projection.build`, with the operator
chosen by {name}`Hex.CAD.Operator`. Under Collins' operator a level is
projected by the same raw projection and factorization as
{ref "hex-coverings"}[HexCoverings]' `Coverings.project`
(`Coverings.collinsRawM` and `Coverings.factorSetM`), after a guard on the
size of the raw projection (`Options.projectionSize`). The samples of the
lifted stacks are real algebraic numbers.

# Certificates
%%%
tag := "hex-cad-kernel"
%%%

The certificate records its operator. The kernel checks a certificate built
from the decomposition, not the search that found it: the projection
identities by polynomial multiplication, each sample point and its cell by
root counts, the coverage of each stack where a quantifier needs it, the
signs of the atoms at the samples, and the quantifier folds. Soundness rests
on the delineability theorem of the operator used, Collins', McCallum's or
Lazard's, from the Tau Ceti library.

{docstring Hex.CAD.Cert.Statement}

{docstring Hex.CAD.Cert.certify}

{docstring Hex.CAD.Cert.checkQE}

The boundary between compiled code and proof is the checker.
{name}`Hex.CAD.Cert.checkQE` is written to be evaluated by the kernel, and
`cad` has the kernel evaluate it on the quoted certificate. Before quoting a
certificate, the tactic runs the compiled copy
{name}`Hex.CAD.Cert.checkQEM`, which can be interrupted, so a certificate
it rejects never reaches the kernel. With the no-op tick the two are equal:

{docstring Hex.CAD.Cert.checkQEM_id}

Certifying `square` and checking the certificate in compiled code:

```lean
open Hex Hex.RealFormula Hex.CAD

#guard match Cert.certify square with
  | .ok (_, S, c) => Cert.checkQE S c
  | .error _ => false
```

# The Mathlib correspondence
%%%
tag := "hex-cad-mathlib"
%%%

`HexCADTheory` interprets a certificate over `ℝ` and proves the checker
sound. The quantified matrix of a statement is read as a proposition about
real points:

{docstring HexCADTheory.Holds}

An accepted certificate shows that the quantified matrix and the answer
agree at every point of the free coordinates, under each of the three
operators:

{docstring HexCADTheory.checkQE_sound}

For a prenex formula, this is the equivalence that `cad` proves:

{docstring HexCADTheory.checkQE_sound_prenex}

The same certificate gives a witness of quantifier elimination in the shape
of Tau Ceti's model-theoretic statement `exists_isQF_realize_iff`:

{docstring HexCADTheory.exists_isQF_realize_iff_of_checkQE}

These theorems are about quantifier elimination. A Mathlib-facing
specification of {name}`Hex.CAD.decompose`, relating a checked decomposition
to Tau Ceti's cylindrical algebraic decompositions, is future work.

References: G. E. Collins, _Quantifier elimination for real closed fields by
cylindrical algebraic decomposition_, 1975; G. E. Collins and H. Hong,
_Partial cylindrical algebraic decomposition for quantifier elimination_,
J. Symbolic Comput. 12 (1991); S. McCallum, _An improved projection operation
for cylindrical algebraic decomposition_, 1998; D. Lazard, _An improved
projection for cylindrical algebraic decomposition_, 1994; S. McCallum,
A. Parusiński and L. Paunescu, _Validity proof of Lazard's method for CAD
construction_, J. Symbolic Comput. 92 (2019); J. H. Davenport and J. Heintz,
_Real quantifier elimination is doubly exponential_, J. Symbolic Comput. 5
(1988).
