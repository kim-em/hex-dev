/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
import HexCoverings
import HexCoveringsTheory.Tactic

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexCoverings: nonlinear real arithmetic by cylindrical coverings" =>
%%%
tag := "hex-coverings"
%%%

`nra` decides whether a system of polynomial constraints in several real
variables has a solution. It finds exact solutions, which may be irrational,
proves that there are none, and reports counterexamples. It proves goals of
the form `∀ x₁ … xₙ, φ` and `∃ x₁ … xₙ, φ` with `φ` quantifier-free, of any
degree. It is one of the methods of {ref "hex-real-tactic"}[`rcf`]. The
tactic lives in `HexCoveringsTheory`. The search, the export of its
certificates and their checkers are compiled code in `HexCoverings`, which can
also be called directly (see {ref "hex-coverings-api"}[the search in compiled code]).

# A solution, a proof and a counterexample
%%%
tag := "hex-coverings-examples"
%%%

An irrational solution. The only `x > 1` with `x * x = x + 1` is the golden
ratio `(1 + √5) / 2`. `nra` finds it as an exact algebraic number and checks
both constraints there.

```lean
example : ∃ x : ℝ, x * x = x + 1 ∧ x > 1 := by
  nra
```

An intersection of two curves. The two unit circles centred at `(0, 0)` and
`(1, 0)` meet at `(1/2, √3/2)`:

```lean
example : ∃ x y : ℝ, x * x + y * y = 1 ∧
    (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by
  nra
```

A universal statement. No point of the unit circle has `x ≥ 2`. `nra`
proves this by showing that the negation, `x * x + y * y = 1 ∧ x ≥ 2`, has
no solution.

```lean
example : ∀ x y : ℝ, x * x + y * y = 1 → x < 2 := by
  nra
```

Local hypotheses. Real variables of the context are treated as universally
quantified, and their hypotheses are used:

```lean
example (x : ℝ) (hx : 1 < x) (y : ℝ) (hy : x < y) :
    x * x < y * y := by
  nra
```

A counterexample. At `x = -1`, `y = -2` the left side is `2` and the right
side `1`:

```lean
/--
error: nra: the goal is false; the search found a
  counterexample: x = -1, y = -2
-/
#guard_msgs (whitespace := lax) in
example : ∀ x y : ℝ, x * y ≤ x * x := by
  nra
```

A counterexample is a diagnostic. It does not close the goal, and it is not
a proof of the negation.

# When to use `nra`
%%%
tag := "hex-coverings-usage"
%%%

`nra` takes one block of quantifiers, all `∀` or all `∃`, over a
quantifier-free formula. A goal that mixes `∀` and `∃` needs
{ref "hex-virtual-subst"}[virtual substitution] or {ref "hex-cad"}[`cad`].
There is no degree bound. Here the solution is the real root of a quintic
that is not solvable by radicals:

```lean
example : ∃ x : ℝ, x ^ 5 - x - 1 = 0 := by
  nra
```

A universal goal uses every hypothesis of the context that is a
quantifier-free polynomial formula over the real variables of the context.
An existential goal uses no hypothesis, and may not mention real variables
of the context:

```lean
/--
error: nra: an existential goal may not mention real
  variables of the local context
-/
#guard_msgs (whitespace := lax) in
example (x : ℝ) : ∃ y : ℝ, y > x := by
  nra
```

Use {ref "hex-cad"}[`cad`] for such a goal: it treats `x` as a parameter.

Compared with `nlinarith`, `nra` rests on a decision procedure for its
fragment, finds witnesses of existential goals, and reports
counterexamples, but it is slower on goals that both prove, and its
certificate export has limits (below).

# Results and limits
%%%
tag := "hex-coverings-limits"
%%%

`nra` ends in one of three ways:

* *Proved.* The search found a model of an existential goal, or showed that
  the negation of a universal goal has no solution, and the certificate was
  exported and checked by the kernel.
* *False.* The search found a model of the negation of a universal goal and
  used every hypothesis of the context, or showed that an existential goal
  has no solution when the context has no hypothesis it could use. This is a diagnostic: the solver checks its result in
  compiled code, but no proof of the negation is built. The counterexample
  shows exact values for rational
  coordinates, six decimals for irrational ones (`≈ 1.414214`), and
  `is irrational` when an approximation would be too expensive. The decimals
  are for reading only; the model itself is exact.
* *Undecided.* The search found the goal false without a hypothesis it
  could not read, or the certificate could not be exported or checked, or
  the search reached `maxHeartbeats`.

The search has no cell, sample or degree budget, and its loops check for
heartbeats and cancellation as they go. Three guards bound compiled steps
that cannot be interrupted, in the search and in the export of its result.
When a guard stops the export of a refutation with McCallum's projection, the
exporter tries Collins' instead (see {ref "hex-coverings-kernel"}[certificates]).
Otherwise a step stopped by a guard leaves the goal undecided, with a reason
that names the guard:

* `projectionSize` bounds the dense coefficients of each projected
  polynomial: in the search before it is factored, and in export before it is
  checked against the factors of the cells. `nra` derives it from
  `maxHeartbeats`;
* `exportDegree` (default 64) bounds the degree of the number field a sample
  with an irrational coordinate is exported in: the largest degree of its coordinates and, unless the field
  of that coordinate is found to contain the others, the product of their
  degrees, an upper bound on the degree of the number field they generate;
* `exportFuel` (default 12) bounds the number of refinements of a sample's
  isolating interval, each doubling its precision, starting from 8 bits.

The `nra` tactic takes no options. The guards are fields of the
{name}`Hex.Coverings.Budget` structure, for callers of the library.

Here {name}`Hex.Coverings.solve` runs with each sample-export guard set too low for the
solutions it finds. The only solutions of `x * x = 2` are `±√2`, and with
`exportFuel := 0` export makes no attempt to isolate the model's coordinate,
so the result is undecided with a reason that names the guard:

```lean
open Hex Hex.RealFormula Hex.Coverings in
/-- `x * x - 2 = 0`. -/
def twoSquare : QF 1 :=
  .atom ⟨MvPoly.X 0 * MvPoly.X 0 - MvPoly.C 2, .eq⟩

/--
info: "model export failed: isolation precision
  (uninterruptible-evaluation guard) exportFuel = 0
  exhausted: isolating a sample's primitive element"
-/
#guard_msgs (whitespace := lax) in
#eval
  match Hex.Coverings.solve twoSquare
      { exportFuel := 0 } with
  | .unknown reason => reason
  | _ => "decided"
```

The model of `x * x = 2 ∧ y * y = 3` has coordinates `±√2` and `±√3`, which
generate a field of degree 4. Neither coordinate's field contains the other, so
`exportDegree := 3` declines it:

```lean
open Hex Hex.RealFormula Hex.Coverings in
/-- `x * x - 2 = 0 ∧ y * y - 3 = 0`. -/
def twoThree : QF 2 :=
  .and (.atom ⟨MvPoly.X 0 * MvPoly.X 0 - MvPoly.C 2, .eq⟩)
    (.atom ⟨MvPoly.X 1 * MvPoly.X 1 - MvPoly.C 3, .eq⟩)

/--
info: "model export failed: sample field degree
  (uninterruptible-evaluation guard) exportDegree = 3
  exceeded: no sample coordinate's field contains the
  others, and their degrees have product 4"
-/
#guard_msgs (whitespace := lax) in
#eval
  match Hex.Coverings.solve twoThree
      { exportDegree := 3 } with
  | .unknown reason => reason
  | _ => "decided"
```

The projection polynomials grow in degree with each eliminated variable, so
the cost rises steeply with the number of variables and the degree.

# How the search works
%%%
tag := "hex-coverings-method"
%%%

The search is the cylindrical algebraic coverings method of Ábrahám,
Davenport, England and Kremer. Like NLSAT (Jovanović and de Moura), it
constructs a model one coordinate at a time and explains each failure by a
cell. It decides whether `φ` has a solution in `ℝⁿ` as follows.

1. *Assign one coordinate.* Over a partial assignment
   `x₁ = a₁, …, xₖ₋₁ = aₖ₋₁`, choose a sample value `aₖ` for `xₖ`.
2. *Exclude an interval.* Either `φ` is already false at the partial
   assignment, or every extension of it fails, which is found by covering the
   line of `xₖ₊₁` recursively. In both cases the failure holds on a whole
   point or open interval around `aₖ`, bounded by real roots of the
   polynomials involved.
3. *Cover the line.* Repeat with a sample outside the intervals found so
   far, until the intervals and points cover the whole line of `xₖ`. Then no
   extension of `x₁ = a₁, …, xₖ₋₁ = aₖ₋₁` exists.
4. *Project.* The polynomials bounding these intervals are projected to
   polynomials in `x₁ … xₖ₋₁`: the discriminant and coefficients of each,
   the resultant of each with the polynomials bounding its interval, and the
   resultants of the polynomials bounding adjacent intervals (the
   covering-based characterization of Ábrahám et al.). Where these keep
   their signs, the bounding roots vary continuously and do not cross, so the
   same covering works. This gives a cell around `(a₁, …, aₖ₋₁)` on which
   no extension exists, and the search continues at level `k - 1`.

A covering of the line of `x₁` by such cells proves that `φ` has no solution.
If the search instead reaches a point where `φ` holds, that point is a model.

For the circle example above, the negation is `x * x + y * y = 1 ∧ x ≥ 2`,
and a covering that refutes it can be found like this. Over a sample `x < 2`
the conjunct `x ≥ 2` is false whatever `y` is, so the
whole interval `x < 2` is excluded. Over the sample `x = 2`, the equation
`y * y = 1 - x * x` has no root in `y`, so the line of `y` is covered.
Projecting `x * x + y * y - 1` gives `1 - x * x`, whose roots are `±1`, so the
same covering of `y` works on the whole interval `x > 1`. The intervals
`x < 2` and `x > 1` overlap and cover the line of `x`.

Unlike a cylindrical algebraic decomposition (see {ref "hex-cad"}[`cad`]),
the cells of a covering may overlap, and only the polynomials needed for
each explanation must keep their signs on it. The search is guided by
samples, so it can stop early at a model or at a covering, whereas a
decomposition is organized so that quantifiers can be evaluated in sequence.

# The search in compiled code
%%%
tag := "hex-coverings-api"
%%%

`HexCoverings` works on the quantifier-free formulas of
{ref "hex-real-formula"}[HexRealFormula]: a `QF n` is a formula over `n` real
coordinates, whose atoms compare a polynomial of
{ref "hex-mv-poly"}[HexMvPoly] with zero. The library builds no proof and does
not use Mathlib.

{docstring Hex.Coverings.search}

{docstring Hex.Coverings.SearchOutcome}

The golden-ratio constraints of the first example, `x * x - x - 1 = 0` and
`x - 1 > 0`, have a model with one coordinate:

```lean
open Hex Hex.RealFormula Hex.Coverings

def golden : QF 1 :=
  .and (.atom ⟨MvPoly.X 0 * MvPoly.X 0 -
      MvPoly.X 0 - MvPoly.C 1, .eq⟩)
    (.atom ⟨MvPoly.X 0 - MvPoly.C 1, .gt⟩)

#guard match search golden with
  | .sat model => model.size == 1
  | _ => false
```

{docstring Hex.Coverings.solve}

{docstring Hex.Coverings.Outcome}

{docstring Hex.Coverings.certify}

The search and the export are controlled by a budget, whose guards are
described under {ref "hex-coverings-limits"}[results and limits]:

{docstring Hex.Coverings.Budget}

When the search generalizes a covering of one coordinate to a cell of the
coordinate before it, it projects the polynomials bounding the covering, with
the subresultant coefficients of {ref "hex-resultant"}[HexResultant], and
factors the result with {ref "hex-mv-factor"}[HexMvFactor]. By default it
projects each bounding polynomial, and computes the Collins cross terms only
for the pairs the covering characterization requires (see
{ref "hex-coverings-method"}[how the search works]).
{name}`Hex.Coverings.project` is the full Collins projection of a family, as
used with `Budget.characterization := .full`:

{docstring Hex.Coverings.project}

Projecting the unit circle `x * x + y * y - 1` in `y` gives the discriminant
`x * x - 1` up to a constant, stored as its factors `x + 1` and `x - 1`:

```lean
open Hex Hex.RealFormula Hex.Coverings

def circle : List (RealFormula.Poly 2) :=
  [MvPoly.X 0 * MvPoly.X 0 +
    MvPoly.X 1 * MvPoly.X 1 - MvPoly.C 1]

#guard project 1 circle ==
  [MvPoly.X 0 + MvPoly.C 1, MvPoly.X 0 - MvPoly.C 1]
```

The samples of the search are tuples of real algebraic numbers
({ref "hex-real-algebraic"}[HexRealAlgebraic]). A model is exported as a
literal sample: a primitive element `θ` of a number field
({ref "hex-number-field"}[HexNumberField]), isolated between two dyadic
endpoints ({ref "hex-real-roots"}[HexRealRoots]), with each coordinate a
polynomial in `θ`:

{docstring Hex.Coverings.LiteralSample}

{docstring Hex.Coverings.SignWitness}

{docstring Hex.Coverings.ModelCert}

# Certificates
%%%
tag := "hex-coverings-kernel"
%%%

The solver exports both kinds of result as certificates and checks them in
compiled code. The kernel replays a certificate when it proves the goal:

* a *model* proves an existential goal, by exact evaluation of every atom at
  the point, whose coordinates are algebraic numbers in an explicit number
  field;
* a *refutation* of the negation proves a universal goal, checked cell by
  cell: sign and root-count facts at exact sample points, projection
  identities, and the coverage of each cylinder.

A counterexample, or a refutation of an existential goal, is reported as a
diagnostic and not replayed.

The search projects with the covering-based characterization of step 4;
`Budget.characterization := .full` instead projects the whole set of bounding
polynomials with Collins' projection. The exporter first tries to certify
the covering with McCallum's smaller projection, and falls back to Collins'
when that export fails or its certificate is rejected. A certificate that is
not in canonical form is declined without the fallback. The
soundness theorem covers both operators, and rests on Collins' and
McCallum's delineability theorems from the Tau Ceti library.

{docstring Hex.Coverings.checkModel}

{docstring Hex.Coverings.Covering.Operator}

{docstring Hex.Coverings.Covering.checkRefutationWith}

The boundary between compiled code and proof is the checker. When `nra`
proves a goal, the kernel evaluates {name}`Hex.Coverings.checkModel` or
{name}`Hex.Coverings.Covering.checkRefutationWith` on the quoted
certificate. Before quoting it, `nra` solves with an interruptible tick, and
the solver checks the certificate with the compiled copies
{name}`Hex.Coverings.checkModelM` and
{name}`Hex.Coverings.Covering.checkRefutationWithM`, so a certificate they
reject never reaches the kernel. {name}`Hex.Coverings.solve` runs the same
checks with a no-op tick, with which the refutation checkers are equal:

{docstring Hex.Coverings.Covering.checkRefutationWithM_id}

Solving `golden` gives a model certificate, and solving the negation of the
circle example, `x * x + y * y = 1 ∧ x ≥ 2`, a refutation, certified with
McCallum's projection:

```lean
open Hex Hex.RealFormula Hex.Coverings

#guard match solve golden with
  | .sat c => checkModel 1 golden.kernelBody c
  | _ => false

def farCircle : QF 2 :=
  .and (.atom ⟨MvPoly.X 0 * MvPoly.X 0 +
      MvPoly.X 1 * MvPoly.X 1 - MvPoly.C 1, .eq⟩)
    (.atom ⟨MvPoly.X 0 - MvPoly.C 2, .ge⟩)

#guard match solve farCircle with
  | .unsat op c => op == .mcCallum &&
    Covering.checkRefutationWith op 2
      farCircle.kernelBody c
  | _ => false
```

The soundness of the two checkers over `ℝ` is proved in `HexCoveringsTheory`
(see {ref "hex-coverings-mathlib"}[the Mathlib correspondence]).

# The Mathlib correspondence
%%%
tag := "hex-coverings-mathlib"
%%%

`HexCoveringsTheory` proves the certificate checkers of `HexCoverings` sound
over `ℝ`. A formula in the kernel encoding is read as a proposition about a
real point by {name}`Hex.RealFormula.Kernel.Body.toProp`, and a shared
quantifier-free formula of {ref "hex-real-formula"}[`HexRealFormula`] by its
`toProp`. The search, the export of certificates and the compiled checks are
outside the proof: the kernel only evaluates the checkers on literal
certificates, and the theorems below turn an accepted check into a statement
about real numbers.

`nra` closes an existential goal with a model and a universal goal with a
refutation of its negation:

{docstring HexCoveringsTheory.checkModel_sound_qf}

{docstring HexCoveringsTheory.Covering.checkRefutationWith_sound_not}

A refutation is a tree of coverings, checked level by level. The soundness of
the tree is proved once for both projection operators. It takes a path
invariant that lifts through the coverings checked with the operator, in the
sense of {name}`HexCoveringsTheory.Covering.Lifting`. The invariant holds for
the empty path over `ℝ⁰` and implies {name}`HexCoveringsTheory.PathGood`: at
base dimension `k`, the path has length `k`, the members of its families have
arity at most `k`, the base is preconnected and the selected factors are
sign-invariant on it. Over a nonempty base, a passing projection check makes
the required families of a new level, whose members have arity `k + 1`,
delineable. When a covering passes its checks, with an ordered chain of
verified boundary points and correct sample counts, the invariant extends to
each of its children: the path with the child's resolved cell and subfamily
appended.

{docstring HexCoveringsTheory.Covering.checkRefutationWith_sound}

Collins' operator lifts {name}`HexCoveringsTheory.PathGood`
({name}`HexCoveringsTheory.Covering.lifting_collins`), and McCallum's lifts
its stronger invariant {name}`HexCoveringsTheory.McGood`
({name}`HexCoveringsTheory.Covering.lifting_mcCallum`), under which the base
is also an analytic submanifold on which every factor of the path has
constant order. The full
Collins format has its own theorem,
{name}`HexCoveringsTheory.checkRefutation_sound`.

Each level is a statement about subsets of `ℝ^(n + 1)`. Over a preconnected
base on which the Collins projection of the level's polynomials is
sign-invariant, Tau Ceti's delineability theorem provides a stack of sections
and sectors. A cell that is valid at one sample point of the base is then a
connected set on which each polynomial of the level has constant sign. If
every cell of a collection is valid at the same sample and the collection
covers the line over that sample, it covers the whole cylinder over the base:

{docstring HexCoveringsTheory.Cell.signInvariant_eval}

{docstring HexCoveringsTheory.Cell.isConnected_toSet}

{docstring HexCoveringsTheory.Cell.cover_toSet}

Above the base level, the projection check verifies identities
`c · q = d · ∏ fᵢ^eᵢ` with nonzero integers `c` and `d`, which write each
projection polynomial `q` as a product of factors from the selected
subfamilies of the ancestor cells. The resultants of McCallum's projection, and of Lazard's in
{ref "hex-cad"}[`cad`], can be supplied as subresultant-chain certificates,
and an accepted chain denotes the resultant of
{ref "hex-resultant-correspondence"}[`HexResultant`]:

{docstring Hex.Coverings.Chain.check_sound}

Kernel polynomials are read as `MvPolynomial` through
{ref "hex-mv-poly-theory"}[`HexMvPolyTheory`], and root counts at sample
points come from the Sturm–Tarski sign variations of
{ref "hex-real-roots-theory"}[`HexRealRootsTheory`].
{ref "hex-cad"}[`cad`] reuses the per-level results, such as
{name}`HexCoveringsTheory.child_valid`, for the cells of its decompositions.

References: D. Jovanović and L. de Moura, _Solving non-linear arithmetic_,
IJCAR 2012; E. Ábrahám, J. H. Davenport, M. England and G. Kremer, _Deciding
the consistency of non-linear real arithmetic constraints with a conflict
driven search using cylindrical algebraic coverings_, JLAMP 119 (2021);
G. E. Collins, _Quantifier elimination for real closed fields by cylindrical
algebraic decomposition_, 1975; S. McCallum, _An improved projection
operation for cylindrical algebraic decomposition_, 1998.
