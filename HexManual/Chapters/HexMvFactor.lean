/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual

import HexMvFactor
import HexMvFactorTheory

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexMvFactor: checked multivariate factorization" =>
%%%
tag := "hex-mv-factor"
%%%

# Introduction
%%%
tag := "hex-mv-factor-intro"
%%%

`HexMvFactor` factors sparse multivariate polynomials over `Int`. Its bounded
driver combines structural answers, content and square-free decomposition,
evaluation-point search, leading-coefficient distribution, and checked
lifting by Wang's EEZ algorithm. Kronecker substitution gives a separate
decision procedure, complete on primitive nonconstant polynomials; when
enabled and within its degree budget, the complete route also uses it to
certify irreducible factors.

A stopped search is data, not an unchecked exception: the partial result
holds a decomposition with evidence that it is accepted by replay, the exact
failure reason, and the generator state. A complete answer additionally replays an irreducibility
certificate for every distinct factor.

The sections below follow the data through the library: the checked
decomposition type, Kronecker splitting, point search and lifting, the public
entry points, and the irreducibility certificates. The worked examples in
those sections use two variables under the lexicographic order and are
checked with `#guard` when the manual is built.

# Checked decompositions
%%%
tag := "hex-mv-factor-decompositions"
%%%

Every answer, complete or partial, carries evidence that
{name}`Hex.MvFactor.checkDecomp` accepts its decomposition against the input
polynomial.

{docstring Hex.MvFactor.Factor}

{docstring Hex.MvFactor.Decomp}

{docstring Hex.MvFactor.checkDecomp}

{docstring Hex.MvFactor.IsDecompOf}

{docstring Hex.MvFactor.CheckedDecomp}

{docstring Hex.MvFactor.checkDecomp_sound}

The decomposition stores integer content separately and gives each
nonconstant, primitive, normalized factor a positive multiplicity. Replay
also checks pairwise distinctness, making the result canonical enough for
downstream comparison and tactic output.

For example, $`6(x+y)(x-y)^2` has content $`6` and the two factors
$`x+y` and $`x-y`, with multiplicities one and two. Replay accepts that
decomposition and rejects the same factors with the wrong multiplicity:

```lean
namespace HexMvFactorChapter
open Hex Hex.MvPoly Hex.MvFactor

abbrev P := MvPoly 2 Int Mono.lex

def x : P := X 0
def y : P := X 1

def f : P := 6 * (x + y) * (x - y) ^ 2

def pairs (d : Decomp 2 Mono.lex) :
    List (P × Nat) :=
  d.factors.map fun e => (e.factor, e.multiplicity)

#guard match factor? f with
  | .ok d => d.raw.content == 6 &&
      pairs d.raw == [(x + y, 1), (x - y, 2)]
  | .error _ => false

#guard checkDecomp f
  ⟨6, [⟨x + y, 1⟩, ⟨x - y, 2⟩]⟩

#guard !checkDecomp f
  ⟨6, [⟨x + y, 1⟩, ⟨x - y, 1⟩]⟩
```

# Kronecker splitting
%%%
tag := "hex-mv-factor-kronecker"
%%%

Kronecker substitution turns a multivariate polynomial into a univariate
one, so that univariate factors can be tested as candidate multivariate
factors.

{docstring Hex.MvFactor.kron}

{docstring Hex.MvFactor.unKron?}

{docstring Hex.MvFactor.findSplit}

{docstring Hex.MvFactor.kronDecide}

{docstring Hex.MvFactor.kronDecide_checks}

{docstring Hex.MvFactor.kronDecide_split}

Mixed-radix weights make the substitution injective on the polynomial's
degree box. Decoding rejects any univariate exponent at or above the size of
that box. Because a decoded polynomial need not be a factor, the split
search decodes products of univariate factors and accepts a candidate only
when exact division and multiplication back in the original multivariate
ring confirm a split into two nonunits.

With degree bound one in each variable the weights are $`1` and $`2`, so
$`x` becomes $`t` and $`y` becomes $`t^2`. The polynomial $`3 + 2x + y + xy`
becomes $`3 + 2t + t^2 + t^3`, and decoding recovers it:

```lean
def degrees : Fin 2 → Nat := fun _ => 1

def packed : P := C 3 + C 2 * x + y + x * y

#guard kron degrees packed ==
  DensePoly.ofList [3, 2, 1, 1]

#guard unKron? (cmp := Mono.lex) degrees
  (DensePoly.ofList [3, 2, 1, 1]) == some packed
```

# Evaluation points and EEZ lifting
%%%
tag := "hex-mv-factor-eez"
%%%

Wang's EEZ algorithm evaluates all but one variable at an integer
point, factors the univariate image, distributes leading coefficients, and
lifts the image factors back to multivariate factors.

{docstring Hex.MvFactor.Config}

{docstring Hex.MvFactor.probe}

{docstring Hex.MvFactor.scoutPoints}

{docstring Hex.MvFactor.scoutPrimes}

{docstring Hex.MvFactor.tryAccepted}

{docstring Hex.MvFactor.distribute?}

{docstring Hex.MvFactor.factorSquarefree}

Point enumeration is deterministic for a fixed `Rand` state. Shell points
are bounded by the shell radius and `pointFuel`, and the prime-coordinate
points tried after shell search are bounded separately by `primePoints`. Probes reject degree drops and unsuitable
images before building a Hensel input. Grouped recombination tests products
of lifted image factors and retains only exact multivariate divisors.

Before searching for points for a target, the lifting step returns the
target as a single factor if it has degree one in some variable and content
`1` in that variable ({name}`Hex.MvFactor.linearPrimitive`): such a
polynomial is irreducible. With a point budget of zero, `factorWith` still
succeeds on `x * y + 1`, with that polynomial as its only factor, of
multiplicity one:

```lean
def noPoints : MvFactor.Config :=
  { MvFactor.Config.default with
    pointFuel := 0, primePoints := 0 }

#guard match factorWith noPoints (x * y + 1) with
  | .ok (d, _) => pairs d.raw == [(x * y + 1, 1)]
  | .error _ => false
```

# Public factorization
%%%
tag := "hex-mv-factor-public"
%%%

The public entry points run the bounded search with a configuration and
return either a checked answer or a checked partial answer.

{docstring Hex.MvFactor.Failure}

{docstring Hex.MvFactor.Partial}

{docstring Hex.MvFactor.factorWith}

{docstring Hex.MvFactor.factor?}

{docstring Hex.MvFactor.completeWith}

{docstring Hex.MvFactor.complete?}

`factor?` returns a checked product decomposition or a checked partial
decomposition with a stopping reason. `complete?` goes further: it requires
the irreducibility producer to certify every factor and performs one final
independent replay.

With the same zero point budget, `x ^ 2 + y ^ 2 - 1` needs a point search,
so the search stops. The partial answer reports a point failure after zero
attempts, holds the checked one-factor decomposition, and returns the
generator state unchanged:

```lean
def r : P := x ^ 2 + y ^ 2 - 1

#guard match factorWith noPoints r with
  | .ok _ => false
  | .error p =>
      (match p.reason with
       | .point 0 none => true
       | _ => false) &&
        pairs p.found.raw == [(r, 1)] &&
        p.rand == noPoints.rand
```

# Irreducibility certificates
%%%
tag := "hex-mv-factor-irreducibility"
%%%

A complete answer pairs each factor with a certificate that a separate
checker replays.

{docstring Hex.MvFactor.IrredCert}

{docstring Hex.MvFactor.checkIrred}

{docstring Hex.MvFactor.checkIrred_sound}

{docstring Hex.MvFactor.Complete}

{docstring Hex.MvFactor.checkComplete}

{docstring Hex.MvFactor.checkComplete_sound}

Certificates cover degree one in a selected variable, degree-preserving
images with irreducible primitive part, embeddings from lower arity, and complete Kronecker
decisions. An image certificate checks that the polynomial is primitive in
the selected variable and that its leading coefficient does not vanish at
the point; the primitive part of the image is left as a univariate
obligation. The checker, not the producer, is the trusted boundary.

The polynomial `x ^ 2 + y ^ 2 + 1` is irreducible. `complete?` returns it
as the only factor, certified by a degree-preserving image whose primitive
part is irreducible, and the certificate replays on its own:

```lean
def isImage : IrredCert 2 Mono.lex → Bool
  | @IrredCert.image _ _ _ _ _ _ _ _ _ => true
  | _ => false

def q : P := x ^ 2 + y ^ 2 + 1

#guard match complete? q with
  | .ok K =>
      pairs K.raw.decomp == [(q, 1)] &&
        match K.raw.certs with
        | [c] => isImage c && checkIrred q c
        | _ => false
  | .error _ => false

end HexMvFactorChapter
```

# Executed search and replayed checks
%%%
tag := "hex-mv-factor-boundary"
%%%

Search, evaluation-point selection, Hensel lifting, recombination and
certificate production run as executable Lean code; none of it is trusted.
What is trusted is replay: {name}`Hex.MvFactor.checkDecomp` checks a
product decomposition, {name}`Hex.MvFactor.checkIrred` checks one
irreducibility certificate, and {name}`Hex.MvFactor.checkComplete` checks
a decomposition together with a certificate for every factor.

Replay leaves univariate obligations: integer polynomials, listed by
{name}`Hex.MvFactor.obligations`, whose irreducibility the certificate
assumes. {name}`Hex.MvFactor.checkIrred_sound` and
{name}`Hex.MvFactor.checkComplete_sound` conclude Mathlib-free
irreducibility and factorization from a passing replay and irreducible
obligations. In `HexMvFactorTheory`,
{name}`HexMvFactorTheory.checkIrred_irreducible` and
{name}`HexMvFactorTheory.factorization_spec` state the same results for
Mathlib's `Irreducible` and `MvPolynomial`.

For an answer produced at run time, each obligation is a factor returned
by the univariate factorizer or its negative.
{name}`HexMvFactorTheory.factorize_irred` proves those factors irreducible,
and {name}`HexMvFactorTheory.irred_neg` covers negation. Given a successful
run, {name}`HexMvFactorTheory.irredCert?_irreducible` and
{name}`HexMvFactorTheory.factorization_spec_of_complete` therefore need no
separate univariate hypothesis. The tactics instead cover the obligations
with univariate irreducibility certificates, and the emitted proof is
checked by the kernel: {name}`HexMvFactorTheory.isFactorizationOf_of_cover`
for factorizations, {name}`HexMvFactorTheory.irred_of_cover` and
{name}`HexMvFactorTheory.irreducible_of_cover` for irreducibility.

# Tactics
%%%
tag := "hex-mv-factor-tactics"
%%%

`HexMvFactorTheory` extends the {ref "factor-tactics"}[`factor_poly` and
`irreducibility` tactics] to multivariate integer polynomials. For an
`MvPoly n Int cmp` input (lexicographic, graded lexicographic or graded
reverse lexicographic order) `factor_poly` returns
{name}`HexMvFactorTheory.MvFactored`, and `irreducibility` proves the
Mathlib-free predicate {name}`Hex.MvHensel.Irred`:

```lean
open Hex

def mvF : MvPoly 2 Int Mono.grevlex :=
  (MvPoly.X 0 + 1) * (MvPoly.X 1 + 1)

def mvFactors := factor_poly mvF

example : mvFactors.factors.length = 2 := rfl

def mvG : MvPoly 2 Int Mono.lex :=
  MvPoly.X 0 * MvPoly.X 1 + 1

theorem mvG_irred : MvHensel.Irred mvG :=
  irreducibility mvG
```

For `MvPolynomial (Fin n) ℤ`, parsed from `X`, `C`, numerals and the
ring operations, the result is {name}`HexMvFactorTheory.Factored`, with
Mathlib irreducibility of every factor:

```lean
open MvPolynomial

noncomputable def mvDiff :=
  factor_poly (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℤ)

example : mvDiff.factors.length = 2 := rfl

example : Irreducible
    (X 0 * X 1 + X 2 ^ 3 + 1 : MvPolynomial (Fin 3) ℤ) := by
  irreducibility
```

An expression in any commutative ring is reified over a table of
atoms, its maximal subexpressions that are not ring operations, and
factored as an integer polynomial in those atoms. The argument need
not be parenthesized:

```lean
example (x y : Int) : True := by
  factor_poly 1 + x + y + x * y
  -- `atoms` sends `0` to `x` and `1` to `y`;
  -- `decomp` holds the factors `X 0 + 1`
  -- and `X 1 + 1`.
  have _ := factors_mul
  trivial
```

The result is {name}`HexMvFactorTheory.FactoredExpr`. Its irreducibility
claims are *formal*: they concern the integer polynomials, not their
values in the ambient ring. Evaluating the atoms is only a ring
homomorphism, and `1 + X 0` is irreducible while its value at `X 0 = 0`
is the unit `1`. For the same reason `irreducibility` declines on such
an expression and explains the distinction; ambient irreducibility is
available for `MvPoly` and `MvPolynomial (Fin n) ℤ` inputs. A local
definition is an atom and is not unfolded: after
`let p := 1 + x + y + x * y`, `factor_poly p` factors the single atom
`p`.

Search, point selection, lifting and certificate construction run
during elaboration. The emitted term replays
{name}`Hex.MvFactor.checkComplete` or {name}`Hex.MvFactor.checkIrred`
on literal certificate data and discharges the univariate obligations
those certificates leave with the univariate certificates used for
`Polynomial ℤ`.

# Cross-references
%%%
tag := "hex-mv-factor-cross-references"
%%%

* {ref "hex-mv-poly"}[`HexMvPoly`] supplies the sparse polynomial type
  and monomial orders.
* {ref "hex-poly-z"}[`HexPolyZ`] supplies the dense integer polynomials
  used for univariate images and Kronecker substitution.
* {ref "hex-berlekamp-zassenhaus"}[`HexBerlekampZassenhaus`] factors the
  univariate images and supplies the univariate certificates that discharge
  replay obligations.
* {ref "hex-mv-gcd"}[`HexMvGcd`] supplies exact division, content, and
  square-free decomposition.
* {ref "hex-mv-hensel"}[`HexMvHensel`] supplies checked reconstruction from
  suitable univariate image factorizations.
* {ref "hex-basic"}[`HexBasic`] supplies the deterministic `Rand`
  generator behind point selection, {ref "hex-poly"}[`HexPoly`] the dense
  polynomial operations, including the derivative, and
  {ref "hex-poly-z-gcd"}[`HexPolyZGcd`] the integer-polynomial GCD used to
  test images for square-freeness.
* {ref "hex-mod-arith"}[`HexModArith`] and {ref "hex-arith"}[`HexArith`]
  supply the word-sized Montgomery arithmetic and modular powers of the
  recombination product test. {ref "hex-poly-fp"}[`HexPolyFp`] and
  {ref "hex-modular"}[`HexModular`] are used through the libraries above.
* The theory companion transports checked results to `MvPolynomial` and
  provides the multivariate {ref "factor-tactics"}[`factor_poly` and
  `irreducibility` tactics] described above.
