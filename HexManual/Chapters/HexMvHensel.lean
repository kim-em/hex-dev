/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual

import HexMvHensel
import HexMvHenselTheory

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexMvHensel: checked multivariate lifting" =>
%%%
tag := "hex-mv-hensel"
%%%

# Introduction
%%%
tag := "hex-mv-hensel-intro"
%%%

`HexMvHensel` reconstructs the factors of a multivariate integer polynomial
from a factorization of a univariate image. Fix a main variable `x` and
evaluate the other variables at integers, `y = a`. If the image of the target
`T` factors as `F₁ ⋯ F_r` in `ℤ[x]`, Hensel lifting looks for polynomials
`f₁, …, f_r` with `T = f₁ ⋯ f_r` whose images at `y = a` are the `Fⱼ`. The
library implements Wang's extended EEZ lifting: it translates the evaluation
point to the origin, installs prescribed leading coefficients, introduces the
remaining variables one at a time, and solves each correction equation modulo
a prime power inside a bounded degree box.

The result is never trusted. Every partial operation returns `Option` or a
structured failure, and a successful lift crosses an independent checker
that multiplies the factors back together, so callers need not trust point
selection, the partial-fraction solver or the reconstruction loop. The main
user is {ref "hex-mv-factor"}[`HexMvFactor`], which chooses evaluation
points and primes, distributes leading coefficients, builds the inputs
described below, and recombines the lifted factors.

The computational library is Mathlib-free. It builds on
{ref "hex-mv-poly"}[`HexMvPoly`] for sparse polynomials,
{ref "hex-poly-z"}[`HexPolyZ`] for the univariate images,
{ref "hex-modular"}[`HexModular`] for symmetric residues, and
{ref "hex-mv-gcd"}[`HexMvGcd`] for content in a named variable. Its
companion `HexMvHenselTheory` imports Mathlib and restates the results for
`MvPolynomial (Fin (n + 1)) ℤ`; see
{ref "hex-mv-hensel-theory"}[The Mathlib correspondence].

# Coordinates and images
%%%
tag := "hex-mv-hensel-coordinates"
%%%

A polynomial in `n + 1` variables is viewed through a main variable `i` and
a point `a : Fin n → Int` for the remaining variables. Lifting happens at the
origin: {name}`Hex.MvHensel.shift` substitutes `y ↦ y + a` for every
remaining variable, and the lifted factors are translated back at the end.

{docstring Hex.MvHensel.shift}

{docstring Hex.MvHensel.unshift}

{docstring Hex.MvHensel.imageAt}

{docstring Hex.MvHensel.lcIn}

{docstring Hex.MvHensel.truncate}

For `x² + yx + 2y + 1` at `y = 3` the image is `x² + 3x + 7`, constant term
first in the dense representation of `HexPolyZ`, and the leading coefficient
in `x` is `1`:

```lean
open Hex Hex.MvHensel Hex.MvPoly

namespace HexMvHenselChapter

abbrev P := MvPoly 2 Int Mono.lex
abbrev L := MvPoly 1 Int Mono.lex

def x : P := X 0
def y : P := X 1

def t : P := x ^ 2 + y * x + 2 * y + 1
def three : Fin 1 → Int := fun _ => 3

#guard imageAt 0 Mono.lex three t ==
  DensePoly.ofCoeffs #[7, 3, 1]
#guard lcIn 0 Mono.lex t == (1 : L)
#guard unshift 0 three (shift 0 three t) == t
```

# Inputs and validation
%%%
tag := "hex-mv-hensel-inputs"
%%%

{docstring Hex.MvHensel.Setup}

{docstring Hex.MvHensel.Input}

The witness is a solution of the partial-fraction equation
`Σⱼ σⱼ · ∏_{k ≠ j} F_k ≡ 1` modulo the working modulus `p^l`, with
`deg σⱼ < deg Fⱼ`; it exists when the images form a nonempty list of
polynomials of positive degree that keep their degrees and are pairwise
coprime modulo `p`. {name}`Hex.MvHensel.witnessOf?` computes it by
the extended Euclidean algorithm in `F_p[x]`, then lifts it one power of `p`
at a time to `p^l`. It returns `none` when the image list is empty, when
an image is zero, is constant, or loses degree modulo `p`, when the images
are not pairwise coprime there, or when the exponent is zero.

{docstring Hex.MvHensel.witnessOf?}

{docstring Hex.MvHensel.valid}

{docstring Hex.MvHensel.Failure}

Validation checks, in this order: the shape of the input, meaning a
nonempty image list with one leading coefficient and one witness entry per
image, a positive exponent, positive degree of the target in the main
variable, and positive degree of every image; that evaluation keeps the degree in the main variable; that the images multiply
to the image of the target and the leading coefficients to its leading
coefficient; that each leading coefficient evaluates to the leading
coefficient of its image; that the prime divides no image leading
coefficient; that the witness solves the partial-fraction equation; and the
witness degrees. The first failed condition is reported.

# Correction equations
%%%
tag := "hex-mv-hensel-corrections"
%%%

Each lifting step must find corrections `Δⱼ` with
`Σⱼ Δⱼ · bⱼ ≡ c`, where `c` is the coefficient of the current power of the
new variable in the error, reduced modulo the prime power and truncated to
the degree box, and `bⱼ` is the product of
all current factors except the `j`-th, taken with the newly introduced
variable set to zero, so that every `bⱼ` has image `∏_{k ≠ j} F_k`. Each
`Δⱼ` must have degree below `deg Fⱼ` in the main variable. In one variable
the witness solves it directly: multiply `c` by each `σⱼ` and reduce modulo
`Fⱼ`, choosing symmetric representatives modulo the prime power. This
solves the equation when the error, reduced modulo the prime power, has
degree below that of the product of the images.

{docstring Hex.MvHensel.UniValid}

{docstring Hex.MvHensel.solveUni}

{docstring Hex.MvHensel.solveUni_spec}

The multivariate solver reduces the equation to the univariate one by
recursion on the non-main variables, expanding the right-hand side in powers
of one variable at a time, and checks the final congruence in the degree
box before returning.

{docstring Hex.MvHensel.diophantine}

{docstring Hex.MvHensel.diophantine_spec}

# Stagewise lifting
%%%
tag := "hex-mv-hensel-lifting"
%%%

{name}`Hex.MvHensel.lift` shifts the target and the leading coefficients to
the origin and embeds each image with its leading coefficient replaced by
the prescribed shifted leading coefficient evaluated at the origin. Stage `k` then brings in the `k`-th remaining variable:
it installs the prescribed leading coefficients restricted to the variables
introduced so far, the new one included. Then, for each power `k` of the
new variable from `1` up to its degree in the shifted target, it computes
the error of the current product against the shifted target with all later
variables set to zero, reduces it modulo `p^l` and truncates it to the
degree box, takes its coefficient of the `k`-th power, solves the
correction equation for that coefficient, and adds each correction,
truncated and reduced modulo `p^l`, multiplied by the new variable to the
power `k`. The shifted factors are translated back
and handed to the checker.

{docstring Hex.MvHensel.IsStage}

{docstring Hex.MvHensel.lift}

The example lifts the images `x + 2` and `x + 1` of `(x + y)(x + 1)` at
`y = 2`. The witness is `(-1, 1)`, since
`-1 · (x + 1) + 1 · (x + 2) = 1`:

```lean
def p5 : ZMod64.Prime where
  m := 5
  bounds := { pPos := by omega, pLtR := by decide }
  prime := Hex.Nat.isPrimeTrial_isPrime (by decide)

def two : Fin 1 → Int := fun _ => 2
def zero : Fin 1 → Int := fun _ => 0

def ux : ZPoly := DensePoly.ofCoeffs #[0, 1]
def ux1 : ZPoly := DensePoly.ofCoeffs #[1, 1]
def ux2 : ZPoly := DensePoly.ofCoeffs #[2, 1]

def simple : Input 1 Mono.lex Mono.lex where
  setup :=
    { main := 0, point := two, prime := p5,
      exponent := 1 }
  target := (x + y) * (x + 1)
  images := [ux2, ux1]
  leading := [1, 1]
  witness := [-1, 1]

#guard valid simple
#guard (lift simple).toOption.map (·.factors) ==
  some [x + y, x + 1]
```

A prescribed leading coefficient need not be constant. The images `x` and
`x + 1` at `y = 0`, with leading coefficients `y + 1` and `1`, lift to the
factors of `((y + 1)x + y)(x + 1)`:

```lean
def leading : Input 1 Mono.lex Mono.lex where
  setup :=
    { main := 0, point := zero, prime := p5,
      exponent := 1 }
  target := ((y + 1) * x + y) * (x + 1)
  images := [ux, ux1]
  leading := [X 0 + 1, 1]
  witness := [1, -1]

#guard (lift leading).toOption.map (·.factors) ==
  some [(y + 1) * x + y, x + 1]
```

# Certificates and replay
%%%
tag := "hex-mv-hensel-certificates"
%%%

{docstring Hex.MvHensel.Cert}

{docstring Hex.MvHensel.IsLiftOf}

{docstring Hex.MvHensel.check}

{docstring Hex.MvHensel.check_sound}

{docstring Hex.MvHensel.lift_checks}

{docstring Hex.MvHensel.lift_progress}

So a valid input either produces a checked lift or fails at reconstruction.
Not every coefficient is reduced. In shifted coordinates, the coefficients
of a factor that involve only the main variable come from its image, and
those in its top main degree from the installed leading coefficient; both
are carried exactly. Every other coefficient is written by a correction,
as a symmetric residue modulo `p^l`. If a true shifted factor has such a
coefficient of absolute value above `p^l / 2`, it comes out wrong, and the
final check rejects the product. The failure records the modulus, and {name}`Hex.MvHensel.liftWith` retries with
the exponent doubled, recomputing the witness, a bounded number of times;
malformed inputs are not retried.

{docstring Hex.MvHensel.Config}

{docstring Hex.MvHensel.liftWith}

For `(x + 3y)(x + 1)` at `y = 0` and `p = 5`, the coefficient `3` is
reconstructed as `-2` modulo `5`. One doubling, to modulus `25`, suffices:

```lean
def retry : Input 1 Mono.lex Mono.lex where
  setup :=
    { main := 0, point := zero, prime := p5,
      exponent := 1 }
  target := (x + 3 * y) * (x + 1)
  images := [ux, ux1]
  leading := [1, 1]
  witness := [1, -1]

#guard match lift retry with
  | .error (.reconstruct 5) => true
  | _ => false
#guard (liftWith { doublings := 1 } retry).toOption.map
    (·.factors) == some [x + 3 * y, x + 1]
```

# Uniqueness and completeness
%%%
tag := "hex-mv-hensel-completeness"
%%%

Under the input conditions there is at most one compatible factor tuple, so
a checked lift is the lift.

{docstring Hex.MvHensel.lift_unique}

A reconstruction failure proves that no lift exists once the modulus
exceeds twice a bound on the coefficients of every compatible factor, taken
in shifted coordinates. {name}`Hex.MvHensel.coeffBound` is such a bound. It
shifts the target to the origin and considers the mixed-radix Kronecker
substitution that sends it to one variable, injectively on its degree box.
Without building that univariate polynomial, it reads its degree `D` and
its squared Euclidean norm off the sparse terms of the shifted target `S`,
and returns the Mignotte bound `binom(D, D/2) · ⌈‖S‖₂⌉`; injectivity makes
`‖S‖₂` the norm of the Kronecker image.

{docstring Hex.MvHensel.coeffBound}

{docstring Hex.MvHensel.BoundsFactors}

{docstring Hex.MvHensel.lift_complete}

{docstring Hex.MvHensel.no_lift_of_reconstruct}

The bound is sufficient, not necessary. For `(x + y²)(x + 1)` at `y = 10`
the bound is `5075`, yet the lift already succeeds modulo `101`. The
shifted factor is `x + y² + 20y + 100`: the constant `100` comes exactly
from the image `x + 100`, and the corrections `20` and `1` lie within
half the modulus.

```lean
def p101 : ZMod64.Prime where
  m := 101
  bounds := { pPos := by omega, pLtR := by decide }
  prime := Hex.Nat.isPrimeTrial_isPrime (by decide)

def far : Setup 1 :=
  { main := 0, point := fun _ => 10, prime := p101,
    exponent := 1 }

def farFactors : List P := [x + y ^ 2, x + 1]

def farInput? : Option (Input 1 Mono.lex Mono.lex) :=
  let images :=
    farFactors.map (imageAt 0 Mono.lex far.point)
  (witnessOf? far images).map fun w =>
    { setup := far, target := mvProduct farFactors,
      images := images,
      leading := farFactors.map (lcIn 0 Mono.lex),
      witness := w }

#guard farInput?.map coeffBound == some 5075
#guard (farInput?.bind fun inp =>
  (lift inp).toOption.map (·.factors)) ==
    some farFactors
```

The lift also transfers irreducibility. Take a valid input and a lift that
has passed the checker, and suppose the target is primitive in the main
variable and every image is irreducible. If a lifted factor splits as
`g · h`, its image splits as the product of the images of `g` and `h`, so
one of them, say that of `g`, is a unit. The image of the factor keeps its
degree in the main variable, so the image of `g` keeps the degree of `g`,
and `g` has main degree zero. A divisor of the target of main degree zero
divides its content in the main variable, so primitivity makes `g` a unit:

{docstring Hex.MvHensel.Irred}

{docstring Hex.MvHensel.irreducible_of_image_irreducible}

# The Mathlib correspondence
%%%
tag := "hex-mv-hensel-theory"
%%%

Everything above is executable and Mathlib-free. `HexMvHenselTheory` imports
Mathlib and transports the lift to `MvPolynomial (Fin (n + 1)) ℤ` through
the ring isomorphism {name}`HexMvPolyTheory.equiv` of
{ref "hex-mv-poly-theory"}[`HexMvPolyTheory`]. A lift in Mathlib's language
is a list of polynomials whose product is the target, whose images at the
point are the univariate factors, and whose leading coefficients in the main
variable are the prescribed ones:

{docstring HexMvHenselTheory.IsLift}

{docstring HexMvHenselTheory.isLiftOf_iff}

The headline theorem combines checking, uniqueness, the coefficient bound
and completeness:

{docstring HexMvHenselTheory.lift_spec}

{docstring HexMvHenselTheory.boundsFactors_coeffBound}

The proof of {name}`HexMvHenselTheory.boundsFactors_coeffBound` goes
through the Kronecker substitution as an algebra homomorphism to
`Polynomial ℤ` and the Mignotte bound of
{ref "hex-poly-z-theory"}[`HexPolyZTheory`].

{docstring HexMvHenselTheory.kronecker}

The image condition is a statement about ideals. Evaluation at the point is
reduction modulo the evaluation ideal, whose residue ring is `ℤ[x]`. The
Mathlib-free library has two congruences in shifted coordinates. The stage
invariant {name}`Hex.MvHensel.IsStage` maintains `BoxCongr`: the product of
the factors agrees, modulo `p^l` and throughout the degree box, with the
shifted target restricted to the variables introduced so far. After undoing
the shift this is membership in the box ideal together with the modulus.
The separate congruence `CongrAt`, agreement through a given total degree
in the non-main variables, is membership in a power of the evaluation ideal
together with the modulus:

{docstring HexMvHenselTheory.evalIdeal}

{docstring HexMvHenselTheory.quotientEvalIdealEquiv}

{docstring HexMvHenselTheory.boxIdeal}

{docstring HexMvHenselTheory.boxCongr_iff}

{docstring HexMvHenselTheory.congrAt_iff}

Mathlib-free irreducibility is Mathlib's `Irreducible`, so the transfer of
irreducibility holds in `MvPolynomial (Fin (n + 1)) ℤ`:

{docstring HexMvHenselTheory.irred_iff}

{docstring HexMvHenselTheory.irreducible_of_image_irreducible'}

{docstring HexMvHenselTheory.lift_isLift}

For instance, a certificate returned by {name}`Hex.MvHensel.lift` is a
lift in Mathlib's sense:

```lean
example (c : Cert 1 Mono.lex)
    (hc : lift simple = .ok c) :
    HexMvHenselTheory.IsLift simple
      (c.factors.map HexMvPolyTheory.equiv) :=
  HexMvHenselTheory.lift_isLift hc

end HexMvHenselChapter
```

# Cross-references
%%%
tag := "hex-mv-hensel-cross-references"
%%%

* {ref "hex-mv-poly"}[`HexMvPoly`] supplies sparse polynomials and the
  recursive view in the main variable.
* {ref "hex-poly-z"}[`HexPolyZ`] supplies the univariate images and the
  Mignotte bound.
* {ref "hex-modular"}[`HexModular`] supplies arbitrary-precision symmetric
  residues.
* {ref "hex-mv-gcd"}[`HexMvGcd`] supplies the named-variable content used in
  the irreducibility transfer.
* {ref "hex-mv-factor"}[`HexMvFactor`] constructs valid lift inputs,
  distributes leading coefficients, and recombines the checked factors.
