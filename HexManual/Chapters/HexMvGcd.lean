/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual

import HexMvGcd
import HexMvGcdTheory

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexMvGcd: checked sparse multivariate gcds" =>
%%%
tag := "hex-mv-gcd"
%%%

# Introduction
%%%
tag := "hex-mv-gcd-intro"
%%%

`HexMvGcd` computes exact quotients, contents, greatest common divisors and
square-free decompositions of the sparse multivariate polynomials
{name}`Hex.MvPoly` of {ref "hex-mv-poly"}[`HexMvPoly`]. The coefficients may
be integers, rationals, or the word-sized prime fields `ZMod64 p`.

Every gcd comes with a certificate: the gcd, the two cofactors, and evidence
that the cofactors have no common factor. A single recursive checker replays
that evidence. Candidates from the fast algorithms are returned only after
the checker has accepted them, and so are the direct certificates for zero
and unit inputs. The remaining branches return the certificate of a
deterministic subresultant computation, which is proved once and for all to
pass the checker. Either way every certificate behind
the public {name}`Hex.MvPoly.gcd` passes the checker, and the algorithms
that propose candidates are never trusted: they affect speed, not
correctness.

Downstream libraries use this as follows. {ref "hex-mv-hensel"}[`HexMvHensel`]
states its irreducibility transfer with the content in a named main variable,
{name}`Hex.MvPoly.contentIn`. {ref "hex-mv-factor"}[`HexMvFactor`] removes
content and calls the square-free decomposition {name}`Hex.MvPoly.sqfDecomp`
before evaluation-point search and lifting, and uses exact division to test
candidate factors.

Here is the gcd of `(x + y + 1)(x + 2)` and `(x + y + 1)(y + 3)` in
`ℤ[x, y]`, with its cofactors:

```lean
open Hex Hex.MvPoly

namespace HexMvGcdChapter

abbrev P := MvPoly 2 Int Mono.lex

def x : P := X 0
def y : P := X 1

def f : P := (x + y + 1) * (x + 2)
def h : P := (x + y + 1) * (y + 3)

#guard MvPoly.gcd f h == x + y + 1
#guard MvPoly.cofactors f h == (x + 2, y + 3)
```

The computational library is Mathlib-free. It builds on
{ref "hex-mv-poly"}[`HexMvPoly`] for the sparse representation and its
recursive view, and on {ref "hex-poly-z-gcd"}[`HexPolyZGcd`] for the gcd of
integer polynomials in one variable. The companion `HexMvGcdTheory`, which
imports Mathlib, transports the results to `MvPolynomial (Fin n) R`; see
{ref "hex-mv-gcd-theory"}[The Mathlib correspondence].

# Exact division and normalization
%%%
tag := "hex-mv-gcd-division"
%%%

Division with remainder follows the polynomial's own monomial order. When
the leading term of the divisor divides the leading term of what is left of
the dividend, the quotient term is recorded and its multiple subtracted;
otherwise that leading term moves to the remainder.

{docstring Hex.MvPoly.divMod}

{docstring Hex.MvPoly.divMod_spec}

Exact division stops at the first term that cannot be cancelled, and returns
`none` when the division leaves a remainder. At each cancellation step the
scalar quotient of the two leading coefficients is checked by multiplying it
back by the divisor's leading coefficient. Soundness, `f = q * g`, follows
from those checks alone, so no hypothesis on the coefficient operations is
needed for it:

{docstring Hex.MvPoly.divExact?}

{docstring Hex.MvPoly.eq_mul_of_divExact?_eq_some}

With lawful coefficient division the test is also complete for a nonzero
divisor. A zero divisor is the exception: `divExact? 0 0` is `none` although
`0 ∣ 0`, so {name}`Hex.MvPoly.instDecidableDvd`, which makes `d ∣ f`
decidable, settles `d = 0` by testing `f = 0` and uses exact division
otherwise.
Here `x + y` divides `x² - y²` and `x + y + 1` does not:

```lean
def sum : P := x + y
def diff : P := x - y

#guard MvPoly.divExact? (sum * diff) sum == some diff
#guard MvPoly.divExact? (sum * diff) (sum + 1) == none
#guard MvPoly.divMod (sum * diff) sum == (diff, 0)
```

The scalar content of a polynomial is the gcd of its coefficients, and the
primitive part divides it out. A gcd is unique only up to a unit, and the
library picks one associate by multiplying by the unit attached to the
leading coefficient in the monomial order: over `Int` the leading coefficient
becomes positive, and over a field it becomes `1`.

{docstring Hex.MvPoly.content}

{docstring Hex.MvPoly.primPart}

{docstring Hex.MvPoly.polyNormalize}

# Certificates
%%%
tag := "hex-mv-gcd-certificates"
%%%

That a candidate `g` divides `f` and `h` is checked by multiplying it by the
two cofactors. That it is the *greatest* common divisor follows once the
cofactors are known to be coprime, and this needs evidence of its own: the
ring of polynomials in several variables is not a principal ideal domain, so
`x` and `y` are coprime in `ℤ[x, y]` although no identity
`u x + v y = 1` exists.

{docstring Hex.MvPoly.GcdCert}

{docstring Hex.MvPoly.CoprimeCert}

{docstring Hex.MvPoly.Cert.Coprime}

The coprimality evidence is a recursive term, one constructor per kind of
argument. Besides a unit cofactor and a Bézout identity `u f + v h = 1`,
there are two recursive constructors in a chosen main variable. In the
first, the images of the cofactors at a point of the other variables,
reduced modulo a prime, keep their degrees and satisfy a Bézout identity
over `F_p`; then every common factor has degree zero in the main variable,
so it divides both contents in that variable, and the evidence continues
with a certificate that those contents, polynomials in one variable fewer,
are coprime. In the second, `u f + v h` is a nonzero polynomial `r` in the
other variables, and the same content recursion follows. The remaining
constructors record evaluation probes at a word-sized prime, described
under the coprimality probes below, and, over `Rat`,
the integer evidence for the primitive integer models of the two cofactors.
That integer evidence is always replayed with integer arithmetic.

{docstring Hex.MvPoly.checkGcd}

The checker multiplies the candidate by each cofactor and compares with the
inputs, checks that the candidate is normalized, and replays the coprimality
evidence for the cofactors. Its soundness theorem names the result:

{docstring Hex.MvPoly.CheckedGcdResult}

{docstring Hex.MvPoly.CoprimeCofactors}

{docstring Hex.MvPoly.checkGcd_sound}

# Computing gcds
%%%
tag := "hex-mv-gcd-computing"
%%%

{docstring Hex.MvPoly.gcdCert}

{docstring Hex.MvPoly.gcdCert_checks}

{name}`Hex.MvPoly.gcdCert` first handles zero and unit inputs, then divides
out the common monomial and the gcd of the scalar contents and multiplies it
back at the end. On the reduced pair a coefficient-specific producer
proposes a certificate, and the proposal is accepted only if
{name}`Hex.MvPoly.checkGcd` replays it for the original inputs. When a
proposal is missing or rejected, the subresultant route described below
runs on the reduced pair, and its certificate is restored and replayed
against the original inputs in the same way. Zero and unit inputs get a
direct certificate, which is replayed too. Only when no reduction applies,
or one of these replays fails, does the dispatcher return the subresultant
certificate for the original inputs directly, without a runtime replay; {name}`Hex.MvPoly.prsCert_checks` proves that this certificate passes
the checker. Over the integers the producer tries, in order:

1. *Arity one.* In one variable this is a separate branch: the inputs are
   handed to the dense integer gcd of
   {ref "hex-poly-z-gcd"}[`HexPolyZGcd`], the candidate it returns is
   checked as a multivariate certificate, and a rejected candidate falls
   back to the subresultant certificate within the branch. The remaining
   methods apply in other arities.
2. *A one-step remainder.* A strict remainder of one input by the other is
   offered as the gcd, and the divisor itself when the division is exact.
3. *Coprimality probes.* For each variable in which both inputs have
   positive degree, the inputs are evaluated at a random point of the other
   variables modulo a word-sized prime; the images must keep the degree in
   that variable and have a constant gcd. Coprime images alone could hide a
   common factor that is constant in that variable, or a scalar one, so the
   certificate also needs a probe for every such variable and a Bézout
   identity over the coefficients, a weighted sum of coefficients of the two
   inputs equal to `1`. Such a certificate shows that the gcd is `1`, the
   common case for rational-function simplification.
4. *The heuristic gcd GCDHEU.* Kronecker substitution of growing powers of
   an integer base turns each input into one integer; their integer gcd is
   read back as a polynomial from its symmetric digits. The integer gcd may
   contain accidental factors, so the candidate can be wrong, and the
   checker decides. The total size of the evaluations is bounded by
   {name}`Hex.MvPoly.GcdConfig`.
5. *Zippel's sparse interpolation.* The variables are added one at a time;
   the support found so far fixes the unknowns, and each new layer solves
   transposed Vandermonde systems over a word-sized prime field.
6. *Brown's modular gcd.* Dense interpolation at evaluation points over
   word-sized primes, combined by the Chinese remainder theorem. Bad points,
   unlucky images of too high degree, and restarts after an image of lower
   degree are separate decisions of the point and prime layers.

If none of these produces an accepted certificate, the result comes from
the deterministic route: the extended subresultant PRS, recursive in the
number of variables, which is proved always to produce a certificate the
checker accepts. Over `Rat` the inputs are first replaced by their primitive
integer models and the integer gcd is lifted back, with Brown's method over
`Rat` as the next attempt; over `ZMod64 p` the probes, and for `p < 2^16` a
recursive content-fold certificate when the probes miss, are followed by
Brown's method over the field.

{docstring Hex.MvPoly.prsCert_checks}

{docstring Hex.MvPoly.GcdConfig}

{name}`Hex.MvPoly.gcdWith` runs the same dispatch under an explicit
configuration and returns the advanced random state. The public gcd and its
cofactors read the certificate of {name}`Hex.MvPoly.gcdCert`:

{docstring Hex.MvPoly.gcd}

{docstring Hex.MvPoly.cofactors}

The checked certificate gives the universal property of a gcd. Maximality
follows from the coprime cofactors by cancellation, which the library proves
through Gauss's lemma for polynomials over a gcd domain:

{docstring Hex.MvPoly.gcd_dvd_left}

{docstring Hex.MvPoly.dvd_gcd}

{docstring Hex.MvPoly.gcd_normalized}

{docstring Hex.MvPoly.cofactors_coprime}

{name}`Hex.MvPoly.isCoprime` tests whether the gcd is a unit,
{name}`Hex.MvPoly.gcdList` is the gcd of a list, equal to the left fold of the gcd
from `0`: it returns `1` at once when some entry is a unit, and otherwise drops the
zero entries and folds smallest first by term count times total degree plus one,
stopping at a unit, and
{name}`Hex.MvPoly.lcm` normalizes the product of the gcd and both
cofactors. The structural
reduction is visible in the second example: the common monomial `xy` and the
common scalar `3` give the whole gcd.

```lean
#guard MvPoly.isCoprime (x + y + 1) (x * y + x + 2)

#guard MvPoly.gcd (6 * x * y * (x + 1))
  (9 * x * y * (y + 1)) == 3 * x * y

#guard MvPoly.gcdList
  [6 * x, 9 * x * y, 15 * x * (y + 1)] == 3 * x

#guard MvPoly.lcm (x + 1) (y + 1) == (x + 1) * (y + 1)
```

# Content in a named variable
%%%
tag := "hex-mv-gcd-content-in"
%%%

Multivariate factorization treats one variable as the main variable and the
others as coefficients. The recursive view {name}`Hex.MvPoly.toUnivariate`
writes `p` as a polynomial in the variable `i` whose coefficients are
sparse polynomials in the remaining `n` variables; the content in `i` is the
gcd of those coefficients, computed by a checked fold of certified gcds.

{docstring Hex.MvPoly.contentIn}

{docstring Hex.MvPoly.primPartIn}

{docstring Hex.MvPoly.contentIn_dvd_coeff}

{docstring Hex.MvPoly.dvd_contentIn}

{docstring Hex.MvPoly.contentIn_mul_primPartIn}

Here {name}`Hex.MvPoly.constIn` embeds a polynomial in the remaining
variables back into the full ring. In `(y + 1)(x² + x + 1)` with main
variable `x`, every coefficient is a multiple of `y + 1`. The content lives
in `MvPoly 1`, whose only variable `X 0` stands for `y`:

```lean
def q : P := (y + 1) * (x ^ 2 + x + 1)

#guard MvPoly.contentIn (0 : Fin 2) Mono.lex q ==
  (X 0 + 1 : MvPoly 1 Int Mono.lex)
#guard MvPoly.primPartIn (0 : Fin 2) Mono.lex q ==
  x ^ 2 + x + 1
```

# Square-free decomposition
%%%
tag := "hex-mv-gcd-square-free"
%%%

A polynomial is square-free when it is nonzero and every repeated divisor
is constant. The
decomposition writes a polynomial as a scalar times `a₁ a₂² ⋯ a_k^k`,
keeping only the nonconstant `aᵢ`, which are primitive, square-free and
pairwise coprime. The scalar is the content times a unit collected from
the normalizations along the recursion: the normalization of the primitive
part, the scalar of the recursive decomposition of the content in the main
variable, and the normalization of the quotient by that content. It runs
Yun's square-free algorithm in one main
variable at a time, using gcds with partial derivatives, and splits off the
content in that variable recursively.

{docstring Hex.MvPoly.SqfDecomp}

{docstring Hex.MvPoly.SqfFactor}

{docstring Hex.MvPoly.sqfDecomp}

{docstring Hex.MvPoly.sqfDecomp_prod}

{docstring Hex.MvPoly.sqfDecomp_squarefree}

{docstring Hex.MvPoly.sqfDecomp_coprime}

The derivative uses the coefficient ring's cast from `Nat`. In positive
characteristic a derivative can vanish, as for `x³` over `F₃`, so the
decomposition and the radical require the characteristic-zero class
`NatNoZero`. The Boolean test {name}`Hex.MvPoly.isSquarefree` compares the
primitive part with all its partial derivatives, and decides
square-freeness whenever the fraction field of the coefficients has
characteristic zero or is perfect, which covers `Int`, `Rat` and `ZMod64 p`:

{docstring Hex.MvPoly.Squarefree}

{docstring Hex.MvPoly.isSquarefree_iff}

{docstring Hex.MvPoly.radical}

{docstring Hex.MvPoly.radical_dvd}

For `-6 (x + 1)³ (y + 2)²` the content, a normalized gcd of the
coefficients, is `6`, while the scalar of the decomposition is `-6`: the
normalizations along the recursion contribute the unit `-1`. The factors
are listed by increasing multiplicity, and the radical is `(x + 1)(y + 2)`:

```lean
def r : P := -6 * (x + 1) ^ 3 * (y + 2) ^ 2

#guard MvPoly.content r == 6
#guard (MvPoly.sqfDecomp r).content == -6
#guard (MvPoly.sqfDecomp r).factors.map
    (fun a => (a.factor, a.multiplicity)) ==
  [(y + 2, 2), (x + 1, 3)]
#guard MvPoly.radical r == (x + 1) * (y + 2)
#guard MvPoly.divExact? r (MvPoly.radical r) ==
  some (-6 * (x + 1) ^ 2 * (y + 2))
```

# The Mathlib correspondence
%%%
tag := "hex-mv-gcd-theory"
%%%

Everything above is executable and Mathlib-free. `HexMvGcdTheory` imports
Mathlib and restates the results for `MvPolynomial (Fin n) ℤ` through the
ring isomorphism {name}`HexMvPolyTheory.equiv` of
{ref "hex-mv-poly-theory"}[`HexMvPolyTheory`]. Mathlib has no normalized gcd
on `MvPolynomial`, so the statements are in terms of divisibility, and the
maximality proved in the Mathlib-free core is mapped through the
isomorphism. The headline theorem collects the whole contract of the gcd:

{docstring HexMvGcdTheory.gcd_spec}

{docstring HexMvGcdTheory.gcd_associated}

For instance, every common divisor in Mathlib's ring divides the image of
the executable gcd:

```lean
example (d : MvPolynomial (Fin 2) ℤ)
    (hf : d ∣ HexMvPolyTheory.equiv f)
    (hh : d ∣ HexMvPolyTheory.equiv h) :
    d ∣ HexMvPolyTheory.equiv (MvPoly.gcd f h) :=
  (HexMvGcdTheory.gcd_spec f h).2.2.1 d hf hh

end HexMvGcdChapter
```

For a nonzero divisor, exact division decides Mathlib divisibility, and
content in a named variable
has the universal property of a gcd of the coefficients of the recursive
view:

{docstring HexMvGcdTheory.divExact?_isSome}

{docstring HexMvGcdTheory.dvd_contentIn}

The relative square-freeness of the executable library agrees with
Mathlib's `Squarefree` once the integer content is accounted for, and the
square-free decomposition is unique up to associates:

{docstring HexMvGcdTheory.squarefree_iff}

{docstring HexMvGcdTheory.sqfDecomp_prod}

{docstring HexMvGcdTheory.sqfDecomp_squarefree}

{docstring HexMvGcdTheory.sqfDecomp_unique}

Finally, the decision procedures make divisibility and square-freeness in
`MvPolynomial (Fin n) ℤ` decidable, by converting to the executable
representation under the lexicographic order and running the checked tests:

{docstring HexMvGcdTheory.decidableDvd}

{docstring HexMvGcdTheory.squarefree_iff_isSquarefree}

# Cross-references
%%%
tag := "hex-mv-gcd-cross-references"
%%%

* {ref "hex-mv-poly"}[`HexMvPoly`] supplies the sparse representation and
  the recursive coefficient view; {ref "hex-mv-poly-theory"}[its Mathlib correspondence] supplies the isomorphism used above.
* {ref "hex-poly-z-gcd"}[`HexPolyZGcd`] supplies the dense integer gcd used
  in one variable.
* {ref "hex-mv-hensel"}[`HexMvHensel`] uses named-variable content in its
  irreducibility transfer.
* {ref "hex-mv-factor"}[`HexMvFactor`] uses the square-free decomposition,
  named-variable content and exact division.
