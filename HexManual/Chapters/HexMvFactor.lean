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
Kronecker splitting, evaluation-point search, leading-coefficient
distribution, and checked extended EEZ lifting.

A stopped search is data, not an unchecked exception: the partial result
retains its already verified decomposition, the exact failure reason, and the
generator state. A complete answer additionally replays an irreducibility
certificate for every distinct factor.

# Checked decompositions
%%%
tag := "hex-mv-factor-decompositions"
%%%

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

# Kronecker splitting
%%%
tag := "hex-mv-factor-kronecker"
%%%

{docstring Hex.MvFactor.kron}

{docstring Hex.MvFactor.unKron?}

{docstring Hex.MvFactor.findSplit}

{docstring Hex.MvFactor.kronDecide}

{docstring Hex.MvFactor.kronDecide_checks}

{docstring Hex.MvFactor.kronDecide_split}

Mixed-radix weights make the substitution injective on the polynomial's
degree box. Decoding rejects exponent vectors outside that box, and every
candidate split is multiplied back in the original multivariate ring before
it is exposed.

# Evaluation points and EEZ lifting
%%%
tag := "hex-mv-factor-eez"
%%%

{docstring Hex.MvFactor.Config}

{docstring Hex.MvFactor.probe}

{docstring Hex.MvFactor.scoutPoints}

{docstring Hex.MvFactor.scoutPrimes}

{docstring Hex.MvFactor.tryAccepted}

{docstring Hex.MvFactor.distribute?}

{docstring Hex.MvFactor.factorSquarefree}

Point enumeration is deterministic for a fixed `Rand` state and explicitly
bounded by shell and fuel limits. Probes reject degree drops and unsuitable
images before building a Hensel input. Grouped recombination tests products
of lifted image factors and retains only exact multivariate divisors.

# Public factorization
%%%
tag := "hex-mv-factor-public"
%%%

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

# Irreducibility certificates
%%%
tag := "hex-mv-factor-irreducibility"
%%%

{docstring Hex.MvFactor.IrredCert}

{docstring Hex.MvFactor.checkIrred}

{docstring Hex.MvFactor.checkIrred_sound}

{docstring Hex.MvFactor.Complete}

{docstring Hex.MvFactor.checkComplete}

{docstring Hex.MvFactor.checkComplete_sound}

Certificates cover constants, selected-variable degree one, irreducible
images with primitive leading data, embeddings from lower arity, and complete
Kronecker decisions. The checker, not the producer, is the trusted boundary.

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
  -- `atoms` is `#[x, y]`; `decomp` holds the
  -- factors `X 0 + 1` and `X 1 + 1`.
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

* {ref "hex-mv-gcd"}[`HexMvGcd`] supplies exact division, content, and
  square-free decomposition.
* {ref "hex-mv-hensel"}[`HexMvHensel`] supplies checked reconstruction from
  suitable univariate image factorizations.
* The theory companion transports checked results to `MvPolynomial` and
  provides the multivariate `factor_poly` and `irreducibility` tactics
  described above.
