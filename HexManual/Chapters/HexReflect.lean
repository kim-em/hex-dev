/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual

import HexReflectTheory

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexReflect: shared algebraic reflection" =>
%%%
tag := "hex-reflect"
%%%

# Introduction
%%%
tag := "hex-reflect-intro"
%%%

`HexReflect` turns a batch of commutative-ring expressions into `Hex.MvPoly`
values over one sealed variable environment and proves that the conversion
preserves interpretation. It is the only Hex library that imports
`Lean.Meta.Sym.Arith`: Lean canonicalizes expressions, classifies their
algebraic structure, and recognizes the fixed ring language, while this
library owns the atom environment, the conversion to executable values, the
interpretation proofs, provider selection, conditions, and resource
accounting. Symbolic frontends such as the planned matrix tactics consume
the session and result records defined here rather than parsing expressions
themselves.

The computational library is Mathlib-free and depends on
{ref "hex-mv-poly"}[`HexMvPoly`] and {ref "hex-basic"}[`HexBasic`].
`HexReflectTheory`, described in
{ref "hex-reflect-theory"}[the correspondence section], states the
conversion theorem for Mathlib's multivariate polynomials.

# Sessions and batches
%%%
tag := "hex-reflect-sessions"
%%%

A session belongs to one tactic invocation or one programmatic batch. The
standalone runner enters `SymM.run` exactly once; every operation is written
over any monad that lifts `SymM` and carries the session state, so a richer
caller can run the same operations without a nested run.

{docstring Hex.Reflect.ReflectM}

{docstring Hex.Reflect.run}

A batch has two phases. While the environment is growing, every input is
canonicalized, classified, and reified with the current Lean reifier; an
otherwise unrecognized subexpression becomes one atom, and repeated
canonical atoms receive the same identifier. Sealing fixes the size `n`, and
every conversion after that point is against the same `Fin n`.

{docstring Hex.Reflect.reifyCommRing}

{docstring Hex.Reflect.reifyCommSemiring}

{docstring Hex.Reflect.sealAtoms}

{docstring Hex.Reflect.reflectRingBatch}

A matrix frontend passes all entries as one batch: calling the
single-expression runner once per entry would number equal atoms
differently and make polynomial matrix operations meaningless.

{docstring Hex.Reflect.reflectRing}

# Conversion and its proof
%%%
tag := "hex-reflect-conversion"
%%%

The conversion consumes the reflected value directly. It normalizes with
`Expr.toPoly`, or with `Expr.toPolyC` when Lean supplies characteristic
evidence, translates each ordered variable and exponent to an exponent
vector, maps every integer coefficient through the selected coefficient
provider, and builds the polynomial with `Hex.MvPoly.ofTerms` under the
requested comparator. Every variable bound is checked.

{docstring Hex.Reflect.convertTerms?}

{docstring Hex.Reflect.ofIntTerms}

{docstring Hex.Reflect.convert}

The value-level soundness theorem is proved from the public
`Lean.Grind.CommRing` denotation theorems and the evaluation laws of
`Hex.MvPoly`.

{docstring Hex.Reflect.eval₂_convertTerms}

{docstring Hex.Reflect.eval₂_convertTermsC}

The Meta proof returned to a caller applies these theorems to the quoted
reflected syntax, sealed context, and term list. The equality between the
pure conversion and the quoted term list is left to reduction of concrete
reflected data, and the result is related to the caller's source by
definitional equality. No symbolic evaluation is decided by the kernel.

{docstring Hex.Reflect.Conversion.mkProof}

{docstring Hex.Reflect.EqualityResult}

# Providers, conditions, and budgets
%%%
tag := "hex-reflect-providers"
%%%

A provider supplies executable operations together with the theorems needed
to interpret them. Registration is separate from `Lean.Meta.Sym.Arith`
recognition: it can change which verified computation handles a request, but
it cannot change the source grammar or atom allocation.

{docstring Hex.Reflect.Registration}

{docstring Hex.Reflect.CoeffLaws}

{docstring Hex.Reflect.ProviderOutcome}

{docstring Hex.Reflect.Decline}

{docstring Hex.Reflect.Failure}

Conditions record the propositions a result depends on, together with their
provenance. Deduplication uses provenance and canonical proposition identity
and preserves the first occurrence, so side-goal order is deterministic.

{docstring Hex.Reflect.Condition}

{docstring Hex.Reflect.dischargeConditions}

Ring normalization runs step by step: `normalizeM` computes the same
polynomial as core's `toPoly` or `toPolyC` with the same operations, and polls
`Core.checkSystem` at every term of every product and at every step of every
power, so `maxHeartbeats` and cancellation stop it. What remains
uninterruptible is a power of a numeral literal, one bignum operation whose
result is exponentially larger than its syntax. A budget holds the single
uninterruptible-evaluation guard on it: the size in bits of the result,
checked on its operands before it runs. Its limit is the
largest numeral size for which the tactic front end still stops promptly under
a small `maxHeartbeats`. An operation past the guard is a decline that reports
the guard, its limit, the requested size, and the operation with its operand
sizes.

{docstring Hex.Reflect.normalizeM}

{docstring Hex.Reflect.Budget}

{docstring Hex.Reflect.BudgetExhausted}

# Mathlib correspondence
%%%
tag := "hex-reflect-theory"
%%%

`HexReflectTheory` records the coefficient interpretation of a reflected
batch as a Mathlib ring homomorphism, translates Mathlib characteristic
evidence into the Grind form used by characteristic-aware normalization, and
states the conversion theorem for `MvPolynomial (Fin n) R` through
`HexMvPolyTheory.equiv`.

{docstring HexReflectTheory.coeffLaws_ofRingHom}

{docstring HexReflectTheory.isCharP_of_charP}

{docstring HexReflectTheory.eval₂_equiv_ofIntTerms}

{docstring HexReflectTheory.aeval_algEquiv_ofIntTerms}
