/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual

import HexReflectTheory
import Mathlib.Algebra.Field.ZMod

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

The batch below reflects two integer expressions over one atom
environment. The first uses the atoms `x` and `y`. In the second, division is
outside the ring language, so `x / y` becomes a third atom and the `x` inside
it is not visited. Each entry's term list pairs an exponent vector over the
sealed atoms with its integer coefficient, in the order of Lean's normal
form; the requested `grevlex` comparator orders the polynomial built from
these terms.

```lean (name := reflectBatch)
open Lean Meta Qq Hex.Reflect in
run_meta do
  withLocalDeclDQ `x q(Int) fun x => do
  withLocalDeclDQ `y q(Int) fun y => do
    let sq := q(($x + $y) * ($x + $y))
    let q := q($x / $y + $y)
    let .success b _ ←
        reflectRingBatch #[sq, q] .grevlex
      | throwError "the batch was not reflected"
    let ts := b.entries.map fun e =>
      e.conversion.terms.map
        fun t => (t.1.toList, t.2)
    logInfo m!"atoms: {b.sealed.atoms}\n\
      {repr ts[0]!}\n{repr ts[1]!}"
```
```leanOutput reflectBatch
atoms: [x, y, x / y]
[([2, 0, 0], 1), ([1, 1, 0], 2), ([0, 2, 0], 1)]
[([0, 1, 0], 1), ([0, 0, 1], 1)]
```

# Conversion and its proof
%%%
tag := "hex-reflect-conversion"
%%%

The conversion consumes the reflected value directly. It normalizes with
`Expr.toPoly`, or with `Expr.toPolyC` when Lean supplies positive
characteristic evidence, translates each ordered variable and exponent to
an exponent vector, maps every integer coefficient through the selected
coefficient provider, and builds the polynomial with `Hex.MvPoly.ofTerms`
under the requested comparator. Every variable bound is checked.

{docstring Hex.Reflect.convertTerms?}

{docstring Hex.Reflect.ofIntTerms}

{docstring Hex.Reflect.convert}

The value-level soundness theorem is proved from the public
`Lean.Grind.CommRing` denotation theorems and the evaluation laws of
`Hex.MvPoly`.

{docstring Hex.Reflect.eval₂_convertTerms}

{docstring Hex.Reflect.eval₂_convertTermsC}

The Meta proof returned to a caller applies their sparse forms to the quoted
reflected syntax, sealed context, and Grind normal form. The equality between
`normalize` and the quoted normal form, and the bound on its variables, are
left to reduction of concrete reflected data; the term list is read off the
normal form by `polyTerms?`; and the result is related to the caller's source
by definitional equality. No symbolic evaluation is decided by the kernel.

{docstring Hex.Reflect.eval₂_normalize_ctx}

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
polynomial as core's `toPoly` or `toPolyC` with the same operations, and
polls `Core.checkSystem` at every term of the first factor of every product
and at every step of every power, so `maxHeartbeats` and cancellation stop
it. What remains uninterruptible is a power of a numeral literal, one bignum
operation whose result is exponentially larger than its syntax, and the last
product of squaring a base with one term. A budget holds the single
uninterruptible-evaluation guard on the first: a conservative bound on the
size in bits of the result, computed from the operands before the operation
runs. Its default limit, `2 ^ 18` bits, is chosen to keep the tactic front
end responsive under a small `maxHeartbeats`. An operation past the guard is
a decline that reports the guard, its limit, the requested size, and the
operation with its operand sizes. The squaring of a base with one term is
not charged; it is declined by name, whatever the limit, only when a lower
bound on the bits of its result exceeds `kernelMaxBits`, `2 ^ 30` bits, past
which the kernel refuses a numeral.

{docstring Hex.Reflect.normalizeM}

{docstring Hex.Reflect.Budget}

{docstring Hex.Reflect.BudgetExhausted}

Here the configured limit is 16 bits. The guard requests a conservative
bound for `3 ^ 12`: the 2-bit base times the exponent 12, or 24 bits. The
batch declines before evaluating the power. The reported usage is the
largest charge the request accepted, and the rejected power was never
charged, so it is zero:

```lean (name := reflectDecline)
open Lean Meta Qq Hex.Reflect in
run_meta do
  withLocalDeclDQ `x q(Int) fun x => do
    let cfg : Hex.Reflect.Config :=
      { budget := { coefficientBits := 16 } }
    match ← reflectRingBatch
        #[q($x + 3 ^ 12)] .lex cfg with
    | .declined d u =>
      logInfo d.toMessageData
      logInfo m!"used: {u.coefficientBits} bits"
    | _ => throwError "expected a decline"
```
```leanOutput reflectDecline
coefficient bits (uninterruptible-evaluation guard) exceeded: limit 16, requested 24 by a power of a 2-bit literal to the exponent 12
```
```leanOutput reflectDecline
used: 0 bits
```

# What is computed and what is proved
%%%
tag := "hex-reflect-boundary"
%%%

Everything up to the term list is computation at elaboration time:
canonicalization and recognition (by Lean), atom numbering and sealing,
normalization with {name}`Hex.Reflect.normalizeM`, translation to
`Hex.MvPoly` terms, provider selection, and budget accounting. None of it
is trusted. A decline or a failure produces no proof,
and a successful result is only as good as the proof it carries.

The proof is a theorem applied to data. {name}`Hex.Reflect.eval₂_convertTerms`
and {name}`Hex.Reflect.eval₂_convertTermsC` state that the polynomial built
from the converted terms evaluates to the denotation of the reflected
expression. {name}`Hex.Reflect.Conversion.mkProof` applies their sparse
forms, {name}`Hex.Reflect.eval₂_normalize_ctx` and, when the carrier has
positive characteristic evidence, {name}`Hex.Reflect.eval₂_normalizeC_ctx`, to the
quoted expression, sealed context and Grind normal form, and relates the
result to the caller's source by definitional equality. The equality between
`normalize` and the quoted normal form, and the bound on its variables, enter
the theorem application as `rfl`, so they are reduction of concrete data. The
kernel is never asked to decide a symbolic evaluation, and there is no
`native_decide`. When a proof is built, the elaborator checks that the
theorem's denotation agrees with the reflected expression's, and that this
agrees with the caller's source. The proof is not kernel-checked unless
`checkProofs` is set; a consumer's kernel checks the proof it uses as part of
the theorem it builds.

The executable library is Mathlib-free. Mathlib enters only in
`HexReflectTheory`, which restates the interpretation for `MvPolynomial`.

# The Mathlib correspondence
%%%
tag := "hex-reflect-theory"
%%%

`HexReflectTheory` states the conversion theorem for Mathlib's
`MvPolynomial (Fin n) C` through `HexMvPolyTheory.equiv`, described in
{ref "hex-mv-poly-theory"}[the `HexMvPoly` correspondence], and translates
Mathlib characteristic evidence into the Grind form used by
characteristic-aware normalization. A provider quotes a coefficient type
`C`, a map `ofInt : ℤ → C`, and an interpretation `C → R` in the source ring
`R` with its coefficient laws. The general Mathlib conversion theorems take a
ring homomorphism `f : C →+* R` and conclude that evaluating the converted
polynomial with coefficients mapped by `f` and variables by the sealed atoms
gives the denotation of the reflected expression. The ring-homomorphism forms
require `C` to be a commutative ring and take `f (ofInt k) = k` for every
integer `k`; when `C` is a ring,
{name}`HexReflectTheory.coeffLaws_ofRingHom` turns that hypothesis into the
coefficient laws for `f`. The classified forms require only a commutative
semiring `C` and take the coefficient laws for `f` directly, stated for the
classified ring, with the agreements on zero, one, addition and
multiplication described below. For the integer provider `C` is `ℤ`; the
integer specializations below fix `f` as the integer cast and need neither
hypothesis.

{docstring HexReflectTheory.coeffLaws_ofRingHom}

{docstring HexReflectTheory.isCharP_of_charP}

{docstring HexReflectTheory.eval₂_equiv_ofIntTerms}

{docstring HexReflectTheory.aeval_algEquiv_ofIntTerms}

A provider may quote coefficients for the exact ring that Lean classified,
which can differ from Mathlib's instance away from zero, one, addition and
multiplication. The classified theorem takes the provider's coefficient laws and
those four agreements; its characteristic-aware form also takes the
characteristic evidence that normalization used.

{docstring HexReflectTheory.eval₂_equiv_classified}

{docstring HexReflectTheory.eval₂_equiv_classifiedC}

Residue coefficients in `Hex.ZMod64 p` are interpreted through Mathlib's
`ZMod p`, using the transfer maps described in
{ref "hex-mod-arith-theory"}[the `HexModArith` correspondence].

{docstring HexReflectTheory.residueHom}

With `HexReflectTheory` imported, a commutative ring whose classification
records a positive characteristic `p` uses residue coefficients in
`ZMod64 p` when `p` is prime and below `2 ^ 31`, Mathlib supplies `IsDomain`
and `CharP` evidence for the carrier, and the carrier's integer cast, zero
and addition agree definitionally with the classified operations. The
characteristic also changes the normal form: over `ZMod 3`, `(a + b) ^ 3`
normalizes to `a ^ 3 + b ^ 3`. The instance below supplies the
characteristic in the form Lean's normalizer reads.

```lean (name := reflectResidue)
instance : Lean.Grind.IsCharP (ZMod 3) 3 :=
  HexReflectTheory.isCharP_of_charP 3

open Lean Meta Qq Hex.Reflect in
run_meta do
  withLocalDeclDQ `a q(ZMod 3) fun a => do
  withLocalDeclDQ `b q(ZMod 3) fun b => do
    match ← reflectRing q(($a + $b) ^ 3) .lex with
    | .success e _ =>
      let ts := e.conversion.terms.map
        fun t => (t.1.toList, t.2)
      let c := e.conversion.char?.getD 0
      logInfo m!"{e.conversion.provider.id.name}, \
        characteristic {c}: {repr ts}"
    | o => throwError
        (o.toMessageData fun _ => m!"?")
```
```leanOutput reflectResidue
HexReflectTheory.residueCoefficients, characteristic 3: [([3, 0], 1), ([0, 3], 1)]
```

A recognized Mathlib ring of prime characteristic without domain evidence
declines with a provider condition rather than falling back to integer
coefficients. Mathlib's `ZMod 7` without a `Fact (Nat.Prime 7)` instance is
an example: it has no `IsDomain` instance, and the conversion declines with
`residue coefficients require Mathlib IsDomain evidence`. A consumer with its
own soundness route can pass the integer provider to
{name}`Hex.Reflect.convert` explicitly.

## Kernel replay

A certificate that is checked by kernel reduction cannot run the elaborator's
normalizer. {name}`Hex.Reflect.Kernel.ringList` replays a reflected expression
as a canonical integer term list by structural recursion, and
{name}`Hex.Reflect.Kernel.ringListMod` does the same with natural residues
modulo `p`. The theorems below interpret the replay in a commutative ring and,
for the residue form, in a ring `F` of characteristic `p`. Each takes the bound
`varBound e ≤ k` on the expression's variables; the residue forms also take
`Hex.ZMod64.Bounds p`, `1 < p` and `CharP F p`. The checked forms add one
computational premise, the structural list equality
{name}`Hex.MvPoly.Kernel.beq` between the replayed list and the quoted one,
given as `beq … = true`.

{docstring HexReflectTheory.Kernel.eval_ringList}

{docstring HexReflectTheory.Kernel.eval_checked}

{docstring HexReflectTheory.Kernel.eval_ringListMod}

{docstring HexReflectTheory.Kernel.eval_checkedMod}

## Displaying side conditions

The rank and determinantal-ideal frontends report the side conditions of a
reflected computation, such as a pivot that must be nonzero, in the
caller's own atoms. Two shared metaprograms do this, and neither is trusted:
{name}`HexReflectTheory.displayPolynomial` simplifies the quoted evaluation
expression and returns a `Simp.Result`: the displayed expression and an
optional proof that the input equals it, where an absent proof means the two
are equal by reflexivity; and
{name}`HexReflectTheory.closedNormNum` returns a proof of a closed numeral
condition or `none`.

{docstring HexReflectTheory.displayPolynomial}

Residue coefficients are shown as signed representatives: a residue `c` with
`p < 2 * c` is shown as `c - p`, so `p - 1` reads as `-1` when `p > 2`, and
the midpoint residue `1` modulo `2` stays `1`. The next theorem justifies the
rewrite.

{docstring HexReflectTheory.residue_signed}

{docstring HexReflectTheory.closedNormNum}
