/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
import HexRealCoefficients

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

#doc (Manual) "HexRealCoefficients: closed real coefficients for rcf" =>
%%%
tag := "hex-real-coefficients"
%%%

# Closed real coefficients for `rcf`

`HexRealCoefficients` extends the univariate `rcf` of {ref "hex-rcf"}[HexRCF]
to goals whose coefficients are real algebraic numbers, such as `Real.sqrt 2`,
or registered closed constants, such as `Real.pi`. Integer and rational goals
keep the base certificate path of `HexRCF`. The coefficient arithmetic comes
from {ref "hex-real-algebraic"}[HexRealAlgebraic],
{ref "hex-number-field"}[HexNumberField], {ref "hex-sturm"}[HexSturm],
{ref "hex-ordered-fn"}[HexOrderedFn] and
{ref "hex-real-closure"}[HexRealClosure], with their theory companions.
The irreducibility proof for the defining polynomial of a coefficient field
is an existing instance, a quadratic-norm certificate, or irreducibility
evidence found and checked by the factorization tactic of
{ref "hex-berlekamp-zassenhaus-theory"}[HexBerlekampZassenhausTheory].

The library has four import surfaces:

* `import HexRealCoefficients.Basic` adds the two coefficient handlers
  ({name}`Hex.RCF.RealCoefficients.CommonTactic.dispatch` and
  {name}`Hex.RCF.RealCoefficients.Tactic.supplied`), the `rcf_constant`
  registration interface and the coefficient constructors to the univariate
  `rcf`, and nothing else. A caller that registers its own `π` imports this.
* `import HexRealCoefficients` also imports the registration of `π`
  (`HexRealCoefficients.Pi`) and {ref "hex-real-tactic"}[HexRealTactic], whose
  `rcf` front end reaches these coefficients through the univariate method. It
  is the one import for the whole `rcf` family.
* `HexRealCoefficients.RealFormula` translates between the sentence language
  of `HexRCF` and the shared formulas of {ref "hex-real-formula"}[HexRealFormula].
* `import HexRealCoefficientsSamples` loads the unreleased
  {ref "hex-real-coefficients-samples"}[tower-sample development], which no
  handler reaches.

The library imports Mathlib; there is no separate theory companion. Its
computational part is producer code: coefficient conversion to a common
number field, root isolation over that field, cell search and the numerical
enclosure of registered constants. A wrong answer from the producers can make
`rcf` fail, but not prove a false statement. The kernel checks every proof.
Each Boolean decision certificate that the handlers replay closes through one
of the lemmas in {ref "hex-real-coefficients-correspondence"}[the Mathlib correspondence].
For direct containment of registered constants the replayed certificate
instead carries an ordinary proof over its frozen rational enclosures, and
there is no fixed closing lemma.
A registered constant enters only through its containment proof.

```lean
theorem rc_sqrt_two :
    ∀ x : ℝ,
      x ^ 2 + Real.sqrt 2 > 0 := by
  rcf
```

```lean (name := rcAxioms)
#print axioms rc_sqrt_two
```
```leanOutput rcAxioms
'rc_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The library keeps the one-variable, one-quantifier fragment and the dyadic
`Ioc` domains of `HexRCF`. It does not decide multivariate sentences, which
are routed by {ref "hex-real-tactic"}[HexRealTactic], and it gives no
completeness guarantee for arbitrary algebraic presentations or registered
constants.

# Coefficients

Coefficients may be integers, rationals, real algebraic numbers given by
`Real.sqrt`, roots and field operations, and checked Hex values:
{name}`Hex.RCF.RealCoefficients.Selected.real` for a selected real root of an
integer polynomial, {name}`Hex.RCF.RealCoefficients.Selected.field` for a
coordinate in the field of such a root, and
{name}`Hex.RCF.RealCoefficients.Coefficients.ofField` for a fixed-field
value that keeps its generator's real embedding. Worked examples are in
{ref "hex-rcf-coefficient-schemas"}[the algebraic coefficients section of HexRCF]
and its subsection on {ref "hex-rcf-closed-coefficients"}[closed coefficient arithmetic].

# Routing a goal

Routing is per goal. The univariate `rcf` first reads the goal as a rational
sentence; only a goal it declines as having unsupported coefficients reaches
the registered handlers, which it tries in name order; a proof or a failure ends the search, and a decline passes the
goal on. Of the two handlers this library ships,
{name}`Hex.RCF.RealCoefficients.CommonTactic.dispatch` runs first; a handler a
caller installs may sort before or between them.
Its common-field frontend declines before preparing the target when the
target is not a candidate, or when `Registration.deferExact` selects the
supplied frontend because the target contains a registered subject outside
the exact syntax, such as `π`. That is an eligibility check, not a fallback
after a failure. On such a decline `dispatch` calls `Tactic.handle`. When the
frontend declines after a successful preparation, as for a goal whose one
coefficient is a bare selected root with rational divisor guards, `dispatch`
passes the prepared source to
{name}`Hex.RCF.RealCoefficients.Tactic.proveSource`; an unsupported
preparation declines. A goal that `dispatch` declines reaches, among the
shipped handlers,
{name}`Hex.RCF.RealCoefficients.Tactic.supplied`, which works from checked
rational enclosures of the coefficients and may itself decline or fail.
Specialization of the goal polynomial to the common field and the ordinary
real enclosures are described in
{ref "hex-rcf-specialization-enclosures"}[specialization and ordinary real enclosures].
The {ref "hex-real-tactic-dispatch"}[HexRealTactic dispatcher] decides which
method sees a goal at all.

# Registered closed constants

{docstring Hex.RCF.RealCoefficients.Registration}

`@[rcf_constant]` registers a monomorphic declaration of this type for a
closed subject. `HexRealCoefficients.Pi` registers `Real.pi`. Caller
registrations are shown in {ref "hex-rcf-registered-bounds"}[caller-supplied finite bounds],
and the user-facing behaviour of `π` in
{ref "hex-real-tactic-constants"}[the HexRealTactic constants section].

# Sentences as formulas

{name}`Hex.RCF.RealFormula.ofSentence` translates an `HexRCF` sentence to a
shared formula, and {name}`Hex.RCF.RealFormula.toSentence?` accepts a shared
sentence with one remaining real quantifier and no free coordinates.
{name}`Hex.RCF.RealFormula.check_sound` composes certificate checking with the
shared semantics.

# The Mathlib correspondence
%%%
tag := "hex-real-coefficients-correspondence"
%%%

The headline correctness theorem of this library is a family of closing
lemmas, one for each certificate format that the coefficient handlers replay.
Each lemma takes the inputs of a Boolean checker and its accepted check. The
single-generator and registered-constant lemmas then conclude the real
sentence. The common-field lemmas instead state that the fold over the cells
is `some true` exactly when the sentence holds, and replay applies the forward
direction to the fold result the kernel decides. The statements are in
namespace `Hex.RCF.RealCoefficients`. The family covers the Boolean decision
certificates; direct containment of registered constants, listed among the
paths below, replays a certificate that carries an ordinary proof and has no
fixed closing lemma.

{docstring Hex.RCF.RealCoefficients.FieldCells.forall_formula}

{docstring Hex.RCF.RealCoefficients.FieldBuild.Result.checkForall_sound}

{docstring Hex.RCF.RealCoefficients.LinearAtoms.check_sound}

{docstring Hex.RCF.RealCoefficients.PolynomialBuild.check_sound}

* {name}`Hex.RCF.RealCoefficients.FieldCells.forall_formula` and
  {name}`Hex.RCF.RealCoefficients.FieldCells.exists_formula` cover the common
  field. The input is a literal sign table and query polynomials over the
  common field `E`, with a radical certificate, an isolation replay and
  root-sign rows for the cells. `atom_eval` states that each query polynomial,
  read at the real value of its field coefficients, evaluates to its atom at
  the valuation. The check is `FieldCells.check … = true`. The post-condition
  is that the strict fold over the cells is `some true` exactly when
  `∀ x, formula.toProp (valuation x)` holds. `exists_formula` is the same
  statement with `OptionFold.anyArray` and `∃ x`.
* {name}`Hex.RCF.RealCoefficients.FieldBuild.Result.checkForall_sound` and
  {name}`Hex.RCF.RealCoefficients.FieldBuild.Result.checkExists_sound` cover
  one selected-root coordinate. The input is a fixed-field result `data` for
  the field of one selected root, the coordinates `values` of the parameters
  in that field and a formula. The check is
  `data.checkForall values formula context = true` (respectively
  `checkExists`). The post-condition is `∀ x` (respectively `∃ x`) of the
  formula at the real values of the coordinates.
* {name}`Hex.RCF.RealCoefficients.LinearAtoms.check_sound` covers the
  linear-atom split over registered constants. The input is rational bounds
  that contain the real values of the coefficient parameters (`contained`), a
  formula in those parameters and one variable, a quantifier and a
  certificate. The check is `LinearAtoms.check bounds formula cert = true`
  together with a fold `run formula quantifier cert = some true`. The
  post-condition is the quantified sentence at the valuation.
* {name}`Hex.RCF.RealCoefficients.PolynomialBuild.check_sound` covers
  polynomial cells over registered constants, with the same input, check and
  post-condition shape. It holds independently of the numerical producer, its
  convergence and any transcendence hypothesis.

The paths, each with the lemma that closes its proof term, are:

* common field (`CommonTactic.dispatch`) → `FieldCells.forall_formula` or
  `FieldCells.exists_formula`, after `FieldCells.checkIndex_eq` rewrites the
  indexed check. The coordinates from `CommonTactic.coordinates`
  (`Field.value rep (values i) = source.valuation i`) and the frontend
  equivalence carry the verdict to the goal.
* one selected-root coordinate → `FieldBuild.Result.checkForall_sound` or
  `FieldBuild.Result.checkExists_sound`, after
  `FieldBuild.Result.checkForallIndex_eq` or `checkExistsIndex_eq` rewrites
  the indexed check. A source whose one coefficient is a bare `α.toReal` of a
  selected root, with rational divisor guards, is passed by
  `CommonTactic.dispatch` to `Tactic.proveSource`, which replays it through
  `FieldLiteral.proveRefining`.
* rational lowering → {name}`Hex.RCF.check_sound`
  (`cert.check s = true → s.toProp`).
* registered constants (`Tactic.supplied`), linear-atom split →
  `LinearAtoms.check_sound`.
* registered constants, polynomial cells → `PolynomialBuild.check_sound`.
* registered constants, direct containment → no fixed closing lemma. The
  inputs are checked rational enclosures of the coefficients and, unless an
  existential has an explicit equality witness, of its witness, together with
  the hypotheses used by the source's checked alias equivalence. A registered
  constant's enclosure comes from its registration's
  `containment : ∀ δ, 0 < δ → Contains (approximation δ) subject`. Each leaf
  is closed by `norm_num`, followed by `nlinarith` on any remaining subgoals,
  over these facts. An existential is closed by `Exists.intro` at the selected
  witness, applied to the proof of the instantiated body. The kernel checks
  these proofs like any other proof term.
* registered constants, reduced target → the closing lemma of the path that
  closes the reduced target. When the registered-constant handler fails on the
  original target with a failure that admits a retry, and no shared enclosure
  is pending, it tries three reductions of that same target in turn, and the
  first that proves it ends the search. `reduceRational` replaces the
  eligible closed algebraic subterms whose value is rational by that value,
  keeping registered subjects, with each equation proved by the exact
  frontend (`AlgebraicBounds.rational?`); the result is proved by the
  registered-constant handler again. The other two each call
  `Relations.reduceLimit?`, one normalizing and one completing squares or
  quartics, and skip a target whose rewrite could remove a divisor other
  than a nonzero rational literal that is no registered subject;
  `solveReduced` proves the rewritten target with the registered-constant
  handler or, when that declines, with `Hex.RCF.proveRationalGoal`,
  `CommonTactic.handle` and `Tactic.handle`, in that order. A reduced target
  can therefore close by direct containment. The proof is transported back
  along the rewrite.
* separation of a closed comparison (front end) → for each half, the path
  above that `Hex.RCF.proveGoal` selects for that half, which may be direct
  containment. `Purify.Standard.lt_trans` composes the halves into a strict
  comparison, and for a non-strict comparison or a disequality
  `Purify.Standard.le_of_lt`, `ne_of_lt` or `ne_of_gt` concludes the goal.

A refutation on the selected-root path closes on
`FieldBuild.Result.forall_formula` or `FieldBuild.Result.exists_formula`.

There is no single theorem because the paths replay different certificates
over different carriers. These are a common number field with authenticated
coordinates, the field of one selected root, rational enclosures of
registered constants, and the rational certificates of `HexRCF`. Each
handler's frontend (reification, purification and coordinate transport) is a
metaprogram, and the `rcf` dispatcher checks its assembled proof against the
original goal in the kernel. The end-to-end post-condition of the handlers is
that a goal they close is true. The kernel enforces it: the dispatcher checks
each proof a handler returns against its target, as in
{ref "hex-real-tactic-trust"}[HexRealTactic].

Supporting lemmas on the common-field path are
`CommonPresentation.checkPolynomials_sound`,
`CommonPresentation.generator_eval`, `Field.literalRep_mk`,
`Field.literalRep_real`, `FieldCells.checkIndex_eq`,
`FieldCells.signs_checked`, `FieldCells.specialize`,
`FieldQuery.cachedIndex_eq`, and `SquareRoot.selected` and
`RationalRoot.selected` for the selected roots. The specialization of a
polynomial at an authenticated real map evaluates by
`RepresentationSpecialize.polynomial_eval`.

# Tower samples

The {ref "hex-real-coefficients-samples"}[tower-sample development] builds
ordinary real samples over selected fields and infinitesimal towers. No
handler reaches it. Outside the `rcf` paths, its nested exporter has a
completeness theorem, `Hex.RealClosure.Tower.Live.Collection.realizeClaimsWith`
(`adapters/HexRealClosureTheory/SampleExport.lean`). Its inputs are a
collection, a lawful shared model of it, the final context's packings, and
successful native checks of the final-context claims and of each owner's
claims. It concludes that one reader satisfies the laws of
`Collection.realizeReplayWith` for the obligations the checker reached, that
the final-context claims hold at that reader, and that each owner's claims
hold at the reader pulled back through that owner's retained inclusion.
`Collection.realizeClaims` and `Collection.realizeReconciledClaims`
specialize it to an actual ordered or reconciled gather, building the model
from the successful gather.
