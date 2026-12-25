# hex-real-coefficients

Closed real coefficients for the real-arithmetic tactics. `HexRealCoefficients`
extends the univariate `rcf` of [hex-rcf](../../HexRCF/SPEC/hex-rcf.md) to
goals whose coefficients are real algebraic numbers (such as `Real.sqrt 2`) or
registered closed constants (such as `Real.pi`). The library depends on `HexRCF`,
on the Mathlib-free arithmetic of HexRealAlgebraic, HexSturm, HexNumberField,
HexOrderedFn and HexRealClosure with their theory companions, and on
HexBerlekampZassenhausTheory, which supplies the irreducibility proofs for the
defining polynomials of the coefficient fields; the full list is declared in
`libraries.yml`.

Imports:

- `import HexRealCoefficients.Basic` adds the two coefficient handlers
  (`CommonTactic.dispatch`, `Tactic.supplied`) with the
  modules they run, the `rcf_constant` registration interface and the
  coefficient constructors below to the univariate `rcf`, and nothing else; a caller that registers its own
  `π` imports this.
- `import HexRealCoefficients` also imports the registration of `π`
  (`HexRealCoefficients.Pi`) and
  [hex-real-tactic](../../HexRealTactic/SPEC/hex-real-tactic.md), whose `rcf`
  front-end reaches these coefficients through the univariate method. It is the
  one import for the whole `rcf` family.
- `HexRealCoefficients.RealFormula` translates between RCF's sentence language
  and the shared formulas of
  [hex-real-formula](../../HexRealFormula/SPEC/hex-real-formula.md).
- `import HexRealCoefficientsSamples` loads the unreleased
  [tower-sample development](#tower-samples), which no handler reaches.

`HexRealCoefficients.Basic` keeps the one-variable, one-quantifier fragment and
the dyadic `Ioc` domains, and allows closed real constants in the
coefficients. Integer and rational goals keep the base certificate path.

## Headline correctness theorem

The headline correctness theorem of this library is a family of closing
lemmas, one for each Boolean decision certificate that the coefficient handlers
replay. Direct containment of registered constants, listed among the paths
below, replays a certificate that carries an ordinary proof and has no fixed
closing lemma.
Each lemma takes the inputs of a Boolean checker and its accepted check. The
single-generator and registered-constant lemmas then conclude the real
sentence. The common-field lemmas instead state that the fold over the cells
is `some true` exactly when the sentence holds, and replay applies the forward
direction to the fold result the kernel decides. The statements are in
namespace `Hex.RCF.RealCoefficients`.

```lean
theorem FieldCells.forall_formula (signs : LiteralSign.Table E) (context : Ctx)
    (query : RealFormula.Poly n → DensePoly E) (formula : QF n)
    (radical : RadicalCert E Ctx) (cert : IsolationReplay E Ctx)
    (rows : FieldRootSigns.Table E Ctx n cert.isolations.intervals.size)
    (valuation : ℝ → Fin n → ℝ)
    (atom_eval : ∀ atom x,
      (interpret (fun x : ℝ => x) (fun _ => Iff.rfl)
        (Transport.polynomial (Field.value (Field.literalRep p s hw hp)) (query atom))).eval x =
          atom.eval (valuation x))
    (accepted : check signs context query formula radical cert rows = true) :
    OptionFold.allArray (Cell.all cert.isolations.intervals.size)
      (fun cell => formula.evalSigns (Decision.cellSign (FieldQuery.cached signs)
        FieldDecision.point query cert (rows.value cert.total) cell)) = some true ↔
      ∀ x, formula.toProp (valuation x)

theorem FieldBuild.Result.checkForall_sound (data : Result p s hw hp Ctx (n + 1))
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx)
    (h : data.checkForall values formula context = true) :
    ∀ x, formula.toProp
      (RealFormula.append (fun j => Field.value (Field.literalRep p s hw hp) (values j)) x)

theorem LinearAtoms.check_sound (bounds : Fin n → Bounds) (valuation : Fin n → ℝ)
    (contained : ∀ i, Contains (bounds i) (valuation i))
    (formula : QF (n + 1)) (quantifier : Quantifier) (cert : Certificate n)
    (checked : check bounds formula cert = true) (folded : run formula quantifier cert = some true) :
    (Prenex.quant quantifier (.matrix formula)).toProp valuation

theorem PolynomialBuild.check_sound (bounds : Fin n → Bounds) (valuation : Fin n → ℝ)
    (contained : ∀ i, Contains (bounds i) (valuation i))
    (formula : QF (n + 1)) (quantifier : Quantifier) (cert : Certificate n)
    (checked : check bounds formula cert = true) (folded : run formula quantifier cert = some true) :
    (Prenex.quant quantifier (.matrix formula)).toProp valuation
```

- `FieldCells.forall_formula` and `FieldCells.exists_formula`
  (`HexRealCoefficients/FieldCells.lean`) cover the common field. The input is
  a literal sign table and query polynomials over the common field `E`, with a
  radical certificate, an isolation replay and root-sign rows for the cells.
  `atom_eval` states that each query polynomial, read at the real value of its
  field coefficients, evaluates to its atom at the valuation. The check is
  `FieldCells.check … = true`. The post-condition is that the strict fold over
  the cells is `some true` exactly when `∀ x, formula.toProp (valuation x)`
  holds. `exists_formula` is the same statement with `OptionFold.anyArray` and
  `∃ x`.
- `FieldBuild.Result.checkForall_sound` and `FieldBuild.Result.checkExists_sound`
  (`HexRealCoefficients/FieldBuild.lean`) cover one selected-root coordinate.
  The input is a fixed-field result `data` for the field of one selected root,
  the coordinates `values` of the parameters in that field and a formula. The
  check is `data.checkForall values formula context = true` (respectively
  `checkExists`). The post-condition is `∀ x` (respectively `∃ x`) of the
  formula at the real values of the coordinates.
- `LinearAtoms.check_sound` (`HexRealCoefficients/LinearAtomsSoundness.lean`)
  covers the linear-atom split over registered constants. The input is
  rational bounds that contain the real values of the coefficient parameters
  (`contained`), a formula in those parameters and one variable, a quantifier
  and a certificate. The check is `LinearAtoms.check bounds formula cert =
  true` together with a fold `run formula quantifier cert = some true`. The
  post-condition is the quantified sentence at the valuation.
- `PolynomialBuild.check_sound` (`HexRealCoefficients/PolynomialSoundness.lean`)
  covers polynomial cells over registered constants, with the same input,
  check and post-condition shape. It holds independently of the numerical
  producer, its convergence and any transcendence hypothesis.

The paths, each with the lemma that closes its proof term, are:

- common field (`CommonTactic.dispatch`) → `FieldCells.forall_formula` or
  `FieldCells.exists_formula`, after `FieldCells.checkIndex_eq` rewrites the
  indexed check. The coordinates from `CommonTactic.coordinates`
  (`Field.value rep (values i) = source.valuation i`) and the frontend
  equivalence carry the verdict to the goal.
- one selected-root coordinate → `FieldBuild.Result.checkForall_sound` or
  `FieldBuild.Result.checkExists_sound`, after
  `FieldBuild.Result.checkForallIndex_eq` or `checkExistsIndex_eq`
  (`HexRealCoefficients/FieldIndex.lean`) rewrites the indexed check. A source
  whose one coefficient is a bare `α.toReal` of a selected root, with rational
  divisor guards, is passed by `CommonTactic.dispatch` to
  `Tactic.proveSource`, which replays it through `FieldLiteral.proveRefining`.
- rational lowering → `Hex.RCF.check_sound` (`HexRCF/Soundness.lean`,
  `cert.check s = true → s.toProp`).
- registered constants (`Tactic.supplied`), linear-atom split →
  `LinearAtoms.check_sound`.
- registered constants, polynomial cells → `PolynomialBuild.check_sound`.
- registered constants, direct containment → no fixed closing lemma. The
  inputs are checked rational enclosures of the coefficients and, unless an
  existential has an explicit equality witness, of its witness, together with
  the hypotheses used by the source's checked alias equivalence. A registered
  constant's enclosure comes from its registration's `containment : ∀ δ, 0 <
  δ → Contains (approximation δ) subject`. Each leaf is closed by `norm_num`,
  followed by `nlinarith` on any remaining subgoals, over these facts. An
  existential is closed by `Exists.intro` at the selected witness, applied to
  the proof of the instantiated body. The
  kernel checks these proofs like any other proof term.
- registered constants, reduced target → the closing lemma of the path that
  closes the reduced target. When the registered-constant handler fails on
  the original target with a failure that admits a retry, and no shared
  enclosure is pending, it tries three
  reductions of that same target in turn, and the first that proves it ends
  the search. `reduceRational` replaces the
  eligible closed algebraic subterms whose value is rational by that value,
  keeping registered subjects, with each equation proved by
  the exact frontend (`AlgebraicBounds.rational?`); the result is proved by the
  registered-constant handler again. The other two each call
  `Relations.reduceLimit?`, one normalizing and one completing squares or
  quartics, and skip a target whose rewrite could remove a divisor other
  than a nonzero rational literal that is no registered subject;
  `solveReduced` proves the rewritten target with the
  registered-constant handler or, when that declines, with
  `Hex.RCF.proveRationalGoal`, `CommonTactic.handle` and `Tactic.handle`, in
  that order. A reduced target can therefore close by direct containment. The
  proof is transported back along the rewrite.
- separation of a closed comparison (front end) → for each half, the path
  above that `Hex.RCF.proveGoal` selects for that half, which may be direct
  containment. `Purify.Standard.lt_trans` composes the halves into a strict
  comparison, and for a non-strict comparison or a disequality
  `Purify.Standard.le_of_lt`, `ne_of_lt` or `ne_of_gt` concludes the goal.

`HexRealCoefficients.Tactic` registers no handler. The supported import
surfaces are `HexRealCoefficients.Basic` and `HexRealCoefficients`, and both
register `CommonTactic.dispatch`. When its common-field frontend declines
before preparing the target, it calls `Tactic.handle`; when it declines after a
successful preparation, it calls `Tactic.proveSource` on the prepared source;
an unsupported preparation declines.

A refutation on the selected-root path closes on
`FieldBuild.Result.forall_formula` or `FieldBuild.Result.exists_formula`
(`HexRealCoefficients/FieldIndex.lean`).

There is no single theorem because the paths replay different certificates
over different carriers. These are a common number field with authenticated
coordinates, the field of one selected root, rational enclosures of
registered constants, and the rational certificates of `HexRCF`. Each
handler's frontend (reification, purification and coordinate transport) is a
metaprogram, and the `rcf` dispatcher checks its assembled proof against the
original goal in the kernel. The end-to-end post-condition of the handlers is
that a goal they close is true. The kernel enforces it: the dispatcher checks
each proof a handler returns against its target, as in
[hex-real-tactic](../../HexRealTactic/SPEC/hex-real-tactic.md#headline-correctness-theorem).

Supporting lemmas on the common-field path are
`CommonPresentation.checkPolynomials_sound`,
`CommonPresentation.generator_eval`, `Field.literalRep_mk`,
`Field.literalRep_real`, `FieldCells.checkIndex_eq`,
`FieldCells.signs_checked`, `FieldCells.specialize`,
`FieldQuery.cachedIndex_eq`, and `SquareRoot.selected` and
`RationalRoot.selected` for the selected roots. The specialization of a
polynomial at an authenticated real map evaluates by
`RepresentationSpecialize.polynomial_eval`.

Outside the `rcf` paths, the nested exporter of the
[tower samples](#tower-samples), which no handler reaches, has a completeness
theorem, `Hex.RealClosure.Tower.Live.Collection.realizeClaimsWith`
(`adapters/HexRealClosureTheory/SampleExport.lean`). Its inputs are a
collection, a lawful shared model of it, the final context's packings, and
successful native checks of the final-context claims and of each owner's
claims. It concludes that one reader satisfies the laws of
`Collection.realizeReplayWith` for the obligations the checker reached, that
the final-context claims hold at that reader, and that each owner's claims hold
at the reader pulled back through that owner's retained inclusion.
`Collection.realizeClaims` and `Collection.realizeReconciledClaims` specialize
it to an actual ordered or reconciled gather, building the model from the
successful gather.

The scan in `reports/bench-results/hex-real-coefficients-headline-scan/`
records which of these theorems occur in the types and values of sample
proofs and of the auxiliary declarations they reach; the attribution
of each to a proof step rests on the source cited above.

## Coefficient grammar

```text
c ::= rational literal | a.toReal | Real.sqrt c | c ^ (1 / n : ℝ)
    | registered closed constant
    | -c | c + c | c - c | c * c | c ^ n | c⁻¹ | c / c
a ::= Selected.real p s …
    | RealAlgebraicNumber.ofAlgebraic (AlgebraicNumber.ofNormalized p … rep …) h
    | field value of a selected generator g
```

Here `a` is a closed `Hex.RealAlgebraicNumber` in one of three constructor
forms, each of which shows the kernel a defining polynomial and an isolating
square: a selected root `Selected.real p s …`; a normalized algebraic number
`RealAlgebraicNumber.ofAlgebraic (AlgebraicNumber.ofNormalized …) h`; or a
value of the field of such a generator `g`, written `Selected.field …`,
`Coefficients.ofField g v`, or `RealAlgebraicNumber.ofAlgebraic
(QAdjoin.toAlgebraicNumber g.toAlgebraic v) h`. These forms may be reached by
unfolding definitions. An opaque `a : RealAlgebraicNumber`, such as a variable
or an axiom, gives the kernel no polynomial to check and is refused.

The exponent of `c ^ (1 / n : ℝ)` is admitted closed
rational arithmetic whose checked value is the reciprocal of a positive integer `n`
within the root-degree guard (`Coefficients.rootDegree`), so `1 / 6 + 1 / 6`
reads as `n = 3`. That exponent's type is `ℝ` up to reducible unfolding
(`isRealExponent`): an exponent of type `R` under `abbrev R := ℝ` is admitted as
a real exponent. An exponent whose type is only definitionally `ℝ`, such as
`id ℝ` or an ordinary `def` equal to `ℝ`, is declined by source preparation.
Enclosure dispatch still classifies such a power as a real power
(`RationalRoot.isRealPower` tests definitional equality), so it goes through
the bounded root recognition and never reaches the unbounded rational
fallback. The exponent `n` of `c ^ n` is a natural literal, under the
standard real power instance, whose type is `ℕ` up to reducible unfolding
(`isNatExponent`): an exponent of type `Count` under `abbrev Count := ℕ` is
admitted, and one whose type is an ordinary, not reducible, `def` equal to `ℕ`
is declined. Its value is
read only when the numeral reduces to it (`natExponent?`), so a numeral whose
`OfNat` instance has another value is declined too. A local
hypothesis `h : y = c` with `c` closed lets `y` stand for `c`. A coefficient
may divide a polynomial in `x`. Division by anything containing `x` and real
powers of `x` remain unsupported.

Every division in the source, including one later cancelled or multiplied by
zero, gives a guard `c ≠ 0` that must be proved before the goal is accepted.
A zero divisor is refused (`rcf: original closed divisor is zero`, with a hint to
rewrite it with `div_zero` or `inv_zero`) even though
Lean's division is total. The refusal is this component's, and the univariate
method's only: the later methods of the `rcf` front end run under Lean's total
division, directly or after purification, so one of them may prove the goal, and
the refusal is reported only when every method fails. A divisor is known to be zero when its
rational value is zero, when its exact algebraic value is zero, or when it is
zero as a ring identity in its atoms (`π - (π + 1) + 1`); a divisor whose
supplied bounds never exclude zero is otherwise unresolved. A divisor that is a
rational literal (a numeral, a decimal literal, a cast to `ℝ` of a natural,
integer or rational term built from numerals, negation and division, or the
negation of one) has its guard decided exactly, even when a provider is registered for the literal; the provider's
claim is still frozen. No inverse is silently cleared from an inequality.

## Frontend

`Reify.prepare` uses the shared reifier of
[hex-real-formula](../../HexRealFormula/SPEC/hex-real-formula.md). After
constructor lowering, a quotient `a / b` that is not closed is rewritten
syntactically: to `a * b⁻¹` when `b` contains a named source (a registered
subject, `a.toReal`, `Real.sqrt`, a real power, `Real.pi` or `Real.exp`), and
to `a * (1 / b)` otherwise; a closed quotient keeps its division head, and
its operands may be normalized (`1 / (2 : ℝ)⁻¹` becomes `1 / (1 / 2)`). Coordinate
collection then abstracts each maximal closed term that syntactically contains
a named source as one parameter, including any quotient inside it, so
`π + 1 / 2`, `Real.sqrt 2 + Real.sqrt 3` and `(4 - Real.pi)⁻¹` are single
coordinates, and so is `Real.sqrt 4` although its value is rational; rational
arithmetic outside those coordinates stays with the shared reifier, and a closed rational inverse `c⁻¹` there is
read as the rational division `1 / c` after its guard is inventoried. When these coordinates fail, the registered-constant handler (see
[Registered closed constants](#registered-closed-constants)) retries once with
*shared* registered subjects split, so every goal the maximal coordinates prove
keeps that proof. A shared subject is an occurrence of a registered subject
that is reachable, through `+`, `-`, `*`, negation and literal natural
powers within the uninterruptible-evaluation exponent guard (64), from two or more of those maximal
subterms. Reachability stops at a whole registered subject and at every other
operation, such as a root or an inverse; occurrences are compared
syntactically, as coordinates are substituted. Every maximal subterm that
reaches a shared occurrence is split through those ring operations, and the
closed subterms this splitting reaches become the parameters. In
`x ^ 2 - 2 * π * x + π ^ 2` the parameters are just `π`, so `2 * π` and `π ^ 2`
are polynomials in one coordinate and identities between them are exact. In
`x ^ 2 = π + √2` the subject `π` is not shared and `π + √2` remains one
coordinate; splitting it would only add a variable to the cell construction. A
registered subject is matched whole and never split, so its own provider is
used; in particular a registered power beyond the exponent guard, such as
`(Real.sin 1) ^ 65`, stays one coordinate. A maximal subterm that reaches no
shared occurrence, such as a purely algebraic coefficient, is never split.
Splitting loses the bounds of the whole subterms (`(late - 3) ^ 2 + 1` encloses
more tightly than its expansion), which is why it is only a fallback; the
algebraic handler `CommonTactic.dispatch` never splits. The result is a `RealFormula.Prenex` sentence with parameters
ordered before the bound variable, the fixed valuation `ρ` of the parameters,
the ordered divisor guards, and a kernel proof of
`Prenex.toProp formula ρ ↔ goal`. Bounded domains become the guard atoms
`a < x ∧ x ≤ b`, so they enter the carrier like any other atom.

## Algebraic coefficients

The common-field frontend of `CommonTactic.dispatch` (`CommonTactic.lean`)
proceeds as follows.

1. **Authenticate each generator** as a selected real root: a defining
   polynomial with an isolating square whose replay fixes one embedding. A
   polynomial equation alone does not choose a conjugate. Each final coordinate
   is proved by evaluating its representation at the authenticated
   generators. `Real.sqrt c` and
   `c ^ (1 / n : ℝ)` with `c ≥ 0` are identified with the nonnegative root of
   `X^n - c` from the power equation (`Real.rpow_inv_natCast_pow`) and
   nonnegativity. `Real.sqrt c` of a negative algebraic `c` is `0`
   (`Real.sqrt_eq_zero_of_nonpos`), from a checked nonpositive sign of `c`'s
   selected root; the guards of `c` are kept. For `n > 1`, negative bases of
   `c ^ (1 / n : ℝ)` get no signed-root reading.
2. **Common field.** `QAdjoin.common` proposes one generator and expresses
   each coordinate as a rational polynomial in it. Each coordinate is checked
   against its source value at the selected root.
   `rcf.algebraic.commonDegree` (default 64) bounds the product of the distinct
   generator degrees before this search, and a decline names that option.
   Coefficient interpretation keeps four *uninterruptible-evaluation guards*
   (`Hex.RCF.RealCoefficients.EvalGuard`). Each ends the algebraic attempt with a
   resource diagnostic naming the guard, as for `(2 : ℝ) ^ (1 / 1000000 : ℝ)`;
   in automatic mode the umbrella `rcf` can then try another enabled,
   applicable method:
   - a natural-power exponent or root degree above 64, in the source's real
     syntax and in rational and `RealAlgebraicNumber` interpretation, checked
     before this library evaluates the base: there `norm_num`, the shared
     reifier and compiled interpretation compute the power in one step, and a
     base such as `Real.sqrt 4` evaluates rationally. The shared reifier's
     scalar recognizer runs `norm_num` on a closed coefficient before this
     check, bounded only by its own closed-literal guard, which does not model
     every head ([#12032](https://github.com/kim-em/hex-dev/issues/12032)). A power of a field element, in a
     `QAdjoin` payload or a carrier power `(g ^ n).toReal`, has no exponent
     cap: binary powering bounds every square and product by the bits and
     field-work guards below and polls for heartbeats at every halving of the
     exponent and before each product. These guards and polls cover the field
     operations the interpreter compiles. A payload leaf it does not
     decompose (an opaque constant, a power with a non-literal exponent, a
     coordinate list under `QAdjoin.ofCoeffs`) runs native code under the
     `Hex.EvalLimit` of the field-work guard below, and its value is bounded by
     the coordinate bit check after evaluation. The enclosure route bounds
     the payload in this guarded pass, then evaluates the original expression
     natively and uses that result directly
     ([#12055](https://github.com/kim-em/hex-dev/issues/12055));
   - a coefficient tree of more than 100000 nodes;
   - a computed value above 262144 numerator and denominator bits: every
     operand and result of fixed-field compilation, of a `QAdjoin` payload of
     `Coefficients.ofField` or `Selected.field` (whose subterms other than field
     arithmetic are evaluated as written and bounded once computed); a finite
     enclosure's endpoints and interval products have the larger limit 2^24,
     since exact interval powers of a constant's enclosure exceed 262144 bits
     in goals that prove; closed rational
     arithmetic is bounded before evaluation by the reifier's literal-power
     guard and coefficient-bit budget;
   - a fixed-field product or inverse whose worst-case bound, from its
     operands and the defining polynomial, exceeds 2^23 bits. The evaluation
     of a payload leaf as written (`FieldRuntime.evalRatPoly`) runs under a
     `Hex.EvalLimit` with this bound, the elaboration's heartbeat limit and its
     cancellation token, so the powers and inverses inside the leaf are bounded
     and poll too, and a leaf whose definition computes `(1 + γ) ^ (10 ^ 9)`
     declines. A stop by heartbeats or cancellation is rethrown as such. The
     other evaluators run library constructions of bounded values and are not
     limited. The tactic never uses a stopped evaluation's value; the code the
     leaf runs sees the substitute a refused operation returns
     (`PolyQuot.substitute`, or `0` for a power of `0`), as `Hex.EvalLimit`
     describes.

   They are not `Hex.Reflect` budget
   dimensions: compiled `RealAlgebraicNumber` evaluation performs one `natPow`,
   root or `mul` as a single pure step that neither heartbeats nor cancellation
   can stop, so without them such a coefficient runs past `maxHeartbeats`.
   Interruptible evaluation would remove them (issue #11407).
3. **Specialize** each atom to a polynomial over the field, with a proved
   evaluation law (`RepresentationSpecialize.polynomial`). Its body adds one
   dense monomial per term, Θ(T·D) coefficient operations for T terms of
   degree D where accumulation by exponent takes O(T+D); it is kept because the
   kernel evaluates it in the cell replay (`FieldCells.checkIndex`), its
   accumulation of terms uses only `+` and `0` on the field representation,
   and the definition assumes no algebraic laws (issue #12449).
4. **Finite cell certificate.** Build a squarefree carrier over the field,
   isolate its real roots with Sturm–Tarski queries at dyadic endpoints, and
   record every atom's sign at every root and at a dyadic sample of every
   sector. The search decides field-element signs by prepared Sturm–Tarski
   queries on the authenticated generator interval. Each entry of the
   replayed sign table carries exact Horner evidence on that interval where it
   resolves the sign and a full query otherwise; the shared generator interval
   takes at most `rcf.algebraic.signRefinements` checked refinement steps, and
   the producer keeps the final refined interval only when its table has fewer
   full queries than the original. When the direct isolation
   proposal fails, or replay rejects it, fixed-field carrier-root enclosures
   are tried at precisions of 1, 2, 4, … bits, `rcf.algebraic.maxDoublings`
   attempts at first and twice as many after each exhausted attempt.
   `rcf.algebraic.directDepth` (default 256) bounds the bisection depth of
   the direct isolation proposal (`FieldIsolate.propose?`) on the fixed-field
   path, and of root isolation in polynomial cell construction over
   registered-constant bounds; the carrier-root enclosure fallback does not
   use it. An exhausted search of `Environment.proveReplay` names it together
   with `maxDoublings`; on an exhausted attempt the tactic's fixed-field
   search instead retries with twice the budget (one when the budget is zero),
   and polynomial cell construction reports unresolved root isolation without
   naming it. No
   known input reaches the rejected-proposal fallback; it remains because
   replay's acceptance of the intervals `FieldIsolate.propose?` emits is
   unproved.
5. **Replay.** On the common-field route the kernel decides
   `FieldCells.checkIndex`, which `checkIndex_eq` rewrites to
   `FieldCells.check … = true`, and decides that the fold over the cells is
   `some true`; the forward direction of `FieldCells.forall_formula` or
   `FieldCells.exists_formula` turns this into
   `∀ x, formula.toProp (valuation x)` or `∃ x, …` at the authenticated real
   values, and the frontend equivalence gives the goal. On the single-generator
   route (`Tactic.proveSource`, which `CommonTactic.dispatch` calls for one bare
   selected-root coordinate, and `Environment.prove`, both through
   `FieldLiteral.proveRefining`) the kernel decides
   `FieldBuild.Result.checkForallIndex` or `checkExistsIndex` instead
   (`checkForallIndex_eq`, `checkExistsIndex_eq`), and `FieldBuild.Result.checkForall_sound` or its
   existential form gives the sentence. `Environment.proveReplay`, which the
   tactic does not call, decides `Replay.check … = .ok true` and applies
   `Replay.check_sound`.

A false verdict on this fixed-field route (`rcf: the universal sentence is false
on the prepared cells`, or its existential form) is reported only after the
kernel has checked its refutation from the same frozen certificate: the
evidence check and `¬ (fold = some true)` are decided in the kernel and
composed with `FieldCells.forall_formula` / `exists_formula`, or on the
single-generator route with `FieldBuild.Result.forall_formula` /
`exists_formula` (`FiniteLiteral.refute`, `FieldLiteral.throwRefuted`). If
that replay fails or exhausts a fresh allowance, the diagnostic is
`rcf: the … sentence may be false on the prepared cells, but its refutation
was not replayed`, which is not a verdict, so dispatch treats it as an ordinary
failure. Interruption, exhaustion of the caller's heartbeats and a failed
invariant propagate.

The checker validates polynomial identities, signs and nonzero leading
coefficients at the selected generator. It does not need irreducibility of the
common defining polynomial: a native field instance is used only to produce
the candidate. `Coefficients.prepare` returns the authenticated coordinates;
their `build` produces a frozen certificate for either verdict, and `check`
revalidates the source and divisor guards before replaying it, so a false
certificate stays a diagnostic. The fixed-field API
(`Coefficients.prepareField`, `Replay.check`, `Replay.check_sound`), which
requires common-polynomial irreducibility, and the packet interfaces of
[`HexRealCoefficientsSamples`](#tower-samples) expose checks to callers that
build certificates themselves: `CellReplay` and `CompleteReplay` check the
full cell decomposition, while `SectionReplay` checks one selected algebraic
section and `PointReplay` one supplied point,
so their accepted results give a witness or a counterexample at that section
or point. These interfaces check nonvanishing of the supplied guard list; the
caller inventories the original divisors and authenticates the supplied values
against them.

```lean
example : ∀ x : ℝ, x ^ 2 + (5 / 3 : ℝ) ^ (1 / 4 : ℝ) > 0 := by rcf
example : ∃ x : ℝ, x = Real.sqrt (3 + Real.sqrt 2) ∧ 2 < x ∧ x < 3 := by rcf
-- α: a selected real quartic root near 1.355 (conformance/HexRCF/FiniteDefault.lean)
example : ∀ x : ℝ,
    x ^ 2 - (α.toReal + Real.sqrt 2) * x + α.toReal * Real.sqrt 2 < 0 →
      1 < x ∧ x < 2 := by rcf
```

These need raised `maxHeartbeats` and `maxRecDepth`, recorded with each
example in the manual.

For algebraic coefficients the procedure is complete: exact arithmetic, signs
and root isolation over a real number field decide every sentence of the
fragment. `CommonPrepare.complete` proves this for the code the tactic runs.
`CommonPrepare.prepare` takes the common field of the deduplicated anchors
(a single anchor is its own generator), writes each leaf in it and checks the
source presentation; `FieldProgram.run` evaluates the closed arithmetic, with
the guarded steps `FieldCompile` uses; and `Common.input` checks the original
divisors. The theorem shows that these succeed and that, for every large enough
doubling budget, `FieldBuild.produceWithin` returns evidence that
`FieldCells.check` accepts, with the verdict of the source sentence, true or
false. Its hypotheses are:

- every leaf's source polynomial and square select its anchor
  (`CommonPrepare.Leaf.Selects`, which `CommonPrepare.selects_self` proves
  when they are the anchor's own polynomial and stored square; the core checks
  the presentation and declines with `rcf: common-field source presentation
  rejected` otherwise, so completeness covers only plans whose source data
  select their anchors; discharging it for the `approxBall` alias squares of
  radical and rational-root sources is
  [#11985](https://github.com/kim-em/hex-dev/issues/11985));
- no division in the source and no original divisor has value zero;
- the evaluation limits cover the program's need (`FieldProgram.need`,
  computed from the unguarded values).

`FieldBuild.produceWithin_decides`, which `CommonPrepare.complete` uses, is the
bounded producer's part (acceptance and verdict), and the
tactic retries an exhausted attempt with twice the `rcf.algebraic.maxDoublings`
budget, checking heartbeats between attempts, so budget exhaustion does not
end the search: it ends with a certificate, when heartbeats run out, and the
error then names the heartbeat limit, or at a named limit (a field operation
above 2^23 bits, or more sign keys than `rcf.algebraic.maxSignKeys`). The tactic runs one attempt of
`FieldBuild.produceWithin` in two native stages
(`FieldBuild.produceWithin_eq_cellsWithin`): `FieldBuild.cellsWithin`
(specialization, the carrier product and its radical, isolation, the atom
chains and the sign keys) and `FieldBuild.Cells.finish` (the sign table). Both
run under `FieldLimit.limited`, so their fixed-field powers and inverses poll
heartbeats and cancellation and are bounded by the field-operation limit; their
other work polls nothing and counts few heartbeats (the counter counts small
allocations). A refused field operation returns a substitute, the stage runs on until
it returns, and its value is discarded. Building the sign table and
checking keys against it compare each key with the table's entries, so between
the stages, and before each check of keys against a table in production, the
number of sign keys is compared with `rcf.algebraic.maxSignKeys` (default 32768): above it the
method stops with `the fixed-field certificate needs K sign keys at <stage>,
above rcf.algebraic.maxSignKeys (L)`, naming the option. The cell stage's work
outside its guarded powers and inverses has no named limit, so `maxHeartbeats`
cannot stop a cell stage that runs long. This is
a known gap, tracked in
[#12448](https://github.com/kim-em/hex-dev/issues/12448). The degree cap
`rcf.algebraic.commonDegree` is checked when the leaves are authenticated,
before the core runs. Completeness stops at native acceptance: kernel replay
of the quoted evidence, including its heartbeat and recursion-depth limits, is
not covered. `Replay.buildCellsTotal_spec` proves the same for prepared
exact-field input with the unbounded producer `FieldCells.produce`, and
`Replay.buildTotal_spec` (with `Replay.buildTotal_checked`) for
`Replay.buildTotal`, which runs `FieldBuild.produce`. The prepared-coordinate
entry points `Coordinates.buildTotal`, `Coordinates.proveTotal` and
`Environment.proveTotalReplay` call these unbounded producers as one native
step: they check for interruption only before and after it, so heartbeats do
not bound them. The tactic does not use them. `Environment.proveReplay` likewise
runs `Replay.build`, and so `produceWithin`, as one step, without the sign-key
limit, and supplied frozen evidence is checked without it.

Besides Lean's heartbeat and recursion-depth limits, the tactic may
therefore fail with a resource diagnostic on a true sentence only through
these fixed, named limits, each of which bounds one
uninterruptible native step (the work of a fixed-field production attempt's cell
stage outside its guarded powers and inverses is not yet bounded by such a limit; see
[#12448](https://github.com/kim-em/hex-dev/issues/12448)): the degree cap above,
the sign-key count `rcf.algebraic.maxSignKeys` above, and the evaluation guards
of step 2 (a source or rational exponent above 64, a tree above 100000 nodes,
a value above 262144 bits, a field product or inverse above 2^23 bits), and
the shared reifier's own limits: 20000 formula nodes after biconditional
expansion (`formulaNodesName`), closed literal values above 2^18 bits
(`closedName`), reflected coefficients above 16384 unreduced bits (`rawName`)
and parsed polynomial products whose operands' cleared coefficients total more
than 4096 bits (`coefficientName`). Interruptible evaluation
would lift the guards ([#11407](https://github.com/kim-em/hex-dev/issues/11407)).
A closed natural power with literal exponent 0 is rewritten to `1` by
`pow_zero` when the source is lowered, before leaves are collected, so its
base is neither authenticated nor evaluated, unless the base contains a
registered subject, which stays for the handler that encloses it. The source
preflight, which runs before lowering, bounds such a base as written; in guarded `QAdjoin` payload
evaluation such a power is `1` without evaluating its base, except on the
enclosure route, which evaluates the payload natively again and so bounds the
base first. The shared reifier's closed-literal
guard still bounds such a base as written, because its scalar recognizer runs
`norm_num` on the unlowered coefficient and `norm_num` evaluates the base of
`b ^ 0`. A field power with exponent 1 or
base 0 or 1 is read off without powering. The base's original divisors were
inventoried before lowering and are still checked, before any coefficient is
compiled.

The tower route of [`HexRealCoefficientsSamples`](#tower-samples) has its own
completeness theorem, `AlgebraicCells.build_complete`, for the cells of a
real-closure tower; `rcf` does not use it.

## Registered closed constants

A transcendental constant such as `Real.pi` or `Real.exp 1` is supported
through a caller registration, which pairs the exact real with a procedure
producing rational enclosures and a proof that every enclosure contains it:

```lean
structure Registration (subject : ℝ) where
  version : Nat
  approximation : Rat → Bounds
  containment : ∀ δ, 0 < δ → Contains (approximation δ) subject
```

`@[rcf_constant]` is a global attribute that registers a monomorphic declaration
of this type for a closed `subject`.
In `hex-dev`, `HexRealCoefficients.Pi` registers `Real.pi`. Its enclosures are
intended to have width at most any positive request `δ`, so that they refine past
any rational other than `π`. This width bound is not yet a theorem: `Pi.lean`
proves containment only, and the bound is tracked in
[#12450](https://github.com/kim-em/hex-dev/issues/12450); the tactic itself requests only its fixed ladder down to `2⁻⁶⁴`, which
already passes Mathlib's twenty-digit bounds. For `δ ≥ 2⁻⁶⁰` it returns Mathlib's twenty-digit bounds (`Real.pi_gt_d20`,
`Real.pi_lt_d20`). Finer requests use Machin's formula
`π = 16 arctan (1/5) - 4 arctan (1/239)`: partial sums of the alternating series
of each `arctan` with an even and an odd number of terms enclose it, rounded
outward to decimals; the request sets the number of terms. Import it to use
`π` (in a `module`, also `meta import` it); the `HexRealCoefficients` umbrella
imports it. `HexRealCoefficients.Basic` does not, so a caller that registers its
own `π` imports `HexRealCoefficients.Basic`, since a second registration would be
a rejected duplicate. Hex supplies no other providers.
When the registered handler `Tactic.supplied` would finally decline, it is the
last registered `@[rcf_handler]`, and the target contains a closed term `e` of
type ℝ, reached through interpreted operations, whose head is not interpreted and
which no registration matches, such as `Real.log 2`, it fails instead with
`rcf: unregistered constant e; register it with @[rcf_constant]`, naming the first
such term; otherwise it declines. An admitted `Real.pi` or `Real.exp 1` without a
registration fails with the same message.
`conformance/HexRCF/NamedConstants.lean` registers `Real.pi` and `Real.exp 1`
with coarse bounds of its own. The tactic evaluates the
procedure, freezes the enclosures as literals, and the kernel checks that the
procedure returns each literal and the containment proofs at those literals. The certificate binds each used
registration's subject and version, and the request `δ` it was built at;
`Finite.check` replays it at that request.

Whole registered subjects are matched first. A root or reciprocal real power
whose syntax passes rational-root admission and which the rational coefficient
recognizer (`recognizeCoefficient`) reads as a rational, such as `√(1/9)` or
`(8 : ℝ) ^ (1 / 3 : ℝ)`, is enclosed by that exact singleton, and its
containment proof uses no provider. Any other square root `√q` of a rational
`q` is rounded outward from the exact radicand by monotonicity
(`Contains.sqrt`), on the dyadic grid of the request, so its proof checks two
rational side conditions for the rounded endpoints. On both paths the claims of
providers registered for matching subterms are still frozen as observations. A
root over a general algebraic base is authenticated by the exact frontend
below, which gives a strict interval even when its value is rational. Any other supported closed algebraic leaf, such as
`√(3 + √2)` or `2 ^ (1 / 3)`, has its enclosure proved by the bounded exact
frontend (`AlgebraicBounds.enclose`); the enclosure of an arithmetic expression of such
leaves, such as `√2 + √3`, is generally composed from theirs by interval
arithmetic, and a subtraction of matching operands
(`Registration.sameSubject`), such as `√2 - √2`, is the zero singleton
(`sub_self`).
Source divisors inside a radicand remain guards of the original sentence, so
`√(2 + 0 / (1 - 1))` is rejected as a zero divisor. The handler proves
each such enclosure once per goal, at the finest request, and shares it with
every provider request, pass and reduced target. It is proved outside the
attempts' transactions, so its proof auxiliaries survive their restores: an
attempt that meets an algebraic coefficient without an enclosure fails, the
handler proves the enclosure and runs the attempts again. If the finest
enclosure fails, each attempt encloses that coefficient at its own request.

The handler retries or falls back only on a failure of a provider request: an
unresolved sign or guard (including supplied bounds that do not separate a divisor
from zero), a failed proof search, construction or replay, the maximum recursion
depth, a repeated root or the remainder-chain work limit, each marked where it
arises. Every other exception stands. A divisor's enclosure failure, or bounds that
do not separate it from zero, returns to the handler only after the exact zero check,
so a divisor that is exactly zero is refused as a zero divisor, finally, rather than
retried. A failed validation or
invariant of a proof or certificate is marked too (`Hex.RCF.invariantTag`), so it
stands even when it arises inside a step whose other failures are retried, and so
does one of the rational solver on a reduced target.

Every stage of the handler shares the caller's heartbeat counter: the `rcf`
method gives the handler one allowance, and the handler resets it nowhere. So
exhaustion of that counter propagates at once with its own error and is retried
nowhere, since every later request, stage or reduced target would exhaust it too.
Every catch that retries, falls back or replaces an error first polls the
counter, and the reduced-target retries poll it after each retry, so the outcome
does not depend on how an inner step wrapped the timeout. The reported failure then
names heartbeats: it is the counter's timeout, or the original failure with the note
`rcf: a reduced-target retry ran out of heartbeats` or
`rcf: the registered-constant handler ran out of heartbeats`. Lean's own fresh
allowances, instance synthesis (`synthInstance.maxHeartbeats`) and the kernel's
check of a declaration, end only their step, and Lean reports their timeout as an
ordinary error (`failed to synthesize` around the timeout, or
`(kernel) deterministic timeout`). With the counter unexhausted, such a timeout in
a search or replay step of a request, or in the replay of a verdict, fails the
request. The maximum recursion depth, Lean's or the kernel's
(`(kernel) deep recursion detected`), is an ordinary failure of the step it stops,
retried where that step is. When it stopped a provider request, a shared enclosure
or a reduced-target retry and no later step proves the goal, the reported failure
names it, with the note `rcf: a provider request reached the maximum recursion depth`,
`rcf: a shared algebraic enclosure reached the maximum recursion depth` or
`rcf: a reduced-target retry reached the maximum recursion depth` unless the
failure already does.

When every provider request fails on the original target, the handler tries a
reduced target once. Every other outcome stands: a final verdict (a replayed
false verdict or a zero divisor), a decline, a returned failure (source
admission, budget, unregistered constant) and any other exception, such as an
elaboration or kernel error. The reduced target replaces each closed algebraic
subterm whose minimal polynomial is linear by its rational value (`AlgebraicBounds.rational?`),
with the equality proved by the exact algebraic frontend and the proof
transported back.

A candidate subterm contains no registered subject and no divisor other than a
nonzero rational literal that is no registered subject, counting real-algebraic carrier divisions as source admission
does. The search descends through ring operations and through subterms
containing registered subjects. A division node is kept and searched only
through its numerator; an inverse is a leaf. The search stops at whole
registered subjects and at every other leaf, and otherwise takes the outermost
candidate. Apart from rational literals, whose guards the original pass decides
exactly, every original divisor survives in the reduced target and keeps its
guard. This includes a divisor inside a whole registered subject that the
reduction exposes: source admission inventories both field and carrier
divisions inside registered subjects.

So in `π * (√2 * √2 - 2)` and `(√2 * √3 - √6) * π` the algebraic factor is
exactly zero rather than enclosed.

If that reduced target also fails, or no subterm qualifies, the handler tries
the coefficients of each comparison (`Relations.reduce?`). A comparison `a ⋈ b`
without the bound variable of an inner binder is collected as the polynomial
`a - b` in the quantified variable and the registered subjects (and other closed
non-algebraic terms, such as `Real.sin 1`), with closed algebraic expressions in
the exact frontend's syntax (`Registration.exactSyntax`) as coefficients. A
closed leaf containing a registered subject, other than the whole subject
itself, is an opaque atom. Rational recognition runs before that rule, so it
applies only when rational recognition fails or the term divides by or inverts
a registered subject: with `4` registered, `√4` is collected as the rational `2`, while
`Real.sqrt (16 / 4)` is an opaque atom so that its divisor guard is kept, and with
`Real.pi` registered, `Real.sin Real.pi` is an opaque atom. A closed term
containing a real power is an
algebraic coefficient only when the exact frontend's value of each such base is
computed and is nonnegative (`AlgebraicBounds.nonnegative?`, a decision aid
without a proof); otherwise, as for `(-√2) ^ (1 / 2 : ℝ)`, or when that
computation fails, as for the base `Real.sqrt 0`, the term is an opaque atom.
Opaque atoms may
still cancel formally. The bit guard of rational recognition applies to every
collected subterm and is an error, not a decline; a comparison whose difference
exceeds its tree-size guard, or whose `ring` replay would receive a synthesized
operand that exceeds it, is not rewritten, since `ring` replay walks its
operands as trees. Exact-syntax classification evaluates a literal or root
degree only when the bit bound models every head in it. In collection, ring
operations, natural powers with literal exponents (of type `ℕ` up to reducible
unfolding, under the standard real power instance) and division by nonzero
rational literals are expanded, and whole registered subjects are matched before
descending. Collection declines a comparison beyond its bounds: more than
`Relations.maxTerms` (512) terms in a collected polynomial, or more than that many
term pairs in a product of two collected operands before it is expanded, a natural
power or a monomial of total degree (algebraic leaves
included) above `Relations.maxExponent` (64), or a rational coefficient whose size,
`Nat.log2` of its numerator's absolute value plus that of its denominator, is above
`Relations.maxBits` (4096). Each coefficient with a rational exact
value (`AlgebraicBounds.rational?`) is replaced by it and zero terms are
dropped; the comparison becomes the reduced collected sum compared with
zero, whose equality to `a - b` is proved by ring normalization and the exact
frontend's coefficient equalities. Only comparisons where some coefficient was
replaced are rewritten, and a target with an original divisor other than a
nonzero rational literal that is no registered subject (counting carrier
divisions as above) is not rewritten, nor is a comparison dividing by a
registered subject, even one that is a rational literal, so no guard is removed. The
providers of the original target are validated first, so a registration error
stands even when the reduced target has no registered subject. This uses relations of the algebraic field that only
appear after polynomial arithmetic, such as `√2 · √2 = 2` in
`π · √2 · √2 - 2 · π` and `√2 · √3 = √6` in `π · √2 · √3 - π · √6`. A reduced
target without registered subjects goes to the exact frontend. Each reduced
target is equal to the original (the rewrite is a proved equality of
propositions), so a final verdict of this handler on a reduced target (a
replayed false verdict or a zero divisor) is final for the original and is
reported. On a reduced target without registered subjects the rational solver, then
`CommonTactic.handle`, then `Tactic.handle` are tried. An exact solver's ordinary
failure, its refutations included (such as
`rcf: the universal sentence is false on the prepared cells`), is discarded while a
later solver or reduced target, or a round over deferred enclosures, can still run.
The failure of `Tactic.handle` on the last reduced target (the completed squares),
with no enclosure deferred, its exception or its `.failed` message, is reported
instead of the original failure, with the note of each earlier step that reached the
maximum recursion depth. An
interruption, heartbeat exhaustion, the maximum recursion depth and a failed
validation or invariant always propagate. Otherwise, if every
reduced target fails, the original failure is reported, so every goal the
original target proves is still proved. A retry that exhausts the heartbeat counter
or reaches the maximum recursion depth adds its note (see above), and an error of a
retry other than a request failure, such as a failed validation, stands. When a
collection bound declined a comparison, a line of the reported failure names the
first such bound with its value, as in `the coefficient rewrite was declined:
collected terms (Relations.maxTerms) exceeded: limit 512, requested 529`. Only
duplicate registrations are validated on the original: a
provider whose approximation or containment fails is not consulted again, so a
reduced target without its subject can still prove the goal or report a false
verdict.

A relation between coefficients of different monomials is used only through a
completed square. In `x ^ 2 - 2 · √2 · π · x + 2 · π ^ 2 ≥ 0`, a tangent at
`x = √2 · π`, the coefficients `1` and `2` are rational, but the tangent needs
`(√2) ^ 2 = 2` across the coefficient `-2 · √2` of `π · x`. If the coefficient
reduction also fails, the target is tried once more with every comparison
(`≤ < ≥ > = ≠`, under a universal or existential quantifier) whose collected
difference is quadratic in the variable,
`A · x ^ 2 + B · x + C` with `A` a nonzero rational in the collected polynomial
itself (an `x ^ 2` term with another atom declines) and `B`, `C` free of the
variable, rewritten to
`A · (x + β) ^ 2 + R` with `β = B / (2 · A)` and `R = C - A · β ^ 2` collected over
the atoms. The rational coefficients of `R` are reduced as above, and the
comparison is rewritten only when one was. Here `R = (2 - (√2) ^ 2) · π ^ 2` is
exactly zero, so the target becomes `(x + -1 · (√2 · π)) ^ 2 ≥ 0`, where the
closed `β` is one coordinate. The same gates and collection bounds apply, to `β` and `R` as well. A linear
comparison such as an explicit witness `x = √2 · π` has no `x ^ 2` term and is
kept, so it still selects the witness. A comparison that is the whole body
with a zero residue becomes `A · (x + β) ^ 2 ⋈ 0` under the one quantifier; when
that is false (for example `∀ x, … > 0`, `∀ x, … ≠ 0` or `∃ x, … < 0` with
`A > 0`), the cells can refute it, and that replayed false verdict is reported
for the original target. A difference that is quartic in the variable, `A · x ^ 4 + B₃ · x ^ 3 + …`
with `A` a nonzero rational in the collected polynomial, is completed twice:
`A · (x ^ 2 + a · x) ^ 2` with `a = B₃ / (2 · A)` matches the two leading terms,
the quadratic remainder is collected with its rational coefficients reduced,
and it is then completed as above or kept when constant in the variable; a
linear remainder declines. Some coefficient must reduce in one of the two
remainders, and an emitted shift that `ring` proves equal to `a` reuses its
syntax so both squares share one coordinate. So `(x ^ 2 - 2 · √2 · π · x + 2 · π ^ 2) · (x ^ 2 + 1)`
becomes `(x ^ 2 + -1 · (√2 · π) · x) ^ 2 + (x + -1 · (√2 · π)) ^ 2`.
Differences of degree three or above four in the variable are not completed.

The tactic refines the request until the proof settles: it tries `δ = 2⁻⁴, 2⁻⁸,
2⁻¹⁶, 2⁻³², 2⁻⁶⁴` (`Finite.requests`) in turn, preparing, building and checking
a certificate at each, one transaction per request. A request whose frozen
enclosures all equal the previous attempt's is not rebuilt, but refinement
continues, since a provider may improve only at a later request. Unresolved
signs, guards and failed proof searches are retried at the next request. A
false verdict is reported only after the kernel has checked its refutation
(`PolynomialBuild.check_refutes`, `LinearAtoms.check_refutes`) from the frozen
certificate; a verdict whose replay fails the request, including by reaching the maximum
recursion depth, is an ordinary failure and is retried at the next request (on the
disjunction fallback below, after direct containment at the same request; the
quadratic fallback below tries direct containment once, after the last request), and so
is a failed kernel replay of the final certificate check. A replay that reaches
the maximum recursion depth at the last request reports it by name.
A replayed false verdict and an exactly zero original divisor are final, since
finer bounds cannot change them. A cell construction that fails before any
verdict replay (outside the disjunction fallback below, where direct containment
is tried next; on the quadratic fallback, once direct containment fails its request
too without reaching the maximum recursion depth) ends the pass when
the radical of the non-linear atoms has a repeated root at the source
valuation: replay needs a nonzero leading coefficient on every element of the
radical's squarefree chain, so no request can certify those cells, singleton
bounds included. The handler shows the repeated root on the signed remainder
chain of the radical and its derivative at the current bounds: the elements up
to one of positive degree have leading coefficients of known nonzero sign, and
every coefficient of the next element is exactly zero, coefficients already certified zero
by their enclosures are accepted, and the others are shown zero by
`Relations.zero?`, within the collection bounds (beyond them the coefficient is
not shown zero and the pass continues): it groups each such coefficient's terms by
monomials in the non-algebraic atoms, every group's algebraic coefficient must evaluate exactly
to zero, and at least one such group must occur. It builds no proof of that
zero, though its exact evaluation may authenticate a selected-root
representation. Zeros shown only by registered providers, such as singleton bounds, do
not stop the pass, though the same argument would apply. The tangent
`x ^ 2 - 2 * √2 * π * x + 2 * π ^ 2` ends its chain in such a constant (its
`π²` coefficient vanishes through `(√2)² = 2`), so the extended pass, whose
cell route it takes, stops after its first request once direct containment fails its
request there too without reaching the maximum recursion depth; the failure reported for the pass is that
request's. When every request fails with the maximal
coordinates, the whole schedule is repeated once in an *extended pass*: shared
registered subjects are split (see [Frontend](#frontend)), square roots and
reciprocal real powers of registered non-algebraic bases are enclosed, and some universal quadratics
go to cells, as described below. The first pass is exactly the procedure without these
three extensions, so every goal it proves keeps its proof. The extended pass
runs only when one of the extensions applies. When it applies but cannot help,
the failure is reported only after a second request schedule. A false verdict or zero divisor from either pass is
reported at once; otherwise, if the extended pass also fails and the original
target's failure is reported (no reduced target proves the goal or reports its own
failure), the last failure of the first pass is reported, followed by the extended pass's last failure
(`rcf: the extended pass failed: …`) when its message differs.

Enclosures prove strict signs (a positive lower or negative upper bound), and a
zero sign only from a checked zero singleton, such as the root `√(π - 4)` of a
nonpositive radicand bound. An interval that merely contains zero leaves the
sign unresolved, so `π - π` needs an algebraic identity. An undetermined sign never
justifies a false verdict: if the enclosures leave a needed sign undetermined,
the tactic fails, with the diagnostic of the failing route. Registered constants combine with algebraic
coefficients, whose enclosures come from `Contains.sqrt` rounding at each
request or from selected-root replay at the finest request, with a per-request
fallback as above; `∃ x, x ^ 2 = π + √2 ∧ 2 < x ∧ x < 3` needs a
request finer than `2⁻⁴` for `√2`. A square root or reciprocal real power
`c ^ (1 / n : ℝ)` outside the rational-root syntax (`RationalRoot.hasSyntax`),
whose base mentions a registered subject and is outside the exact algebraic
syntax, such as `√π` or `π ^ (1 / 3 : ℝ)`, is a candidate for an interval
enclosure; for a real power, a registered subject outside the exact algebraic
syntax must occur outside the base of a zero natural power such as
`π ^ (0 : ℕ)`, which the exact frontends read as `1`. The
extended pass tries to enclose such a root from the base's bounds by
monotonicity of the root (`Contains.sqrt`, `Contains.rpow`), rounded outward to
a dyadic grid of width at most a quarter of the request, finer when a positive
base bound needs it; identities such as `(√π) ^ 2 = π` are not used. For a real
power, `Coefficients.rootDegree` reads `n` from the exponent, with
`1 ≤ n ≤ 64`, `norm_num` proves the exponent equal to `1 / n`, and the base's
enclosure must have a nonnegative lower bound. If this enclosure fails the
request, the handler tries the algebraic enclosure of the first pass instead; so a negative base such as
`(-π) ^ (1 / 3 : ℝ)` has no enclosure, while a base that is algebraic only after
source lowering keeps its algebraic enclosure. An algebraic enclosure of the
power that the handler already holds is used instead of the root enclosure;
otherwise a successful root enclosure is not compared with the algebraic one, so
for such a base it may be the looser of the two. The claims of providers matched in the exponent are frozen as
observations too. It is a separate coordinate when
coordinate collection reaches it alone; in `√π + 1` the coordinate is the whole
sum, whose enclosure encloses `√π` recursively. As for exact-handler deferral, the goal's syntax
decides, so a registered algebraic alias under a root keeps the exact algebraic
route.

Some producers read an undecided sign as `0`. `PolynomialBuild.buildResult`
and `buildResultM` build the radical's chains, isolation and atom rows this
way; `PolynomialSigns.build?` then re-derives every sign the certificate reads
with `PolynomialBounds.sign?` and fails on an undecided one, and
`PolynomialBuild.check`, which the kernel replays and
`PolynomialBuild.check_sound` proves sound, re-checks the result.
`Finite.repeatedRoot` also reads an undecided sign as `0`; its result only
decides whether the pass retries. In the fixed field, the producer's search
signs are prepared Sturm–Tarski queries (`Field.literalSign`, whose `none`
branch is unreachable for a checked real literal: the generator interval
prepares, `HexSturmTheory.prepare_isSome`, as `Field.literalSign_spec` uses).
`FieldBuild.proposalSign`, the semantic sign these are proved equal to,
falls back to `0` only when the real embedding fails to convert; on a checked
embedding `FieldBuild.canonical_isSome` excludes the fallback and
`FieldBuild.proposalSign_spec` gives the exact sign. `FieldProgram.get` and
`getReal` read an out-of-range operand index as `0` in both the executable and
the real semantics, so operand indices are not validated:
`FieldProgram.value_plain` proves that the unguarded evaluation agrees with the
real one at a real embedding of the root when the leaf values agree, and
`FieldProgram.run_eq` relates the guarded `run` to it when its limits suffice
and no divisor is zero. Three replay lookups also read a missing entry as `0` or as a
caller fallback, and in each the checker rejects the missing case before it can
decide a verdict:
- `QueryReplay.cached` reads a missing sign as `0`, but callers run `covered` on
  every key first, and `FieldQuery.cached_eq` shows that `cached` agrees with
  the recorded sign on every covered key;
- `FieldBuild.Result.finiteSign` reads a missing key as `0`, but `recorded`
  rejects an envelope with a missing sample key before `checkFinite` replays
  it, and `checkFinite_eq` requires every key to be recorded;
- `FieldRootSigns.Table.evidence` returns the caller's fallback certificate for
  an unlisted atom, but `Table.checkWith` rejects a formula atom with no row, and
  `Table.checkRows` binds the complete row inventory (`checkRows_checked`), so
  `FieldRootSigns.Table.query_checkedWith` gives a checked query for every
  formula atom and the fallback is never accepted.

Separately, a coefficient sign missing from the literal sign table makes the
query check fail (`FieldQuery.missing_rejects`).

The emitted theorem rests instead on the preparation's
`valuationProof`, built by `CommonTactic.coordinates`: for each
coordinate `i` it proves `Field.value rep (values i) = source.valuation i`. The
tactic replays the formula at the quoted coordinates, transports the verdict
along that equality to the source valuation, and the `rcf` dispatcher checks
the assembled proof against the original goal in the kernel.
`Coefficients.Coordinates.authenticate` checks the same equality for inputs
supplied through the public preparation API.

```lean
example : ∀ x : ℝ, x ^ 2 > Real.pi - 4 := by rcf
example : ∀ x : ℝ, x ^ 2 + 1 / (4 - Real.pi) > 0 := by rcf   -- proves 4 - π ≠ 0
example : ∃ x : ℝ, x = Real.exp 1 ∧ 2 < x ∧ x < 3 := by rcf
```

These goals need only signs of closed expressions. The existential takes its
witness from the conjunct `x = Real.exp 1`. A goal whose cells depend on the
constant uses the cell construction of the algebraic path with
enclosure-derived coefficient signs: the carrier is the specialized atom
polynomials over the coefficient expressions, repeated roots are removed by
checked root-preserving identities, and every atom sign at every root and
sector sample is recorded and replayed from frozen evidence. The caller
supplies no witness, convergence law or transcendence hypothesis.

An atom whose specialized polynomial is `a * x + b` with rational `a ≠ 0` and
`b`, such as `2 < x`, stays out of the carrier when the goal also has another
atom. Its root `-b / a` is one of a sorted list of rational points, and its
sign on each cell of those points follows from the root's position and the sign
of `a`. The carrier of the remaining atoms is isolated as before, with each
interval bisected until no rational point lies strictly inside it; the check
also requires that every interval lies weakly on one side of every point, in
one merge walk over the intervals and the sorted points that accepts intervals
in ascending order. A real point lies in one cell of each decomposition, and
the replay evaluates the formula on each pair of cells that meet. A second
merge walk lists these pairs, the cells of the common refinement, from left to
right, comparing the next interval's upper endpoint with the next point. If
bisection reaches a carrier root equal to a rational point, no split applies, the
split's base certificate construction returns a failure (a thrown work or
resource error instead follows the enclosing attempt's retry and fallback
rules), or `checkLinear` declines (its native
preflight rejects the certificate or leaves a cell unresolved), the goal uses the
carrier of all atoms; any failure of the split's kernel replay, true or false, is
an ordinary failure, as above.

With `k` carrier roots and `r` rational points the sortedness check compares
adjacent points, and the separation check and the pair enumeration each take
`O(k + r)` steps; the formula is evaluated, reading every atom, on the
`2(k + r) + 1` pairs that meet. On synthetic data with `k = r = 32`, kernel
reduction of the separation check, the sortedness check and the enumeration
took about 43, 14 and 32 ms, against 396, 123 and 2 321 ms for an all-pairs
separation check, `List.Pairwise` and a filter of all `(2k + 1)(2r + 1)` pairs
of cells; at `k = 4` and `r = 8` the three steps took about 15 ms (78 ms
before). These are observations from #11700 (medians of three runs on one core),
not a retained benchmark. A goal of this shape, reconstructed from the description
since the goal of #11700 is not recorded,
`∀ x, x ^ 2 - π > 0 ∨ x ^ 2 - 4π < 0 ∨ x < 2 ∨ x = 1/7 ∨ … ∨ x = 7/7`, whose
carrier roots are `±√π` and `±2√π` (`k = 4`) and whose rational points are `2` and
`i/7` for `i = 1, …, 7` (`r = 8`), took 9.9 s of kernel time in one run
(`reports/data/hex-real-coefficients-p4-remeasure.json`, case `K4`).

A universal statement whose body is a disjunction, with linear atoms beside
other atoms and no retained caller hypotheses, that the rules below do not
already send to cells (degree above two, or the extended pass's quadratic
rules, which also try direct containment on a retryable cell failure), is sent to cells, which try
this split first, even at degree two (`∀ x, x ^ 2 - π > 0 ∨ x < 2 ∨ x = 1/7 ∨ …`).
Direct containment has no disjunction case, and with consistent bound facts its
`nlinarith` cannot close one. If building the cell certificate fails the request
(see above), the maximum recursion depth and a repeated root included, direct
containment is tried as before, within the same heartbeat budget, so a goal direct
containment proved is still proved when its search fits the budget the cells
leave; an interruption, heartbeat exhaustion, a replayed false verdict, a zero
divisor, a failed validation or invariant and any other error stand. When building
failed at the maximum recursion depth and direct containment fails its request too,
the first failure is reported. The fallback covers every such failure while
the certificate is built, including the replay of its verdict; once built, the certificate's separate final check
(`Finite.check`) is not followed by direct containment.
Once a split certificate is built, it is declined, and the whole product tried,
only when its native preflight rejects it or leaves a cell unresolved; every
failure of its kernel replay propagates.

Every signed remainder chain of a cell certificate, the squarefree chain of the
radical and each atom's query chain, is built without content removal, so its
coefficients can grow exponentially along the chain, and each pseudo-division is
costly. Two mechanisms bound the construction. The early, named one: before every
division construction polls heartbeats and refuses a division whose estimated work
(`PolynomialBuild.chainWork`) exceeds `Finite.maxChainWork` (10^10), with
`rcf: remainder-chain work … exceeds the limit …`. The estimate counts the term
products of a schoolbook division: with `d` quotient terms, each step multiplies the
running coefficients by the divisor's leading coefficient and subtracts a multiple
of the divisor, so no coefficient formed has more than `PolynomialBuild.stepTerms`
terms, the smaller of `(2 t) ^ d s` (`s`, `t` the largest term counts of a
coefficient of the dividend and the divisor) and the monomials within the degree
box those steps allow. The estimate is `d` times that bound times the products per
step, times `d + 1` times the largest coefficient bit size. It is an estimate,
not a bound: `DensePoly.pseudoDivMod` also multiplies stored powers of the leading
coefficient with each other, and rational sizes can grow faster. On the chains
measured in #11800, the time from a division estimated at 4.5·10^9 to the next guard
call, which includes some work besides the division, was 0.83 s (one sample), and at
1.2·10^9 it was 165 and 166 ms (two samples); these are observations, not a retained
benchmark. The largest estimate among the existing tests that must prove is 4.5·10^9;
the guard-rejection test exceeds the limit on purpose. The hard stop: every division
runs as `DensePoly.positivePseudoDivWith` with `MvPoly.mulM`, which polls heartbeats and
cancellation (`Finite.chainTick`) before every coefficient multiplication and, within a
product with no one-term factor and at least 32 term products, before each row or heap
batch; when the pseudo-exponent is odd it also polls before and after the sign query of
the divisor's leading coefficient. That sign query (`PolynomialBounds.sign?M`, through
`encloseM`) polls before each term and before each interval multiplication of the
term's monomial (`Mono.prodM`, the squarings of its powers included), but not before
the multiplication of the monomial's enclosure by the term's rational coefficient, its
addition to the sum, or the final `exactSign?`. Work outside these polls is not split
further: encoding the operands of a dense product and reading out its cells, building
the heap and the result of a heap product, a whole product with a one-term factor or
fewer than 32 term products, an addition or subtraction, and the final negation of the
three results when the leading coefficient's sign is negative. At a poll, exhausted
`maxHeartbeats` stops the division with ``(deterministic) timeout at `rcf
pseudo-division` `` and cancellation stops it with an interrupt; both propagate. On the
disjunction fallback the maximum recursion depth, in construction or verdict replay,
falls back to direct containment; if that fails its request too, reaching the depth
again or not, the first is reported (`after`), and any other error of direct
containment stands. Within a
large product of two sparse polynomials in the coefficient variables the unit between
polls is thus a row or batch, not the whole product (#11796). The sign query evaluates a
coefficient already formed under polling at the fixed bounds; each step between its
polls costs polynomially in the bit sizes of the endpoints, but these grow with the
monomial's exponents, which can grow geometrically along a chain, so one step is not
bounded by the polled work (#11796). The work failure is retried at the next
provider request like any other, except that a request whose frozen bounds repeat
the previous attempt's skips construction, so a pass makes at most
`Finite.requests.size` (five) attempts, and the extended pass, when it applies, at
most five more, plus the one direct-containment attempt of an extended-pass quadratic
described below. When both passes fail with ordinary errors the last failure of the
first pass is reported for the original target, followed by the extended pass's when it differs; a final verdict or zero divisor in the extended pass or on
a reduced target supersedes it, and deferred algebraic enclosures can restart the
round. A work failure never becomes a silent decline. On the disjunction and quadratic fallbacks,
direct containment is still tried after a work failure, and the work failure is
reported if it fails its request too without reaching the maximum recursion depth. Unguarded are the steps before the chains: the product of
the atoms, the radical, computed by `PolynomialRadical.build` whose multivariate gcd
is not guarded (#11790), and each chain's initial product `f * p'`, one
multiplication of the inputs; certificate replay also multiplies unguarded.
`PolynomialBuild.buildResultM_pure` and `LinearAtoms.buildM_pure` show that the
guarded construction builds the same certificates in `Id` with the no-op guard
`fun _ _ => pure ()` and the default no-op `tick := pure ()`; their statements cover
only that specialization.
For `∀ x, x ^ 2 - π > 0 ∨ x < 2 ∨ x = 1/7 ∨ … ∨ x = m/7` with `m = 8, 16, 32`
equalities, goals reconstructed from the description since those of #11619 are not
recorded, the sum of Lean's cumulative profiler categories other than `import` (which
still includes elaboration, kernel checking, interpretation, among it about 0.15 s of
imported initializers, compilation and linting) was 1.8, 2.2 and 3.3 s on this split in
one run each
(`reports/data/hex-real-coefficients-p4-remeasure.json`, cases `L8`, `L16`, `L32`).
In total tactic time, a different scope, the failed direct search followed by
purification and `virtual_subst` took 2.2, 3.8 and 9.7 s before the split, against
1.9, 2.2 and 3.7 s for the split in the same measurement (#11619, medians of three paired runs on one core; not a
retained benchmark).

```lean
example : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 1 < x ∧ x < 2 := by rcf
example : ∃ x ∈ Set.Ioc (1 : ℝ) 2, x ^ 2 = Real.pi := by rcf
example : ∀ x : ℝ, (x ^ 2 - Real.pi) ^ 2 ≥ 0 := by rcf
```

These need raised `maxHeartbeats` and `maxRecDepth`
(`conformance/HexRCF/PolynomialTactic.lean`). The method is chosen from the
syntax and the registered bounds before any search. An explicit equality witness
always keeps direct containment. Otherwise cells are used for an atom of degree
above two, a quadratic existential whose matrix has a nonlinear
equation or disequation atom and a syntactic `Eq` application in the bound
variable, not necessarily the same one and found through `¬`, `∧`, `∨`, `↔`
and nondependent implications, whose sides are not definitionally equal at
reducible transparency at its designated registered witness (with no
designated witness, the nonlinear atom alone suffices), and a quadratic existential
refuted at that witness, either by the bounds (`∃ x, x ^ 2 < π - 3`) or by a
strict inequality whose sides agree definitionally there (`∃ x, x ^ 2 < π ^ 2`),
and a universal goal whose normalized matrix has exactly one atom occurrence,
under any Boolean connectives and constants, quadratic with a coefficient in
the coordinates (`∀ x, x ^ 2 - π * x + 3 > 0`), or that has a quadratic atom
with a rational leading coefficient, a constant term in the coordinates and a
formally zero discriminant (`∀ x, x ^ 2 - 2 * π * x + π ^ 2 ≥ 0`, once `π` is
shared), the last two only in the extended pass. When building the cells of
one of these extended-pass quadratics fails the request, the next request tries
the cells again; once every request has failed, direct containment is tried once,
at the finest request whose cells failed, and at once after a repeated root of the
cells, which ends the requests. If direct containment fails its request too, the
cells' failure is reported, or the maximum recursion depth when direct containment
reached it. A replayed false verdict of the
cells is final, and the certificate's separate final check (`Finite.check`) is not
followed by direct containment. This addresses interval dependency under
fixed-width registrations: a sign key of the cell certificate such as
`16 c ^ 2 - (224/5) c + 784/25 = 16 (c - 7/5) ^ 2`, evaluated monomial by
monomial over the bounds of `c = √π`, contains zero when `π` is registered with
the fixed bounds `[3, 63/20]`, which no finer request narrows, while direct
containment proves `∀ x, x ^ 2 + √π - 7/5 > 0` from those bounds; it also proves
`∀ x, x ^ 2 + (π - π) ^ (1/3) ≥ 0`, whose zero coordinate gives the radical a
repeated root. After those rules and before
direct containment, a universal goal with no retained caller hypothesis whose
body is a disjunction with linear atoms beside other atoms tries cells with a
direct-containment fallback (described above), and the extended-pass quadratics
fall back to it once, as just described; every other goal not sent to cells keeps direct containment, including a rational tangent such as `x ^ 2 ≥ 0`. Direct
containment runs `norm_num` and then `nlinarith` on the remaining goals, which
proves `∀ x, x ^ 2 + π > 0`. It emits no root-isolation or multiplicity
certificate, so it cannot certify a double root by isolation. For an equality witness it substitutes the
witness, so `∃ x : ℝ, x = π ∧ (x - π) ^ 2 = 0` is proved at `x = π`. A
failed search reports `rcf: supplied bounds did not establish the goal`. A witness that is a source coefficient is substituted
exactly, so `x - π` at `x = π` is zero. A witness the bounds leave undecided is
not refuted, since direct bounds may still prove it. Apart from the disjunction
and extended-pass quadratic routes, where direct containment is tried after building the
cells fails the request (on the quadratic route once, after the last request), a retryable failure of the verdict's replay or
exhausted isolation depth included (not a failure of the separate `Finite.check`),
neither method retries the other after a false verdict, replay failure or exhausted
isolation depth; a replayed false verdict is final on every route.

Direct containment first proves the statement with every enclosed coefficient
source replaced by a variable, from the bounds of those variables and the
hypotheses of the checked alias equivalence, and applies that proof to the
sources. Mathlib's `ring`, which `nlinarith` uses for its certificate,
normalises an expression as a tree, so a source with shared subterms would cost
its unshared size: for `∀ x, x ^ 2 + s_d > 0` with `s_0 = π` and `s_{k+1} = s_k
+ s_k` (a source of `d + 1` distinct subterms), the certificate proof over the
sources had 75 387, 272 137 and 1 059 377 objects at `d = 6, 8, 10` and took
283, 627 and 3 706 ms to build and check, against about 10 800 objects and 161, 111
and 113 ms over coefficient variables (#11611, medians of three paired runs on one
core; not a retained benchmark). In a later run with a different scope, which
the #11611 figures cannot be compared with, the current tactic proves each goal of
this family, built in MetaM with shared subterms by a driver of our own (the drivers
of #11611 are not recorded), over coefficient variables without the retry:
`Hex.RCF.proveGoal`, the whole of `Hex.RCF.checkProof` (term sharing, goal
agreement, dependency checks and the kernel check) and adding the result as a
theorem took 254, 257 and 265 ms in one run each, and the values of the declarations it adds have 13 609,
14 131 and 14 677 expression objects in total
(`reports/data/hex-real-coefficients-p4-remeasure.json`, cases `S6`, `S8`, `S10`). When the variables lose a relation the proof
needs, such as `π ^ 2 = π · π` between the coefficients `π` and `π ^ 2`, the
statement over the sources is tried next, as before, after a failure of the
request in the first attempt, the maximum recursion depth included. Both attempts share the caller's heartbeat budget, so heartbeat
exhaustion in the first propagates, and this route proves every goal it proved
before whose search still fits the budget left by the first attempt. An abstraction that is not
type-correct, which replacement inside a dependent argument can produce, fails
inside the first attempt. The retry keeps `ring`'s unshared cost; a goal that
needs it, or fails, pays for the first attempt as well. On the conformance
suites and the real-coefficient goals of the `rcf` usefulness corpus the retry
ran 23 times in 94 direct searches and proved none of them (#11611, one
instrumented run with an uncommitted counter; not retained).

With finite enclosures the procedure is incomplete: it cannot decide a
relation that needs an exact identity between constants, beyond the polynomial
identities in shared subjects that the frontend exposes. Apart from closed
algebraic subterms, comparison coefficients and completed-square residues with
rational values, an
algebraic coordinate is a free variable in this path, so a relation that needs
an elimination beyond a completed square is never settled. A complete mode would
need convergent approximations and transcendence of each constant over the
field generated by the previous ones (transcendence of π and of e over ℚ does
not give this for ℚ(π, e)). Such hypotheses are not assumed.

## Tower samples

The library `HexRealCoefficientsSamples` (source under `adapters/`, module
names `HexRealCoefficients.*` and `HexRealClosureTheory.*`) holds the code that
consumes the towers of
[hex-real-closure](../../HexRealClosure/SPEC/hex-real-closure.md): tower cell
decompositions (`AlgebraicCells`, `GatherCells`), native sample, source and
selection searches, the packet replays `CellReplay`, `CompleteReplay`,
`SectionReplay` and `PointReplay` with their kernel quotations, `Realization`,
and the nested sample exporter `HexRealClosureTheory.SampleExport` with its
completeness theorem and the replay realizations only it uses. No `rcf`
handler reaches it: exact algebraic coefficients such as `√2` are decided over
number fields (`CommonTactic`, `FieldCompile`), and registered constants such
as `π`, with any algebraic coefficients beside them, through certified rational
enclosures (`Finite`). It is built in CI and
is not released; using its samples inside `rcf` is
[#10378](https://github.com/kim-em/hex-dev/issues/10378).

Towers produce samples with positive infinitesimals. `Realization.exists_real` turns
an accepted one-infinitesimal replay and a true complete sign row of positive
count into an ordinary real witness for the interpreted shared formula;
transport to the original goal uses the checked source equivalence.
Infinitesimals stay internal: a real existential is concluded only after the finite constraints
at the sample are realized at an ordinary real point.

## Conformance

The `core` profile is `conformance/HexRealCoefficients/Conformance.lean`
([SPEC/testing.md § Per-library module contract](../../SPEC/testing.md#per-library-module-contract)).
Its oracle, which [§ Oracle strategy](../../SPEC/testing.md#oracle-strategy)
leaves to each library SPEC, is none, in mode `always`: the library
emits no fixtures, and each expected value is derived from the contract above
or the documented interface of the operation (a sign, a root, a field identity
or a named diagnostic), not from an external tool or from running the
operation. The module's docstring lists the covered operations, properties and edge
cases, most of whose checks are in the `conformance/HexRCF` modules it names.

## Library boundary

The real-coefficient support is the library `HexRealCoefficients`
(`HexRealCoefficients/`, namespace `Hex.RCF.RealCoefficients`), which depends on
`HexRCF` and is not imported by the `HexRCF` umbrella. Its dependencies are
declared in `libraries.yml`. It uses the
arithmetic, root isolation and sign determination of the Mathlib-free libraries
HexRealAlgebraic, HexSturm, HexNumberField, HexOrderedFn and HexRealClosure,
none of which depends on `HexRealCoefficients`. Isolation of the carrier roots
over the fixed field from Sturm–Tarski query results (`FieldIsolate.fromQuery?`)
and the assembly of the atom sign rows at those roots
(`FieldRootSigns.Table.buildFrom`)
belong to `HexRealCoefficients`. A move of these two to a Mathlib-free library
is planned (#11909).

Some public declarations are implementation details of the sections above,
not API. They are public only because other modules, conformance or quoted
proof terms refer to them:
- `Registration.deferExact` and `Registration.exactSyntax` (exact-handler
  deferral);
- the `Retry` module (the retry policy of the registered-constant handler);
- `Coefficients.root_toReal` and `Coefficients.root_two` in `RootAliases`
  (proof terms that `Interpret` quotes);
- `AlgebraicRoot.identify` (root identification, exercised by conformance). `fromQuery?` brackets the roots by `±2 ^ e`
for `e < 32`, and otherwise by the Fujiwara bound `±2 ^ (e + 1)`, where
`|aᵢ| < 2 ^ (e (n - i)) |aₙ|` for every lower coefficient as decided by the
supplied sign (`e` is least when that sign is exact), shrunk by bisection on the
exponent to a `±2 ^ k` whose root count is the total (the least one when the
sign is exact). Complex roots can
make `e` much larger than `k`. The exponent search forms `2 ^ (g n)` for a
`g < 2 e + 2`, and the shrinking evaluates `head` at points up to `2 ^ (e + 1)`,
so a coefficient far above the leading one costs about `n e` bits.

