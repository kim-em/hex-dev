# hex-real-tactic

One tactic for real arithmetic. `HexRealTactic` makes `rcf` the single
front-end for the decision procedures over `ℝ`. It reads the shape of the
goal, keeps the methods that can apply, and tries them in a fixed order, set
by measured cost (§ Dispatch order), until one closes the goal. The table
lists the methods in that order:

| Method | Tactic | Library | Goals |
| --- | --- | --- | --- |
| univariate | `rcf` | [hex-rcf](../../HexRCF/SPEC/hex-rcf.md) | one quantified real variable, ℤ/ℚ, algebraic and registered-constant coefficients |
| Positivstellensatz | `rcf (method := .psatz)` | [hex-virtual-subst](../../HexVirtualSubst/SPEC/hex-virtual-subst.md) | universal polynomial goals refuted by products of the hypotheses, the negated goal and squares |
| virtual substitution | `virtual_subst` | [hex-virtual-subst](../../HexVirtualSubst/SPEC/hex-virtual-subst.md) | any quantifier structure, low degree in the quantified variables |
| coverings | `nra` | [hex-coverings](../../HexCoverings/SPEC/hex-coverings.md) | one block of `∀` or of `∃` over a quantifier-free polynomial body |
| CAD | `cad` | [hex-cad](../../HexCAD/SPEC/hex-cad.md) | any polynomial first-order goal, including quantifier elimination `P ↔ R` |

A linear sentence over `ℚ` is first replaced by the same sentence over `ℝ`
(§ Rational goals), which the methods then decide.

The front-end adds no trusted step. Each method closes the goal through its
own kernel-checked certificate and soundness theorem, with one exception: the
registered-constant handlers of the univariate method (`HexRealCoefficients`)
prove some goals, by direct containment, from the facts of a constant's
enclosure with `norm_num` and `nlinarith`, whose proofs the kernel checks
like any other proof term. Every
theorem `rcf` proves depends only on `propext`, `Classical.choice` and
`Quot.sound`.

## Placement and naming

`HexRealTactic` is a Mathlib library that imports `HexRCF`,
`HexVirtualSubstTheory`, `HexCoveringsTheory` and `HexCADTheory`. It is not
released. The transfer of linear goals over `ℚ` to `ℝ` and its
correctness proof are in `HexRealTactic/Rational.lean` and
`HexRealTactic/Transfer.lean`. Released `hex-rcf` does not import it, and its dependency surface
does not change.

Closed real coefficients reach the univariate method through the
`@[rcf_handler]` handlers in the environment. The handlers for `Real.sqrt`,
roots and registered constants such as `Real.pi` live in the library
`HexRealCoefficients`, which depends on `HexRealTactic`; its umbrella imports
`HexRealTactic` and `π`, so `import HexRealCoefficients` brings in the whole
family.

`HexRCF` declares the univariate `rcf`. `HexRealTactic` declares a second
`rcf` syntax, `rcf optConfig (" [" term,* "]")?`, at higher parser priority.
A file that does not import `HexRealTactic` gets the univariate tactic, as
released. A file that imports it gets the front-end for every `rcf` it
parses. Syntax quoted as `(tactic| rcf)` in a module that does not import
`HexRealTactic` keeps the univariate tactic. The
front-end reaches the univariate method as `(method := .rcf)`, through
`Hex.RCF.proveGoal`. The method tactics `virtual_subst`, `nra` and `cad`
remain available as the entry points of their methods.

## Options

- `(method := .m)` runs the method `m` (`.psatz`, `.rcf`, `.virtualSubst`,
  `.nra`, `.cad`) and nothing else, even where the shape pass would skip it. Its own
  error is reported verbatim. The default `.auto` dispatches.
- `(methods := [.m₁, …])` restricts the methods dispatch may try. The order
  stays the dispatch order.
- `(purify := false)` turns off purification and the closed-goal rule
  (§ Purification); `(separate := false)` keeps the closed-goal rule but
  turns off its rational separation.
- `[h₁, …]` are the hypotheses handed to `virtual_subst`, which uses only
  the hypotheses it is given. Without them it first receives the hypotheses
  that `nra` and `cad` use on their own: those of the local context that
  reify quantifier-free over its real variables. If it fails with these, it
  runs again with none, since a hypothesis the goal does not need can raise
  its degree. The first run keeps the attempt's limits; the rerun has a
  fresh heartbeat budget of the attempt's limit, finite even under
  `maxHeartbeats 0` (§ Dispatch). The error reported is that of the first run. The hints are
  also the hypotheses of `psatz`, which otherwise uses those that `nra` and
  `cad` use, once. The univariate method uses no hypotheses other than the
  coefficient aliases of its variables (§ Dispatch).

`set_option trace.rcf.dispatch true` logs the shape, each method that was
skipped and why, and the outcome and wall time of each attempt.
`set_option trace.rcf.limits true` logs whether each stage runs under a
heartbeat limit (§ Dispatch).

## Rational goals

After the options and hints are elaborated, and before anything else, also
when a method is pinned, a goal over `ℚ` is replaced by the same sentence
over `ℝ`. A goal is over `ℚ` when its target contains a binder of type `ℚ`, an `Exists` over `ℚ`,
or a comparison `=`, `≠`, `<`, `≤`, `>`, `≥` of rationals; the detection visits each distinct
subterm of the target once, does not read the value of a `let`, and stops at the first one. So
`let p : Prop := (0 : ℚ) < 1; p` is not detected and goes to the methods over `ℝ`, while a binder
or comparison over `ℚ` anywhere in the target, even in an argument that is not used, makes the
goal over `ℚ`. Types are compared with `ℚ` by `isDefEq` at reducible transparency, at a fresh
metavariable depth, and with `zeta`, `zetaDelta` and `zetaUnused` off: an `abbrev` of `ℚ` counts,
while neither a `let` inside the type nor a local definition is unfolded, so an alias of `ℚ` bound
by a `let`, in the target or in the local context, does not count. A goal that is not over `ℚ` is
left as it is, also when it mentions rationals in other ways, such as a cast `(q : ℝ)`, the type
or value of a `let`, or the value of a local definition. A goal over `ℚ` whose target or the type
of a reverted local has a `let`, or whose reverted locals include a local definition, declines with
``rcf: let-bound terms in ℚ goals are not supported; use `intro` or `simp only []` first``.

Every variable of type `ℚ` of the local context is reverted into the goal,
with every hypothesis that mentions it, so the goal becomes a sentence with
the hypotheses as antecedents. A hypothesis about a rational variable is
never dropped: when it is not linear, the goal declines. A hint `[h]` that
is a proof among the reverted hypotheses is accepted and dropped; any other hint on a goal over `ℚ`, a rational variable `[x]`
included, declines with `rcf: hints are not used on goals over ℚ; hypotheses
about rational variables are already part of the goal`. The hints are checked
before the goal is read.

The sentence must be *linear over `ℚ`*: it is built from `∀ x : ℚ`,
`∃ x : ℚ`, `¬`, `∧`, `∨`, `→`, `↔`, `True`, `False` and comparisons of
rationals, whose sides are linear terms. A binder of type `ℚ` is a
quantifier also when its variable is unused. A linear term is built from the
bound variables and rational constants by `+`, `-` and negation, a product
with a factor whose linear form is constant, a quotient or inverse of a term
that mentions no rational variable, and a power with a literal natural exponent whose
base is constant or whose exponent is `0` or `1`. A constant is read as its
exact rational value: numerals, decimals such as `0.5`, and the operations
above, with `q / 0 = 0` and `0⁻¹ = 0` as in `ℚ`; any other term of type `ℚ`
that mentions no rational variable, such as `((3 : ℕ) : ℚ)` or `((7 / 2 : ℕ) : ℚ)`, is evaluated by
the `norm_num` core evaluator (`Mathlib.Meta.NormNum.derive`), without simp
lemmas, after every literal exponent of `^` in it passes the guard below and every decimal in it
has a literal mantissa and a literal exponent that passes it, and declines when it gives no rational value: `max 1 2`, or a cast
`(n : ℚ)` of a natural number variable. A power of a constant and the
exponent of a decimal are evaluated only when the exponent passes Lean's
`exponentiation.threshold` (`checkExponent`, 256 by default), the guard that
`norm_num` applies to each power; `(2 : ℚ) ^ 1000000000` and `|(1e300 : ℚ)|` decline, and so
does a decimal whose mantissa or exponent is not a literal. The guard covers the applications of
`^` and the decimals that appear in the term itself. Two known limits, as for closed real
coefficients (#12032): nested powers such as `((2 : ℚ) ^ 200) ^ 200` pass the guard at each level
and can still build very large constants, and a constant behind a definition that `norm_num`
unfolds, such as `abbrev big : ℚ := 1e300`, is not checked. Each comparison is read as
an atom `∑ cᵢ xᵢ + d ⋈ 0` with rational coefficients, `⋈` one of `<`, `≤`,
`=`; `≠` is the negation of `=`, and `>`, `≥` swap the sides. Every other
goal over `ℚ` declines with

```
rcf: over ℚ only linear sentences are supported (found x * y)
```

naming the first term or proposition that is not in the fragment: a product
of two terms with variables, a power of a variable above `1`, a division by a
term with a variable, a quantifier over another type, a comparison over
another type, or any other head. `¬∃ x : ℚ, x ^ 2 = 2` is true over `ℚ` and
false over `ℝ`, and declines.

The formula `φ` read from the goal has a meaning `denote K φ` in every
ordered field `K`. The theorem

```
Formula.transfer (φ : Formula) (ρ : List ℚ) :
  denote ℚ φ ρ ↔ denote K φ (ρ.map (↑))
```

states that a linear formula has the same truth value over `ℚ` and over any
ordered field, for rational values of its free variables: ordered divisible
abelian groups admit quantifier elimination. Its proof eliminates the
quantifiers by the Ferrante–Rackoff method, correct in every ordered field:
`∃ x, φ` holds exactly when `φ` holds at `-∞`, at `+∞`, or at the midpoint of
two roots of its atoms in `x`, a root paired with itself included. A
quantifier-free formula transfers because the cast is an ordered field
embedding. The elimination is a proof device: no proof evaluates it.

The goal over `ℚ` and the sentence over `ℝ` are each proved equivalent to
`denote` of the same formula, one congruence lemma per connective and
quantifier, and one identity per comparison relating its two sides to its
atom. Each identity is proved by `simp only` unfolding the atom, then
`push_cast` if it applies, then `ring1`, or `norm_num` followed by `ring1`;
this runs once over `ℚ` and once over `ℝ` for each comparison. A comparison
whose identity is not proved, for instance because of an unusual instance,
declines with the message above naming the comparison; when only the final
assembly fails, the decline names the whole goal. The goal is closed by
`transfer` from a proof of the sentence over
`ℝ`, which becomes the goal for the rest of the tactic: the universal
conjunction split, the shape pass and dispatch. Errors and false verdicts are
reported for the sentence over `ℝ`, whose truth value is the goal's.

Nonlinear goals over `ℚ` are outside the fragment even when they are true,
such as `∃ x y : ℚ, x ^ 2 + y ^ 2 = 1 ∧ x > 0`: the theory of `ℚ` as an
ordered field is undecidable, and its sentences need not keep their truth
value in `ℝ`.

## Shape pass

The front-end reads off the goal without reifying it, after unfolding
local definitions as the methods do. It reads the goal as the reifiers do:
through the connectives, implications, real quantifiers and real
comparisons. A binder is real when its type is closed
and definitionally `ℝ`; a binder of any other type is read as an
implication. The pass reads:

- the leading block of real quantifiers, `∀ x : ℝ` and `∃ x : ℝ`, through
  antecedents such as `x > 0 →` or `x ∈ Set.Ioc a b →`, that is, binders
  whose type is not `ℝ`;
- whether a real quantifier occurs anywhere else (nested);
- the number of real quantifiers;
- the real variables of the local context that occur as operands in the
  arithmetic of a real comparison, or anywhere in a non-polynomial term
  there;
- a non-polynomial real term in the arithmetic of a real comparison, read
  through the polynomial operations and those that purification interprets
  (division, inverse, `|·|`, `max`, `min`):
  `Real.pi`, `Real.sqrt`, `NNReal.sqrt`, `Real.exp`, `Real.log`,
  `Real.sin`, `Real.cos`, `Real.tan`, `Real.arctan`, `Real.rpow`, or a power
  with a real exponent.

The pass visits each subterm once, identifying subterms by pointer, so a
subterm shared in memory counts once; it reads a head through at most six
arguments and infers no type. It checks each distinct quantifier, local and
comparison type against `ℝ` by definitional unfolding, a Lean operation that
may walk the type's application arguments, so types sharing a long
application prefix can cost time quadratic in its length. Reading a
hypothesis `y = c` as a coefficient alias removes the metadata around its
sides without a memo, so hypotheses whose sides share a long metadata chain
can cost time quadratic in its length (#11771). Local definitions
are unfolded first,
visiting each distinct subterm once per enclosing `let` and binder depth at
which it occurs below one, and finding each definition of the context by its
id. The value of each definition is unfolded the same way, separately, so a
term shared by the values of several definitions is read once for each of
them (#11769). A local definition of a function is beta-reduced
at its applications, which instantiates its body once per application in
memory and binder depth, in each removal of a `let` and again when the
definitions are replaced (#11769).
A goal built with sharing and without `let`s is read with one visit per
subterm in memory.
The univariate method itself receives the goal with only its own `let`s
unfolded: it keeps the local definitions of the context, so that a
hypothesis about one still gives a coefficient alias. Reading a binder of another type as an
implication, and searching only that arithmetic, can only let more methods
through.

A method is skipped only when the goal is outside the inputs it accepts:

- univariate: unless the goal has exactly one real quantifier, at its head,
  or none (below), and no real variable of the local context, unless a
  hypothesis `y = c` or `c = y` with `y` a local and `c` closed may let the
  method read `y`, or a local definition, as the coefficient `c`;
- `psatz`, `virtual_subst`, `nra`, `cad`: when the goal has a non-polynomial
  term. The shared reifier refuses every non-variable atom.
- `psatz`: when a real quantifier is nested or the block has an `∃`; it
  refutes the negated matrix of a universal sentence.
- `nra`: when a quantifier is nested, or when the block mixes `∀` and `∃`, or
  when an existential goal mentions real variables of the local context.

The pass never skips a method that could prove the goal, with one exception:
`psatz` prenexes its goal, so run alone it also proves some nested goals that
prenex to one block of `∀`, which dispatch leaves to the complete methods. A goal it lets
through may still be refused by the method, which then fails at the method's
own reifier.

## Universal conjunctions

Before the shape pass, when no method is pinned, a goal
`∀ x₁ … xₖ : ℝ, A₁ ∧ … ∧ Aₙ` (at least one binder, every binder over `ℝ`,
the body a tree of `∧`) is split into the goals `∀ x₁ … xₖ, Aᵢ`, each
dispatched as below; the other goals are kept. A conjunct that is again such
a block is split in turn, under the binders of both blocks. Splitting needs
every conjunct to have no quantifier of its own, read syntactically: an `∃`,
a dependent `∀`, or a `∀` over `ℝ`, used or not, that does not open such a
block. Otherwise, and for a goal that opens with `∃`, mixes quantifiers or
has an antecedent before the conjunction, the goal is dispatched whole. The
scan and the assembly remember each subterm, so a goal built with sharing is
read once and a repeated conjunct is proved once. The proofs are joined by
`And.intro` under one `fun x₁ … xₖ`, so the kernel checks `n` small
certificates in place of one joint certificate, which for the univariate
method grows quadratically in `n` (#11902).

The goal is the conjunction of its conjuncts, so it is proved exactly when
each one is. The first conjunct that fails ends the tactic, restoring the
state before the split, and the error names it, by its position among the
distinct conjuncts and its statement, above that conjunct's own report. The
head says how that report ends: `is false, so the goal is false` for a false
verdict that ended the conjunct's dispatch (§ Dispatch), `is not proved: it
ran out of heartbeats` or `is not proved: it reached a fixed limit` for those
stops, and `is not proved` otherwise.
Under a nonzero `maxHeartbeats` the conjuncts share one budget, counted from
the start of the split: each is dispatched with what the earlier ones left
in place of the whole limit, so no conjunct starts once the limit is spent,
and no attempt on a conjunct runs longer than what remained when the
conjunct started, in the elaborator or in a method's kernel check of an
auxiliary declaration, never above a lower `maxHeartbeats` option set
inside the proof; the kernel check of the finished proof reads the caller's
limit, as for an unsplit goal. Heartbeat exhaustion anywhere in a conjunct's
dispatch is that conjunct's failure. A conjunct reached with less than the
kernel's unit of 1000 heartbeats left is not tried, and the error says so.
Under `maxHeartbeats 0`, each conjunct is dispatched as an unsplit goal is.

## Dispatch

Dispatch tries the applicable allowed methods in the order below. Each
attempt runs on a saved state with a fresh heartbeat budget. A failure,
including a runtime exception such as heartbeat exhaustion, restores the
state and moves to the next method. Interrupts propagate.

Under `maxHeartbeats 0`, only the final attempt runs without a limit: the
last applicable method on the original goal or, when none applies, the last
applicable method on the purified goal. Every earlier attempt gets a fresh,
finite allowance at Lean's default, for the elaborator and the kernel, so an
attempt that would run indefinitely cannot keep the later ones from running.
Purification and its shape scan get the same allowance, except when the
final attempt is on the purified goal: then they keep the caller's limit,
as does the dispatch shape scan, since the final attempt cannot run without
them. Within the final or pinned `virtual_subst` attempt without hints, the
run with the context's hypotheses is the one without a limit; its rerun
without hypotheses, a heuristic, gets the finite allowance. A nonzero
`maxHeartbeats` applies to every stage unchanged, the rerun of
`virtual_subst` with a fresh budget of that size.

A checked false verdict ends dispatch when there are no hints and the local
context does not constrain the goal's variables: it has no propositional
hypothesis, local definitions included, and no local whose type mentions
another local, such as `h : PLift (0 < x)`. A method decides the goal under the hypotheses it
used, and the methods use different ones. The univariate method uses only
coefficient aliases (§ Shape pass): for each variable `y` of the goal, the
first hypothesis `y = c` or `c = y` with `c` closed, which it reads through a
checked substitution. The report of unused hypotheses omits the alias of each
variable that the shape pass finds in a real term of the goal.
Existential `nra` uses none. `nra`, `cad` and `virtual_subst` drop
hypotheses that do not reify. With an unconstrained context every method
decides the same sentence, so no later method can prove a goal one of them
found false. With hypotheses, a false verdict falls through like any other
failure.

A method that dropped a hypothesis never reports the goal false. Its false
verdict decides only the weaker goal without that hypothesis, so it reports
the goal undecided (`<method>: could not decide the goal: without the
hypotheses it did not use, …`) and names each dropped hypothesis with why it
was not used, such as the reifier's refusal of `(x - 9) / (x + 1)`. The
front-end wraps a false verdict of the univariate method the same way when
the local context has a propositional hypothesis other than an alias
exempted by the shape scan; it recognizes that method's false verdicts by
their start (`univariateFalse`), so a new false verdict of the univariate
method must be added there. An undecided verdict is not in
`falseVerdicts`. The front-end recognizes a verdict by the start of its message
(`falseVerdicts`). A verdict whose wording changes is treated as an ordinary
failure, so the only cost is the remaining attempts.

When every method fails or is skipped, the error has a header, one row per
attempted method in dispatch order, a row per method whose shape test
failed, one line for the methods that `methods` excludes, and then any
advice:

```
rcf: no method proved the goal; 2 attempts ran out of heartbeats.
  psatz          <reason>
  nra            stopped at maxHeartbeats 200000, in nra (31.0 s)
  cad            stopped at maxHeartbeats 200000, in whnf (40.2 s)
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 2
  not allowed by `methods`: virtual_subst
Try: each method has its own budget of maxHeartbeats. To give one method more, write `set_option maxHeartbeats 2000000 in` before the declaration and call `rcf (method := .cad)`.
```

A row's reason is the method's own error without the method's name and the
`failed: ` and `real-formula: ` heads. The report rewrites it in four cases:

* a heartbeat stop (Lean's maximum-heartbeats error, from elaboration or the
  kernel) becomes `stopped at maxHeartbeats N`, with the stage Lean's message
  names; N is the kernel's own limit for a kernel timeout. Under
  `maxHeartbeats 0` it reads `stopped at its allowance of N under maxHeartbeats
  0`, since there all attempts but one have a finite allowance. A
  typeclass-synthesis timeout, governed by
  `synthInstance.maxHeartbeats`, keeps Lean's message;
* a reason whose first line says that a limit named as an
  uninterruptible-evaluation guard was exceeded or exhausted calls it
  `(fixed limit)`;
* `virtual_subst` keeps only why its first route declined, without the
  reason's constructor name; the report then says that the pinned method
  gives the full reason;
* a false verdict on the purified goal reads as not deciding the goal.

The univariate method is named `univariate`. An attempt that took a second or
more shows its time, unless the option `rcf.times` is `false`. The advice is:

* when an attempt on the original goal stopped at its heartbeats, the
  command-level `set_option maxHeartbeats` with ten times the budget, for the
  last such method pinned. A tactic-level `set_option maxHeartbeats` does not
  change the limit of the running declaration. Under `maxHeartbeats 0`, the
  advice is that method pinned, which runs it alone;
* when every attempt stopped at a fixed limit, that no option raises it;
* when an attempt reported a false verdict that did not end dispatch, that the
  goal may be false, naming a method other than `virtual_subst` when there is
  one, since that method's false verdict is diagnostic only;
* after purification with a false verdict on the purified goal, to state the
  facts the proof needs about the purified terms with `have`.

When every attempted method reports a comparison that is not between real
numbers, and purification adds nothing to the report (nothing was purified,
or `methods` allows no method after purification), the error is that single
fact, with what the methods name of the comparison, and suggests `exfalso` for
contradictory hypotheses. Otherwise the report is the usual one.

A false verdict that ends dispatch has the header `rcf: the goal is false, so
no further method was tried.` and the rows of the attempts so far. The false
verdict of `nra` on a universal goal names its model of the negated goal:
exact values for rational coordinates and six-decimal approximations,
`≈`, for irrational ones, which nothing checks; an irrational coordinate with
large coefficients, or of a large generator, is reported only as irrational.

## Purification

When no method proves the goal, dispatch *purifies* it
(`HexRealTactic/Purify.lean`) and tries `virtual_subst`, `nra` and `cad`
again on the result, those of them that `methods` allows; with none allowed,
it does not purify. `(purify := false)` turns this off, together with the
closed-goal rule below. Purification runs with a fresh heartbeat budget. If
it fails, heartbeat exhaustion included, the report of the attempts before
it is kept and gains a row `purification` with the error.

Each real term outside the grammar of the shared reifier becomes a fresh real
variable `ρᵢ`, with a hypothesis stating its defining constraint. The terms
are read in the target, after unfolding local definitions, and in every
propositional hypothesis other than local definitions and implementation
details, which the methods do not use: through the connectives, the real
quantifiers, the real comparisons and the endpoints and element of a
membership `x ∈ Set.Ioo a b` of a real `x` and the other intervals the
reifier reads. They
are numbered innermost first. The real arguments of an interpreted term and
of a bounded opaque term (`Real.exp e`, `x ^ y` with a real `y`, `x ^ n` with
a symbolic natural `n`) are read before it, so `Real.exp (√x)` gives `√x`
first; the arguments of any other opaque term are not read, so it is
replaced as a whole. All of them are then replaced at once: the
hypotheses that mention one are reverted, each occurrence of a term is
replaced by its variable, and the variables and hypotheses are introduced
again. Each traversal reads each subterm once, and the head of an
application from at most its last six arguments and metadata nodes, so a goal
built with sharing is never expanded into its tree. The Lean operations it
calls are not bounded this way: classifying a hypothesis as a proposition,
reducing a comparison's type, and comparing two separately built copies of a
term each walk an application's arguments, so propositions or terms that
share a long application prefix can cost time quadratic in its length.
Reading a natural literal, such as an exponent, removes the metadata around
it without a memo, with the same cost for literals that share a long metadata
chain (#11771). The
report of the replaced terms is rendered once per term, in the purified
context, whose names are made printable once for all the terms. If the
replaced goal does not type-check, as when a term occurs inside a dependent
type, the goal is not purified.

A term is in the grammar when its head is a polynomial operation of the
reifier and, for a division, the divisor is a closed term of the grammar
with a nonzero rational value and no division by zero inside. A scalar is a term of the reifier's scalar
grammar: numerals, decimal literals, casts from `ℕ`, `ℤ` and `ℚ`, and
arithmetic with literal natural exponents, each operation evaluated as in its
own type (truncated subtraction in `ℕ`, rounded division in `ℕ` and `ℤ`). Its
value is computed directly, not by `norm_num`, once per distinct
subterm, and
a value of more than `maxBits` = 4096 bits is discarded: such a scalar has
no value, so it is not in the grammar where one is needed, as a divisor or
as a literal or cast read whole, and is purified by its row of the table
below. When that row is opaque, the report names it (below). A power or a decimal literal is not computed when a
lower estimate of its size already exceeds 4096 bits; one whose estimate is
at most 4096 bits, such as `2 ^ 4096`, is computed and, if larger, then
discarded. Lean's `q / 0 = 0` gives a scalar division by zero the
value `0`, as `norm_num` does. `ℝ` and the scalar types `ℕ`, `ℤ` and `ℚ` are
read up to reducible unfolding and the natural exponent type up to
definitional unfolding. Hints
are first added as hypotheses, so they are purified too, and `virtual_subst`
then receives them together with the constraints and the antecedents
introduced below.

| Term | Constraint on `t` |
| --- | --- |
| `a / b` | `(b ≠ 0 ∧ t * b = a) ∨ (b = 0 ∧ t = 0)`; `b ≠ 0 ∧ t * b = a` when `b ≠ 0` is proved |
| `b⁻¹` | the same with `a = 1` |
| `√e` | `0 ≤ t ∧ (t ^ 2 = e ∨ (e < 0 ∧ t = 0))`; `0 ≤ e ∧ 0 ≤ t ∧ t ^ 2 = e` when `0 ≤ e` is proved |
| `\|e\|` | `(0 ≤ e ∧ t = e) ∨ (e < 0 ∧ t = -e)` |
| `max a b`, `min a b` | `(b ≤ a ∧ t = a) ∨ (a < b ∧ t = b)`, `(a ≤ b ∧ t = a) ∨ (b < a ∧ t = b)` |
| `x ^ y` or `Real.rpow x y`, `y` a numeral `k` | `t = x ^ k` |
| `x ^ y` or `Real.rpow x y` with real `y`, `x ^ n` with non-literal `n : ℕ` | `(x < 0 ∨ 0 ≤ t) ∧ (x ≤ 0 ∨ 0 < t)` |
| `↑n` for `n : ℕ` | `0 ≤ t` |
| `Real.exp x` | `0 < t` |
| `Real.pi` | `3.14 < t ∧ t < 3.15` when `Real.pi_gt_d2` is in the environment, else `3 < t ∧ t < 4` when `Real.pi_gt_three` is, else `0 < t` |
| any other term, such as `f x`, `‖v‖`, `Real.log x`, `↑z` | none |

The first six rows are *interpreted*: their constraint has exactly one
solution, the term's value, including Lean's `a / 0 = 0`, `0⁻¹ = 0` and
`√e = 0` for `e < 0`. The proved guard of a shortened constraint is part of
the constraint, so it does not depend on a hypothesis a method might drop.
The guard is found among the hypotheses, the constraints of the terms before
it and their conjuncts, looked up by their comparison up to its orientation,
metadata and beta-reduction at the head of a side, or by `positivity`, or by `norm_num` when the term
is closed. A lookup tries every fact sharing the guard's comparison key,
which leaves out the order instance and the instance of a zero numeral, so it
is linear in those facts (#11768). The other rows are *opaque*: a weakening. A constraint is stated
on the term exactly as it occurs, once the term is checked to be
definitionally the operation of its row; an operation under another
instance, such as a division by a non-standard `HDiv ℝ ℝ ℝ`, is opaque.

The standard operations are fixed by the statements of
`Hex.RealTactic.Purify.Standard`, one per operation of `ℕ`, `ℤ`, `ℚ` and
`ℝ`, under the instances they elaborate to in this library. Purification
reads an operation as polynomial, or as a closed scalar with a value, or as
an interpreted or bounded row, only when its type and instance arguments
agree with that statement's left side at instance transparency, the
operands not compared. Every other operation, under a nonstandard local
instance or a scoped one that takes priority, is opaque as a whole: its
arguments are not read. Separation builds its rational and the comparisons
it proves from the same statements, and its estimates read only standard
operations.

The leading block of `∀ x : ℝ` binders of the target, with the antecedents
between them, is introduced first when the target has a term to purify, so
that terms in those variables can be replaced. A term that depends on any
other bound variable, under an `∃` or a nested quantifier, stays, and the
methods refuse it as before.

A proof of the purified goal proves the original goal by instantiating each
`ρᵢ` with its term; the methods still close it only through their own
certificates. A failure after purification never decides the original goal,
since opaque terms are generalized and methods drop hypotheses. A false
verdict there does not decide the goal. The error gains the lines

```
After purification (ρ₁ := 1 / x, ρ₂ := √(x + 1)):
  virtual_subst  <the method's reason>
  nra            the formula it read from the purified goal is false, which does not decide the goal
```

with `(opaque terms generalized)` inside the parentheses when an opaque term
was replaced. When the opaque terms include closed scalars whose value
exceeded the guard `maxBits`, the note names their variables:
`(opaque terms generalized; ρ₂ is a closed scalar whose evaluation exceeded
maxBits = 4096 bits)`.

A goal without real quantifiers, such as `√2 < 1.4143`, `3 < π`, or
`a * a < 6` under `h : a = √2 + 1`, is given to the univariate method as
`∀ _x : ℝ, G`, which is equivalent, so that its coefficient handlers can
decide it. A real variable of such a goal must be read as a coefficient
through a hypothesis, as in the skip rule above, and the separation below
runs only on a comparison whose sides are closed once it is exposed.

The univariate method reads each maximal closed subterm as one coordinate
and decides a comparison of two coordinates in a common field, whose degree
is the product of theirs: `√2 + √3 < √10` needs degree 8 and does not finish
in minutes. A closed comparison `a < b`, `a ≤ b`, `a > b`, `a ≥ b` or
`a ≠ b` is therefore first separated by a rational (`HexRealTactic/Separate.lean`).
Both sides are estimated in floating point, each subterm in memory once for
each orientation tried, a metadata wrapper included. When the gap is above a
relative threshold of `10⁻⁹`, `q` is a decimal with few digits in its middle
half, chosen from the rounded endpoints,
and the method proves `a < q` and `q < b`, one coordinate each; `lt_trans`
gives the comparison. The estimate only chooses `q`. If either half fails,
the comparison itself goes to the method, so nothing is declined. When the
estimates order the sides the other way and the method proves `b < a`, the
goal is reported false with that proposition (`rcf: the closed comparison
is false: it proves …`), after checking that it refutes the goal, so a
comparison under another order instance on `ℝ` is not refuted. Its sides
are closed, so this verdict reads no hypothesis, and it ends
dispatch by the same rule (§ Dispatch): with no hints and an unconstrained
context. Otherwise the other methods run, and with propositional hypotheses
the verdict is reported as `could not decide`. A comparison with a side in
the scalar grammar of § Purification already has one coordinate and is not
separated; a natural exponent is estimated only when it is a literal, its
type read up to definitional unfolding as in § Purification. The univariate
method, which proves each half, takes a natural exponent whose type is `ℕ`
up to reducible unfolding, as the coefficient grammar of `HexRealCoefficients`
states, so it decides a closed comparison with a power such as
`√2 ^ (3 : Count)` under `abbrev Count := ℕ`, while it declines a power of a
non-rational coefficient such as `√2` whose exponent type is an ordinary, not
reducible, `def` equal to `ℕ`. The floating-point
estimates carry no error bound, so a divisor near zero or a non-finite value
skips separation, and a wrong estimate only makes a half fail. When
separation was tried, the comparison itself runs with a fresh heartbeat
allowance.

## Dispatch order

The order is univariate, `psatz`, `virtual_subst`, `nra`, `cad`.

Every goal of `scripts/bench/real_tactic_dispatch.py` is elaborated with
each method that the shape pass lets through, as `rcf (methods := [.m])`, which
is exactly the attempt dispatch would make. The `rcf.dispatch` trace times
each attempt in wall-clock time. That covers search, certificate construction
and the kernel replay of auxiliary theorems, for successes and for failures.
A method the shape pass rules out costs nothing and is marked skipped.

The table gives the median of four runs: one AB/BA pair, where arm A runs
the methods of each goal in the order univariate, `virtual_subst`, `nra`,
`cad` and arm B in reverse. Each run is one `lake lean` process pinned with
`taskset` to a CPU chosen by `scripts/bench/idle_core.py`, on the shared
development host with load average 51 to 212 (context, not a filter). The
runs are in `reports/data/hex-real-tactic-dispatch.json`, together with an
earlier pair and audit arm taken before dispatch passed `nra` a determinant
budget, which has since been removed (§ No size budgets). The two sets agree on every outcome. The largest change is `nra` on
`n4`, which failed after 72 s then and after 180 ms with the budget. The order effect is
small next to the gaps between methods. The median ratio of arm A to arm B
times is 1.00 to 1.02 per method, and the largest max/min spread of a cell
over the four runs is 1.76. No rerun was needed.

| Goal | Statement | univariate | `virtual_subst` | `nra` | `cad` |
| --- | --- | --- | --- | --- | --- |
| u1 | `∀ x : ℝ, x ^ 2 + 1 > 0` | proved 6 ms | proved 123 ms | proved 214 ms | proved 304 ms |
| u2 | `∃ x : ℝ, x ^ 3 = 2` | proved 6 ms | proved 138 ms | proved 204 ms | proved 764 ms |
| u3 | `∀ x : ℝ, x ^ 6 - 3 * x ^ 2 + 3 > 0` | proved 4 ms | proved 152 ms | proved 752 ms | failed 101 ms |
| u4 | `∃ x : ℝ, x ^ 5 - x - 1 = 0` | proved 6 ms | proved 170 ms | failed 90.8 s | failed 99 ms |
| u5 | `∀ x : ℝ, x ^ 2 > 0` | failed 4 ms | failed 83 ms | failed 99 ms | failed 80 ms |
| q1 | `∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y` | skipped | proved 162 ms | proved 1.2 s | proved 1.1 s |
| q2 | `∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b` | skipped | proved 270 ms | skipped | proved 3.4 s |
| q3 | `∀ b : ℝ, ∃ x : ℝ, x ^ 2 + b * x - 1 = 0` | skipped | proved 189 ms | skipped | proved 1.8 s |
| q4 | `(x : ℝ) (hx : x > 0) : x * x * x > 0` | skipped | proved 217 ms | proved 396 ms | proved 413 ms |
| n1 | `∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0` | skipped | proved 255 ms | proved 372 ms | proved 2.2 s |
| n2 | `∀ x y : ℝ, x * x + y * y = 1 → x < 2` | skipped | proved 211 ms | proved 1.1 s | proved 2.2 s |
| n3 | `∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 ≥ x * y + y * z + z * x` | skipped | proved 334 ms | proved 7.8 s | proved 6.6 s |
| n4 | `∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y` | skipped | failed 129 ms | failed 180 ms | failed 173 ms |
| n5 | `∃ x y : ℝ, x ^ 3 - y ^ 2 = 1 ∧ x + y > 3` | skipped | proved 504 ms | proved 369 ms | proved 6.6 s |
| n6 | `∀ x y : ℝ, x ^ 3 * y ^ 3 + 1 > 0 ∨ x * y < 0` | skipped | failed 137 ms | proved 2.0 s | proved 3.3 s |
| c1 | `∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0` | skipped | proved 191 ms | skipped | proved 733 ms |
| c2 | `∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2` | skipped | proved 158 ms | skipped | proved 472 ms |
| c3 | `(a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0` | skipped | proved 412 ms | skipped | proved 3.7 s |
| c4 | `∀ x : ℝ, ∃ y : ℝ, y ^ 3 + x * y + 1 = 0` | skipped | failed 126 ms | skipped | proved 6.3 s |
| c5 | `∀ x : ℝ, ∃ y : ℝ, y ^ 5 + x * y + 1 = 0` | skipped | failed 125 ms | skipped | failed 111 ms |

How the measurements set the order:

- **Univariate first.** On one-variable goals it takes 4 to 6 ms, more than
  15 times less than any other method. Its failure is just as cheap.
- **`virtual_subst` second.** It proves 15 of the 20 goals, including every
  quadratic, block and alternating goal that any method proves except `n6`
  and `c4`. Each proof takes 120 to 510 ms, less than `nra` and `cad` on
  every goal but `n5`. It declines in 80 to 140 ms, so falling through it is
  cheap.
- **`nra` before `cad`.** `nra` and `cad` are reached only when the methods
  before them fail. Where both prove the goal, `nra` is faster on `u1`,
  `u2`, `q4`, `n1`, `n2`, `n5` and `n6`, by factors from 1.04 to 18. On
  `n6`, the one block goal only these two prove, it takes 2.0 s against
  3.3 s. It is slower on `q1` (9%) and `n3` (19%).

`psatz` was placed second from `reports/data/hex-real-tactic-dispatch-psatz.json`:
the same harness and goals with `psatz` added, four runs in an AB/BA pair
with arm A in the order univariate, `psatz`, `virtual_subst`, `nra`, `cad`,
load average 108 to 266. Its median times:

| Goal | `psatz` | Goal | `psatz` |
| --- | --- | --- | --- |
| u1 | failed 96 ms | q4 | proved 167 ms |
| u3 | failed 86 ms | n2 | failed 100 ms |
| u5 | failed 77 ms | n3 | proved 272 ms |
| q1 | proved 138 ms | n4 | failed 113 ms |
| n6 | failed 112 ms | others | skipped (existential) |

- **After the univariate method.** A `psatz` attempt costs 77 to 113 ms
  even when it fails at once: reifying the goal and evaluating its kernel
  form, which `virtual_subst` also pays. In first place it would add that to
  every univariate win of 4 to 14 ms. Second, it costs a univariate goal
  nothing, since the univariate method proves it first or ends dispatch with
  a checked false verdict.
- **Before `virtual_subst`.** It proves `q1`, `q4` and `n3` 13 to 40% faster
  than `virtual_subst`, and fails in about the time `virtual_subst` takes to
  decline. On the goals only later methods prove, a failed `psatz` adds 100
  to 113 ms (`n2`, `n6`). Its value is the polynomial goals no other method
  proves in reasonable time: of ten goals on which `rcf` timed out at 60 s
  (competition inequalities and Mathlib `nlinarith` goals), it proves all ten
  in 0.5 to 3 s, where `virtual_subst` first spent up to 4 minutes in kernel
  replay or failed. One of them, a product bounded on a box, needs the
  degeneracy case splits of the second search.
- **On the larger benchmarks.** On the 53 instances of
  `reports/data/hex-real-tactic-sweep-instances.txt`
  (`scripts/bench/real_tactic_sweep.py`, its `psatz` arm, and `rcf` without
  `psatz` as `rcf (methods := [.rcf, .virtualSubst, .nra, .cad])`), `rcf`
  decides 27 instances with and without `psatz`, and `psatz` alone decides
  2. On the 486 goals of the `rcf` usefulness corpus, `rcf` with `psatz`
  proves 10 goals it did not prove within 60 s, of which `psatz` alone proves
  all ten. The one goal it proved before and not after took 46 s before and
  times out at 60 s in both arms when rerun. A failed `psatz` there takes
  218 ms at the median and 1.2 s at the 95th percentile. With the degeneracy
  splits, `rcf` proves one more goal (the box) and loses none; `psatz` alone
  also proves one goal `rcf` already proved. On the 311 goals `psatz` still
  fails on, its failure takes 200 ms at the median (216 ms without the
  splits), 1.0 s at the 95th percentile (1.2 s), and at most 3.9 s (3.0 s).

Every method runs on the original goal: a failed attempt restores the saved
state, so when `virtual_subst` eliminates some quantifiers and then declines,
the residual formula is not handed to `nra` or `cad`. A hand-off was tried on
the SMT-LIB instances of the coverings sweep that `virtual_subst` does not
decide; `nra` and `cad` decided the residual on only one of them.

On larger SMT-LIB goals, the time `virtual_subst` takes before `nra` runs
matters. `reports/data/hex-real-tactic-sweep.json` has the `rcf.dispatch`
trace times on two trees:

- The tree with DAG-aware coverings reflection (#11302) ran all twelve cases
  of the four `hycomp/simple_ballistics_reach.01` instances that plain `nra`
  proves. The
  cases are the goals the SMT-LIB translation produces by splitting Boolean
  variables, three per instance. Dispatch proves every one through `nra`;
  the `nra` attempt takes 2.8 to 44 s. Before it, `virtual_subst` declines in 1.7 to
  40 s on nine cases, but on the three cases of `seq_lazy_lemmas_global_0`
  it runs 25 to 29 minutes first.
- The tree that adds ranked `virtual_subst` elimination with early size
  checks (#11306) ran the three `seq_lazy_lemmas_global_0` cases and
  `kissing_2_4`.
  `virtual_subst` proves the three cases in about 18 s each. On
  `kissing_2_4` it declines after 10 s and `nra` refutes the goal in 12.6 s;
  without #11306, the front-end timed out at 900 s on this goal in the
  end-to-end run of the `virtual_subst` coverage sweep, still inside
  `virtual_subst`.

Dispatch keeps its fixed method order for these goals. The slow declines are
a cost of `virtual_subst` that #11306 removes, and running `nra` first on
large goals was not measured.

## No size budgets

No method declines a goal because of a cell count, a determinant size, a
sample count or a projection degree: `nra` has no cell, sample or projection
degree budget and no determinant bound, and `cad` has no cell budget and no
projection degree bound. Each attempt runs under a fresh
`maxHeartbeats` budget. The compiled search, projection, lifting and export
loops of `nra` and `cad` call `Core.checkSystem` before each sample, root
isolation, factorization, determinant, stack member, cell and exported
member, and through the compiled self-checks `Covering.checkRefutationWithM`
and `Cert.checkQEM`, which replay the exported certificate once before the
kernel does, so an attempt that runs long usually ends at the heartbeat limit
and dispatch goes on to the next method. A single call between two polls can
still run past the limit: one root isolation, or `cad`'s free-cell
collection. § Limits lists every limit that remains.

The limits that remain are named, with their values, in the error of an
attempt that stops at one. The uninterruptible-evaluation guards
`exportDegree` and `exportFuel` of the `nra` and `cad` exporters bound single
compiled calls (see [hex-coverings](../../HexCoverings/SPEC/hex-coverings.md#search-termination-and-fall-through)),
and `virtual_subst` keeps `maxNodes` and `maxTerms` (a block whose every
binder is estimated to exceed them declines with `sizeEstimate`).

On the 53 real-tactic sweep instances at the default `maxHeartbeats`
(paired AB/BA trials, one pinned CPU each, 900 s), removing the budgets
raised the decided count from 30 to 34 for both `rcf` and `nra`
(`zankl/matrix-1-all-11`, `-33`, `zankl/matrix-2-all-23` and `-25`) and
lost none; `cad` decided 2 in both. Each attempt that the budgets used to
end in a decline after 8 to 42 s now ends at the heartbeat limit after 28
to 180 s. The goals that ran to the wall clock before the change still do,
in both trees: `zankl/matrix-1-all-9` and `-21` (`rcf`, `nra`),
`zankl/matrix-2-all-9` (`rcf`, `cad`) and `zankl/matrix-1-all-7`, `-15`
and `-20` (`cad`). At `maxHeartbeats 0`, `rcf` and `nra` decide
`zankl/matrix-1-all-01`, `-11`, `-33`, `-34` and `zankl/matrix-2-all-23`
and `-25` in 18 to 244 s, where the budgets declined them or `rcf` ran to
900 s.

## Limits

Besides `maxHeartbeats`, Lean's `maxRecDepth` and
`synthInstance.maxHeartbeats`, and cancellation, only the limits below stop a
method. The error of an attempt that stops at one says which limit it was,
with its value, unless the table says otherwise. An
*uninterruptible-evaluation guard* bounds a single compiled call that
neither heartbeats nor cancellation can stop; where its message says so,
the report of `rcf` writes *(fixed limit)* instead (§ Dispatch). The option
column gives what raises a limit. An option set with `set_option` applies
under `rcf` too, but `rcf` passes no configuration to a method, so a limit
raised by a method's own configuration is raised only by calling that
method directly: `virtual_subst (maxSteps := n)`, or for `psatz` the
`Psatz.Options` argument of `provePsatz`, which no tactic syntax exposes,
since `rcf (method := .psatz)` uses the defaults. A limit with none is raised
by nothing. Under `maxHeartbeats 0`, every attempt but the final one, as §
Dispatch defines it, also runs under the allowance `maxHeartbeats`
`Hex.Reflect.defaultMaxHeartbeats` (200000).

The shared reifier (`psatz`, `virtual_subst`, `nra`, `cad`, and the
closed-coefficient handlers of the univariate method):

| Limit | Value | Option | Reported as | Library |
| --- | --- | --- | --- | --- |
| `coefficientBits` | 2¹⁸ bits | none | `coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested N` | [hex-reflect](../../HexReflect/SPEC/hex-reflect.md) |
| `formulaNodes` | 20000 | none | `formula nodes after biconditional expansion (uninterruptible-evaluation guard) exceeded: limit 20000, …` | [hex-real-formula](../../HexRealFormula/SPEC/hex-real-formula.md) |

The univariate method:

| Limit | Value | Option | Reported as | Library |
| --- | --- | --- | --- | --- |
| `maxClosedBits` | 2¹⁸ bits | none | `coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested N` | [hex-rcf](../../HexRCF/SPEC/hex-rcf.md) |
| `maxCoefficientBits` | 4096 bits | none | `polynomial coefficient bits (uninterruptible-evaluation guard) exceeded: limit 4096` | hex-rcf |
| `maxRawBits` | 16384 bits | none | `reflected coefficient bits (uninterruptible-evaluation guard) exceeded: limit 16384` | hex-rcf |
| `maxTreeNodes` | 100000 | none | `a closed coefficient expands to more than 100000 syntax nodes`, or `a comparison outside the reflected syntax …` | hex-rcf |
| `maxFormulaNodes` | 20000 | none | `the formula has more than 20000 connectives and atoms` | hex-rcf |
| `rcf.algebraic.commonDegree` | 64 | `rcf.algebraic.commonDegree` | `common-field degree (rcf.algebraic.commonDegree) exceeded: limit 64, …` | [hex-real-coefficients](../../HexRealCoefficients/SPEC/hex-real-coefficients.md) |
| `rcf.algebraic.maxDoublings` | 10 | `rcf.algebraic.maxDoublings` | `algebraic interval refinement budget exhausted; increase rcf.algebraic.maxDoublings or rcf.algebraic.directDepth`, without the value | hex-real-coefficients |
| `rcf.algebraic.directDepth` | 256 | `rcf.algebraic.directDepth` | as `maxDoublings` in fixed-field refinement; in polynomial cell construction, `polynomial root isolation remains unresolved with the current search limits …`, which does not name it | hex-real-coefficients |
| `EvalGuard.maxExponent` | 64 | none | `coefficient exponent (uninterruptible-evaluation guard) exceeded: limit 64, …` | hex-real-coefficients |
| `EvalGuard.maxNodes` | 100000 | none | `coefficient tree nodes (uninterruptible-evaluation guard) exceeded: limit 100000, …` | hex-real-coefficients |
| `EvalGuard.maxBits` | 2¹⁸ bits | none | `coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested N` | hex-real-coefficients |
| `EvalGuard.maxEndpointBits` | 2²⁴ bits | none | `coefficient bits (uninterruptible-evaluation guard) exceeded: limit 16777216, requested N` | hex-real-coefficients |
| `fieldWorkLimit` | 2²³ bits | none | `field operation bits (uninterruptible-evaluation guard) exceeded: limit 8388608, requested N` | hex-real-coefficients |
| `maxChainWork` | 10¹⁰ | none | `remainder-chain work W of one pseudo-division exceeds the limit 10000000000` | hex-real-coefficients |

`psatz`, whose error is `psatz: <guard>; no Positivstellensatz certificate`
(the guards of [#11917](https://github.com/kim-em/hex-dev/pull/11917); until
it lands, `psatz` instead stops at the end of its ladder or at the work
budgets `work` and `splitWork` of 40,000,000 units each, and reports `no
Positivstellensatz certificate within the search budget` in every case):

| Limit | Value | Option | Reported as | Library |
| --- | --- | --- | --- | --- |
| `ladder` | top rung `(4, 4)` | `Psatz.Options.ladder` | `ladder exhausted at (k, D) = (4, 4)` | [hex-virtual-subst](../../HexVirtualSubst/SPEC/hex-virtual-subst.md) |
| `maxColumns` | 3000 | `Psatz.Options.maxColumns` | `column guard maxColumns = 3000 reached …` | hex-virtual-subst |
| `maxTableau` | 40,000,000 entries | `Psatz.Options.maxTableau` | `tableau guard maxTableau = 40000000 reached …`, an uninterruptible-evaluation guard that its message does not mark | hex-virtual-subst |
| `centered` | 4 variables | `Psatz.Options.centered` | `centered-squares guard centered = 4 reached …` | hex-virtual-subst |
| `exactSize` | 60000 entries | `Psatz.Options.exactSize` | `exact-retry guard exactSize = 60000 reached …` | hex-virtual-subst |
| `splits` | 8 | `Psatz.Options.splits` | `degeneracy-split guard splits = 8 exhausted` | hex-virtual-subst |

`virtual_subst`, whose row in the report of `rcf` keeps only why its first
route declined; the pinned method reports the others (§ Dispatch):

| Limit | Value | Option | Reported as | Library |
| --- | --- | --- | --- | --- |
| `maxSteps` | 100000 test points | `virtual_subst (maxSteps := n)` | `stepBudget: more than maxSteps = 100000 test points` | hex-virtual-subst |
| `maxNodes` | 1000000 | `virtual_subst (maxNodes := n)` | `nodeBudget: … exceeds maxNodes = 1000000`, or `sizeEstimate: …` | hex-virtual-subst |
| `maxTerms` | 1000000 | `virtual_subst (maxTerms := n)` | `termBudget: … exceeds maxTerms = 1000000`, or `sizeEstimate: …` | hex-virtual-subst |
| `denseGuard` | `maxHeartbeats × 1000` coefficients, 2 × 10⁸ under `maxHeartbeats 0` | `maxHeartbeats` | `dense residual coefficients (uninterruptible-evaluation guard) exceeded: limit L, requested N` | hex-virtual-subst |

`virtual_subst`'s `maxReplay` and `maxSearch` apply only to its
`certificate` and `refute` modes, which `rcf` does not use.

`nra` and `cad`:

| Limit | Value | Option | Reported as | Library |
| --- | --- | --- | --- | --- |
| `exportDegree` | 64 | none | `sample field degree (uninterruptible-evaluation guard) exportDegree = 64 exceeded: …` | [hex-coverings](../../HexCoverings/SPEC/hex-coverings.md#search-termination-and-fall-through) |
| `exportFuel` | 12 doublings | none | `isolation precision (uninterruptible-evaluation guard) exportFuel = 12 exhausted: …` | hex-coverings |

Purification stops no method, but `maxBits` (4096 bits) can weaken the
purified goal: a closed scalar whose evaluation exceeds it has no value, and
when it is purified as an opaque term, the purification line of the report
names the guard and its variable (§ Purification).

Other constants are strategy choices that change which route runs, not
whether a method can finish: `replayDetSize` (8) sends a projection to
Collins' operator, `eliminantCap` (1024) to direct isolation over a common
field, the bisection fuel of `Hex.Coverings.Enclose` (128) to a Tarski
certificate, and the `psatz` work units `firstWork` to the search with
degeneracy splits. The `virtual_subst` rerun without context hypotheses is
bounded by the attempt's allowance; it is strategy, because it only hands off
to the final with-hypotheses run, which is unbounded at `maxHeartbeats 0`.

These limits do not yet name themselves in the error, and each is being
named or removed:

| Limit | Value | Library |
| --- | --- | --- |
| precision ladder of a registered constant's enclosure | 2⁻⁶⁴ | hex-real-coefficients |
| root bracket and gap search of a constant-coefficient polynomial | 2³¹, 64 tries | hex-real-coefficients |
| `Relations` rewrite: `maxTerms`, `maxExponent`, `maxBits` | 512, 64, 4096 | hex-real-coefficients |
| unfolding fuel of the polynomial-syntax parser | 16 | hex-rcf |
| a Gauss pivot above `maxTerms`, skipped and reported as `degreeExceeded` | 1000000 | hex-virtual-subst |
| dense coefficient slots of `coeffsIn`, unguarded | none | hex-coverings |

## Kernel replay and `maxHeartbeats`

`cad` and `nra` close a goal by asking the kernel to check `check = true`,
where `check` is the fully applied checker (`checkQE`,
`Covering.checkRefutationWith` or `checkModel`) on the exported certificate.
After its first counted step, both `maxHeartbeats` and cancellation stop this
replay, so it has no uninterruptible-evaluation guard (#11435). Its limits
differ from the elaborator's in three ways:

- **Units.** The kernel receives `maxHeartbeats × 1000`, but counts it in
  kernel steps: one per `whnf_core`, `infer_type_core` or `is_def_eq_core`
  call, on a counter separate from the elaborator's count of small
  allocations. It checks for cancellation at the same points. The default
  therefore allows 200M kernel steps. On the replays measured, one kernel step
  cost about 3.6 allocation heartbeats (sphere-product, `cad`), 5.6 (Kahan,
  `cad`) and 6 (zankl `matrix-1-all-43`, `nra`). At those rates 200M steps is
  720M, 1.12G and 1.2G allocation heartbeats. These replays take about 100M,
  150M and 30M kernel steps, so the default does not stop them. The kernel
  stops with `(kernel) deterministic timeout` once its count exceeds
  `maxHeartbeats × 1000`; `maxHeartbeats 0` disables the limit.
- **Scope.** The kernel's counter is per thread, and running a task resets
  it. Under `Elab.async`, which the command line and
  the language server turn on by default, each replay runs in its own task, so
  it starts from zero and its work is not charged against the elaborator's
  budget for the goal. Under `Elab.async false` the replay continues the
  calling thread's kernel count, and its allocations also count against the
  elaborator's budget.
- **Uncounted start.** Before its first counted step the kernel runs
  `sharecommon` over the declaration's value and type, then checks the type
  for metavariables and free variables. Neither heartbeats nor cancellation
  can stop this part. Re-adding each replay's declaration on a thread whose
  kernel count already exceeded the limit, so that the kernel stopped at its
  first counted step, took 4.7 to 7.6 s for sphere-product (6.9M objects in the
  checked term), 7.4 to 9.2 s for `matrix-1-all-43` (5.05M) and 17.6 s for
  Kahan (15.9M): 0.7 to 1.8 µs per object. The project accepts this cost
  rather than guarding it (#11435).

## Tests

`HexRealTactic/Tests.lean` (library `HexRealTacticTests`) holds the tests.
The closed-coefficient goals, `Real.sqrt 2` and `π` through a registered
enclosure, are in `conformance/HexRealTactic/Coefficients.lean`, because
they import `HexRealCoefficients`. The tests cover:

- representative goals of each method;
- hypothesis hints;
- one test per `method :=` value whose error is that method's own false
  verdict;
- `methods :=` restrictions;
- shapes and hypotheses: an antecedent inside a block, a false verdict that
  ignored a hypothesis falling through, and the `virtual_subst` rerun
  without hypotheses;
- the all-methods-failed and false-verdict errors;
- purification: division, inverse, square root, absolute value, `max`,
  `min`, literal real exponents, opaque terms and casts, nested terms,
  the leading block, hints, and a true goal whose purified form is false;
- closed goals under a dummy quantifier and rational separation, in the
  conformance file;
- the method tactics on their own;
- the axioms of proved theorems.

`HexRealTactic/RationalTests.lean` tests goals over `ℚ`: the `zulip-exists`
rows of the usefulness corpus, quantifier alternation, rational constants
and division by `0`, rational variables of the local context with linear and
nonlinear hypotheses, a pinned method, the declines, and the axioms.
