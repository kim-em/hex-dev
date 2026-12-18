/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual
import HexRealCoefficients
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
-- The `first | positivity | nlinarith | rcf` examples leave some
-- alternatives unused by design.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

#doc (Manual) "Deciding real arithmetic with `rcf`" =>
%%%
tag := "hex-real-tactic"
%%%

`rcf` decides statements about real numbers built from polynomial equations
and inequalities. The statement may combine them with `∧`, `∨`, `¬`, `→` and
`↔`, quantify over `ℝ` with `∀` and `∃` in any arrangement, and mention real
variables and hypotheses of the local context. On such a goal `rcf` either
proves it, reports that it is false, or explains why it could not decide it.
The methods run until they decide the goal or reach `maxHeartbeats`; a few
remaining limits, on degrees and certificate size, can still leave a goal in
the fragment undecided, and the message then names the limit (see
{ref "hex-real-tactic-hard-goals"}[hard goals]).
Every proof is checked by the Lean kernel and uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

The first-order theory of the real numbers with addition, multiplication and
order is decidable: this is Tarski's theorem, and the structures it applies to
are the real closed fields. `rcf` is a front-end over four decision procedures
for that theory and a search for Positivstellensatz certificates, each of
which produces a certificate that the kernel checks.
It needs no hints and no witnesses.

# Imports
%%%
tag := "hex-real-tactic-imports"
%%%

```
import HexRealCoefficients
```

`import HexRealCoefficients` provides `rcf` with rational coefficients and with
closed real constants as coefficients, among them square roots and other real
roots of rationals, such as `√2`, and `π`, read with Mathlib's twenty-digit
bounds on `π` (see {ref "hex-real-tactic-constants"}[constants]).
`import HexRealTactic` alone provides `rcf` with rational coefficients. Both
depend on Mathlib. Every example in this chapter is checked with
`import HexRealCoefficients`. The libraries are still incubating
in `hex-dev` and have not been released.

Run files that use `rcf` through `lake build`, `lake lean <file>` or the
editor. Plain `lean` and `lake env lean` do not load the native libraries
that implement Hex's compiled code, and when `rcf` reaches the handler of a
closed coefficient, such as `√2`, `π` or an algebraic number, the Lean
process aborts with
`libc++abi: terminating due to uncaught exception of type lean::exception`
rather than reporting an error in the file.

# A first look
%%%
tag := "hex-real-tactic-first-look"
%%%

Each of the following is one call. The first is the two-variable case of the
inequality of arithmetic and geometric means, the second is Cauchy–Schwarz in
the plane, and the third follows from the hypothesis by a nonlinear argument
that `linarith` cannot find.

```lean
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  rcf

example (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤
      (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  rcf

example (a b : ℝ) (h : a ^ 2 + b ^ 2 = 2) : a * b ≤ 1 := by
  rcf
```

Existential statements need no witness, even when every witness is
irrational. Here two unit circles meet in a point above the axis, and
`x ^ 4 + 4x + 3`, whose minimum is `0` at `x = -1`, is nonnegative:

```lean
example : ∃ x y : ℝ, x * x + y * y = 1 ∧
    (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by
  rcf

example (x : ℝ) : x ^ 4 + 4 * x + 3 ≥ 0 := by
  rcf
```

Quantifiers may alternate. The first goal below is the shape of an `ε`–`δ`
argument, the second says that every nonnegative real has a square root, and
the third that the reals are dense:

```lean
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by
  rcf

example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by
  rcf

example : ∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b := by
  rcf
```

An equivalence between a quantified formula and a quantifier-free one is a
statement of quantifier elimination. `rcf` checks it like any other goal:
here, the quadratic `y ^ 2 - x * y + a` is nonnegative for every `y` for some
choice of `x` exactly when `a ≥ 0`.

```lean
example (a : ℝ) :
    (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by
  rcf
```

# What `rcf` decides
%%%
tag := "hex-real-tactic-scope"
%%%

The goal must be a formula of the language described in
{ref "hex-real-tactic-language"}[the formula language of `rcf`]. In short:

* *Terms* are polynomials in real variables with integer and rational
  literal coefficients: `+`, `-`, `*`, division by a nonzero numeral, and
  powers with a literal natural exponent.
* *Atoms* compare two terms with `=`, `≠`, `<`, `≤`, `>` or `≥`.
* *Formulas* combine atoms with `True`, `False`, `¬`, `∧`, `∨`, `→` and `↔`,
  and quantify over `ℝ` with `∀` and `∃`, including bounded forms such as
  `∀ x > 0, …` and `∃ x ∈ Set.Ioc a b, …`.
* Real variables of the local context are *parameters*: the goal is proved
  for every value of them. Hypotheses of the local context that are formulas
  of the same language are used as assumptions (see
  {ref "hex-real-tactic-hypotheses"}[hypotheses]).

Closed constants such as `√2` and `π` may appear as coefficients of
one-variable goals (see {ref "hex-real-tactic-constants"}[constants]).
Division by a variable, square roots, absolute values, `max`, `min` and other
functions are outside this language, but `rcf` brings most such goals into
it by *purification*: each such term becomes a fresh variable with a
polynomial constraint (see
{ref "hex-real-tactic-nonpolynomial"}[non-polynomial terms]).

# How `rcf` chooses a method
%%%
tag := "hex-real-tactic-dispatch"
%%%

`rcf` tries five methods in a fixed order and stops at the first that proves
the goal:

1. *Univariate* (`rcf (method := .rcf)`): the decision procedure of
   {ref "hex-rcf"}[HexRCF] for one quantified real variable. It isolates the
   real roots of the polynomials in the goal, checks the formula on each
   root and on each interval between them, and certifies the result with
   Sturm sequences. It applies when the goal has exactly one real
   quantifier, at its head, and mentions no real variable of the local
   context.
2. *Positivstellensatz* (`rcf (method := .psatz)`): a universal polynomial
   goal. The negated goal and the hypotheses are refuted by a nonnegative
   combination of their products and of squares, found by linear
   programming and checked by the kernel as one polynomial identity. When
   that search fails, a second search, with its own work budget, may assume
   non-strict linear atoms `p ≥ 0` strict; a certificate that needs such an
   assumption splits the atom into the cases `p > 0` and `p = 0`, and each
   case is searched afresh, with at most eight splits.
3. *Virtual substitution* (`virtual_subst`, see
   {ref "hex-virtual-subst"}[virtual substitution]): quantifier elimination for
   goals of degree at most two in each quantified variable, with any
   quantifier structure.
4. *Cylindrical algebraic coverings* (`nra`, see
   {ref "hex-coverings"}[coverings]): a block of `∀` or a block of `∃` over a
   quantifier-free body, with no fixed degree bound.
5. *Cylindrical algebraic decomposition* (`cad`, see
   {ref "hex-cad"}[CAD]): any formula of the language, including quantifier
   elimination statements `P ↔ R`.

The order follows the measured cost of each method on goals it proves
([SPEC](https://github.com/kim-em/hex-dev/blob/main/HexRealTactic/SPEC/hex-real-tactic.md#dispatch-order)).
Before trying a method, `rcf` reads the shape of the goal syntactically and
skips methods that cannot apply: the univariate method unless the goal has
exactly one real quantifier, at its head, and no real variable of the
context; `psatz` unless the goal is a universal sentence with one block of
`∀`; `nra` when quantifiers alternate; and the four polynomial methods
when the goal contains `Real.pi`, `Real.sqrt`, `Real.exp`, `Real.log`, a
trigonometric function or a real power. Other terms outside the language,
such as `|x|` or `p / q`, reach the method and are refused by its reader,
with a message naming the term. Each attempt runs with a fresh
heartbeat budget; if it fails, its partial work is discarded and the next
method runs on the original goal.

When no method proves the goal and it contains terms outside the language,
`rcf` purifies it and runs those of virtual substitution, `nra` and `cad`
that `methods` allows again (see
{ref "hex-real-tactic-nonpolynomial"}[non-polynomial terms]). A goal with no
real variable at all, such as `√2 < 1.4143`, is given to the univariate
method as `∀ _x : ℝ, …`.

To see what happened, turn on the dispatch trace. It shows the shape that
was read, which methods were skipped and why, and the wall time of each
attempt:

```lean
set_option trace.rcf.dispatch true in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  rcf
```

The method tactics `virtual_subst`, `nra` and `cad` are also available on
their own; `rcf` adds no proof step beyond theirs.

# Options
%%%
tag := "hex-real-tactic-options"
%%%

* `rcf (method := .m)` runs only the method `m`, one of `.rcf`,
  `.psatz`, `.virtualSubst`, `.nra` and `.cad`, even where the shape check would skip
  it, and reports that method's own error. It takes precedence over
  `methods`. The default, `.auto`, dispatches.
* `rcf (methods := [.m₁, …])` restricts the methods that dispatch may try.
  The order stays the dispatch order.
* `rcf (purify := false)` turns off purification and the treatment of goals
  without real variables.
* `rcf (separate := false)` keeps the treatment of goals without real
  variables but does not first separate a closed comparison (`<`, `≤`, `>`,
  `≥` or `≠`) by a rational `q`, proving each side's comparison with `q` on
  its own.
* `rcf [h₁, …]` lists the hypotheses that virtual substitution uses. See
  {ref "hex-real-tactic-hypotheses"}[hypotheses].

```lean
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by
  rcf (methods := [.cad])

example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by
  rcf (method := .nra)
```

# Reading the result
%%%
tag := "hex-real-tactic-failures"
%%%

An `rcf` call ends in one of three ways.

*Proved.* The goal is closed by a kernel-checked proof.

*False.* A method found the goal false by an exact computation. For a goal
with parameters, this means that some values of the parameters satisfy the
hypotheses the method used and falsify the goal. A false verdict is a
diagnostic computed by the method's compiled code, not a proof of the
negation. When the local context has no propositional hypothesis and no
hints were given, every method decides the same sentence, so dispatch stops
at the first false verdict:

```lean
/--
error: rcf: the goal is false, so no further method was
  tried.
  univariate  the existential sentence is false.
  Every relevant decomposition cell was checked and
  found false, so there is no witness
-/
#guard_msgs (whitespace := lax) in
example : ∃ x : ℝ, x * x < 0 := by
  rcf
```

*Undecided.* No method proved the goal. The error has one line per method
that ran, in dispatch order, saying how it failed; then a line for each
method that does not accept the goal's shape, and one naming the methods
that `methods` excludes. An attempt that took a second or more shows its
time. With hypotheses in the context, a method's own false verdict can
appear on its line: the methods use different hypotheses, so dispatch goes
on to the next one, and the error says that the goal may be false. When
there is a next step to try, the error ends with it.

```lean
/--
error: rcf: no method proved the goal.
  nra  not applicable: it needs one block of quantifiers
  that are all `∀` or all `∃`
  not allowed by `methods`: univariate, psatz,
  virtual_subst, cad
-/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by
  rcf (methods := [.nra])
```

The common reasons are:

* `not applicable`: the goal has a shape the method does not accept. The
  line says which.
* `` `y` has degree 5, above the quadratic bound 2`` (virtual substitution):
  a quantified variable occurs with degree above two, and the residual could
  not be handed on. `rcf (method := .virtualSubst)` gives the full reason.
* `limit L = v reached: …` (`nra`, `cad`): the search or the certificate
  export reached the named limit `L` at its value `v`.
* `stopped at maxHeartbeats N, in <stage>`: the method ran out of time;
  raise `maxHeartbeats` (see {ref "hex-real-tactic-hard-goals"}[hard goals]).
* `<limit> (fixed limit) … exceeded`: a single step that heartbeats cannot
  interrupt would be too large, so the method declined before starting it.
  No option raises a fixed limit.
* a refusal of the formula language, such as `division by a non-constant
  expression is unsupported` followed by the term: the goal contains
  something outside the language, such as `p / q` with `q` a variable.

A method that found the goal false *without using some hypothesis* does not
report the goal false: the hypothesis it ignored may be what makes the goal
true. It says `could not decide the goal` and names each hypothesis it did not
use and why. Here `|x|` is outside the formula language, so `cad` decides the
goal without `h`, finds it false for `x = 0`, and reports that it could not
decide it:

```lean
/--
error: cad: could not decide the goal: without the
  hypotheses it did not use, the goal is false for some
  value of the parameters. The goal may hold under them.
  Not used:
h : |x| < 1
  unsupported polynomial expression: `abs` is not a
  polynomial operation
    |x|
-/
#guard_msgs (whitespace := lax) in
example (x : ℝ) (h : |x| < 1) : ∃ y : ℝ, x * y = 1 := by
  rcf (method := .cad)
```

So a false verdict from `rcf` always concerns the goal with all of its
hypotheses.

# Hard goals and `maxHeartbeats`
%%%
tag := "hex-real-tactic-hard-goals"
%%%

No method declines a goal because of a cell count or a determinant size.
Each attempt runs with a fresh `maxHeartbeats` budget, and the compiled
loops of `nra` and `cad` (search, projection, lifting, certificate export
and the compiled self-check of the certificate) check the budget and
cancellation at every sample, factorization, determinant and cell. On a
hard goal an attempt therefore usually runs until the heartbeat limit, its
row in the error reads `stopped at maxHeartbeats N, in <stage>`, and
dispatch goes on to the next method. A goal that defeats
every method can so take one budget per method tried before `rcf` reports.
Pinning the method avoids spending the others' budgets, and
`set_option maxHeartbeats N in`, written before the declaration, raises the
limit for that declaration. Inside the proof, as a tactic, `set_option
maxHeartbeats` does not change the limit of the running declaration.
Under `maxHeartbeats 0` only the final attempt runs without a limit: the
last applicable allowed method on the goal as stated, or, when none
applies, the last on the purified goal. The shape scans and the
purification that attempt depends on also run without a limit; every other
attempt gets the default budget of 200000. A single call between two
checks can still run past the limit: one root isolation, or `cad`'s
collection of the free cells.

A few limits remain, and a method that reaches one names it and its value:
the certificate size of the `nra` and `cad` exporters (`exportDegree` and
`exportFuel`), and the step and term budgets of
virtual substitution (`maxSteps`, `maxNodes` and `maxTerms`). The
univariate method has no degree limit: its certificate builder and the
products and powers of its parser check the heartbeat budget as they go.
Its reader refuses a closed coefficient or a `rcf_ring` comparison whose
tree has more than 100000 nodes, and a formula whose expanded tree has more
than 20000 atoms and connectives.

Some steps cannot be interrupted at all: once they start, neither
`maxHeartbeats` nor cancellation stops them. They are bounded in advance by
*uninterruptible-evaluation guards*, which decline by name, so dispatch goes
on to the next method. The report of `rcf` calls those of the univariate
method and of closed coefficients, which no option raises, fixed limits; a
pinned method's own error names the guard:

* in the univariate method, a reflected value whose unreduced numerators or
  denominators would exceed 16384 bits (`reflected coefficient bits`), and
  a product of parsed polynomials whose cleared coefficients total more than
  4096 bits (`polynomial coefficient bits`), since one big-integer multiply
  or gcd is a single step;
* in virtual substitution, a residual handed to the univariate method that
  needs more dense coefficients than `maxHeartbeats × 1000` (the default
  200000000 when `maxHeartbeats` is `0`), since the translation allocates them in one step
  (`dense residual coefficients`);
* for a closed coefficient (`HexRealCoefficients`), a natural-power exponent
  or root degree above 64, and a coefficient tree of more than 100000 nodes,
  since each power, root or product of its value is one compiled step;
* rational arithmetic that the reader evaluates, such as the argument of a
  square root in a closed coefficient, a divisor such as the `3 ^ 200000`
  in `x / 3 ^ 200000`, or a cast of a rational, when a bound computed
  before evaluation on the size of its result exceeds 2^18 bits; and, for
  a closed coefficient computed in an algebraic number field, a value whose
  coordinates' numerators and denominators exceed 2^18 bits in total
  (`coefficient bits`);
* for a closed coefficient computed in an algebraic number field, a single
  product or inverse whose worst-case size exceeds 2^23 bits
  (`field operation bits`), checked before the operation runs;
* when a goal's closed coefficients include a registered constant such as
  `π`, which is handled through rational interval enclosures, an endpoint
  above 2^24 numerator and denominator bits, or an interval product or
  quotient whose operands' endpoints total more (`coefficient bits`).

Elsewhere, the reader of `psatz`, virtual substitution, `nra` and `cad`
computes powers of numerals, such as the `3 ^ 200000` in
`x * 3 ^ 200000`, step by step like other products, so they stop at
`maxHeartbeats` rather than at a size limit.

```lean
/--
error: rcf: coefficient bits
  (uninterruptible-evaluation guard) exceeded:
  limit 262144, requested 262145
-/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ, x ^ 2 + Real.pi + Real.sqrt
    ((((2 : ℝ) ^ (64 : ℕ)) ^ (64 : ℕ)) ^ (64 : ℕ)) > 0 := by
  rcf (method := .rcf)
```

```lean
/--
error: rcf: reflected coefficient bits
  (uninterruptible-evaluation guard) exceeded:
  limit 16384
-/
#guard_msgs (whitespace := lax) in
example : ∀ x : ℝ,
    (2 * x) ^ 20000 = (2 * x) ^ 20000 := by
  rcf (method := .rcf)
```

The kernel's check of a certificate has its own count. The elaborator
allows `maxHeartbeats × 1000` small allocations; the kernel receives the
same number but counts kernel steps, so the default allows 200 million
steps. On three large `nra` and `cad` replays measured, a kernel step cost
about 3.6 to 6 allocation heartbeats. A check that exceeds the limit stops
with `(kernel) deterministic timeout`. With `Elab.async`, the default on the
command line and in the editor, each check runs in its own task and is not
charged to the elaborator's budget for the goal; with `Elab.async false` it
continues the calling thread's kernel count, and its allocations count
against the elaborator's budget. Before its first counted
step the kernel prepares the term, and neither heartbeats nor cancellation
stop that part; on the three certificates measured it took 0.7 to 1.8 µs
per object of the checked term, 4.7 to 17.6 s in all
([SPEC](https://github.com/kim-em/hex-dev/blob/main/HexRealTactic/SPEC/hex-real-tactic.md#kernel-replay-and-maxheartbeats)).

# Hypotheses
%%%
tag := "hex-real-tactic-hypotheses"
%%%

The methods read hypotheses differently:

* The univariate method reads only the goal and, for each variable `y` of
  the goal, the first hypothesis `y = c` or `c = y` giving it a closed value
  `c`.
* `psatz` uses the hypotheses listed as hints `rcf [h₁, …]`, and without
  hints those that `nra` uses for a universal goal.
* `nra` uses, for a universal goal, every hypothesis of the local context
  that is a quantifier-free formula of the language over the real variables
  of the context. Antecedents inside the goal, as in `∀ x, x > 0 → …`, are
  part of the goal and must be in the language. For an existential goal it
  uses no hypothesis, and the goal may not mention real variables of the
  context.
* `cad` uses the same hypotheses as `nra`, and also on existential goals.
* Virtual substitution uses the hypotheses listed as hints `rcf [h₁, …]`;
  hints affect only this method.
  Without hints, dispatch first gives it the hypotheses `nra` and `cad` would
  use, and, if that fails, runs it again with none, since a hypothesis the
  goal does not need can raise its degree.

```lean
example (b : ℝ) (h : b ^ 2 < 4) :
    ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by
  rcf [h]

example (x : ℝ) (h : 0 < x) : ∃ y : ℝ, x * y = 1 := by
  rcf

example (x : ℝ) (hx : x * x = 1) :
    ∀ y : ℝ, y * y = 1 → x * y ≤ 1 := by
  rcf
```

Hypotheses about other types, and real hypotheses outside the language, are
not used, and the methods report which ones they dropped when that matters
(see {ref "hex-real-tactic-failures"}[reading the result]).

# Constants: `π` and square roots
%%%
tag := "hex-real-tactic-constants"
%%%

With the coefficient import of {ref "hex-real-tactic-imports"}[imports],
`rcf` accepts closed real constants as coefficients of a one-variable goal:
square roots and other real roots of rationals, arithmetic combinations of
them, and `π`. The univariate method decides such a goal by exact arithmetic
in a real number field for algebraic constants, and by certified rational
bounds for `π`:

```lean
example : ∀ x : ℝ, x ^ 2 + Real.sqrt 2 > 0 := by
  rcf

-- (x - √2) ^ 2 ≥ 0, with equality at x = √2.
example : ∀ x : ℝ, x ^ 2 - 2 * Real.sqrt 2 * x + 2 ≥ 0 := by
  rcf

example : ∀ x : ℝ, x ^ 2 + Real.pi > 0 := by
  rcf

-- The discriminant π ^ 2 - 12 is negative.
example : ∀ x : ℝ, x ^ 2 - Real.pi * x + 3 > 0 := by
  rcf

example : ∃ x : ℝ, x ^ 2 = Real.pi ∧ 1 < x ∧ x < 2 := by
  rcf
```

The univariate method needs exactly one real quantifier, at the head of a
quantifier-free body, and no real variable of the context. A comparison of
constants alone is given to it under a dummy quantifier:

```lean
example : 3.1415 < Real.pi := by
  rcf

example : Real.sqrt 2 < 1.4143 := by
  rcf
```

The polynomial methods do not read constants. In a goal with several
variables, purification replaces `π` by a variable `t` with the bounds
`3.14 < t < 3.15`, which suffices when the goal holds for every `t` in that
range:

```lean
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 + Real.pi > 3 := by
  rcf
```

When the goal needs more than those bounds, the methods find the purified
goal false, which does not decide the original goal, and `rcf` fails.

Algebraic constants are represented exactly, so identities between them are
decided too. `π` is known only through its rational bounds: a goal is proved
when the bounds certify every sign and root fact the decision needs, as in
the examples above, and a statement that would need the exact value of `π`,
such as an identity between transcendental numbers, is not proved. Other
constants, such as `Real.exp 1`, can be registered with an enclosure and a
proof that it contains the constant, as described in {ref "hex-rcf"}[HexRCF].

# Non-polynomial terms
%%%
tag := "hex-real-tactic-nonpolynomial"
%%%

A goal with `1 / x`, `Real.sqrt x` or `|x|` is outside the language of the
polynomial methods. When no method proves such a goal, `rcf` *purifies* it:
each term outside the language becomes a fresh variable with a polynomial
constraint, and virtual substitution, `nra` and `cad` run again on the
result.

```lean
example (x : ℝ) (hx : 0 < x) : x + 1 / x ≥ 2 := by
  rcf

example : ∀ x : ℝ, |x| ≥ x := by
  rcf

example (x y : ℝ) (h : x ≤ y) : max x y = y := by
  rcf
```

Division, inverses, square roots, absolute values, `max`, `min` and powers
with a literal exponent are *interpreted*: the constraint has exactly one
solution, the value of the term (including Lean's `a / 0 = 0` and
`√e = 0` for `e < 0`). {ref "hex-real-tactic-language-purify"}[The formula
language] lists the constraints. Other terms are *opaque* and are only
given a sign fact: `Real.exp x` is positive, a natural-number cast is
nonnegative, `π` lies between 3.14 and 3.15, and an application such as
`f x` or `Real.log x` gets no fact. Terms in the variables of the leading
`∀` block and of the context are replaced, in the goal and in the
hypotheses; a term under an `∃` or a nested quantifier is left in place, and
the methods refuse it.

A proof of the purified goal proves the original goal. A failure after
purification decides nothing, because opaque terms lose information and a
method may drop hypotheses: a false verdict on the purified goal is
reported as "could not decide". The error lists the replaced terms and the
attempt of each method after purification. The inequality `eˣ ≥ x + 1`
holds, but the fact `0 < t` about `t = eˣ` is not enough to prove it:

```lean
/--
After purification (ρ₁ := Real.exp x
  (opaque terms generalized)):
  virtual_subst  the formula it read from the purified
  goal is false
-/
#guard_msgs (whitespace := lax, substring := true) in
example : ∀ x : ℝ, Real.exp x ≥ x + 1 := by
  rcf
```

The full error begins with `rcf: no method proved the goal.` and the line
of each method on the original goal, followed by the lines checked above,
one such line each for `nra` and `cad`, and the suggestion to state facts
about the purified terms as hypotheses.

When purification is not enough, the remedy is to replace the term by hand,
with the facts the proof needs. For a term under an `∃`, or a term about
which more is known than its sign, prove the fact about the original term
and generalize it:

```lean
example (x : ℝ) (hx : 0 < x) :
    Real.exp x + 1 / Real.exp x ≥ 2 := by
  have h : Real.exp x * (1 / Real.exp x) = 1 := by
    field_simp
  have hp : 0 < Real.exp x := Real.exp_pos x
  generalize Real.exp x = t at h hp ⊢
  rcf
```

`generalize` replaces `Real.exp x` by `t` in the facts and in the goal. The
new goal implies the original, by taking `t := Real.exp x`, so proving it is
enough; if `rcf` finds it false, that says nothing about the original goal.
A term that mentions a quantified variable must be generalized after that
variable is introduced, for example after `intro x`.

# Performance
%%%
tag := "hex-real-tactic-performance"
%%%

All times below are wall-clock times on a shared development host, include
the kernel check, and depend on the host; they are observations, not
budgets.

* *Small goals.* On the twenty goals of the dispatch measurement, a
  successful attempt, including the kernel replay, takes 4 to 6 ms with the
  univariate method, 120 to 510 ms with virtual substitution, and from 0.2 s
  to several seconds with `nra` and `cad`
  ([SPEC](https://github.com/kim-em/hex-dev/blob/main/HexRealTactic/SPEC/hex-real-tactic.md#dispatch-order),
  data in `reports/data/hex-real-tactic-dispatch.json`).
* *Goals from Mathlib, competitions and Zulip.* A study of 486 such goals
  ([kim-em/hex-dev#11365](https://github.com/kim-em/hex-dev/pull/11365),
  measured on the `rcf` front-end of kim-em/hex-dev#11284) found `rcf`
  typically takes 0.2 to 2 s, three to six times the time of `nlinarith` on
  goals both prove. On the polynomial miniF2F statements `rcf` proves 47 of
  55 and `nlinarith` without hints 28. On the 55 Mathlib `nlinarith` call
  sites whose goal could be checked standalone (of 97 selected), `rcf`
  proves 53 and `nlinarith` 52, and the median ratio of their times on goals
  both prove is 5.9.
* *Larger goals.* Cost grows quickly with the number of variables and the
  degree; full CAD is doubly exponential in the number of variables in the
  worst case. In the study `rcf` timed out (60 s) on ten goals, among them
  Mathlib goals with eight to ten variables and many linear hypotheses that
  `nlinarith` proves in under 0.3 s. On a set of 52 SMT-LIB QF\_NRA
  instances and one further goal, it decides 27 (proves them or finds them
  false) with a 900 s timeout per instance, as many as its best single
  method
  ([scoreboard](https://github.com/kim-em/hex-dev/blob/main/reports/data/hex-real-tactic-scoreboard.md)).
  These figures do not include the `psatz` method. With it, `rcf` proves
  within 60 s ten goals of the study that it did not prove without it, all
  ten by `psatz`; one goal proved before in 46 s times out in both
  configurations when rerun. The degeneracy case splits of `psatz` add one
  more goal, a product bounded on a box, and lose none. On the SMT-LIB set
  it decides 27 instances with and without `psatz`
  ([SPEC](https://github.com/kim-em/hex-dev/blob/main/HexRealTactic/SPEC/hex-real-tactic.md#dispatch-order)).
  In a later paired measurement at the default `maxHeartbeats` with a
  900 s timeout, `rcf` decides 34 of these 53 instances without the cell
  and determinant budgets the methods used to have, and 30 with them
  ([SPEC](https://github.com/kim-em/hex-dev/blob/main/HexRealTactic/SPEC/hex-real-tactic.md#no-size-budgets)).

# `rcf`, `positivity`, `nlinarith` and `linear_combination`
%%%
tag := "hex-real-tactic-comparison"
%%%

Mathlib's tactics for real arithmetic solve different problems:

* `positivity` proves `0 < e`, `0 ≤ e` and `e ≠ 0` by the syntactic structure
  of `e`. It is fast and understands `Real.sqrt`, `Real.exp`, absolute values
  and many other functions. It uses hypotheses only as sign facts about
  subterms, never in combination.
* `nlinarith` adds the products of pairs of hypotheses and hint terms, and
  the squares it detects, to the hypotheses, and then calls `linarith`,
  which looks for a nonnegative linear combination of these facts that is
  contradictory. It is fast and treats any term it does not
  understand as an atom, but it is incomplete: many true inequalities need
  hints such as `sq_nonneg (x - y)`, and it gives no verdict when it fails.
  It proves goals of the form "hypotheses imply a comparison" and does not
  prove existential statements or disjunctions.
* `linear_combination e` proves an equality, or an inequality, from the
  combination `e` of hypotheses that you supply. `polyrith`, which found such
  combinations for equalities with an external computer algebra service, no
  longer works, since that service was shut down.

The `psatz` method of `rcf` also refutes the negated goal with a nonnegative
combination of products of the hypotheses, the negated goal and squares. It
enumerates products up to a bound and finds the weights, and polynomial
multipliers for equations, by linear programming; the kernel checks the
result as one polynomial identity. It applies to universal polynomial goals
and takes hints as optional extra hypotheses.

`rcf` is a decision procedure for its fragment. It needs no hints, proves
existential, disjunctive, alternating and `↔` statements, and, given time,
tells true goals from false ones. It is slower, and only polynomial
in the variables.

`rcf` runs only its own methods. It does not try `positivity` or
`nlinarith` first. To use the fast tactics where they apply and `rcf`
otherwise, combine them:

```lean
example (x : ℝ) : 0 ≤ Real.exp x + x ^ 2 := by
  first | positivity | nlinarith | rcf

example (x : ℝ) : x ^ 4 + 4 * x + 3 ≥ 0 := by
  first | positivity | nlinarith | rcf
```

The first goal is closed by `positivity`, which `rcf` could not do since
`Real.exp x` is outside its language. In the second, `positivity` and
`nlinarith` fail and `rcf` proves it. A project can name the combination
with a macro:

```lean
macro "real_arith" : tactic =>
  `(tactic| first | positivity | nlinarith | rcf)

example (a b : ℝ) (h : a ^ 2 + b ^ 2 = 2) : a * b ≤ 1 := by
  real_arith
```

As a rule of thumb: try `positivity` for sign goals, `nlinarith` for
inequalities a short product argument proves, and `rcf` for the rest, in
particular when a quantifier, a disjunction or an existential is involved,
when `nlinarith` needs hints you cannot find, or when you want to know
whether the goal is true at all.

# What the kernel checks
%%%
tag := "hex-real-tactic-trust"
%%%

`rcf` adds no trusted step. Each method searches outside the kernel, by
compiled code, and the kernel checks the result against the method's
soundness theorem:

* the univariate method: sign tables and Sturm root counts, replayed by
  evaluation;
* virtual substitution: by default the elimination itself, which the kernel
  runs again by evaluation, together with the univariate certificate when
  the residual is handed on;
* `nra`: a covering of the space by cells, with sign and root-count facts at
  literal sample points, or an exact model;
* `cad`: the cells the quantifiers need, with sample points, projection
  identities and stack coverage.

No `native_decide`, no `Lean.ofReduceBool` and no new axiom is involved, so
a theorem proved by `rcf` depends only on the standard axioms and on the
hints you supply:

```lean (name := realTacticAxioms)
theorem amGm : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by
  rcf

#print axioms amGm
```
```leanOutput realTacticAxioms
'amGm' depends on axioms: [propext, Classical.choice, Quot.sound]
```
