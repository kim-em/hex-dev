/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic
public meta import HexRealTactic

/-!
# Conformance of `rcf`

**Oracle:** none. Each goal's truth value is derived by hand in the comment beside it, from the
algebra of the statement (a completed square, a discriminant, a sign table, an explicit witness or
counterexample), not from running `rcf`.

**Mode:** `always`.

**Covered operations:**
- `rcf` with dispatch (`.auto`);
- `rcf (method := .m)` for each of `.rcf`, `.psatz`, `.virtualSubst`, `.nra`, `.cad`;
- `rcf (methods := [...])`;
- `rcf [h₁, …]` hypothesis hints;
- `rcf (purify := false)` and `rcf (denominators := false)`;
- clearing denominators whose sign the context or an antecedent gives, before purification;
- `rcf (separate := false)`, in `Coefficients.lean`, where closed comparisons with coefficients
  such as `√2` can be separated;
- goals over `ℚ` (§ Rational goals);
- goals with `∃!`, rewritten by the definition of `ExistsUnique` (§ Unique existence);
- universal conjunctions, proved one conjunct at a time;
- `shape`, the shape pass: block, nesting, quantifier count, non-polynomial term;
- purification of interpreted, bounded and opaque terms, and `Purify.closedValue?`, its scalar
  grammar;
- `Separate.between` and `Separate.decimal`, the choice of a separating rational;
- linear substitution before `virtual_subst`, `nra` and `cad`, with only `nra` allowed: from a
  hypothesis, from the block, and in the branches of a split.

**Covered properties:**
- soundness at the interface: a true goal is closed, and a false goal is never closed. Each false
  goal below fails, and each pinned method that decides the sentence (`virtual_subst`, `nra`,
  `cad`) reports its own false verdict; `psatz` only searches for a refutation;
- a pinned method runs alone. Its error names that method only;
- `methods :=` excludes the methods not listed: a goal only an excluded method decides fails;
- a checked false verdict ends dispatch exactly when there are no hints and the context does not
  constrain the goal's variables; the all-failed report has a row for a method whose shape test
  failed and one line for the methods `methods` excludes;
- a fact given only as a hint is used;
- the shape pass counts every occurrence of a real quantifier;
- purification of interpreted terms is exact; opaque terms, an operation under a nonstandard
  instance included, are a weakening: a goal that needs the standard reading is not proved, and
  the report says opaque terms were generalized;
- the separating rational lies in the middle half of the gap between the estimates;
- every proof depends only on `propext`, `Classical.choice` and `Quot.sound`.

**Covered edge cases:**
- closed goals with no quantifier;
- a single quantified variable, and the univariate method's coefficient bound;
- alternating quantifiers `∀ ∃`;
- contradictory hypotheses;
- strict and non-strict boundaries at a double root;
- a goal that is false only at one point;
- division, absolute value and `max` (purification);
- denominators: cleared under positivity, under `≠ 0` for an equation, and declined for an
  unknown sign, a sign `≥ 0` in an order comparison, a divisor under an inner binder, and more
  than eight divisors; a false verdict on the cleared goal, reported and ending dispatch;
- `|·|`, `max` and `min` under binders: direct rewrites, case splits, and both bounds;
- a comparison that is not between reals;
- a hint on a goal over `ℚ`, and a nonlinear goal over `ℚ`;
- a local whose type mentions a variable; a goal with no allowed method that applies;
- division by zero, the inverse of zero and the square root of a negative number;
- an opaque term, a bounded one, and operations under nonstandard local instances;
- a scalar above the 4096-bit bound;
- equal, reversed or too close estimates.
-/

namespace Hex.RealTactic.Conformance

set_option rcf.times false

/-! ## Dispatch on true goals -/

-- `x² - 2x + 1 = (x - 1)² ≥ 0`.
public theorem square_nonneg' : ∀ x : ℝ, x ^ 2 - 2 * x + 1 ≥ 0 := by rcf

-- The discriminant of `x² + x + 1` is `1 - 4 < 0`, so it has no real root and is positive.
public theorem no_root : ∀ x : ℝ, x ^ 2 + x + 1 > 0 := by rcf

-- `x² + y² - 2xy = (x - y)² ≥ 0`.
public theorem amgm2 : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by rcf

-- `x = 1` is a witness.
example : ∃ x : ℝ, x ^ 3 - x ^ 2 + x - 1 = 0 := by rcf

-- For every `a`, `y = a` gives `y - a = 0`.
example : ∀ a : ℝ, ∃ y : ℝ, y - a = 0 := by rcf

-- For every `x`, `y = x² + 1` is a witness of `y > x²`.
example : ∀ x : ℝ, ∃ y : ℝ, y > x ^ 2 := by rcf

-- Closed: `2 · 3 = 6 < 7`.
example : (2 : ℝ) * 3 < 7 := by rcf

-- From `0 < a` and `a < b`, `a² < b²` since `b² - a² = (b - a)(b + a)` with both factors positive.
example (a b : ℝ) (ha : 0 < a) (hab : a < b) : a ^ 2 < b ^ 2 := by rcf

-- The hypotheses `x < 0` and `x > 0` are contradictory.
example (x : ℝ) (h₁ : x < 0) (h₂ : x > 0) : x ^ 2 < -1 := by rcf

/-! ## Each method pinned, on a goal it decides -/

-- `(x - 1)² + 1 > 0`.
example : ∀ x : ℝ, x ^ 2 - 2 * x + 2 > 0 := by rcf (method := .rcf)
-- Pins a current limitation of `psatz`, not intended behaviour: its pool holds the inequality
-- factors and the squares of variable differences only (hex-virtual-subst § Positivstellensatz),
-- so it has no `(x - c)²` term, and with one variable no square at all. Products of the negated
-- goal alone cannot cancel `x²`. If `psatz` learns this goal, flip the case to positive. The other
-- methods pinned above and below prove it.
/-- error: psatz: ladder exhausted -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, x ^ 2 - 2 * x + 2 > 0 := by rcf (method := .psatz)

-- A goal in its pool's reach: the negated goal `2xy - x² - y² > 0` plus the square
-- `(x - y)² ≥ 0` sums to the constant `0` with a strict product.
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by rcf (method := .psatz)
example : ∀ x : ℝ, x ^ 2 - 2 * x + 2 > 0 := by rcf (method := .virtualSubst)
example : ∀ x : ℝ, x ^ 2 - 2 * x + 2 > 0 := by rcf (method := .nra)
example : ∀ x : ℝ, x ^ 2 - 2 * x + 2 > 0 := by rcf (method := .cad)

/-! ## False goals are not closed

`x² - 2x + 1 = (x - 1)²` vanishes at `x = 1`, so the strict inequality fails there. -/

/-- error: rcf: -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, x ^ 2 - 2 * x + 1 > 0 := by rcf

-- No real `x` has `x² + 1 ≤ 0`: each pinned method reports its own false verdict.
/-- error: nra: the goal is false -/
#guard_msgs (substring := true) in
example : ∃ x : ℝ, x ^ 2 + 1 ≤ 0 := by rcf (method := .nra)

/-- error: cad: the goal is false -/
#guard_msgs (substring := true) in
example : ∃ x : ℝ, x ^ 2 + 1 ≤ 0 := by rcf (method := .cad)

/-- error: virtual_subst: the closed computation is false -/
#guard_msgs (substring := true) in
example : ∃ x : ℝ, x ^ 2 + 1 ≤ 0 := by rcf (method := .virtualSubst)

-- `y² = x` has no solution at `x = -1`.
/-- error: rcf: -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, ∃ y : ℝ, y ^ 2 = x := by rcf

/-! ## Restricting and hinting -/

-- Two quantified variables, so the univariate method does not apply, and it is the only one
-- allowed.
/-- error: rcf: no method proved the goal. -/
#guard_msgs (substring := true) in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 0 := by rcf (methods := [.rcf])

-- `x² + y² ≥ 0` as a sum of squares.
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 0 := by rcf (methods := [.psatz, .cad])

-- From `h : 1 ≤ x`, `x² ≥ x` since `x² - x = x(x - 1) ≥ 0`.
example (x : ℝ) (h : 1 ≤ x) : x ^ 2 ≥ x := by rcf [h]

/-! ## Purification -/

-- `|x| ≥ x` for every real `x`.
example : ∀ x : ℝ, |x| ≥ x := by rcf

-- `max x y ≥ x`.
example : ∀ x y : ℝ, max x y ≥ x := by rcf

-- For `x > 0`, `1 / x > 0`.
example : ∀ x : ℝ, x > 0 → 1 / x > 0 := by rcf

-- Without purification, the absolute value is not polynomial and no method reads the goal.
/-- error: rcf: -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, |x| ≥ x := by rcf (purify := false)

/-! ## Rational goals -/

-- Over `ℚ`: `x < y` gives `(x + y) / 2` strictly between them.
example : ∀ x y : ℚ, x < y → ∃ z : ℚ, x < z ∧ z < y := by rcf

-- Over `ℚ`, a nonlinear goal: `x² = 2` has no rational solution, but `rcf` transfers only linear
-- sentences, so it declines.
/-- error: rcf: -/
#guard_msgs (substring := true) in
example : ¬∃ x : ℚ, x ^ 2 = 2 := by rcf

/-! ## Universal conjunctions -/

-- Both conjuncts hold: `x² + 1 > 0`, and `(x - y)² ≥ 0`.
example : ∀ x y : ℝ, x ^ 2 + 1 > 0 ∧ x ^ 2 + y ^ 2 ≥ 2 * x * y := by rcf

-- The second conjunct fails at `x = 0`.
/-- error: rcf: conjunct 2 of 2 -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, x ^ 2 + 1 > 0 ∧ x ^ 2 > 0 := by rcf

/-! ## A comparison that is not real -/

/-- error: rcf: the goal has a comparison whose sides are not real numbers -/
#guard_msgs (substring := true) in
example : (0 : ℕ) = 1 := by rcf

/-! ## Unique existence -/

#guard_msgs in
/-- `a * x + b = 0` with `a ≠ 0` has the one solution `x = -b / a`. -/
public theorem linear_unique (a b : ℝ) (ha : a ≠ 0) : ∃! x : ℝ, a * x + b = 0 := by rcf

-- Every occurrence is rewritten, in a conjunction and nested: `x = -a` and `x = a / 2`; and
-- `y = 1` forces `x = -1`.
#guard_msgs in
example (a : ℝ) : (∃! x : ℝ, x + a = 0) ∧ ∃! x : ℝ, 2 * x = a := by rcf

#guard_msgs in
example : ∃! x : ℝ, ∃! y : ℝ, x + y = 0 ∧ y = 1 := by rcf

-- Metadata inside the application `ExistsUnique p`, as a metaprogram may leave it, is read
-- through: `x = -1`.
#guard_msgs in
example : ∃! x : ℝ, x + 1 = 0 := by
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let .app (.app f α) p ← g.getType | throwError "unexpected goal"
    Lean.Elab.Tactic.replaceMainGoal
      [← g.replaceTargetDefEq (.app (.mdata {} (.app f α)) p)]
  rcf

-- The pinned path rewrites too: `x³ + x` is strictly increasing and unbounded both ways.
#guard_msgs in
example : ∀ c : ℝ, ∃! x : ℝ, x ^ 3 + x = c := by rcf (method := .cad)

-- Over `ℚ`, the rewriting comes before the transfer to `ℝ`: `x = -1`.
#guard_msgs in
example : ∃! x : ℚ, x + 1 = 0 := by rcf

-- A pinned method's failure carries the note too: the rewritten goal has an `∃`, which `psatz`
-- does not read.
/--
error: psatz: the goal is not a universal sentence
  ∃! was expanded by its definition: ∃! x, P x to ∃ x, P x ∧ ∀ y, P y → y = x.
-/
#guard_msgs (whitespace := exact) in
example : ∀ c : ℝ, ∃! x : ℝ, x ^ 3 + x = c := by rcf (method := .psatz)

-- `x = 1` and `x = -1` both solve `x² = 1`: the rewritten goal is false, and its negation is
-- checked.
/--
error: rcf: the goal is false, so no further method was tried.
  ∃! was expanded by its definition: ∃! x, P x to ∃ x, P x ∧ ∀ y, P y → y = x.
  virtual_subst  the closed computation is false
Its negation is proved (checked by rcf).
-/
#guard_msgs (whitespace := exact) in
example : ∃! x : ℝ, x ^ 2 = 1 := by rcf

-- False at `a = 1` (two roots) and `a = -1` (none); with the parameter `a` and the quantifier
-- inside, the false verdict is not verified.
/--
error: rcf: no method proved the goal.
  ∃! was expanded by its definition: ∃! x, P x to ∃ x, P x ∧ ∀ y, P y → y = x.
  virtual_subst  the closed computation is false
  cad            the goal is false for some value of the parameters
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 2
  psatz          not applicable: it needs one block of `∀` quantifiers
  nra            not applicable: it needs one block of quantifiers that are all `∀` or all `∃`
The goal may be false: cad reports a false verdict, which was not verified: no counterexample search reads a goal with a quantifier inside.
-/
#guard_msgs (whitespace := exact) in
example (a : ℝ) : ∃! x : ℝ, x ^ 2 = a := by rcf

-- The median `b` is the unique minimizer, but the rewritten goal needs more case splits on `|·|`
-- than purification allows; the report names the rewriting below its first line.
/--
error: rcf: no method proved the goal.
  ∃! was expanded by its definition: ∃! x, P x to ∃ x, P x ∧ ∀ y, P y → y = x.
  virtual_subst  unsupported polynomial expression: `abs` is not a polynomial operation
                   |m - a|
  cad            unsupported polynomial expression: `abs` is not a polynomial operation
                   |m - a|
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 4
  psatz          not applicable: it needs one block of `∀` quantifiers
  nra            not applicable: it needs one block of quantifiers that are all `∀` or all `∃`
  purification  expanding |·|, max and min under binders needs more case splits than allowed: at most 4 along one branch of a comparison and 64 copies of comparisons
-/
#guard_msgs (whitespace := exact) in
example (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∃! m : ℝ, ∀ x : ℝ, |m - a| + |m - b| + |m - c| ≤ |x - a| + |x - b| + |x - c| := by rcf

section Front

open Lean Meta

/-! ## More restricting and hinting (§ Options, lines 57–75) -/

-- Restricted to `cad` and the univariate method, listed out of dispatch order (lines 60–61):
-- `x² + 1 > 0` has no real root.
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (methods := [.cad, .rcf])

-- From `a² + b² = 2`: `2 - 2ab = a² + b² - 2ab = (a - b)² ≥ 0`, so `ab ≤ 1`.
example (a b : ℝ) (h : a ^ 2 + b ^ 2 = 2) : a * b ≤ 1 := by rcf [h]

-- `x ≤ y` and `y ≤ x` give `x = y`.
example (x y : ℝ) (h₁ : x ≤ y) (h₂ : y ≤ x) : x = y := by rcf [h₁, h₂]

-- A fact given only as a hint is used (lines 65–75, 566–569): `hf x : f x > 0` is about the
-- opaque term `f x`. The goal is true, by `hf x`. Without the hint no method can use `hf`, a
-- quantified statement about `f`, and with `f x` generalized the goal is false, so it is not
-- proved.
example (f : ℝ → ℝ) (x : ℝ) (hf : ∀ t, f t > 0) : f x > 0 := by rcf [hf x]
/-- error: rcf: no method proved the goal -/
#guard_msgs (substring := true) in
example (f : ℝ → ℝ) (x : ℝ) (hf : ∀ t, f t > 0) : f x > 0 := by rcf

/-! ## More pinned methods (§ Options, lines 57–59) -/

-- `x = √2` is a witness.
example : ∃ x : ℝ, x ^ 2 = 2 := by rcf (method := .rcf)
-- `(x - y)² ≥ 0`, a square of a variable difference.
example : ∀ x y : ℝ, (x - y) ^ 2 ≥ 0 := by rcf (method := .psatz)
-- `x = (a + b) / 2` lies strictly between `a < b`.
example : ∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b := by rcf (method := .virtualSubst)
-- A sum of squares.
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 0 := by rcf (method := .nra)
-- `y = x + 1` is a witness.
example : ∀ x : ℝ, ∃ y : ℝ, y > x := by rcf (method := .cad)
-- The univariate method's coefficient bound (hex-rcf § Reification, `polynomial coefficient
-- bits`): a parser product whose operands' cleared coefficients total more than 4096 bits is
-- declined. `((3/2) x)⁴⁰⁰⁰` clears to `3⁴⁰⁰⁰ x⁴⁰⁰⁰`, and `3⁴⁰⁰⁰` alone has about 6340 bits. The
-- goal is true, an even power; the pinned method's own error is reported (line 58).
/-- error: rcf: polynomial coefficient bits (uninterruptible-evaluation guard) exceeded: limit 4096 -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, 0 ≤ (((3 * 2⁻¹ : ℚ) : ℝ) * x) ^ 4000 := by rcf (method := .rcf)

/-! ## More rational goals (§ Rational goals, lines 83–145) -/

-- Linear over `ℚ`: `x < x + 1` for every `x`.
example : ∀ x : ℚ, x < x + 1 := by rcf

-- `x * y` is a product of two terms with variables, outside the linear fragment (lines 136–143).
/-- error: rcf: over ℚ only linear sentences are supported (found x * y) -/
#guard_msgs (substring := true) in
example : ∀ x y : ℚ, x * y = y * x := by rcf

-- A hint that is not among the reverted hypotheses: `h` mentions no rational variable
-- (lines 104–107).
/-- error: rcf: hints are not used on goals over ℚ; hypotheses
about rational variables are already part of the goal -/
#guard_msgs (substring := true) in
example (h : (0 : ℝ) < 1) : ∀ x : ℚ, x < x + 1 := by rcf [h]

/-! ## More universal conjunctions (§ Universal conjunctions, lines 264–288) -/

-- Three conjuncts, each true: `x² ≥ 0`, `x² + 1 > 0`, `(x - 1)² ≥ 0`.
example : ∀ x : ℝ, x ^ 2 ≥ 0 ∧ x ^ 2 + 1 > 0 ∧ (x - 1) ^ 2 ≥ 0 := by rcf

-- On a proved goal the split is visible in the `rcf.dispatch` trace (§ Options, lines 78–79):
-- three conjuncts under one block of `∀` (lines 266–268).
/-- split: 3 conjuncts -/
#guard_msgs (substring := true) in
set_option trace.rcf.dispatch true in
example : ∀ x : ℝ, x ^ 2 ≥ 0 ∧ x ^ 2 + 1 > 0 ∧ (x - 1) ^ 2 ≥ 0 := by rcf

-- `x > 0` fails at `x = -1`, a false verdict that ends that conjunct's dispatch, so the head
-- says the goal is false (lines 284–286).
/-- is false, so the goal is false -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, x ^ 2 + 1 > 0 ∧ x > 0 := by rcf

-- A pinned method runs alone, so its error names no other method (lines 57–59): `nra` reports the
-- false `∃ x, x² + 1 ≤ 0` (no real `x` has `x² ≤ -1`), and no other method appears in the error.
open Lean Elab Command in
run_cmd do
  let saved ← get
  elabCommand (← `(command| example : ∃ x : ℝ, x ^ 2 + 1 ≤ 0 := by rcf (method := .nra)))
  let texts ← (← get).messages.toList.mapM fun m => m.toString
  set saved
  unless texts.any (·.contains "nra: the goal is false") do throwError "no nra verdict: {texts}"
  for other in ["univariate", "psatz", "virtual_subst", "cad"] do
    if texts.any (·.contains other) then throwError "{other} named: {texts}"

/-- Whether the proof of `thm`, or of an auxiliary declaration under its name, uses `c`. -/
private meta def proofUses (thm c : Lean.Name) : Lean.Meta.MetaM Bool := do
  let env ← Lean.getEnv
  let mut todo := [thm]
  let mut seen : Lean.NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | continue
    let some v := info.value? (allowOpaque := true) | continue
    for d in v.getUsedConstants do
      if d == c then return true
      if thm.isPrefixOf d || d.isInternal then todo := d :: todo
  return false

/-! ## The shape pass (§ Shape pass, lines 192–205) -/

/-- `shape` of a closed goal statement, in an empty context. -/
private meta def shapeOf (stx : Lean.Term) : Lean.Meta.MetaM Shape := do
  shape (← Lean.Elab.Term.TermElabM.run' do Lean.Elab.Term.elabTerm stx none)

-- The leading block reads through an antecedent: `∀ x`, then `∃ y`; two quantifiers, none
-- nested, no non-polynomial term.
#guard_msgs in
run_meta do
  let s ← shapeOf (← `(∀ x : ℝ, x > 0 → ∃ y : ℝ, y * y = x))
  unless s.block == #[true, false] && !s.nested && s.binders == 2 && s.atom.isNone do
    throwError "block {s.block}, nested {s.nested}, binders {s.binders}"

-- A quantifier under a conjunction is nested, and every real quantifier is counted (line 196):
-- three.
#guard_msgs in
run_meta do
  let s ← shapeOf (← `(∀ x : ℝ, (∃ y : ℝ, y > x) ∧ (∃ z : ℝ, z < x)))
  unless s.block == #[true] && s.nested && s.binders == 3 do
    throwError "block {s.block}, nested {s.nested}, binders {s.binders}"

-- A square root is found through the arithmetic of a comparison.
#guard_msgs in
run_meta do
  let s ← shapeOf (← `(∀ x : ℝ, Real.sqrt (x ^ 2) ≥ 0))
  unless s.atom.any (·.isAppOfArity ``Real.sqrt 1) do throwError "no square root found"

/-! ## False verdicts and dispatch (§ Dispatch, lines 359–372, 388–403, 445–446) -/

-- No hint and no hypothesis: `x² > 1` fails at `x = 0`, and the univariate method's checked
-- false verdict ends dispatch with the header of lines 445–446.
/-- error: rcf: the goal is false, so no further method was tried. -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, x ^ 2 > 1 := by rcf

-- A hint keeps the false verdict from ending dispatch (line 359), so every method runs; the
-- report says that the goal is false once a counterexample checks on the goal as stated.
/-- error: rcf: the goal is false. -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, x ^ 2 > 1 := by rcf [show (0 : ℝ) ≤ 1 by norm_num]

-- A local whose type mentions `x` constrains it, so no false verdict ends dispatch
-- (lines 359–362), and the report is the all-failed one (lines 388–394). The goal is true, from
-- `_h.down`, but `PLift (1 < x)` is not a proposition the methods read, and without it `1 < x`
-- fails at `x = 0`.
/-- error: rcf: no method proved the goal -/
#guard_msgs (substring := true) in
example (x : ℝ) (_h : PLift (1 < x)) : 1 < x := by rcf (methods := [.nra, .cad])

-- The report's row for a method whose shape test failed (lines 388–399).
/-- not applicable: it needs exactly one quantified real variable, and the goal has 2 -/
#guard_msgs (substring := true) in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 + 1 > 0 := by rcf (methods := [.rcf])

-- One line for the method `methods` excludes (lines 390–391, 399). A propositional hypothesis
-- keeps the false verdicts (`x * y > 0` fails at `x = 0`) from ending dispatch, so the report is
-- the all-failed one, and it contains that line.
/-- not allowed by `methods`: virtual_subst -/
#guard_msgs (substring := true) in
example (_h : (0 : ℝ) ≤ 1) : ∀ x y : ℝ, x * y > 0 := by rcf (methods := [.rcf, .psatz, .nra, .cad])

/-! ## More purification (§ Purification, lines 519–522, 571–609, 644) -/

-- Interpreted terms: each constraint has exactly one solution, Lean's `a / 0 = 0`, `0⁻¹ = 0` and
-- `√e = 0` for `e < 0` included (lines 585–587).
-- `x / x = 1` for `x ≠ 0`.
example (x : ℝ) (h : 0 < x) : x / x = 1 := by rcf
-- A division by zero is `0`.
example : ∀ x : ℝ, x / 0 = 0 := by rcf
-- The inverse of `0` is `0`.
example : ∀ x : ℝ, x = 0 → x⁻¹ = 0 := by rcf
-- `(x / y) · y = x` for `y ≠ 0`, which holds only for the exact quotient.
example : ∀ x y : ℝ, y ≠ 0 → x / y * y = x := by rcf
-- `x · x⁻¹ = 1` for `x ≠ 0`.
example (x : ℝ) (h : x ≠ 0) : x * x⁻¹ = 1 := by rcf
-- `√x = 0` for `x < 0`.
example (x : ℝ) (h : x < 0) : Real.sqrt x = 0 := by rcf
-- `√x · √x = x` for `x ≥ 0`.
example (x : ℝ) (h : 0 ≤ x) : Real.sqrt x * Real.sqrt x = x := by rcf
-- `√(x²) = |x|`: the root of the constraint is the nonnegative one (line 575).
example : ∀ x : ℝ, Real.sqrt (x ^ 2) = |x| := by rcf
-- `max a b - min a b` is the larger minus the smaller, `|a - b|`.
example (a b : ℝ) : |a - b| = max a b - min a b := by rcf
-- `min a b ≤ a`.
example : ∀ a b : ℝ, min a b ≤ a := by rcf
-- A real power with numeral exponent `3` is `x³` (line 578).
example (x : ℝ) : x ^ (3 : ℝ) = x * x * x := by rcf

-- Opaque and bounded terms: a weakening, which still proves a goal that needs only their bound
-- (lines 579–583, 594). `(f x)² + 1 > 0` whatever `f x` is.
example (f : ℝ → ℝ) (x : ℝ) : f x ^ 2 + 1 > 0 := by rcf
-- `↑n ≥ 0`.
example (n : ℕ) : (n : ℝ) + 1 > 0 := by rcf
-- `exp t > 0`.
example (x : ℝ) : 0 < Real.exp (Real.sqrt x) := by rcf
-- `exp (√0) = 1`, so `exp (√x) < 1` fails at `x = 0`; the report lists the purified terms, `√x`
-- first, since the argument of a bounded term is read before it (lines 519–522).
/-- After purification (ρ₁ := √x -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, Real.exp (Real.sqrt x) < 1 := by rcf

-- `(purify := false)` leaves polynomial goals to the methods, and a non-polynomial one to their
-- reifiers, which refuse it (§ Options, line 62): `x / x` with a variable divisor. With
-- `0 < x`, clearing the denominator still proves it (`x = x`), unless it is turned off too.
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (purify := false)
example (x : ℝ) (h : 0 < x) : x / x = 1 := by rcf (purify := false)
/-- error: rcf: no method proved the goal -/
#guard_msgs (substring := true) in
example (x : ℝ) (h : 0 < x) : x / x = 1 := by rcf (purify := false) (denominators := false)

-- An operation under a nonstandard local instance is opaque as a whole (lines 596–597,
-- 605–607), so only what holds of every real proves it.
example [HDiv ℝ ℝ ℝ] (x : ℝ) : (x / 1) ^ 2 + 1 > 0 := by rcf
example [HAdd ℝ ℝ ℝ] (x : ℝ) : (x + 1) ^ 2 ≥ 0 := by rcf
-- Under the standard instance `x / 1` is read: `x / 1 = x`. Under a local one it is opaque, so
-- `x / 1 = x` and `x + 1 > x` are not proved, and the report says why (line 644).
example : ∀ x : ℝ, x / 1 = x := by rcf
/-- (opaque terms generalized) -/
#guard_msgs (substring := true) in
example [HDiv ℝ ℝ ℝ] (x : ℝ) : x / 1 = x := by rcf
/-- (opaque terms generalized) -/
#guard_msgs (substring := true) in
example [HAdd ℝ ℝ ℝ] (x : ℝ) : x + 1 > x := by rcf

-- `f x > 0` does not hold for every `f`, so the purified goal is not proved, and the report
-- says an opaque term was generalized (line 644).
/-- (opaque terms generalized) -/
#guard_msgs (substring := true) in
example (f : ℝ → ℝ) (x : ℝ) : f x > 0 := by rcf

/-- The value of the closed real term `stx`, as the scalar grammar reads it. -/
private meta def valueOf (stx : Lean.Term) : Lean.Meta.MetaM (Option ℚ) := do
  let e ← Lean.Elab.Term.TermElabM.run' do
    let e ← Lean.Elab.Term.elabTerm stx none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Lean.instantiateMVars e
  (Purify.closedValue? e).run' {}

-- The scalar grammar evaluates each operation exactly, Lean's `q / 0 = 0` included, and
-- discards a value of more than 4096 bits (lines 551–563): `2⁴⁰⁰⁰` has 4001 bits, `2⁵⁰⁰⁰` 5001.
#guard_msgs in
run_meta do
  unless (← valueOf (← `(((3 : ℝ) / 4 - 1 / 4) * 2 ^ 3))) == some 4 do throwError "wrong value"
  unless (← valueOf (← `((1 : ℝ) / (1 - 1)))) == some 0 do throwError "division by zero"
  unless (← valueOf (← `((2 : ℝ) ^ 4000))) == some (2 ^ 4000) do throwError "2 ^ 4000 not read"
  if (← valueOf (← `((2 : ℝ) ^ 5000))).isSome then throwError "2 ^ 5000 computed"

/-! ## Closed goals and separation (§ Purification, lines 650–668; § Tests) -/

-- A goal without real quantifiers reaches the univariate method under a dummy quantifier
-- (lines 650–653), so the front end, which accepts a goal with no quantifier for the
-- univariate method, decides it with that method pinned. Goals with closed coefficients such as `√2`, and their separation through `rcf`, are in
-- `Coefficients.lean`, which imports the coefficient handlers (§ Tests).
-- `1/3 < 1/2`.
example : (1 : ℝ) / 3 < 1 / 2 := by rcf
example : (1 : ℝ) / 3 < 1 / 2 := by rcf (method := .rcf)
-- `2¹⁰ = 1024 ≠ 1000`.
example : (2 : ℝ) ^ 10 ≠ 1000 := by rcf (method := .rcf)

/-- The rational `Separate.between a b` lies in the middle half of `[a, b]` (lines 663–665),
compared exactly. The endpoints are dyadic, so their floating-point estimates are exact. -/
private meta def middle (a b : ℚ) : Bool :=
  let fl (q : ℚ) : Float := Float.ofInt q.num / q.den.toFloat
  match Separate.between (fl a) (fl b) with
  | some q => decide (a + (b - a) / 4 ≤ q) && decide (q ≤ b - (b - a) / 4)
  | none => false

#guard middle 1 2
#guard middle (201 / 64) (203 / 64)
#guard middle (-5 / 2) (-9 / 4)
#guard middle (1 / 1024) (3 / 2048)
-- The decimal with fewest digits in the interval (`Separate.decimal`): `1.5` is the only one-digit
-- decimal in `[1.45, 1.55]`, `3` the only integer in `[2.6, 3.4]`, `0` in `[-0.5, 0.5]`.
/-- info: some "3/2" -/
#guard_msgs in #eval (Separate.decimal 1.45 1.55).map toString
/-- info: some "3" -/
#guard_msgs in #eval (Separate.decimal 2.6 3.4).map toString
/-- info: some "0" -/
#guard_msgs in #eval (Separate.decimal (-0.5) 0.5).map toString
-- Equal, reversed, or too close estimates, below the relative threshold `10⁻⁹`, give none
-- (line 664).
#guard Separate.between 1 1 == none
#guard Separate.between 2 1 == none
#guard Separate.between 1 (1 + 1e-12) == none

/-! ## Linear substitution (§ Linear substitution, lines 452–490)

With only `nra` allowed, the univariate method and `psatz`, which see the goal as stated, do not
run (lines 474–475), and the pass runs before `nra` (lines 454–455). -/

-- A hypothesis equation determines `y` linearly (lines 459–463): with `y = 2x + 1`,
-- `y² = 4x² + 4x + 1 > 4x² + 4x`.
example (x y : ℝ) (h : y = 2 * x + 1) : y ^ 2 > 4 * x ^ 2 + 4 * x := by rcf (methods := [.nra])

-- An equation in the block (lines 464–467): `y = x + 1` gives `y² = x² + 2x + 1 > x² + 2x`.
example : ∀ x y : ℝ, y = x + 1 → y ^ 2 > x ^ 2 + 2 * x := by rcf (methods := [.nra])

-- On a proved goal the pass is visible in the proof: the reduced block is replayed through
-- `Gauss.ofParts` (lines 464–466), which a proof by `nra` on the goal as stated does not use.
private theorem blockEquation : ∀ x y : ℝ, y = x + 1 → y ^ 2 > x ^ 2 + 2 * x := by
  rcf (methods := [.nra])
#guard_msgs in
run_meta do
  unless ← proofUses ``blockEquation ``Hex.RealTactic.Gauss.ofParts do
    throwError "the proof does not go through the linear substitution"

-- The pass is visible in a counterexample (lines 464–467): in `∀ x y, x = 0 → y = 0` the
-- equation eliminates `x`, so `nra`'s false verdict names a model of the surviving `y` only. The
-- goal is false at `x = 0`, `y = -1`, and the verdict ends dispatch (§ Dispatch, line 445) once
-- the counterexample, which assigns every variable of the goal, checks. The SPEC promises the
-- names; the check also relies on the model printing each coordinate as a `y = ` or `x = `
-- fragment.
open Lean Elab Command in
run_cmd do
  let saved ← get
  elabCommand (← `(command| example : ∀ x y : ℝ, x = 0 → y = 0 := by rcf (methods := [.nra])))
  let texts ← (← get).messages.toList.mapM fun m => m.toString
  set saved
  unless texts.any (·.contains "rcf: the goal is false, so no further method was tried.") do
    throwError "no false verdict ending dispatch: {texts}"
  let rows := (texts.flatMap (·.splitOn "\n")).filter (·.contains "search found a counterexample")
  unless rows.any (·.contains "y = ") do throwError "the survivor `y` is not named: {texts}"
  if rows.any (·.contains "x = ") then throwError "the eliminated `x` is named: {texts}"
  -- The binders of the quoted goal are hygienic, so their names carry `✝`.
  unless texts.any (·.contains "Counterexample (checked by norm_num): x✝ = 0, y✝ = ") do
    throwError "the counterexample does not assign the eliminated `x`: {texts}"

-- The constraint of a purified `|x|` is a disjunction of equations, which splits the goal
-- (lines 477–486): on each side `|x|² = x²`.
example : ∀ x : ℝ, |x| ^ 2 = x ^ 2 := by rcf (methods := [.nra])

-- The split is visible when a branch fails (lines 484–490): `|x| = x` holds on the side
-- `0 ≤ x`, `ρ₁ = x`, and fails on `x < 0`, `ρ₁ = -x`.
/-- branch x < 0 (1 of 2 branches proved before it) -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, |x| = x := by rcf (methods := [.nra])

/-! ## `|·|`, `max` and `min` under binders (§ Purification, lines 818–855) -/

-- Continuity of `x²` at `0`: given `ε > 0`, `δ = min 1 ε` works, since `|x| < δ ≤ 1` gives
-- `|x²| = |x|² ≤ |x| < ε`. `|x| < δ` and `|x²| < ε` are whole sides of `<`: direct rewrites.
public theorem sq_continuous :
    ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ x : ℝ, |x| < δ → |x ^ 2| < ε := by rcf

-- The same with `≤`: `δ = min 1 ε` gives `|x²| ≤ |x| ≤ δ ≤ ε`.
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ x : ℝ, |x| ≤ δ → |x ^ 2| ≤ ε := by rcf

-- `|·|` on the right of `<`: `x = |d| + 1` has `|x| > d`.
example : ∀ d : ℝ, ∃ x : ℝ, d < |x| := by rcf

-- `|x|` inside arithmetic, split on the sign of `x`: `δ = min 1 (ε / 2)` gives
-- `|x|² + |x| ≤ 2|x| < ε`.
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ x : ℝ, |x| < δ → |x| ^ 2 + |x| < ε := by rcf

-- An equation, split: for `d ≥ 0`, `x = d` has `|x| = d`.
example : ∀ d : ℝ, d ≥ 0 → ∃ x : ℝ, |x| = d := by rcf

-- `max x (-x) = |x|`, a whole side of `<`: `δ = min 1 ε` works as above.
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ x : ℝ, max x (-x) < δ → x ^ 2 < ε := by rcf

-- `min` in an inequality and in an equation: `x = a - 1` has `min x a = x ≤ a`.
example : ∀ a : ℝ, ∃ x : ℝ, min x a ≤ a ∧ min a x = x := by rcf

-- An antecedent of the leading block is expanded too (lines 818–825): no `x` has `|x| < 0`.
example : (∃ x : ℝ, |x| < 0) → False := by rcf

-- On a proved goal the expansion is visible in the `rcf.dispatch` trace (lines 852–855).
/-- purified: |·|, max and min under binders expanded in 2 steps -/
#guard_msgs (substring := true) in
set_option trace.rcf.dispatch true in
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ x : ℝ, |x| < δ → |x ^ 2| < ε := by rcf

-- A term in the leading block's variables is purified, not expanded (lines 849–851):
-- `y = |x| + 1` works.
open Lean Elab Command in
run_cmd do
  let saved ← get
  elabCommand (← `(command|
    set_option trace.rcf.dispatch true in
    example : ∀ x : ℝ, ∃ y : ℝ, y > |x| := by rcf))
  let texts ← (← get).messages.toList.mapM fun m => m.toString
  set saved
  unless texts.any (·.contains "purified: ρ₁ := |x") do throwError "not purified: {texts}"
  if texts.any (·.contains "expanded") then throwError "expanded: {texts}"
  if texts.any (·.contains "error") then throwError "not proved: {texts}"

-- `Real.sin x` under the binders is not expanded, so the goal still declines after the
-- expansion of the two `|·|`.
/-- After purification (|·|, max and min under binders expanded in 2 steps):
  psatz          not applicable: the goal is not polynomial: it contains Real.sin -/
#guard_msgs (substring := true) in
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ ∀ x : ℝ, |x| < δ → |Real.sin x| < ε := by rcf

-- False at `x = 0`: no `y` has `|y| < 0`. The expanded goal is equivalent, but a false verdict
-- after purification does not decide the goal (lines 859–861).
/-- cad            the formula it read from the purified goal is false, which does not decide the goal -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, ∃ y : ℝ, |y| < x := by rcf

-- Five `|·|` inside one sum need five splits along a branch, past the bound of 4 (lines 842–849).
/-- purification  expanding |·|, max and min under binders needs more case splits than allowed -/
#guard_msgs (substring := true) in
example : ∃ x : ℝ, |x - 1| + |x - 2| + |x - 3| + |x - 4| + |x - 5| = 6 := by rcf

-- Seventeen comparisons with two `|·|` each split into 4 comparisons apiece, 68 in all, past the
-- bound of 64 (lines 842–849). Each comparison holds for every `x`.
/-- purification  expanding |·|, max and min under binders needs more case splits than allowed -/
#guard_msgs (substring := true) in
example : ∃ x : ℝ,
    |x - 1| + |x + 1| ≥ 0 ∧ |x - 2| + |x + 2| ≥ 0 ∧ |x - 3| + |x + 3| ≥ 0 ∧
    |x - 4| + |x + 4| ≥ 0 ∧ |x - 5| + |x + 5| ≥ 0 ∧ |x - 6| + |x + 6| ≥ 0 ∧
    |x - 7| + |x + 7| ≥ 0 ∧ |x - 8| + |x + 8| ≥ 0 ∧ |x - 9| + |x + 9| ≥ 0 ∧
    |x - 10| + |x + 10| ≥ 0 ∧ |x - 11| + |x + 11| ≥ 0 ∧ |x - 12| + |x + 12| ≥ 0 ∧
    |x - 13| + |x + 13| ≥ 0 ∧ |x - 14| + |x + 14| ≥ 0 ∧ |x - 15| + |x + 15| ≥ 0 ∧
    |x - 16| + |x + 16| ≥ 0 ∧ |x - 17| + |x + 17| ≥ 0 := by rcf

-- A repeated comparison counts each time it occurs (lines 842–849): 33 copies of `|x| + 1 = 2`,
-- true at `x = 1`, split in two each, make 66 copies, past the bound of 64.
/-- purification  expanding |·|, max and min under binders needs more case splits than allowed -/
#guard_msgs (substring := true) in
example : ∃ x : ℝ,
    |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧
    |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧
    |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧
    |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧
    |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 ∧
    |x| + 1 = 2 ∧ |x| + 1 = 2 ∧ |x| + 1 = 2 := by rcf

/-! ## Clearing denominators (§ Clearing denominators) -/

/-- The messages of `cmd`, elaborated with `trace.rcf.dispatch` on, its effects rolled back. -/
private meta def messagesOf (cmd : Lean.Syntax) : Lean.Elab.Command.CommandElabM (List String) := do
  let saved ← get
  Lean.Elab.Command.elabCommand cmd
  let texts ← (← get).messages.toList.mapM fun m => m.toString
  set saved
  return texts

-- For `a, b > 0` the cleared comparison is `4ab ≤ (a + b)²`, that is `(a - b)² ≥ 0`.
private theorem harmonic (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 1 / a + 1 / b ≥ 4 / (a + b) := by
  rcf
#guard_msgs in
run_meta do
  unless ← proofUses ``harmonic ``Hex.RealTactic.Denominators.ge do
    throwError "the proof does not clear the denominators"

-- Nesbitt's inequality: cleared, `2 (a(c + a)(a + b) + b(b + c)(a + b) + c(b + c)(c + a)) ≥
-- 3 (b + c)(c + a)(a + b)`, whose difference is `Σ (a + b)(a - b)² ≥ 0`.
private theorem nesbitt (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a / (b + c) + b / (c + a) + c / (a + b) ≥ 3 / 2 := by rcf
#guard_msgs in
run_meta do
  unless ← proofUses ``nesbitt ``Hex.RealTactic.Denominators.ge do
    throwError "the proof does not clear the denominators"

-- The sign comes from an antecedent of the block: `x + 1/x ≥ 2` is `x² + 1 ≥ 2x`, `(x - 1)² ≥ 0`.
private theorem amgm1 : ∀ x : ℝ, 0 < x → x + 1 / x ≥ 2 := by rcf
#guard_msgs in
run_meta do
  unless ← proofUses ``amgm1 ``Hex.RealTactic.Denominators.ge do
    throwError "the proof does not clear the denominators"

-- An equation needs only `y ≠ 0`: cleared, `x * y = x * y`.
private theorem cancel : ∀ x y : ℝ, y ≠ 0 → x / y * y = x := by rcf
#guard_msgs in
run_meta do
  unless ← proofUses ``cancel ``Hex.RealTactic.Denominators.eq do
    throwError "the proof does not clear the denominators"

-- `(denominators := false)` leaves the goal to purification.
open Lean Elab Command in
run_cmd do
  let texts ← messagesOf (← `(command| set_option trace.rcf.dispatch true in
    example : ∀ x : ℝ, 0 < x → x + 1 / x ≥ 2 := by rcf (denominators := false)))
  if texts.any (·.contains "denominators:") then throwError "the stage ran: {texts}"
  unless texts.any (·.contains "purified:") do throwError "not purified: {texts}"
  if texts.any (·.contains "error") then throwError "not proved: {texts}"

-- A divisor of unknown sign is not cleared, and purification proves the goal from the
-- constraint `(b ≠ 0 ∧ ρ * b = a) ∨ (b = 0 ∧ ρ = 0)`.
private theorem unsigned (a b : ℝ) : a / b * b = a ∨ b = 0 := by rcf
#guard_msgs in
run_meta do
  if ← proofUses ``unsigned ``Hex.RealTactic.Denominators.eq then
    throwError "a divisor of unknown sign was cleared"
open Lean Elab Command in
run_cmd do
  let texts ← messagesOf (← `(command| set_option trace.rcf.dispatch true in
    example (a b : ℝ) : a / b * b = a ∨ b = 0 := by rcf))
  unless texts.any (·.contains "denominators: not cleared: no sign of the divisor") do
    throwError "no decline: {texts}"

-- An order comparison needs `0 < b`; `0 ≤ b` is not enough, and purification proves
-- `0 ≤ a / b` (`b = 0` gives `0`, `b > 0` a positive quotient).
open Lean Elab Command in
run_cmd do
  let texts ← messagesOf (← `(command| set_option trace.rcf.dispatch true in
    example (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ a / b := by rcf))
  unless texts.any fun t => (t.contains "denominators: not cleared: no sign of the divisor") &&
      t.contains "(0 < d is needed)" do
    throwError "no decline: {texts}"
  unless texts.any (·.contains "purified:") do throwError "not purified: {texts}"
  if texts.any (·.contains "error") then throwError "not proved: {texts}"

-- A quotient only in an antecedent leaves the target with nothing to clear, and the goal goes to
-- purification unchanged: `x / x = 1` rules out `x = 0`, where `x / x = 0`.
open Lean Elab Command in
run_cmd do
  let texts ← messagesOf (← `(command| set_option trace.rcf.dispatch true in
    example : ∀ x : ℝ, x / x = 1 → x ≠ 0 := by rcf))
  unless texts.any (·.contains
      "denominators: not cleared: there is no divisor to clear outside the leading binders") do
    throwError "the stage did not decline: {texts}"
  unless texts.any (·.contains "purified: ρ₁ := x") do throwError "not purified: {texts}"
  if texts.any (·.contains "error") then throwError "not proved: {texts}"

-- A cleared goal that keeps a term the methods do not read, `|x|`, fails each attempt; the state
-- is restored and purification proves the goal as stated, from `ρ₁ * x = 1`, `ρ₂ = |x| ≥ 0`.
open Lean Elab Command in
run_cmd do
  let texts ← messagesOf (← `(command| set_option trace.rcf.dispatch true in
    example (x : ℝ) (hx : 0 < x) : 1 / x + |x| > 0 := by rcf))
  unless texts.any (·.contains "denominators: cleared by x") do throwError "not cleared: {texts}"
  unless texts.any (·.contains "purified: ρ₁ := 1 / x") do
    throwError "purification did not see the quotient: {texts}"
  if texts.any (·.contains "error") then throwError "not proved: {texts}"

-- The degree cap: `0 < 1 / x ^ 12` clears to degree 12, `0 < 1 / x ^ 13` would have degree 13.
open Lean Elab Command in
run_cmd do
  let texts ← messagesOf (← `(command| set_option trace.rcf.dispatch true in
    example (x : ℝ) (h : 0 < x) : 0 < 1 / x ^ 12 := by rcf (purify := false)))
  unless texts.any fun t => t.contains "denominators: cleared by x" && t.contains "^ 12" do
    throwError "not cleared: {texts}"
  let texts ← messagesOf (← `(command| set_option trace.rcf.dispatch true in
    example (x : ℝ) (h : 0 < x) : 0 < 1 / x ^ 13 := by rcf (purify := false)))
  unless texts.any (·.contains
      "denominators: not cleared: the cleared comparison has estimated degree 13, more than 12") do
    throwError "no decline: {texts}"

-- A divisor in a comparison under an inner binder is not cleared: `∃ x, x / a = 1` holds at
-- `x = a`, and no method reads it.
open Lean Elab Command in
run_cmd do
  let texts ← messagesOf (← `(command| set_option trace.rcf.dispatch true in
    example (a : ℝ) (ha : 0 < a) : ∃ x : ℝ, x / a = 1 := by rcf))
  unless texts.any (·.contains "denominators: not cleared: a divisor to clear is under a binder") do
    throwError "no decline: {texts}"
  unless texts.any (·.contains "rcf: no method proved the goal.") do throwError "proved: {texts}"

-- Nine divisor occurrences are above the cap of eight.
open Lean Elab Command in
run_cmd do
  let texts ← messagesOf (← `(command| set_option trace.rcf.dispatch true in
    example : ∀ x : ℝ, 0 < x → 1 / (x + 1) + 1 / (x + 2) + 1 / (x + 3) + 1 / (x + 4) +
      1 / (x + 5) + 1 / (x + 6) + 1 / (x + 7) + 1 / (x + 8) + 1 / (x + 9) ≥ 0 := by
      rcf (purify := false)))
  unless texts.any (·.contains "denominators: not cleared: 9 divisor occurrences, more than 8") do
    throwError "no decline: {texts}"

-- The cleared goal is equivalent to the goal, so its false verdict is reported as one about the
-- goal: for `a > 0`, `1 / a ≤ 0` is `1 ≤ 0 * a`, false at `a = 1`, and the counterexample checks.
open Lean Elab Command in
run_cmd do
  let texts ← messagesOf (← `(command|
    example (a : ℝ) (ha : 0 < a) : 1 / a ≤ 0 := by rcf (purify := false)))
  unless texts.any (·.contains "After clearing denominators (by a") do
    throwError "no cleared attempts: {texts}"
  unless texts.any (·.contains "rcf: the goal is false.") do
    throwError "no false verdict: {texts}"
  unless texts.any (·.contains "Counterexample (checked by norm_num): a✝ = 1 (satisfies ha✝)") do
    throwError "no counterexample: {texts}"

-- With no hypothesis the sign `0 < x² + 1` is the divisor's own, and the false verdict on the
-- cleared goal ends dispatch: `1 / (x² + 1) > 1` is `x² + 1 < 1`, false at every `x`.
open Lean Elab Command in
run_cmd do
  let texts ← messagesOf (← `(command| set_option trace.rcf.dispatch true in
    set_option trace.rcf.limits true in
    example : ∀ x : ℝ, 1 / (x ^ 2 + 1) > 1 := by rcf))
  if texts.any (·.contains "[rcf.limits] purification") then
    throwError "purification started after the verdict: {texts}"
  unless texts.any (·.contains "rcf: the goal is false, so no further method was tried.") do
    throwError "no false verdict ending dispatch: {texts}"
  unless texts.any (·.contains "After clearing denominators (by x") do
    throwError "the verdict is not on the cleared goal: {texts}"
  -- The univariate method's verdict on the cleared goal is the last attempt: nothing starts after
  -- it in the trace.
  let some trace := texts.find? (·.contains "denominators: cleared by") | throwError "no trace"
  let after := (trace.splitOn "denominators: cleared by").getLastD ""
  unless after.contains "rcf: failed" do throwError "no univariate verdict: {after}"
  for m in ["psatz:", "virtual_subst:", "nra:", "cad:", "purified", "purification"] do
    if after.contains m then throwError "{m} ran after the verdict: {after}"

end Front

/-! ## Axioms -/

/-- info: 'Hex.RealTactic.Conformance.no_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_root

/-- info: 'Hex.RealTactic.Conformance.square_nonneg'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms square_nonneg'

/-- info: 'Hex.RealTactic.Conformance.amgm2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms amgm2

/-- info: 'Hex.RealTactic.Conformance.sq_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sq_continuous

/-- info: 'Hex.RealTactic.Conformance.linear_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms linear_unique

end Hex.RealTactic.Conformance
