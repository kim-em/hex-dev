/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic

/-! # Tests of the `rcf` front-end: errors, hypotheses and shapes -/

namespace Hex.RealTactic.Tests

set_option rcf.times false

/-! ## Errors -/

/--
error: rcf: the goal is false, so no further method was tried.
  univariate  the existential sentence is false. Every relevant decomposition
              cell was checked and found false, so there is no witness
Its negation is proved (checked by rcf).
-/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf

/--
error: rcf: no method proved the goal.
  nra  not applicable: it needs one block of quantifiers that are all `∀` or all `∃`
  not allowed by `methods`: univariate, psatz, virtual_subst, cad
-/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by rcf (methods := [.nra])

/--
error: rcf: no method proved the goal.
  virtual_subst  `y` has degree 8, above the quadratic bound 2
  nra            model export failed: sample field degree (fixed limit) exportDegree = 64 exceeded: no sample coordinate's field contains the others, and their degrees have product 72
  cad            certificate export failed: sample field degree (fixed limit) exportDegree = 64 exceeded: no sample coordinate's field contains the others, and their degrees have product 72 (under Collins' operator, the fallback from Lazard's)
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 2
  psatz          not applicable: it needs one block of `∀` quantifiers
`rcf (method := .virtualSubst)` reports the full reason.
-/
#guard_msgs in
example : ∃ x y : ℝ, x ^ 9 = 2 ∧ y ^ 8 = 3 := by rcf

-- A pinned method's decline at one of its limits names the limit and its value.
/--
error: cad: certificate export failed: sample field degree (uninterruptible-evaluation guard) exportDegree = 64 exceeded: no sample coordinate's field contains the others, and their degrees have product 72 (under Collins' operator, the fallback from Lazard's)
-/
#guard_msgs in
example : ∃ x y : ℝ, x ^ 9 = 2 ∧ y ^ 8 = 3 := by rcf (method := .cad)

/-! ## Shapes and hypotheses -/

/-- An antecedent between two universal binders keeps one block, so `nra` applies. -/
example : ∀ x : ℝ, 0 < x → ∀ y : ℝ, 0 < x + y ^ 2 := by rcf (methods := [.nra])

/-- The univariate method ignores `h` and finds the goal false; since it did not see every
hypothesis, dispatch goes on, and `virtual_subst` proves the goal from `h`. -/
example (h : (1 : ℝ) < 0) : ∀ x : ℝ, x ^ 2 < 0 := by rcf

/-- `virtual_subst` fails with the cubic hypothesis `h` and succeeds without it. -/
example (x y : ℝ) (_h : y ^ 3 = x) : x ^ 2 + 1 > 0 := by rcf (methods := [.virtualSubst])

/-- A local definition is unfolded before the shape is read. -/
example : ∀ x : ℝ, let c := (2 : ℝ); x ^ 2 + c > 0 := by rcf

-- `nra` has no projection-degree limit: it proves a goal whose projection factor
-- `x ^ 50 + x + 2` has degree 50.
example : ∀ x y : ℝ, x ^ 50 + x + y ^ 2 + 2 > 0 := by rcf (methods := [.nra])

-- `virtual_subst` fails at run time on a quartic (`degreeExceeded`), and dispatch goes on to
-- `nra`, which proves it.
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > 0 := by rcf (methods := [.virtualSubst, .nra])

-- `nra` is not applicable to an existential over a local real variable; dispatch goes on to
-- `cad`, which proves it.
example (a : ℝ) : ∃ x : ℝ, x > a := by rcf (methods := [.nra, .cad])

-- Dispatch proves the quartic that the former dispatch determinant limit refused.
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by rcf

/-! ## Hypotheses that do not reify

A method that drops a hypothesis it cannot read reports the goal undecided, naming the
hypothesis and the reason, and never reports a true goal false. `(purify := false)` keeps
purification, which proves several of these goals, from running. The first goals are from the
miniF2F, Mathlib and Zulip goals on which the methods reported true goals false. -/

-- miniF2F `mathd_algebra_80`: division by a variable.
/--
error: rcf: no method proved the goal.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  could not decide the goal: without the hypotheses it did not use, the closed computation is false. The goal may hold under them. Not used:
                 h₁ : (x - 9) / (x + 1) = 2
                   division by a non-constant expression is unsupported
                     (x - 9) / (x + 1)
  nra            could not decide the goal: without the hypotheses it did not use, the search found a counterexample: x = -12. The goal may hold under them. Not used:
                 h₁ : (x - 9) / (x + 1) = 2
                   division by a non-constant expression is unsupported
                     (x - 9) / (x + 1)
  cad            could not decide the goal: without the hypotheses it did not use, the goal is false for some value of the parameters. The goal may hold under them. Not used:
                 h₁ : (x - 9) / (x + 1) = 2
                   division by a non-constant expression is unsupported
                     (x - 9) / (x + 1)
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 0
-/
#guard_msgs in
example (x : ℝ) (h₀ : x ≠ -1) (h₁ : (x - 9) / (x + 1) = 2) : x = -11 := by rcf (purify := false)

-- miniF2F `mathd_algebra_263`: a square root.
/--
error: rcf: no method proved the goal.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  could not decide the goal: without the hypotheses it did not use, the closed computation is false. The goal may hold under them. Not used:
                 h₁ : √(19 + 3 * y) = 7
                   unsupported polynomial expression: `Real.sqrt` is not a polynomial operation
                     √(19 + 3 * y)
  nra            could not decide the goal: without the hypotheses it did not use, the search found a counterexample: y = 0. The goal may hold under them. Not used:
                 h₁ : √(19 + 3 * y) = 7
                   unsupported polynomial expression: `Real.sqrt` is not a polynomial operation
                     √(19 + 3 * y)
  cad            could not decide the goal: without the hypotheses it did not use, the goal is false for some value of the parameters. The goal may hold under them. Not used:
                 h₁ : √(19 + 3 * y) = 7
                   unsupported polynomial expression: `Real.sqrt` is not a polynomial operation
                     √(19 + 3 * y)
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 0
-/
#guard_msgs in
example (y : ℝ) (h₀ : 0 ≤ 19 + 3 * y) (h₁ : Real.sqrt (19 + 3 * y) = 7) : y = 10 := by rcf (purify := false)

-- miniF2F `amc12_2000_p5`: an absolute value.
/--
error: rcf: no method proved the goal.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  could not decide the goal: without the hypotheses it did not use, the closed computation is false. The goal may hold under them. Not used:
                 h₁ : |x - 2| = p
                   unsupported polynomial expression: `abs` is not a polynomial operation
                     |x - 2|
  nra            could not decide the goal: without the hypotheses it did not use, the search found a counterexample: x = 0, p = 0. The goal may hold under them. Not used:
                 h₁ : |x - 2| = p
                   unsupported polynomial expression: `abs` is not a polynomial operation
                     |x - 2|
  cad            could not decide the goal: without the hypotheses it did not use, the goal is false for some value of the parameters. The goal may hold under them. Not used:
                 h₁ : |x - 2| = p
                   unsupported polynomial expression: `abs` is not a polynomial operation
                     |x - 2|
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 0
-/
#guard_msgs in
example (x p : ℝ) (h₀ : x < 2) (h₁ : |x - 2| = p) : x - p = 2 - 2 * p := by rcf (purify := false)

-- miniF2F `mathd_algebra_59`: a power with a real exponent.
/--
error: rcf: no method proved the goal.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  could not decide the goal: without the hypotheses it did not use, the closed computation is false. The goal may hold under them. Not used:
                 h₀ : 4 ^ b + 2 ^ 3 = 12
                   power exponent must have type Nat: a power with a real exponent is unsupported
                     4 ^ b
  nra            could not decide the goal: without the hypotheses it did not use, the search found a counterexample: b = 0. The goal may hold under them. Not used:
                 h₀ : 4 ^ b + 2 ^ 3 = 12
                   power exponent must have type Nat: a power with a real exponent is unsupported
                     4 ^ b
  cad            could not decide the goal: without the hypotheses it did not use, the goal is false for some value of the parameters. The goal may hold under them. Not used:
                 h₀ : 4 ^ b + 2 ^ 3 = 12
                   power exponent must have type Nat: a power with a real exponent is unsupported
                     4 ^ b
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 0
-/
#guard_msgs in
example (b : ℝ) (h₀ : (4 : ℝ) ^ b + 2 ^ 3 = 12) : b = 1 := by rcf (purify := false)

-- Zulip: division by a variable among polynomial hypotheses.
/--
error: rcf: no method proved the goal.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  could not decide the goal: without the hypotheses it did not use, the closed computation is false. The goal may hold under them. Not used:
                 h₁ : p / q < 2
                   division by a non-constant expression is unsupported
                     p / q
  nra            could not decide the goal: without the hypotheses it did not use, the search found a counterexample: p = 7, q = 19/6. The goal may hold under them. Not used:
                 h₁ : p / q < 2
                   division by a non-constant expression is unsupported
                     p / q
  cad            could not decide the goal: without the hypotheses it did not use, the goal is false for some value of the parameters. The goal may hold under them. Not used:
                 h₁ : p / q < 2
                   division by a non-constant expression is unsupported
                     p / q
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 0
-/
#guard_msgs in
example (p q : ℝ) (h₁ : p / q < 2) (h₂ : q > 3) : p + q - q ^ 2 < 0 := by rcf (purify := false)

-- Mathlib `BinaryEntropy`: an inverse.
/--
error: rcf: no method proved the goal.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  could not decide the goal: without the hypotheses it did not use, the closed computation is false. The goal may hold under them. Not used:
                 h₁ : 0 < p ∧ p < 1 - t⁻¹
                   inverse of a non-constant expression is unsupported
                     t⁻¹
  nra            could not decide the goal: without the hypotheses it did not use, the search found a counterexample: p = 0, t = 3. The goal may hold under them. Not used:
                 h₁ : 0 < p ∧ p < 1 - t⁻¹
                   inverse of a non-constant expression is unsupported
                     t⁻¹
  cad            could not decide the goal: without the hypotheses it did not use, the goal is false for some value of the parameters. The goal may hold under them. Not used:
                 h₁ : 0 < p ∧ p < 1 - t⁻¹
                   inverse of a non-constant expression is unsupported
                     t⁻¹
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 0
-/
#guard_msgs in
example (p t : ℝ) (h₀ : 2 ≤ t) (h₁ : 0 < p ∧ p < 1 - t⁻¹) : p ≠ 0 := by rcf (purify := false)

-- Zulip: a literal exponent of 2025. No budget refuses it, so the methods that
-- accept the degree run until `maxHeartbeats`. The statement itself trips a core
-- linter.
/--
error: rcf: no method proved the goal; 1 attempt ran out of heartbeats.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  stopped at maxHeartbeats 20000, in virtual_subst
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 0
  nra            not tried: this call's maxHeartbeats was spent before it
  cad            not tried: this call's maxHeartbeats was spent before it
Try: the methods share the declaration's maxHeartbeats, the cheaper ones first. To give them more, write `set_option maxHeartbeats 200000 in` before the declaration; `rcf (method := .virtualSubst)` then runs the method that stopped last alone.
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
set_option linter.constructorNameAsVariable false in
example (a : ℝ) (h : a ^ 2025 < 1) (g : a > 2) : (0 : ℝ) = 1 := by rcf (purify := false)

-- The univariate method reads only the goal, so a hypothesis leaves its false verdict
-- undecided.
/--
error: rcf: could not decide the goal: without the hypotheses it did not use, the universal sentence is false on the open cell at dyadic sample -3. The goal may hold under them. Not used:
h : 1 < 0
  the univariate method reads only the goal and one coefficient alias of each of its variables
-/
#guard_msgs in
example (h : (1 : ℝ) < 0) : ∀ y : ℝ, y ^ 2 < 0 := by rcf (method := .rcf)

-- The alias of a variable is its first hypothesis `y = c` or `c = y` with `c` closed; a later
-- one, and the alias of a local the goal does not mention, are not. One pass over the context
-- finds them all, so `n` variables with their aliases after them take time linear in `n`.
open Lean Meta in
run_meta do
  let real := mkConst ``Real
  withLocalDeclsDND #[(`x, real), (`y, real), (`z, real)] fun v => do
    let c (k : Nat) := mkNumeral real k
    withLocalDeclsDND #[(`hx, ← mkEq v[0]! (← c 1)), (`hx', ← mkEq v[0]! (← c 2)),
        (`hy, ← mkEq (← c 3) v[1]!), (`hz, ← mkEq v[2]! (← c 4))] fun h => do
      let target ← mkAppM ``LT.lt #[← mkAdd v[0]! v[1]!, ← c 0]
      let used ← usedAliases target
      unless used == #[h[0]!.fvarId!, h[2]!.fvarId!] do throwError "aliases {used.map mkFVar}"
  let n := 3000
  withLocalDeclsDND ((Array.range n).map fun i => (Name.mkSimple s!"x{i}", real)) fun xs => do
    let hs ← xs.mapM fun x => return (`h, ← mkEq x (← mkNumeral real 1))
    withLocalDeclsDND hs fun h => do
      let sum ← xs.foldlM (fun s x => mkAdd s x) (← mkNumeral real 0)
      let used ← usedAliases (← mkAppM ``LT.lt #[sum, ← mkNumeral real 0])
      unless used == h.map (·.fvarId!) do throwError "{used.size} aliases of {n} variables"

/-! ## Nested biconditionals

A biconditional of quantifier-free operands is one node through prenex conversion, so the
formula-node guard admits a chain of `h` of them above its old expanded-size limit. -/

example : ∀ x : ℝ,
    (x ^ 2 + 1 > 0 ↔ (x ^ 2 + 2 > 0 ↔ (x ^ 2 + 3 > 0 ↔ (x ^ 2 + 4 > 0 ↔ (x ^ 2 + 5 > 0 ↔
    (x ^ 2 + 6 > 0 ↔ (x ^ 2 + 7 > 0 ↔ (x ^ 2 + 8 > 0 ↔ (x ^ 2 + 9 > 0 ↔ (x ^ 2 + 10 > 0 ↔
    (x ^ 2 + 11 > 0 ↔ (x ^ 2 + 12 > 0 ↔ x ^ 2 + 13 > 0)))))))))))) := by
  rcf (method := .nra)
example : ∀ x : ℝ,
    (x ^ 2 + 1 > 0 ↔ (x ^ 2 + 2 > 0 ↔ (x ^ 2 + 3 > 0 ↔ (x ^ 2 + 4 > 0 ↔ (x ^ 2 + 5 > 0 ↔
    (x ^ 2 + 6 > 0 ↔ (x ^ 2 + 7 > 0 ↔ (x ^ 2 + 8 > 0 ↔ (x ^ 2 + 9 > 0 ↔ (x ^ 2 + 10 > 0 ↔
    (x ^ 2 + 11 > 0 ↔ (x ^ 2 + 12 > 0 ↔ x ^ 2 + 13 > 0)))))))))))) := by
  rcf (method := .cad)
example : ∀ x : ℝ,
    (x ^ 2 + 1 > 0 ↔ (x ^ 2 + 2 > 0 ↔ (x ^ 2 + 3 > 0 ↔ (x ^ 2 + 4 > 0 ↔ (x ^ 2 + 5 > 0 ↔
    (x ^ 2 + 6 > 0 ↔ (x ^ 2 + 7 > 0 ↔ (x ^ 2 + 8 > 0 ↔ (x ^ 2 + 9 > 0 ↔ (x ^ 2 + 10 > 0 ↔
    (x ^ 2 + 11 > 0 ↔ (x ^ 2 + 12 > 0 ↔ x ^ 2 + 13 > 0)))))))))))) := by
  rcf

example : ∀ x : ℝ,
    (x ^ 2 + 1 > 0 ↔ (x ^ 2 + 2 > 0 ↔ (x ^ 2 + 3 > 0 ↔ (x ^ 2 + 4 > 0 ↔ (x ^ 2 + 5 > 0 ↔
    (x ^ 2 + 6 > 0 ↔ (x ^ 2 + 7 > 0 ↔ (x ^ 2 + 8 > 0 ↔ (x ^ 2 + 9 > 0 ↔ (x ^ 2 + 10 > 0 ↔
    (x ^ 2 + 11 > 0 ↔ (x ^ 2 + 12 > 0 ↔ (x ^ 2 + 13 > 0 ↔ (x ^ 2 + 14 > 0 ↔ (x ^ 2 + 15 > 0 ↔
    (x ^ 2 + 16 > 0 ↔ x ^ 2 + 17 > 0)))))))))))))))) := by
  rcf (method := .nra)
example : ∀ x : ℝ,
    (x ^ 2 + 1 > 0 ↔ (x ^ 2 + 2 > 0 ↔ (x ^ 2 + 3 > 0 ↔ (x ^ 2 + 4 > 0 ↔ (x ^ 2 + 5 > 0 ↔
    (x ^ 2 + 6 > 0 ↔ (x ^ 2 + 7 > 0 ↔ (x ^ 2 + 8 > 0 ↔ (x ^ 2 + 9 > 0 ↔ (x ^ 2 + 10 > 0 ↔
    (x ^ 2 + 11 > 0 ↔ (x ^ 2 + 12 > 0 ↔ (x ^ 2 + 13 > 0 ↔ (x ^ 2 + 14 > 0 ↔ (x ^ 2 + 15 > 0 ↔
    (x ^ 2 + 16 > 0 ↔ x ^ 2 + 17 > 0)))))))))))))))) := by
  rcf (method := .cad)
example : ∀ x : ℝ,
    (x ^ 2 + 1 > 0 ↔ (x ^ 2 + 2 > 0 ↔ (x ^ 2 + 3 > 0 ↔ (x ^ 2 + 4 > 0 ↔ (x ^ 2 + 5 > 0 ↔
    (x ^ 2 + 6 > 0 ↔ (x ^ 2 + 7 > 0 ↔ (x ^ 2 + 8 > 0 ↔ (x ^ 2 + 9 > 0 ↔ (x ^ 2 + 10 > 0 ↔
    (x ^ 2 + 11 > 0 ↔ (x ^ 2 + 12 > 0 ↔ (x ^ 2 + 13 > 0 ↔ (x ^ 2 + 14 > 0 ↔ (x ^ 2 + 15 > 0 ↔
    (x ^ 2 + 16 > 0 ↔ x ^ 2 + 17 > 0)))))))))))))))) := by
  rcf

/-! ## Unsupported constructs in the goal -/

/--
error: rcf: no method proved the goal.
  psatz          division by a non-constant expression is unsupported
                   p / q
  virtual_subst  division by a non-constant expression is unsupported
                   p / q
  nra            division by a non-constant expression is unsupported
                   p / q
  cad            division by a non-constant expression is unsupported
                   p / q
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 0
-/
#guard_msgs in
example (p q : ℝ) : p / q < 2 := by rcf (purify := false)

-- A division by a bound variable names the variable.
/--
error: real-formula: division by a non-constant expression is unsupported
  p / q
-/
#guard_msgs in
example : ∀ p q : ℝ, p / q < 2 := by rcf (method := .cad)

/--
error: rcf: no method proved the goal.
  psatz          the goal depends on a local that is neither real nor a selected hypothesis: n : ℕ
  virtual_subst  the goal depends on a local that is neither real nor a selected hypothesis: n : ℕ
  nra            a cast of a variable is unsupported: only casts of numeric literals are read
                   ↑n
  cad            a cast of a variable is unsupported: only casts of numeric literals are read
                   ↑n
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 0
-/
#guard_msgs in
example (n : ℕ) : (n : ℝ) ^ 2 ≥ 0 := by rcf (purify := false)

/-! ## Shapes and contexts -/

-- A local whose type mentions a variable constrains it, so `nra`'s counterexample over all `x`
-- does not end dispatch.
/-- error: rcf: no method proved the goal -/
#guard_msgs (substring := true) in
example (x : ℝ) (_h : PLift (0 < x)) : 0 < x := by rcf (methods := [.nra])

/-- The domain of a real binder is not searched for non-polynomial terms. -/
abbrev RealAt (_ : ℝ) := ℝ
example : ∀ x : RealAt Real.pi, 0 ≤ x * x := by rcf (methods := [.nra])

-- A binder whose domain mentions a variable is not vetoed either: `nra` runs, and refuses the
-- literal whose instance mentions `x`.
/-- error: rcf: no method proved the goal.
  nra  a cast of a variable is unsupported -/
#guard_msgs (substring := true) in
example : ∀ x : ℝ, ∀ y : RealAt (Real.sqrt x), 0 ≤ y * y := by rcf (methods := [.nra])

-- A binder over a function is read as an implication, and the goal reaches the methods.
/-- error: rcf: no method proved the goal -/
#guard_msgs (substring := true) in
example : ∀ p : ℝ → Prop, p 0 → True := by rcf (purify := false)

-- A variable beside a non-polynomial term is a parameter: the goal is not closed.
example (x : ℝ) : Real.sqrt 2 ≤ x ^ 2 + 2 := by rcf

-- A variable anywhere in a non-polynomial term is a parameter.
open Lean Meta Elab Term in
run_meta do
  withLocalDeclD `x (mkConst ``Real) fun _ => do
    let g ← TermElabM.run' do
      let x := mkIdent `x
      instantiateMVars (← elabTerm (← `(0 ≤ Real.sqrt (if 0 ≤ $x then $x else -$x))) none)
    let s ← shape g
    unless s.params == 1 do throwError "params {s.params}"

-- A variable equal to a closed coefficient does not skip the univariate method.
example (a : ℝ) (h : a = Real.sqrt 2 + 1) : ∀ x : ℝ, x ^ 2 + 1 / a > 0 := by rcf

-- A variable equal to a closed coefficient through a local definition does not skip the
-- univariate method.
open Lean Meta in
run_meta do
  let real := mkConst ``Real
  withLocalDeclD `b real fun b => do
    withLetDecl `a real (← mkAppM ``HAdd.hAdd #[b, ← mkNumeral real 1]) fun a => do
      let root ← mkAppM ``Real.sqrt #[← mkNumeral real 2]
      let c ← mkAppM ``HAdd.hAdd #[root, ← mkNumeral real 1]
      withLocalDeclD `h (← mkEq a c) fun _ => do
        let g ← withLocalDeclD `x real fun x => do
          let sum ← mkAppM ``HAdd.hAdd #[x, a]
          mkForallFVars #[x] (← mkAppM ``LT.lt #[← mkNumeral real 0, sum])
        let s ← shape g
        if let some m := notApplicable s false .rcf then throwError "skipped: {m}"

-- A local definition of a function is unfolded and beta-reduced.
example : let f := fun y : ℝ => y ^ 2; ∀ x : ℝ, 0 ≤ f x := by rcf

-- The univariate method receives the goal with its own `let`s unfolded.
example : let G : Prop := ∀ x : ℝ, x ^ 2 + 1 > 0; G := by rcf (methods := [.rcf])

-- With no polynomial method allowed, the goal is not purified.
/--
error: rcf: no method proved the goal.
  univariate  not applicable: it needs exactly one quantified real variable, and the goal has 0
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example (x : ℝ) (h : 1 / x > 2) : x > 0 := by rcf (methods := [.rcf])

end Hex.RealTactic.Tests
