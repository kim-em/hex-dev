/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic

/-! # Tests of the `rcf` front-end: the methods, pinning and purification -/

namespace Hex.RealTactic.Tests

set_option rcf.times false

/-! ## The univariate method -/

example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf
example : ∃ x ∈ Set.Ioc (1 : ℝ) 2, x ^ 2 = 2 := by rcf
example : ∀ x : ℝ, x ^ 6 - 3 * x ^ 2 + 3 > 0 := by rcf
/-! ## Virtual substitution -/

public theorem amGm : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by rcf
example : ∀ ε : ℝ, ε > 0 → ∃ δ : ℝ, δ > 0 ∧ 2 * δ < ε := by rcf
example : ∀ a b : ℝ, a < b → ∃ x : ℝ, a < x ∧ x < b := by rcf
-- An exponent of `2 ^ 32` or more reaches a proof the kernel accepts.
example : ∃ x y : ℝ, x ^ 10000000000 + y < 0 := by rcf
/-- Hypotheses are hints for `virtual_subst`. -/
example (b : ℝ) (h : b ^ 2 < 4) : ∀ x : ℝ, x ^ 2 + b * x + 1 > 0 := by rcf [h]
example (y : ℝ) (h : y ≠ 0) : ∃ x : ℝ, y * x = 1 := by rcf [h]

/-! ## Coverings -/

public theorem two_circles :
    ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 := by rcf
example : ∀ x y : ℝ, x * x + y * y = 1 → x < 2 := by rcf
example (x : ℝ) (hx : x * x = 1) : ∀ y : ℝ, y * y = 1 → x * y ≤ 1 := by rcf
example (n : Nat) (_hn : n = 0) (x : ℝ) (hx : x * x < 0) : x > 5 := by rcf

/-! ## Cylindrical algebraic decomposition -/

public theorem sqrt_exists : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by rcf
example : ∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2 := by rcf
example (a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by rcf
example (x : ℝ) (h : 0 < x) : ∃ y : ℝ, x * y = 1 := by rcf

/-! ## Positivstellensatz certificates -/

/-- Schur's inequality (IMO 1964 P2): the negated goal times a hypothesis, plus products with
the squares of the differences. -/
public theorem schur (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) (h₁ : c < a + b) (h₂ : b < a + c)
    (h₃ : a < b + c) :
    a ^ 2 * (b + c - a) + b ^ 2 * (c + a - b) + c ^ 2 * (a + b - c) ≤ 3 * a * b * c := by
  rcf
/-- An equation goal is split into its two strict cases (AMC 12B 2002 P19). -/
example (a b c : ℝ) (h₀ : 0 < a ∧ 0 < b ∧ 0 < c) (h₁ : a * (b + c) = 152)
    (h₂ : b * (c + a) = 162) (h₃ : c * (a + b) = 170) : a * b * c = 720 := by
  rcf (method := .psatz)
/-- Both conjuncts of IMO 1984 P1; the upper bound needs the centered squares. -/
example (x y z : ℝ) (h₀ : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z) (h₁ : x + y + z = 1) :
    0 ≤ x * y + y * z + z * x - 2 * x * y * z ∧
      x * y + y * z + z * x - 2 * x * y * z ≤ (7 : ℝ) / 27 := by
  rcf (method := .psatz)
/-- A product on a box is at least the least corner product: the bilinear interpolation needs a
nondegenerate box, so the box is split on whether `u = a` and `v = d`. -/
example (a b c d x u v : ℝ) (ab : a ≤ b) (cd : c ≤ d) (xac : x ≤ a * c) (xad : x ≤ a * d)
    (xbc : x ≤ b * c) (xbd : x ≤ b * d) (au : a ≤ u) (ub : u ≤ b) (cv : c ≤ v) (vd : v ≤ d) :
    x ≤ u * v := by
  rcf (method := .psatz)
/-- `≠` hypotheses are strictly positive squares (IMO 1961 P1). -/
example (x y z a b : ℝ) (h₀ : 0 < x ∧ 0 < y ∧ 0 < z) (h₁ : x ≠ y) (h₂ : y ≠ z) (h₃ : z ≠ x)
    (h₄ : x + y + z = a) (h₅ : x ^ 2 + y ^ 2 + z ^ 2 = b ^ 2) (h₆ : x * y = z ^ 2) :
    0 < a ∧ b ^ 2 < a ^ 2 ∧ a ^ 2 < 3 * b ^ 2 := by
  rcf (method := .psatz)

/-- error: psatz: the goal is not a universal sentence -/
#guard_msgs in
example : ∃ x : ℝ, x * x = 2 := by rcf (method := .psatz)

/--
error: psatz: ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
Other methods may still apply: `rcf` tries them in turn.
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by rcf (method := .psatz)

/-! ### The guards at which `psatz` stops

Each error names the guard and its value. The options are set through `provePsatz`, which the
front-end calls with the defaults. -/

open Lean Elab Tactic in
/-- `psatz` with the options `opts`, from the hypotheses of the local context. -/
meta def psatzWith (opts : Hex.VirtualSubst.Psatz.Options) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let hs ← (← getLCtx).foldlM (init := #[]) fun acc d => do
    if !d.isImplementationDetail && (← Meta.isProp d.type) then return acc.push d.toExpr
    return acc
  g.assign (← Hex.VirtualSubst.Tactic.provePsatz (← getRef) (← g.getType) hs opts)
  replaceMainGoal []

/--
error: psatz: linear program columns exceeded: limit 3 at (k, D) = (4, 4); no Positivstellensatz certificate
Other methods may still apply: `rcf` tries them in turn.
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by run_tac psatzWith { maxColumns := 3 }

/--
error: psatz: square family columns exceeded: limit 0, requested 1; no Positivstellensatz certificate
Other methods may still apply: `rcf` tries them in turn.
-/
#guard_msgs in
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by run_tac psatzWith { maxColumns := 0 }

/--
error: psatz: centered-square variables exceeded: limit 2, requested 3; no Positivstellensatz certificate
Other methods may still apply: `rcf` tries them in turn.
-/
#guard_msgs in
example : ∀ x y z : ℝ, x * y * z > 0 := by run_tac psatzWith { centered := 2 }

-- The floating-point vertex of this badly scaled program does not reconstruct.
/--
error: psatz: exact retry tableau entries exceeded: limit 0, requested 60 at (k, D) = (4, 4); no Positivstellensatz certificate
Other methods may still apply: `rcf` tries them in turn.
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1000000000000 ≥ 2000000 * x := by
  run_tac psatzWith { exactSize := 0 }

-- A false goal: the search without splits runs its whole ladder on a non-strict linear
-- conjunct, with no split allowed.
/--
error: psatz: degeneracy splits exhausted: limit 0; no Positivstellensatz certificate
Other methods may still apply: `rcf` tries them in turn.
-/
#guard_msgs in
example : ∀ x : ℝ, x ≥ 0 → x < 0 := by run_tac psatzWith { splits := 0 }

-- In dispatch a `psatz` guard is a failed attempt like any other: here `psatz` stops at the
-- top of its ladder, and `cad`, which runs after it, proves the goal.
/--
error: psatz: ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
Other methods may still apply: `rcf` tries them in turn.
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 4 + 1 > 0 := by rcf (method := .psatz)
/--
trace: [rcf.limits] shape scan: limited
[rcf.limits] psatz: limited
[rcf.limits] cad: limited
-/
#guard_msgs in
set_option trace.rcf.limits true in
example : ∀ x : ℝ, x ^ 4 + 1 > 0 := by rcf (methods := [.psatz, .cad])

-- A failing `psatz` hands the goal on: here the search with degeneracy splits spends its work
-- units (`Psatz.Options.splitWork`), and `nra` then proves the goal.
/--
error: psatz: work units exceeded: limit 40000000; no Positivstellensatz certificate
Other methods may still apply: `rcf` tries them in turn.
-/
#guard_msgs in
example (K t1 t2 t3 t4 t5 x : ℝ) (hK₁ : 1 < K) (hKφ : K < t2) (hA₁ : t3 ≤ K * t4)
    (hA₂ : t5 ≤ K * t4) (hKφ' : 0 < t2 - K) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4) (ht5 : 0 ≤ t5) :
    0 < K - t1 ∨ x ^ 4 + 1 > 0 := by rcf (method := .psatz)

-- With smaller work bounds the search without splits spends `work` and hands over, and the
-- search with splits spends `splitWork`, whose value the error names.
/--
error: psatz: work units exceeded: limit 2000; no Positivstellensatz certificate
Other methods may still apply: `rcf` tries them in turn.
-/
#guard_msgs in
example (K t1 t2 t3 t4 t5 x : ℝ) (hK₁ : 1 < K) (hKφ : K < t2) (hA₁ : t3 ≤ K * t4)
    (hA₂ : t5 ≤ K * t4) (hKφ' : 0 < t2 - K) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4) (ht5 : 0 ≤ t5) :
    0 < K - t1 ∨ x ^ 4 + 1 > 0 := by run_tac psatzWith { work := 1000, splitWork := 2000 }

-- Under a smaller `maxHeartbeats` the same search stops at the heartbeat limit before its work
-- units run out, and the error is Lean's. (At 4000 the work units run out first; at 1000 the
-- limit is reached before the search starts.)
/--
error: (deterministic) timeout at `psatz`, maximum number of heartbeats (2000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
example (K t1 t2 t3 t4 t5 x : ℝ) (hK₁ : 1 < K) (hKφ : K < t2) (hA₁ : t3 ≤ K * t4)
    (hA₂ : t5 ≤ K * t4) (hKφ' : 0 < t2 - K) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4) (ht5 : 0 ≤ t5) :
    0 < K - t1 ∨ x ^ 4 + 1 > 0 := by rcf (method := .psatz)
/--
trace: [rcf.limits] shape scan: limited
[rcf.limits] psatz: limited
[rcf.limits] nra: limited
-/
#guard_msgs in
set_option trace.rcf.limits true in
example (K t1 t2 t3 t4 t5 x : ℝ) (hK₁ : 1 < K) (hKφ : K < t2) (hA₁ : t3 ≤ K * t4)
    (hA₂ : t5 ≤ K * t4) (hKφ' : 0 < t2 - K) (ht3 : 0 ≤ t3) (ht4 : 0 ≤ t4) (ht5 : 0 ≤ t5) :
    0 < K - t1 ∨ x ^ 4 + 1 > 0 := by rcf (methods := [.psatz, .nra])

/-! ## Pinning and restricting the method

A pinned method runs even where the shape pass would skip it, and its own error is reported,
with the evidence when its false verdict is verified. Each method's false verdict below has its
own wording, so each test shows that its method, and no other, gave the verdict; the check of a
verdict may run another method on a residue. -/

/--
error: rcf: the existential sentence is false. Every relevant decomposition
cell was checked and found false, so there is no witness
Its negation is proved (checked by rcf).
-/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf (method := .rcf)

/--
error: virtual_subst: the closed computation is false
Its negation is proved (checked by rcf).
-/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf (method := .virtualSubst)

/--
error: nra: the goal is false; the formula has no real solution
Its negation is proved (checked by rcf).
-/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf (method := .nra)

/--
error: cad: the goal is false
Its negation is proved (checked by rcf).
-/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf (method := .cad)

/-! A local that a counterexample cannot assign, here `_e : Empty`, makes the closure true, so the
pinned method's false verdict is not verified. -/
/--
error: rcf: cad reports a false verdict, which was not verified: the goal depends on _e : Empty, which a counterexample does not assign.
  cad: the goal is false
-/
#guard_msgs in
example (_e : Empty) : ∃ x : ℝ, x * x < 0 := by rcf (method := .cad)

-- `cad`'s false verdict, from its compiled checker, is not verified: no counterexample search
-- reads a goal with a quantifier inside, so the goal is not reported false.
/--
error: rcf: no method proved the goal.
  cad  the goal is false
  not allowed by `methods`: univariate, psatz, virtual_subst, nra
The goal may be false: cad reports a false verdict, which was not verified: no counterexample search reads a goal with a quantifier inside.
-/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, x * y = 1 ∧ x * x > 2 := by rcf (methods := [.cad])

-- Each method proves a univariate goal when pinned.
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (method := .rcf)

-- A nested biconditional is one `Formula.iff` node per `↔`, so the reflected formula's size is
-- linear in the depth rather than exponential. Every atom holds for large `x`.
example : ∃ x : ℝ,
    (x > 1 ↔ (x > 2 ↔ (x > 3 ↔ (x > 4 ↔ (x > 5 ↔
    (x > 6 ↔ (x > 7 ↔ (x > 8 ↔ (x > 9 ↔
    x > 10))))))))) := by
  rcf (method := .rcf)
example : ∃ x : ℝ,
    (x > 1 ↔ (x > 2 ↔ (x > 3 ↔ (x > 4 ↔ (x > 5 ↔
    (x > 6 ↔ (x > 7 ↔ (x > 8 ↔ (x > 9 ↔ (x > 10 ↔
    (x > 11 ↔ (x > 12 ↔ x > 13)))))))))))) := by
  rcf (method := .rcf)
example : ∃ x : ℝ,
    (x > 1 ↔ (x > 2 ↔ (x > 3 ↔ (x > 4 ↔ (x > 5 ↔
    (x > 6 ↔ (x > 7 ↔ (x > 8 ↔ (x > 9 ↔ (x > 10 ↔
    (x > 11 ↔ (x > 12 ↔ (x > 13 ↔ (x > 14 ↔ (x > 15 ↔
    (x > 16 ↔ x > 17)))))))))))))))) := by
  rcf (method := .rcf)

example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (method := .virtualSubst)

-- The residual's dense polynomial is built and trimmed in the kernel; the trim
-- used to need recursion depth half its coefficient count.
example (a : ℝ) (_ha : a > 0) : ∀ x : ℝ, x ^ 1024 + a > 0 := by rcf (method := .virtualSubst)
example (a : ℝ) (_ha : a > 0) : ∀ x : ℝ, x ^ 1536 + a > 0 := by rcf (method := .virtualSubst)

-- The covering and CAD checkers evaluate, specialize and trim polynomials of degree 1024 in
-- the kernel; each of those used to need recursion depth proportional to the degree.
set_option maxHeartbeats 1000000 in
example (a : ℝ) (_ha : a > 0) : ∀ x : ℝ, x ^ 1024 + a > 0 := by rcf (method := .nra)
set_option maxHeartbeats 1000000 in
example (a : ℝ) (_ha : a > 0) : ∀ x : ℝ, x ^ 1024 + a > 0 := by rcf (method := .cad)

-- At degree 2048 the residual's sign check evaluates the polynomial in the kernel; the
-- evaluation used to need recursion depth proportional to the degree.
example (a : ℝ) (_ha : a > 0) : ∀ x : ℝ, x ^ 2048 + a > 0 := by rcf (method := .virtualSubst)
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (method := .nra)
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (method := .cad)

/-- error: nra: the goal body is not quantifier-free -/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by rcf (method := .nra)

example : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by rcf (methods := [.cad])

-- A negated real existential is refuted as the universal of its negated body, also under
-- binders and hypotheses.
example : ¬∃ a b c : ℝ, a + b + c = 10 ∧ a + b - c = 8 ∧ a + b + 2 * c = 12 := by
  rcf (method := .nra)
example : ∀ a : ℝ, a > 0 → ¬∃ x : ℝ, x ^ 2 + a = 0 := by rcf (method := .nra)
example : ¬∃ x y : ℝ, x ^ 2 + y ^ 2 < 0 := by rcf (method := .nra)
-- Dispatch reads the negated existential as a block of `∀` binders, so `nra` is tried.
example : ¬∃ a b c : ℝ, a + b + c = 10 ∧ a + b - c = 8 ∧ a + b + 2 * c = 12 := by
  rcf (methods := [.nra])
example : ∀ a : ℝ, a > 0 → ¬∃ x : ℝ, x ^ 2 + a = 0 := by rcf (methods := [.nra])

/--
error: nra: the goal is false; the search found a counterexample: x = 0
Its negation is proved (checked by rcf).
-/
#guard_msgs in
example : ¬∃ x : ℝ, x ^ 2 = 0 := by rcf (method := .nra)

-- A goal that quantifies over `ℕ` or `ℤ` and does not mention `ℝ` fails with one line,
-- whichever methods are allowed.
/-- error: rcf: only quantifiers over ℝ are supported (found ℤ) -/
#guard_msgs in
example : ∃ a b : ℤ, a + b = 5 := by rcf
/-- error: rcf: only quantifiers over ℝ are supported (found ℕ) -/
#guard_msgs in
example : ¬∃ a b c : ℕ, a + b + c = 10 ∧ a + b - c = 8 ∧ a + b + 2 * c = 12 := by rcf
-- A goal over `ℚ` declines before dispatch with the reason it is not transferred.
/-- error: rcf: over ℚ only linear sentences are supported (found x ^ 2) -/
#guard_msgs in
example : ¬∃ x : ℚ, x ^ 2 = 2 := by rcf (method := .cad)

-- A goal that mentions `ℝ` anywhere, through a cast, a comparison or a local definition, is
-- not declined.
open Lean Elab Term in
#eval show TermElabM Unit from do
  for t in [← `(∀ n : ℕ, ∃ x : ℝ, x = n ∧ x ≥ 0), ← `(∀ n : ℕ, 0 < n → (1 : ℝ) / n ≤ 1),
      ← `(∀ x : ℝ, (∃ n : ℕ, n ≠ 0) → (let y := Real.sqrt x; 0 ≤ y))] do
    let e ← instantiateMVars (← elabTerm t none)
    if let some n := numberQuantifier? e then throwError "declined over {n}"

/-! ## Purification

Non-polynomial terms become fresh variables with their defining constraints, and the polynomial
methods run again. `(methods := …)` without the univariate method makes each test exercise the
purified route. -/

/-- A true goal that dispatch used to report false, having dropped `h₁`. -/
public theorem div_hyp (x : ℝ) (h₀ : x ≠ -1) (h₁ : (x - 9) / (x + 1) = 2) : x = -11 := by rcf

example (x : ℝ) (xpos : x > 0) : x + 1 / x ≥ 2 := by rcf
example (y : ℝ) (h₀ : 0 ≤ 19 + 3 * y) (h₁ : Real.sqrt (19 + 3 * y) = 7) : y = 10 := by rcf
example (x : ℝ) (h₀ : x ≠ 0) (h₁ : 3 + 1 / x = 7 / x) : x = 2 := by rcf
-- Division by zero is `0`, so the purified constraint has a branch for it.
example (x : ℝ) : x / x = 1 ∨ x = 0 := by rcf
example (x : ℝ) : x⁻¹ * x = 1 ∨ x = 0 := by rcf
-- The square root of a negative number is `0`.
example (x : ℝ) (h : x < 0) : Real.sqrt x = 0 := by rcf
example (b : ℝ) : b < Real.sqrt (b ^ 2 + 1) := by rcf
example (x p : ℝ) (h₀ : x < 2) (h₁ : |x - 2| = p) : x - p = 2 - 2 * p := by rcf
example (a : ℝ) (h₀ : 1 / 5 * |9 + 2 * a| < 1) : -7 < a ∧ a < -2 := by rcf
example (a b c : ℝ) : min a b + c = min (a + c) (b + c) := by rcf
example (a b : ℝ) : max a b ≥ a ∧ max a b ≥ b := by rcf
-- Nested terms are purified innermost first.
example (x : ℝ) (h : 0 ≤ x) : Real.sqrt (Real.sqrt x) ^ 4 = x := by rcf
-- A term of the leading universal block is purified after its binder is introduced.
example : ∀ x : ℝ, x > 0 → x + 1 / x ≥ 2 := by rcf
-- An opaque term becomes a variable; a natural cast keeps `0 ≤ ↑n`.
example (f : ℝ → ℝ) (x : ℝ) (h : f x > 1) : f x ^ 2 > 1 := by rcf
example (ε : ℝ) (N n : ℕ) (hN : 1 < ε * N) (this : ε * N ≤ ε * n) : 1 < n * ε := by rcf
example (n : ℕ) : (n : ℝ) + 1 > 0 := by rcf
-- A literal natural real exponent is a natural power.
example (x : ℝ) : x ^ (2 : ℝ) ≥ 0 := by rcf
-- Hints are purified with the goal, and the introduced antecedents join them.
example (x : ℝ) (h : 1 / x > 2) : x > 0 := by rcf [h]
example : ∀ x : ℝ, x = 4 → Real.sqrt x = 2 := by rcf (methods := [.virtualSubst]) []
-- A divisor is polynomial only if its syntax is, as the reifier checks.
example (x : ℝ) : x / |(-2 : ℝ)| = x / 2 := by rcf
-- Local definitions are unfolded, and `ℝ` is read up to reducible unfolding.
example (x : ℝ) : let y := Real.sqrt x; 0 ≤ y := by rcf
-- An unfolded local function is beta-reduced at its applications, also when its value carries
-- metadata and where removing a `let` of the goal exposes the application; and `3000`
-- definitions `yᵢ := x` unfold `yₙ = x` to `x = x`.
open Lean Meta in
run_meta do
  let real := mkConst ``Real
  withLocalDeclD `x real fun x => do
    let one ← mkNumeral real 1
    let succ ← withLocalDeclD `t real fun t => do mkLambdaFVars #[t] (← mkAdd t one)
    withLetDecl `f (← mkArrow real real) succ fun f => do
      let r ← Hex.RealFormula.Reify.unfoldLets (← mkEq (mkApp f x) x)
      unless r == (← mkEq (← mkAdd x one) x) do throwError "not beta-reduced: {r}"
    withLetDecl `g (← mkArrow real real) (.mdata {} succ) fun g => do
      let r ← Hex.RealFormula.Reify.unfoldLets (← mkEq (mkApp g x) x)
      unless r == (← mkEq (← mkAdd x one) x) do throwError "not beta-reduced under metadata: {r}"
    let all ← withLocalDeclD `y real fun y => do mkForallFVars #[y] (← mkEq y y)
    let prop := mkSort .zero
    withLetDecl `d prop all fun d => do
      let apply := .lam `k (← mkArrow prop prop) (mkApp (.bvar 0) d) .default
      let goal := .letE `z (mkConst ``Nat) (mkNatLit 0)
        (mkApp apply (.lam `p prop (.bvar 0) .default)) false
      let r ← Hex.RealFormula.Reify.unfoldLets goal
      unless r == all do throwError "not beta-reduced after a let: {r}"
    let n := 3000
    let mut lctx ← getLCtx
    let mut last := x
    for i in [0:n] do
      let id ← mkFreshFVarId
      lctx := lctx.mkLetDecl id (Name.mkSimple s!"y{i}") real x
      last := mkFVar id
    let r ← withLCtx lctx (← getLocalInstances) do Hex.RealFormula.Reify.unfoldLets (← mkEq last x)
    unless r == (← mkEq x x) do throwError "not unfolded: {r}"

-- A `let` whose value and body are one shared term: `3000` nested `Eᵢ₊₁ := let p := Eᵢ; Eᵢ`
-- around `True` unfold to `True`.
open Lean Meta in
run_meta do
  let mut e := mkConst ``True
  for _ in [0:3000] do
    e := .letE `p (mkSort .zero) e e false
  unless (← Hex.RealFormula.Reify.elimLets e) == mkConst ``True do throwError "not unfolded"

-- `1000` nested `let`s around a conjunction of `1000` references to them are instantiated at
-- once: the body is walked once, within `unfoldNodes`, not once per `let`.
open Lean Meta in
run_meta do
  let k := 1000
  let mut body := mkConst ``True
  let mut expected := mkConst ``True
  for i in [0:k] do
    body := mkAnd (.bvar i) body
    expected := mkAnd (mkConst ``True) expected
  let mut e := body
  for _ in [0:k] do
    e := .letE `x (mkSort .zero) (mkConst ``True) e false
  unless (← Hex.RealFormula.Reify.elimLets e) == expected do throwError "not unfolded"

/-! Definitions that each apply the previous one twice unfold to a conjunction of depth `2ⁿ`.
Unfolding declines once it has visited `unfoldNodes` nodes, and the collection of a formula declines
once its size passes `formulaNodes`, before either recurses deeper. -/

example : True := by
  let f₀ := fun p : Prop => p ∧ True
  let f₁ := fun p => f₀ (f₀ p)
  let f₂ := fun p => f₁ (f₁ p)
  let f₃ := fun p => f₂ (f₂ p)
  let f₄ := fun p => f₃ (f₃ p)
  let f₅ := fun p => f₄ (f₄ p)
  let f₆ := fun p => f₅ (f₅ p)
  let f₇ := fun p => f₆ (f₆ p)
  let f₈ := fun p => f₇ (f₇ p)
  let f₉ := fun p => f₈ (f₈ p)
  let f₁₀ := fun p => f₉ (f₉ p)
  have : f₁₀ True := by rcf
  trivial

/-- error: rcf: nodes visited by unfolding local definitions (fixed limit) exceeded: limit 262144 -/
#guard_msgs in
example : True := by
  let f₀ := fun p : Prop => p ∧ True
  let f₁ := fun p => f₀ (f₀ p)
  let f₂ := fun p => f₁ (f₁ p)
  let f₃ := fun p => f₂ (f₂ p)
  let f₄ := fun p => f₃ (f₃ p)
  let f₅ := fun p => f₄ (f₄ p)
  let f₆ := fun p => f₅ (f₅ p)
  let f₇ := fun p => f₆ (f₆ p)
  let f₈ := fun p => f₇ (f₇ p)
  let f₉ := fun p => f₈ (f₈ p)
  let f₁₀ := fun p => f₉ (f₉ p)
  let f₁₁ := fun p => f₁₀ (f₁₀ p)
  let f₁₂ := fun p => f₁₁ (f₁₁ p)
  let f₁₃ := fun p => f₁₂ (f₁₂ p)
  let f₁₄ := fun p => f₁₃ (f₁₃ p)
  let f₁₅ := fun p => f₁₄ (f₁₄ p)
  let f₁₆ := fun p => f₁₅ (f₁₅ p)
  let f₁₇ := fun p => f₁₆ (f₁₆ p)
  let f₁₈ := fun p => f₁₇ (f₁₇ p)
  have : f₁₈ True := by rcf
  trivial

/-- error: rcf: nodes visited by unfolding local definitions (fixed limit) exceeded: limit 262144 -/
#guard_msgs in
example : True := by
  let f₀ := fun p : Prop => p ∧ True
  let f₁ := fun p => f₀ (f₀ p)
  let f₂ := fun p => f₁ (f₁ p)
  let f₃ := fun p => f₂ (f₂ p)
  let f₄ := fun p => f₃ (f₃ p)
  let f₅ := fun p => f₄ (f₄ p)
  let f₆ := fun p => f₅ (f₅ p)
  let f₇ := fun p => f₆ (f₆ p)
  let f₈ := fun p => f₇ (f₇ p)
  let f₉ := fun p => f₈ (f₈ p)
  let f₁₀ := fun p => f₉ (f₉ p)
  let f₁₁ := fun p => f₁₀ (f₁₀ p)
  let f₁₂ := fun p => f₁₁ (f₁₁ p)
  let f₁₃ := fun p => f₁₂ (f₁₂ p)
  let f₁₄ := fun p => f₁₃ (f₁₃ p)
  let f₁₅ := fun p => f₁₄ (f₁₄ p)
  let f₁₆ := fun p => f₁₅ (f₁₅ p)
  let f₁₇ := fun p => f₁₆ (f₁₆ p)
  let f₁₈ := fun p => f₁₇ (f₁₇ p)
  let f₁₉ := fun p => f₁₈ (f₁₈ p)
  let f₂₀ := fun p => f₁₉ (f₁₉ p)
  let f₂₁ := fun p => f₂₀ (f₂₀ p)
  let f₂₂ := fun p => f₂₁ (f₂₁ p)
  let f₂₃ := fun p => f₂₂ (f₂₂ p)
  let f₂₄ := fun p => f₂₃ (f₂₃ p)
  let f₂₅ := fun p => f₂₄ (f₂₄ p)
  let f₂₆ := fun p => f₂₅ (f₂₅ p)
  let f₂₇ := fun p => f₂₆ (f₂₆ p)
  let f₂₈ := fun p => f₂₇ (f₂₇ p)
  let f₂₉ := fun p => f₂₈ (f₂₈ p)
  let f₃₀ := fun p => f₂₉ (f₂₉ p)
  have : f₃₀ True := by rcf
  trivial

-- Only the definitions that the goal reaches are unfolded: an unused chain beside it costs nothing.
example (x : ℝ) : True := by
  let f₀ := fun p : Prop => p ∧ True
  let f₁ := fun p => f₀ (f₀ p)
  let f₂ := fun p => f₁ (f₁ p)
  let f₃ := fun p => f₂ (f₂ p)
  let f₄ := fun p => f₃ (f₃ p)
  let f₅ := fun p => f₄ (f₄ p)
  let f₆ := fun p => f₅ (f₅ p)
  let f₇ := fun p => f₆ (f₆ p)
  let f₈ := fun p => f₇ (f₇ p)
  let f₉ := fun p => f₈ (f₈ p)
  let f₁₀ := fun p => f₉ (f₉ p)
  let f₁₁ := fun p => f₁₀ (f₁₀ p)
  let f₁₂ := fun p => f₁₁ (f₁₁ p)
  let f₁₃ := fun p => f₁₂ (f₁₂ p)
  let f₁₄ := fun p => f₁₃ (f₁₃ p)
  let f₁₅ := fun p => f₁₄ (f₁₄ p)
  let f₁₆ := fun p => f₁₅ (f₁₅ p)
  let f₁₇ := fun p => f₁₆ (f₁₆ p)
  let f₁₈ := fun p => f₁₇ (f₁₇ p)
  let f₁₉ := fun p => f₁₈ (f₁₈ p)
  let f₂₀ := fun p => f₁₉ (f₁₉ p)
  let y := x * x
  have : y ≥ 0 := by rcf
  trivial

-- The univariate method, pinned, unfolds the goal's own `let`s under the same limit.
/-- error: nodes visited by unfolding local definitions (uninterruptible-evaluation guard) exceeded: limit 262144 -/
#guard_msgs in
example : True := by
  have :
    let f₀ := fun p : Prop => p ∧ True;
    let f₁ := fun p => f₀ (f₀ p);
    let f₂ := fun p => f₁ (f₁ p);
    let f₃ := fun p => f₂ (f₂ p);
    let f₄ := fun p => f₃ (f₃ p);
    let f₅ := fun p => f₄ (f₄ p);
    let f₆ := fun p => f₅ (f₅ p);
    let f₇ := fun p => f₆ (f₆ p);
    let f₈ := fun p => f₇ (f₇ p);
    let f₉ := fun p => f₈ (f₈ p);
    let f₁₀ := fun p => f₉ (f₉ p);
    let f₁₁ := fun p => f₁₀ (f₁₀ p);
    let f₁₂ := fun p => f₁₁ (f₁₁ p);
    let f₁₃ := fun p => f₁₂ (f₁₂ p);
    let f₁₄ := fun p => f₁₃ (f₁₃ p);
    let f₁₅ := fun p => f₁₄ (f₁₄ p);
    let f₁₆ := fun p => f₁₅ (f₁₅ p);
    let f₁₇ := fun p => f₁₆ (f₁₆ p);
    let f₁₈ := fun p => f₁₇ (f₁₇ p);
    f₁₈ (∀ x : ℝ, x * x ≥ 0) := by
    rcf (method := .rcf)
  trivial

-- An unused `let` is dropped before its value is expanded: the chain it alone uses costs nothing.
example : True := by
  have :
    let f₀ := fun p : Prop => p ∧ True;
    let f₁ := fun p => f₀ (f₀ p);
    let f₂ := fun p => f₁ (f₁ p);
    let f₃ := fun p => f₂ (f₂ p);
    let f₄ := fun p => f₃ (f₃ p);
    let f₅ := fun p => f₄ (f₄ p);
    let f₆ := fun p => f₅ (f₅ p);
    let f₇ := fun p => f₆ (f₆ p);
    let f₈ := fun p => f₇ (f₇ p);
    let f₉ := fun p => f₈ (f₈ p);
    let f₁₀ := fun p => f₉ (f₉ p);
    let f₁₁ := fun p => f₁₀ (f₁₀ p);
    let f₁₂ := fun p => f₁₁ (f₁₁ p);
    let f₁₃ := fun p => f₁₂ (f₁₂ p);
    let f₁₄ := fun p => f₁₃ (f₁₃ p);
    let f₁₅ := fun p => f₁₄ (f₁₄ p);
    let f₁₆ := fun p => f₁₅ (f₁₅ p);
    let f₁₇ := fun p => f₁₆ (f₁₆ p);
    let f₁₈ := fun p => f₁₇ (f₁₇ p);
    let dead := f₁₈ (∀ x : ℝ, x * x ≥ 0);
    ∀ x : ℝ, x * x ≥ 0 := by
    rcf (method := .rcf)
  trivial

-- The reachability pass over the local definitions polls for heartbeats as unfolding does: with
-- `3000` definitions that the goal does not reach, the pass is cancelled at its first poll.
open Lean Meta in
run_meta do
  let real := mkConst ``Real
  withLocalDeclD `x real fun x => do
    let mut lctx ← getLCtx
    for i in [0:3000] do
      lctx := lctx.mkLetDecl (← mkFreshFVarId) (Name.mkSimple s!"y{i}") real x
    let goal := .letE `z real x (mkApp3 (mkConst ``Eq [1]) real (.bvar 0) (.bvar 0)) false
    let r ← tryCatchRuntimeEx
      (withTheReader Core.Context ({ · with maxHeartbeats := 1 }) do
        discard <| withLCtx lctx (← getLocalInstances) (Hex.RealFormula.Reify.unfoldLets goal)
        pure "finished")
      fun ex => do
        unless ex.isMaxHeartbeat do throw ex
        ex.toMessageData.toString
    unless (r.splitOn "unfolding local definitions").length > 1 do throwError "not polled: {r}"

/-- `rcf` on `True ∧ True ∧ ⋯` with `n` conjunctions, nested to the left or to the right, on a
goal of its own, which no declaration states. -/
meta def deepAnd (n : Nat) (left : Bool) : Lean.Elab.TermElabM Unit := do
  let t := Lean.mkConst ``True
  let mut e := t
  for _ in [0:n] do
    e := if left then Lean.mkAnd e t else Lean.mkAnd t e
  let g ← Lean.Meta.mkFreshExprMVar e
  discard <| Lean.Elab.Tactic.run g.mvarId! (Lean.Elab.Tactic.evalTactic (← `(tactic| rcf)))

/--
error: rcf: no method proved the goal.
  univariate     the formula has more than 20000 connectives and atoms
  psatz          formula nodes after biconditional expansion (fixed limit) exceeded: limit 20000, consumed 0, requested 20001
  virtual_subst  formula nodes after biconditional expansion (fixed limit) exceeded: limit 20000, consumed 0, requested 20001
  nra            formula nodes after biconditional expansion (fixed limit) exceeded: limit 20000, consumed 0, requested 20001
  cad            formula nodes after biconditional expansion (fixed limit) exceeded: limit 20000, consumed 0, requested 20001
-/
#guard_msgs in
run_elab deepAnd 200000 true

/--
error: rcf: no method proved the goal.
  univariate     the formula has more than 20000 connectives and atoms
  psatz          formula nodes after biconditional expansion (fixed limit) exceeded: limit 20000, consumed 0, requested 20001
  virtual_subst  formula nodes after biconditional expansion (fixed limit) exceeded: limit 20000, consumed 0, requested 20001
  nra            formula nodes after biconditional expansion (fixed limit) exceeded: limit 20000, consumed 0, requested 20001
  cad            formula nodes after biconditional expansion (fixed limit) exceeded: limit 20000, consumed 0, requested 20001
-/
#guard_msgs in
run_elab deepAnd 200000 false
abbrev R := ℝ
example (x : R) : |x| ≥ 0 := by rcf

-- A false verdict after purification does not decide the original goal. Here the goal is
-- true, and only integrality, which purification drops, proves it.
/--
error: rcf: no method proved the goal.
  univariate     symbolic or non-rational coefficient
                   ↑n
  psatz          the goal depends on a local that is neither real nor a selected hypothesis: n : ℕ
  virtual_subst  the goal depends on a local that is neither real nor a selected hypothesis: n : ℕ
  nra            a cast of a variable is unsupported: only casts of numeric literals are read
                   ↑n
  cad            a cast of a variable is unsupported: only casts of numeric literals are read
                   ↑n
After purification (ρ₁ := ↑n (opaque terms generalized)):
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  the formula it read from the purified goal is false, which does not decide the goal
  nra            the formula it read from the purified goal is false, which does not decide the goal
  cad            the formula it read from the purified goal is false, which does not decide the goal
No counterexample to the goal was verified: the goal depends on n : ℕ, which a counterexample does not assign.
Try: state what the proof needs about the purified terms as hypotheses, with `have`, and run `rcf` again without hints: the methods then use them, purified with the goal.
-/
#guard_msgs in
example (n : ℕ) : (n : ℝ) ≠ 1 / 2 := by rcf

-- The leading universal variable is introduced, so `√(x ^ 2)` is purified inside `∃ y`.
example : ∀ x : ℝ, ∃ y : ℝ, y = Real.sqrt (x ^ 2) := by rcf

-- A term that depends on an existential variable is not purified.
#guard_msgs (drop error) in
example : ∃ y : ℝ, Real.sqrt y = 2 := by rcf

/-! ## The method tactics remain available -/

example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by virtual_subst
example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by nra
example : ∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2 := by cad

/-- info: 'Hex.RealTactic.Tests.amGm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms amGm

/-- info: 'Hex.RealTactic.Tests.two_circles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_circles

/-- info: 'Hex.RealTactic.Tests.sqrt_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_exists

/-- info: 'Hex.RealTactic.Tests.div_hyp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms div_hyp

/-- info: 'Hex.RealTactic.Tests.schur' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms schur

end Hex.RealTactic.Tests
