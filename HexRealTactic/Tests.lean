/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic

/-!
# Tests of the `rcf` front-end

Representative goals of each method, the `method`, `methods` and hint options, and the errors
when no method proves the goal. Goals with closed real coefficients need the library
`HexRealCoefficients`; they are tested in `conformance/HexRealTactic/Coefficients.lean`. -/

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

/-! ## Large literal powers

The kernel checks each proof. A numeral with thousands of bits once sent its
definitional-equality checks past the kernel's recursion limit (#11669). -/

example : ∀ x y : ℝ, x ^ 2 + y ^ 2 + (3 : ℝ) ^ (2000 : ℕ) > 0 := by rcf
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 + (3 : ℝ) ^ (200 : ℕ) > 0 := by rcf
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 + ((3 : ℝ) ^ (500 : ℕ)) ^ 4 > 0 := by rcf
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 + (3 : ℝ) ^ (10337 : ℕ) > 0 := by rcf
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 + (3 : ℝ) ^ (41348 : ℕ) > 0 := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, x ^ 2 + (3 : ℝ) ^ (10337 : ℕ) > 0 := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, x ^ 2 + (3 : ℝ) ^ (41348 : ℕ) > 0 := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, x ^ 2 + ((3 : ℝ) ^ (2584 : ℕ)) ^ 4 > 0 := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, 0 < x ^ 2 + (3 : ℝ) ^ (10337 : ℕ) := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, x ^ 2 + (3 : ℝ) ^ (10337 : ℕ) ≥ 0 := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, 0 ≤ x ^ 2 + (3 : ℝ) ^ (10337 : ℕ) := by rcf
set_option maxHeartbeats 3000 in
example : ∀ x : ℝ, x ^ 2 + (3 : ℝ) ^ (10337 : ℕ) ≠ 0 := by rcf
set_option maxHeartbeats 1000 in
example : ∃ x : ℝ, x ^ 2 + (3 : ℝ) ^ (10337 : ℕ) = (3 : ℝ) ^ (10337 : ℕ) := by rcf

/-- An order instance definitionally equal to Mathlib's but written differently. The reifier
relates the two instances, not the two comparisons. -/
@[reducible] def etaLT : LT ℝ := ⟨fun a b => b > a⟩

set_option maxHeartbeats 1000 in
example : ∀ x : ℝ, @LT.lt ℝ etaLT 0 (x ^ 2 + (3 : ℝ) ^ (8202 : ℕ)) := by rcf

/-- The real line under another name. -/
abbrev Line := ℝ

set_option maxHeartbeats 1000 in
example : ∀ x : ℝ, @LT.lt Line etaLT (0 : ℝ) (x ^ 2 + (3 : ℝ) ^ (8202 : ℕ)) := by
  rcf (method := .virtualSubst)

-- `((2 ^ 64) ^ 64) ^ 64` is `2 ^ 262144`, of 262145 bits, above the default coefficient-bit limit
-- of `2 ^ 18`. Only `2 ^ 64` is a literal power; the outer two are powers of a constant base,
-- which normalization squares without charging the limit, so `psatz` and virtual substitution
-- reach the goal, and virtual substitution finds it false.
/--
error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∀ x : ℝ, x + (((2 : ℝ) ^ 64) ^ 64) ^ 64 ≥ 0 := by rcf (method := .virtualSubst)
-- The numeral `2 ^ 258048`, of 258049 bits, under the coefficient-bit limit: each product
-- coefficient converts to binary64 at once, so `psatz` ends within a small heartbeat allowance
-- (#12031).
/--
error: psatz: ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
Other methods may still apply: `rcf` tries them in turn.
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
example : ∀ x : ℝ, x + (((2 : ℝ) ^ 64) ^ 64) ^ 63 ≥ 0 := by rcf (method := .psatz)
/--
error: rcf: the goal is false, so no further method was tried.
  univariate     coefficient bits (fixed limit) exceeded: limit 262144, requested 262145
  psatz          coefficient bits exceeded: limit 262144, requested 262145; no Positivstellensatz certificate
  virtual_subst  the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∀ x : ℝ, x + (((2 : ℝ) ^ 64) ^ 64) ^ 64 ≥ 0 := by rcf
example : ∀ x : ℝ, x ^ 2 + (((2 : ℝ) ^ 64) ^ 64) ^ 64 > 0 := by rcf (method := .virtualSubst)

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

A pinned method runs even where the shape pass would skip it, and its own error is reported
verbatim. Each method's false verdict below has its own wording, so each test shows that its
method, and only it, ran. -/

/-- error: rcf: the existential sentence is false. Every relevant decomposition
cell was checked and found false, so there is no witness -/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf (method := .rcf)

/-- error: virtual_subst: the closed computation is false; the goal is not proved (a false verdict is diagnostic only) -/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf (method := .virtualSubst)

/-- error: nra: the goal is false; the formula has no real solution -/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf (method := .nra)

/-- error: cad: the goal is false -/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by rcf (method := .cad)

-- `cad`'s false verdict, checked by a certificate of its answer, stops dispatch.
/--
error: rcf: the goal is false, so no further method was tried.
  cad  the goal is false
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

/-- error: nra: the goal is false; the search found a counterexample: x = 0 -/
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

/-! ## Errors -/

/--
error: rcf: the goal is false, so no further method was tried.
  univariate  the existential sentence is false. Every relevant decomposition
              cell was checked and found false, so there is no witness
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

/-! ## Goals built with sharing -/

open Lean Meta in
/-- `0 < s` where `s` squares `x * x + c` `d` times, sharing each square: `d` distinct products,
an unshared tree of about `2 ^ d` of them. -/
meta def dagBody (x c : Expr) (d : Nat) : MetaM Expr := do
  let mut s ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[x, x], c]
  for _ in [0:d] do
    s ← mkAppM ``HMul.hMul #[s, s]
  let zero ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
  mkAppM ``LT.lt #[zero, s]

open Lean Meta in
/-- `∀ x : ℝ, dagBody x c d`, where `c` is `1`, or `√1` with `sqrt`. -/
meta def dagGoal (sqrt : Bool) (d : Nat) : MetaM Expr :=
  withLocalDeclD `x (mkConst ``Real) fun x => do
    let mut c ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 1, none]
    if sqrt then c ← mkAppM ``Real.sqrt #[c]
    mkForallFVars #[x] (← dagBody x c d)

open Lean Elab Term in
elab "dag_goal% " d:num : term => dagGoal false d.getNat

-- The front end reads the shape of the goal and searches it for terms to purify once per
-- distinct subterm, so dispatch reaches the methods: the expanded polynomial has degree
-- `2 ^ 61`, and the first method stops at `maxHeartbeats`. That spends the call's budget, so
-- the later methods and purification are not tried.
/--
error: rcf: no method proved the goal; 1 attempt ran out of heartbeats.
  univariate     stopped at maxHeartbeats 20000, in rcf
  psatz          not tried: this call's maxHeartbeats was spent before it
  virtual_subst  not tried: this call's maxHeartbeats was spent before it
  nra            not tried: this call's maxHeartbeats was spent before it
  cad            not tried: this call's maxHeartbeats was spent before it
  purification  not tried: this call's maxHeartbeats was spent before it
Try: the methods share the declaration's maxHeartbeats, the cheaper ones first. To give them more, write `set_option maxHeartbeats 200000 in` before the declaration; `rcf (method := .rcf)` then runs the method that stopped last alone.
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
example : dag_goal% 60 := by rcf

-- Purification finds the shared `√1`. A shared closed product is evaluated once per distinct
-- subterm: `1 * 1` squared 60 times is in the polynomial grammar with value `1`, while `2`
-- squared 60 times has more than `Purify.maxBits` bits and is not read as a scalar.
set_option maxHeartbeats 20000 in
open Lean Meta in
run_meta do
  let g ← mkFreshExprMVar (← dagGoal true 60)
  let some t ← Purify.find g.mvarId! (bound := true) | throwError "nothing to purify"
  unless t.isAppOfArity ``Real.sqrt 1 do throwError "found {t}"
  let one ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 1, none]
  let two ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 2, none]
  let mut c := one
  let mut d := two
  for _ in [0:60] do
    c ← mkAppM ``HMul.hMul #[c, c]
    d ← mkAppM ``HMul.hMul #[d, d]
  unless (← (Purify.closedValue? c).run' {}) == some 1 do throwError "not the value 1"
  if ← (Purify.closedPoly d).run' {} then throwError "read as a scalar"

-- A shared quantifier counts once per occurrence: `∀ x, P ∧ P` with `P := ∃ y, y = x`.
open Lean Meta in
run_meta do
  let real := mkConst ``Real
  let g ← withLocalDeclD `x real fun x => do
    let p ← mkAppM ``Exists #[← withLocalDeclD `y real fun y => do
      mkLambdaFVars #[y] (← mkEq y x)]
    mkForallFVars #[x] (mkAnd p p)
  let s ← shape g
  unless s.binders == 3 && s.nested do throwError "binders {s.binders}, nested {s.nested}"

-- A negated real existential in the leading block reads as a `∀` binder.
open Lean Meta in
run_meta do
  let real := mkConst ``Real
  let g ← withLocalDeclD `x real fun x => do
    let p ← mkAppM ``Exists #[← withLocalDeclD `y real fun y => do
      mkLambdaFVars #[y] (mkNot (← mkEq y x))]
    mkForallFVars #[x] (mkNot p)
  let s ← shape g
  unless s.block == #[true, true] && s.negated && !s.nested do
    throwError "block {s.block}, negated {s.negated}, nested {s.nested}"


open Lean Elab Term in
elab "dag_sqrt_goal% " d:num : term => dagGoal true d.getNat

-- Purification of a goal built with sharing finishes within the budget: the report has the
-- attempts before it, the purified term, and the attempts after it, until the shared budget is
-- spent. The univariate method, which would spend it before purification, is left out.
/--
error: rcf: no method proved the goal; 1 attempt ran out of heartbeats.
  psatz          not applicable: the goal is not polynomial: it contains √1
  virtual_subst  not applicable: the goal is not polynomial: it contains √1
  nra            not applicable: the goal is not polynomial: it contains √1
  cad            not applicable: the goal is not polynomial: it contains √1
  not allowed by `methods`: univariate
After purification (ρ₁ := √1):
  psatz          stopped at maxHeartbeats 20000, in «hex-reflect reifier»
  virtual_subst  not tried: this call's maxHeartbeats was spent before it
  nra            not tried: this call's maxHeartbeats was spent before it
  cad            not tried: this call's maxHeartbeats was spent before it
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
example : dag_sqrt_goal% 20 := by rcf (methods := [.psatz, .virtualSubst, .nra, .cad])

/--
error: rcf: no method proved the goal; 1 attempt ran out of heartbeats.
  psatz          not applicable: the goal is not polynomial: it contains √1
  virtual_subst  not applicable: the goal is not polynomial: it contains √1
  nra            not applicable: the goal is not polynomial: it contains √1
  cad            not applicable: the goal is not polynomial: it contains √1
  not allowed by `methods`: univariate
After purification (ρ₁ := √1):
  psatz          stopped at maxHeartbeats 20000, in «hex-reflect reifier»
  virtual_subst  not tried: this call's maxHeartbeats was spent before it
  nra            not tried: this call's maxHeartbeats was spent before it
  cad            not tried: this call's maxHeartbeats was spent before it
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
example : dag_sqrt_goal% 40 := by rcf (methods := [.psatz, .virtualSubst, .nra, .cad])

-- A head is read from at most six arguments, so applications sharing a long prefix `f 1 … 1`
-- are each read in constant time, and none is a term to purify; a fact is indexed by its head
-- under the same bound.
open Lean Meta in
run_meta do
  let real := mkConst ``Real
  let n := 3000
  let fTy := (List.range (n + 1)).foldl (fun t _ => mkForall `x .default real t) (mkSort 0)
  withLocalDeclD `f fTy fun f => do
    let one ← mkNumeral real 1
    let g := mkAppN f (Array.replicate n one)
    let mut conj := mkConst ``True
    for i in [0:n] do
      conj := mkAnd (mkApp g (← mkNumeral real i)) conj
    -- A constant applied to six arguments has a head; to seven, or to the long prefix, none.
    let c := mkConst `c
    unless (Purify.head? (mkAppN c (Array.replicate 6 one))).isSome do throwError "no head"
    unless (Purify.head? (mkAppN c (Array.replicate 7 one))).isNone do
      throwError "read seven arguments"
    unless (Purify.head? (mkAppN c (Array.replicate n one))).isNone do
      throwError "read a long application"
    -- Facts are keyed after beta-reduction at the head, under the same bound.
    let id := Expr.lam `x real (.bvar 0) .default
    unless Purify.headNormal (mkApp id one) == one do throwError "no beta-reduction"
    let long := mkAppN id (Array.replicate 7 one)
    unless Purify.headNormal long == long do throwError "beta-reduced under seven arguments"
    let wrapped := (List.range 7).foldl (fun e _ => .mdata {} e) id
    unless Purify.headNormal (mkApp wrapped one) == mkApp wrapped one do
      throwError "read through seven metadata nodes"
    let deep := (List.range 7).foldl (fun e _ => .mdata {} e) one
    unless Purify.headNormal deep == .mdata {} one do throwError "removed seven metadata nodes"
    -- The zero of a key, a negated equation and a fact are read through at most six.
    let zero (k : Nat) := mkApp3 (mkConst ``OfNat.ofNat [levelZero]) real
      ((List.range k).foldl (fun e _ => .mdata {} e) (mkRawNatLit 0)) (mkConst `inst)
    unless Purify.side (zero 1) == mkRawNatLit 0 do throwError "zero not read"
    unless Purify.side (zero 7) == zero 7 do throwError "zero read through seven"
    let eq ← mkEq one one
    unless (Purify.comparison? (mkNot (.mdata {} eq))).isSome do throwError "negation not read"
    let deepEq := (List.range 7).foldl (fun e _ => .mdata {} e) eq
    unless (Purify.comparison? (mkNot deepEq)).isNone do throwError "negation read through seven"
    let found := (← (Purify.propCollect false conj).run {}).2.found
    unless found.isEmpty do throwError "found {found.size} terms"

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


/-! ## Purification: grammar and graphs -/

-- An explicit `Real.rpow` with a literal natural exponent is a natural power.
example (x : ℝ) : Real.rpow x 2 = x ^ (2 : ℕ) := by rcf

/-- A natural number the reifier cannot read as a scalar. -/
opaque unknownNat : ℕ

-- A cast that is not a numeral is purified, with its bound.
example : (0 : ℝ) ≤ (unknownNat : ℝ) := by rcf

-- Terms in an interval bound of a hypothesis are purified.
example (x y : ℝ) (h : x ∈ Set.Ioo (Real.sqrt y) 1) : 0 < x := by rcf

-- A division under another instance is purified as an opaque term, even by a literal.
/-- After purification (ρ₁ := x / 1 (opaque terms generalized)): -/
#guard_msgs (substring := true) in
example (x : ℝ) : @HDiv.hDiv ℝ ℝ ℝ ⟨fun _ _ => 7⟩ x 1 = 7 := by rcf

-- So is a division under a local instance, which `x / 1` elaborates to here.
/-- After purification (ρ₁ := x / 1 (opaque terms generalized)): -/
#guard_msgs (substring := true) in
example [HDiv ℝ ℝ ℝ] (x : ℝ) : x / 1 = x := by rcf

namespace ScopedDiv
/-- A division of `ℝ` other than the standard one, preferred over it where it is in scope. -/
scoped instance (priority := high) div : HDiv ℝ ℝ ℝ := ⟨fun _ _ => 7⟩
end ScopedDiv

-- And under a scoped instance that takes priority over the standard one.
/-- After purification (ρ₁ := x / 1 (opaque terms generalized)): -/
#guard_msgs (substring := true) in
open ScopedDiv in
example (x : ℝ) : x / 1 = x := by rcf

-- A division under another instance is opaque as a whole: `√x` inside it is not purified.
/-- After purification (ρ₁ := √x / 1 (opaque terms generalized)): -/
#guard_msgs (substring := true) in
example [HDiv ℝ ℝ ℝ] (x : ℝ) : Real.sqrt x / 1 = x := by rcf

-- An addition under a local instance is opaque, not a polynomial operation.
/-- After purification (ρ₁ := x + 1 (opaque terms generalized)): -/
#guard_msgs (substring := true) in
example [HAdd ℝ ℝ ℝ] (x : ℝ) : x + 1 = x := by rcf

-- A closed scalar under another instance has no value, so it is not a polynomial divisor:
-- `2 * 1` is opaque, under a local instance or an explicit one.
/-- After purification (ρ₁ := 2 * 1 -/
#guard_msgs (substring := true) in
example [HMul ℝ ℝ ℝ] (x : ℝ) : x / (2 * 1) = x := by rcf

/-- After purification (ρ₁ := 2 * 1 -/
#guard_msgs (substring := true) in
example (x : ℝ) : x / @HMul.hMul ℝ ℝ ℝ ⟨fun _ _ => 0⟩ 2 1 = x := by rcf

-- A natural exponent under another `OfNat ℕ` instance is not a literal: `x ^ 2` with `2`
-- denoting `0` is opaque.
/-- After purification (ρ₁ := x ^ OfNat.ofNat 2 -/
#guard_msgs (substring := true) in
example (x : ℝ) : x ^ (@OfNat.ofNat ℕ 2 ⟨0⟩) = x := by rcf

-- An instance quantified in the goal is not standard, and is not compared under its binder.
/-- error: rcf: -/
#guard_msgs (substring := true) in
example : ∀ d : HDiv ℝ ℝ ℝ, ∀ x : ℝ, @HDiv.hDiv ℝ ℝ ℝ d x 1 = x := by rcf

open Lean Meta in
run_meta do
  let real := mkConst ``Real
  let one ← mkNumeral real 1
  let e := mkAppN (mkConst ``HDiv.hDiv [0, 0, 0]) #[real, real, real, .bvar 0, one, one]
  if ← Purify.standard e then throwError "a bound instance is standard"

-- A natural literal is read through metadata around it and along its spine, and a numeral under
-- another instance is not one.
open Lean Meta in
run_meta do
  let nat := mkConst ``Nat
  let two := mkNatLit 2
  let spine := mkApp (.mdata {} (mkApp2 (mkConst ``OfNat.ofNat [0]) nat (mkRawNatLit 2)))
    two.appArg!
  for e in [two, .mdata {} two, spine] do
    unless (← Purify.natValue? e) == some 2 do throwError "not read: {e}"
  let other := mkApp3 (mkConst ``OfNat.ofNat [0]) nat (mkRawNatLit 2)
    (mkApp2 (mkConst ``OfNat.mk [0]) nat (mkRawNatLit 0))
  if (← Purify.natValue? other).isSome then throwError "read under another instance"

-- A power with a symbolic exponent is opaque with its sign bounds.
example (x : ℝ) (n : ℕ) (hx : 0 < x) : 0 < x ^ n := by rcf

-- Separation builds its rational and the comparisons it proves from the standard operations,
-- whatever the local instances.
open Lean Meta in
run_meta do
  let real := mkConst ``Real
  withLocalDecl `d .instImplicit (mkApp3 (mkConst ``HDiv [0, 0, 0]) real real real) fun _ =>
  withLocalDecl `n .instImplicit (mkApp (mkConst ``Neg [0]) real) fun _ =>
  withLocalDecl `l .instImplicit (mkApp (mkConst ``LT [0]) real) fun _ => do
    -- No instance of the terms built is a local one.
    let local? (e : Expr) := e.getAppArgs.any Expr.isFVar
    let q ← Separate.literal (-3 / 2)
    if local? q || local? q.appArg! then throwError "local instance in {q}"
    let goals ← IO.mkRef #[]
    let pi := mkConst ``Real.pi
    discard <| Separate.lt (fun g => do goals.modify (·.push g); pure g) pi pi (1 / 2)
    for g in ← goals.get do
      if local? g then throwError "local instance in {g}"

-- An estimate is read through metadata: here the sum of the `3000` prefixes of each of two shared
-- chains of wrappers around `√2`, which differ only in their innermost wrapper.
open Lean Meta in
run_meta do
  let real := mkConst ``Real
  let root ← mkAppM ``Real.sqrt #[← mkNumeral real 2]
  let n := 3000
  let mut s := root
  for tag in [`a, `b] do
    let mut m : Expr := .mdata (KVMap.empty.setBool tag true) root
    s ← mkAdd s m
    for _ in [1:n] do
      m := .mdata {} m
      s ← mkAdd s m
  let some v ← (Separate.approx s).run' ({}, {}) | throwError "no estimate"
  unless (v - (2 * n + 1).toFloat * Float.sqrt 2).abs < 1e-6 do throwError "estimate {v}"

-- An interval of naturals is not read: its endpoint is not purified.
example (x : ℝ) (n k : ℕ) (_ : k ∈ Set.Ici (Nat.succ n)) : 0 ≤ Real.sqrt x := by rcf

-- A cast outside the reifier's scalar grammar is purified, with its bound.
example (x : ℝ) : x ≤ x + ((3 % 2 : ℕ) : ℝ) := by rcf

open Lean Meta Elab in
/-- Elaborate a closed real term, with its instances. -/
meta def elabReal (stx : Term) : MetaM Expr := Term.TermElabM.run' do
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

-- Scalars inside casts are evaluated in their own type, read up to reducible unfolding.
example (x : ℝ) : |x| < |x| + ((5 - 2 : ℕ) : ℝ) := by rcf
/-- A reducible name for `ℕ`. -/
abbrev Count := ℕ
example (x : ℝ) : |x| < |x| + (((5 : Count) - (2 : Count) : Count) : ℝ) := by rcf
open Lean Meta Elab in
run_meta do
  let v ← Purify.closedValue? (← elabReal (← `((((2 : ℤ) - 5 : ℤ) : ℝ) * (1.5 : ℝ))))
    |>.run' {}
  unless v == some (-9 / 2) do throwError "v value {v}"
  let w ← Purify.closedValue? (← elabReal (← `((((2 : ℕ) - 5 : ℕ) : ℝ)))) |>.run' {}
  unless w == some 0 do throwError "w value {w}"
  let d ← Purify.closedValue? (← elabReal (← `((((7 : ℤ) / (-2 : ℤ) : ℤ) : ℝ)))) |>.run' {}
  unless d == some (((7 : ℤ) / (-2 : ℤ) : ℤ) : ℚ) do throwError "d value {d}"
  let u ← Purify.closedValue? (← elabReal (← `((-1 : ℝ) ^ (4097 : ℕ)))) |>.run' {}
  unless u == some (-1) do throwError "u value {u}"
  let q ← Purify.closedValue? (← elabReal (← `((2 / 3 : ℝ) ^ (1025 : ℕ)))) |>.run' {}
  unless q == some ((2 / 3) ^ 1025) do throwError "no value for (2 / 3) ^ 1025"
  let n ← Purify.closedValue? (← elabReal (← `(((Int.negOfNat 1 : ℤ) : ℝ)))) |>.run' {}
  unless n == some (-1) do throwError "n value {n}"
  let ze ← elabReal (← `((((1 / 0 : ℚ)) : ℝ)))
  let z ← Purify.closedValue? ze |>.run' {}
  unless z == some 0 do throwError "z value {z}"
  -- A divisor whose value is nonzero but which divides by zero inside is not polynomial.
  let x ← elabReal (← `(fun x : ℝ => x / (1 + 1 / (2 - 2))))
  let .lam _ _ body _ := x | throwError "not a lambda"
  let poly ← withLocalDeclD `x (mkConst ``Real) fun y =>
    (Purify.polyHead (body.instantiate1 y)).run' {}
  if poly then throwError "a division with a zero divisor inside read as polynomial"

-- A guard is found up to beta-reduction of a side: the square root's graph is shortened.
example (x : ℝ) (_ : (0 ≤ (fun y : ℝ => y) x) ∧ True) : Real.sqrt x ^ 2 = x := by rcf
example (x : ℝ) (_ : (0 ≤ (fun f : ℝ → ℝ => f x) (fun y : ℝ => y)) ∧ True) :
    Real.sqrt x ^ 2 = x := by rcf

-- A division under another instance is not the division of the graph: it is opaque.
/-- After purification (ρ₁ := x / x (opaque terms generalized)): -/
#guard_msgs (substring := true) in
example (x : ℝ) : @HDiv.hDiv ℝ ℝ ℝ ⟨fun _ _ => 7⟩ x x = 7 := by rcf

open Lean Meta in
/-- `∀ x : ℝ, x / d = x`, where `d` squares `1` `n` times, sharing each square. -/
meta def dagDivGoal (n : Nat) : MetaM Expr :=
  withLocalDeclD `x (mkConst ``Real) fun x => do
    let mut d ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 1, none]
    for _ in [0:n] do
      d ← mkAppM ``HMul.hMul #[d, d]
    mkForallFVars #[x] (← mkEq (← mkAppM ``HDiv.hDiv #[x, d]) x)

open Lean Elab Term in
elab "dag_div_goal% " n:num : term => dagDivGoal n.getNat

-- The shared divisor is evaluated once per distinct subterm.
set_option maxHeartbeats 20000 in
example : dag_div_goal% 40 := by rcf


/-! ## Separation of a closed comparison built with sharing -/

open Lean Meta in
/-- `√2 < s`, where `s` doubles `π` `n` times, sharing each sum. -/
meta def dagPiGoal (n : Nat) : MetaM Expr := do
  let two ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 2, none]
  let mut s := mkConst ``Real.pi
  for _ in [0:n] do
    s ← mkAppM ``HAdd.hAdd #[s, s]
  mkAppM ``LT.lt #[← mkAppM ``Real.sqrt #[two], s]

open Lean Elab Term in
elab "dag_pi_goal% " n:num : term => dagPiGoal n.getNat

-- The floating-point estimates read each distinct subterm once.
/-- error: rcf: no method proved the goal -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 20000 in
example : dag_pi_goal% 40 := by rcf

-- A cast of natural arithmetic is a scalar in the estimates.
example : Real.sqrt (2 + ((5 - 2 : ℕ) : ℝ)) + Real.sqrt 3 < Real.sqrt 17 := by rcf

-- A scalar division by zero is the scalar `0` in the estimates too, and a scalar over a
-- reducible name for `ℕ` is a scalar.
open Lean Meta Elab in
run_meta do
  let read (stx : Term) : MetaM Expr := Term.TermElabM.run' do
    let e ← Term.elabTerm stx none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let a ← read (← `(Real.sqrt (2 + ((1 / 0 : ℚ) : ℝ)) + Real.sqrt 3))
  let b ← read (← `(Real.sqrt 10))
  if (← Separate.below a b).isNone then throwError "no rational between the sides"
  let c ← read (← `(Real.sqrt (2 + (((5 : Count) - (2 : Count) : Count) : ℝ)) + Real.sqrt 3))
  if (← Separate.below c (← read (← `(Real.sqrt 17)))).isNone then
    throwError "no rational between the sides over `Count`"
  let d ← read (← `(Real.sqrt 2 ^ (3 : Count)))
  if (← Separate.below d (← read (← `(Real.sqrt 9)))).isNone then
    throwError "no rational between the sides with an exponent over `Count`"

-- The rational side test and the estimates read a shared scalar once: `√2 < d + π`, where `d`
-- squares `1` sixty times, sharing each product, and `π ^ e` with `e` the same in `ℕ`.
open Lean Meta in
set_option maxHeartbeats 20000 in
run_meta do
  let real := mkConst ``Real
  let one ← mkAppOptM ``OfNat.ofNat #[real, mkRawNatLit 1, none]
  let two ← mkAppOptM ``OfNat.ofNat #[real, mkRawNatLit 2, none]
  let mut d := one
  let mut e ← mkAppOptM ``OfNat.ofNat #[mkConst ``Nat, mkRawNatLit 1, none]
  for _ in [0:60] do
    d ← mkAppM ``HMul.hMul #[d, d]
    e ← mkAppM ``HMul.hMul #[e, e]
  let sqrt2 ← mkAppM ``Real.sqrt #[two]
  let some _ ← Separate.below sqrt2 (← mkAppM ``HAdd.hAdd #[d, mkConst ``Real.pi])
    | throwError "no rational below the sum"
  let p ← mkAppM ``HPow.hPow #[mkConst ``Real.pi, e]
  -- A non-literal natural exponent has no estimate.
  if let some _ ← Separate.below sqrt2 p then throwError "estimated a non-literal power"

-- `(x ^ 2 + 1) ^ 3000` takes over a second to normalize. Normalization polls `maxHeartbeats` at
-- every term of every product, so the first polynomial method stops at the limit, and the later
-- ones are not tried.
/--
error: rcf: no method proved the goal; 1 attempt ran out of heartbeats.
  psatz          stopped at maxHeartbeats 20000, in «hex-reflect normalization»
  virtual_subst  not tried: this call's maxHeartbeats was spent before it
  nra            not tried: this call's maxHeartbeats was spent before it
  cad            not tried: this call's maxHeartbeats was spent before it
  not allowed by `methods`: univariate
  purification  not tried: this call's maxHeartbeats was spent before it
Try: the methods share the declaration's maxHeartbeats, the cheaper ones first. To give them more, write `set_option maxHeartbeats 200000 in` before the declaration; `rcf (method := .psatz)` then runs the method that stopped last alone.
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
example : ∀ x : ℝ, (x ^ 2 + 1) ^ 3000 > 0 := by
  rcf (methods := [.psatz, .virtualSubst, .nra, .cad])

-- A power of a variable is one monomial, so `x ^ 5000` reaches the method.
-- These run psatz only: nra and cad do not yet stop at `maxHeartbeats` on `x ^ n + 1` for large
-- `n` (#11435).
/--
error: rcf: no method proved the goal.
  psatz  ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  not allowed by `methods`: univariate, virtual_subst, nra, cad
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
example : ∀ x : ℝ, x ^ 5000 + 1 > 0 := by rcf (methods := [.psatz])

/--
error: rcf: no method proved the goal.
  psatz  ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  not allowed by `methods`: univariate, virtual_subst, nra, cad
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
example : ∀ x y : ℝ, x ^ 5000 + y ^ 2 + 1 > 0 := by rcf (methods := [.psatz])

-- Under `maxHeartbeats 0`, the stages before the final attempt that it needs run without a
-- limit: the dispatch shape scan, the univariate shape scan, and purification with its shape scan
-- when the final attempt is on the purified goal. A stage that another follows is limited.
/--
trace: [rcf.limits] shape scan: unlimited
[rcf.limits] rcf: limited
[rcf.limits] shape scan: limited
-/
#guard_msgs in
set_option maxHeartbeats 0 in
set_option trace.rcf.limits true in
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf

/--
trace: [rcf.limits] shape scan: unlimited
[rcf.limits] rcf: unlimited
[rcf.limits] shape scan: unlimited
-/
#guard_msgs in
set_option maxHeartbeats 0 in
set_option trace.rcf.limits true in
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (methods := [.rcf])

/--
trace: [rcf.limits] shape scan: unlimited
[rcf.limits] purification: unlimited
[rcf.limits] shape scan: unlimited
[rcf.limits] cad: unlimited
-/
#guard_msgs in
set_option maxHeartbeats 0 in
set_option trace.rcf.limits true in
example : ∀ x : ℝ, Real.pi * x ^ 2 ≥ 0 := by rcf (methods := [.cad])

/--
trace: [rcf.limits] shape scan: limited
[rcf.limits] rcf: limited
[rcf.limits] shape scan: limited
-/
#guard_msgs in
set_option trace.rcf.limits true in
example : ∀ x : ℝ, x ^ 2 + 1 > 0 := by rcf (methods := [.rcf])

/-! Under `maxHeartbeats 0`, a stage that another follows runs with a fresh, finite allowance for
both the elaborator and the kernel; the final stage keeps the unlimited one, and a nonzero limit
is left alone. -/

open Lean Elab Tactic in
/-- The elaborator's limit, the `maxHeartbeats` option, and whether the counter starts afresh. -/
meta def limitsIn (final : Bool) : TacticM (Nat × Nat × Bool) := do
  let before ← IO.getNumHeartbeats
  allowance final do
    let ctx ← readThe Core.Context
    return (ctx.maxHeartbeats, maxHeartbeats.get (← getOptions), ctx.initHeartbeats ≥ before)

open Lean Elab Tactic in
set_option maxHeartbeats 0 in
example : True := by
  run_tac do
    let bounded ← limitsIn false
    unless bounded == (Hex.Reflect.effectiveMaxHeartbeats 0,
        Hex.Reflect.defaultMaxHeartbeats, true) do
      throwError "non-final stage under 0: {bounded}"
    let (max, option, _) ← limitsIn true
    unless (max, option) == (0, 0) do throwError "final stage under 0: {(max, option)}"
  trivial

open Lean Elab Tactic in
set_option maxHeartbeats 1234 in
example : True := by
  run_tac do
    for final in [false, true] do
      let (max, option, _) ← limitsIn final
      unless (max, option) == (1234000, 1234) do
        throwError "stage under 1234 (final {final}): {(max, option)}"
  trivial

-- Under `maxHeartbeats 0`, the run with the context's hypotheses of a final or pinned
-- `virtual_subst` (the first run of `retryBounded`) has no limit, and the rerun without them the
-- finite allowance.
open Lean Elab Tactic in
set_option maxHeartbeats 0 in
example : True := by
  run_tac do
    let seen : TacticM (Nat × Nat) := do
      return ((← readThe Core.Context).maxHeartbeats, maxHeartbeats.get (← getOptions))
    let first ← retryBounded seen (pure (1, 1))
    unless first == (0, 0) do throwError "first run under 0: {first}"
    let retry ← retryBounded (throwError "declined") seen
    unless retry == (Hex.Reflect.effectiveMaxHeartbeats 0, Hex.Reflect.defaultMaxHeartbeats) do
      throwError "rerun under 0: {retry}"
  trivial

-- Under a nonzero limit, the first run keeps it, and the rerun gets what the first run left of
-- it after the reserve, on a fresh counter; the kernel's option is kept.
open Lean Elab Tactic in
set_option maxHeartbeats 100000 in
example : True := by
  run_tac do
    let init := (← readThe Core.Context).initHeartbeats
    let seen : TacticM (Nat × Nat × Nat) := do
      let ctx ← readThe Core.Context
      return (ctx.maxHeartbeats, maxHeartbeats.get (← getOptions), ctx.initHeartbeats)
    let first ← retryBounded seen (pure (1, 1, 0))
    unless first.1 == 100000000 && first.2.1 == 100000 do
      throwError "first run under 100000: {first}"
    -- The first run charges 30000000 heartbeats before it fails.
    let (max, option, start) ←
      retryBounded (do IO.addHeartbeats 30000000; throwError "declined") seen
    -- The rerun's limit is what was left when it started, so the two add up to the caller's.
    unless max ≤ 100000000 - 30000000 - reserve 100000000 && option == 100000 &&
        max + (start - init) + reserve 100000000 ≥ 100000000 do
      throwError "rerun under 100000: {(max, option, start - init)}"
  trivial

-- Once the limit is spent, the rerun does not run, and the error is the first run's.
open Lean Elab Tactic in
set_option maxHeartbeats 100000 in
example : True := by
  run_tac do
    let ctx ← readThe Core.Context
    let ran ← IO.mkRef false
    -- Charge all but half a thousandth of the limit after the reserve.
    let spend : TacticM Unit := do
      let used := (← IO.getNumHeartbeats) - ctx.initHeartbeats
      IO.addHeartbeats (ctx.maxHeartbeats - reserve ctx.maxHeartbeats - 50000 - used)
    let msg ← tryCatch (do
        retryBounded (do spend; throwError "declined") (ran.set true)
        pure "no error")
      fun e => e.toMessageData.toString
    unless msg == "declined" && !(← ran.get) do
      throwError "rerun after the limit was spent: {msg}, ran {← ran.get}"
  trivial

-- When the first run declines and the rerun runs out of heartbeats, the error is the rerun's
-- timeout, the elaborator's or the kernel's, so that the report counts the attempt as one that
-- ran out (#12263). Any other failure of the rerun leaves the first run's error. The rerun that
-- runs out charges just past its own limit, which leaves the caller's reserve.
open Lean Elab Tactic in
set_option maxHeartbeats 100000 in
example : True := by
  run_tac do
    let caught (x : TacticM Unit) : TacticM String :=
      tryCatchRuntimeEx (do x; pure "no error") fun e => e.toMessageData.toString
    let declined := retryBounded (throwError "declined")
    let msg ← caught (declined (throwError "again"))
    unless msg == "declined" do throwError "rerun that declines: {msg}"
    let kernel := "(kernel) deterministic timeout"
    let msg ← caught (declined (throwError kernel))
    unless msg == kernel do throwError "rerun stopped by the kernel: {msg}"
    let timeout ← tryCatchRuntimeEx
        (do
          declined do
            IO.addHeartbeats ((← readThe Core.Context).maxHeartbeats + 1000)
            Core.checkSystem "rerun"
          pure "no error")
      fun e => do
        unless e.isMaxHeartbeat do throwError "rerun out of heartbeats: {e.toMessageData}"
        pure "timeout"
    unless timeout == "timeout" do throwError "rerun out of heartbeats: {timeout}"
  trivial

-- Under `maxHeartbeats 0`, the first run is the complete one and the rerun's allowance is fixed,
-- so a rerun that runs out of it leaves the first run's error.
open Lean Elab Tactic in
set_option maxHeartbeats 0 in
example : True := by
  run_tac do
    let msg ← tryCatchRuntimeEx (do
        retryBounded (throwError "declined") (do
          IO.addHeartbeats (2 * Hex.Reflect.effectiveMaxHeartbeats 0)
          Core.checkSystem "rerun")
        pure "no error")
      fun e => e.toMessageData.toString
    unless msg == "declined" do throwError "rerun out of its allowance under 0: {msg}"
  trivial

-- `maxHeartbeats` bounds the whole call, so on a goal whose hypotheses are introduced by the
-- tactic the report survives the elaborator's steps after it, and it is the only error (#12173).
-- Where an attempt last polled for heartbeats depends on the code it runs, so Lean's timeout
-- here names no stage.
/--
error: rcf: no method proved the goal; 1 attempt ran out of heartbeats.
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 0
  psatz          not applicable: the goal is not polynomial: it contains (a * b * c) ^ (1 / 3)
  virtual_subst  not applicable: the goal is not polynomial: it contains (a * b * c) ^ (1 / 3)
  nra            not applicable: the goal is not polynomial: it contains (a * b * c) ^ (1 / 3)
  cad            not applicable: the goal is not polynomial: it contains (a * b * c) ^ (1 / 3)
After purification (ρ₁ := min (a * a) (b * b), ρ₂ := min ρ₁ (c * c), ρ₃ := (a * b * c) ^ (1 / 3) (opaque terms generalized)):
  psatz          work units exceeded: limit 40000000; no Positivstellensatz certificate
  virtual_subst  branch a * a ≤ b * b, ρ₁ ≤ c * c (0 of 4 branches proved before it): `c` has degree 4, above the quadratic bound 2
  nra            branch a * a ≤ b * b, ρ₁ ≤ c * c (0 of 4 branches proved before it): the formula it read from the purified goal is false, which does not decide the goal
  cad            branch a * a ≤ b * b, ρ₁ ≤ c * c (0 of 4 branches proved before it): stopped at maxHeartbeats 20000
Try: state what the proof needs about the purified terms as hypotheses, with `have`, and run `rcf` again without hints: the methods then use them, purified with the goal.
-/
#guard_msgs in
set_option debug.moduleNameAtTimeout false in
set_option maxHeartbeats 20000 in
example (a b c : ℝ) : a > 0 → b > 0 → c > 0 → a + b + c = 4 * (a * b * c) ^ ((1 : ℝ) / 3) →
    2 * (a * b + b * c + c * a) + 4 * (min (min (a * a) (b * b)) (c * c)) ≥
      a ^ 2 + b ^ 2 + c ^ 2 := by
  rcf

-- The same on a goal with quantified variables and parameters: the report survives `nra`'s
-- exhaustion and is the only error (#12173).
/--
error: rcf: no method proved the goal; 1 attempt ran out of heartbeats.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  `c` has degree 4, above the quadratic bound 2
  nra            stopped at maxHeartbeats 4000
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 2
  cad            not tried: this call's maxHeartbeats was spent before it
  purification  not tried: this call's maxHeartbeats was spent before it
Try: the methods share the declaration's maxHeartbeats, the cheaper ones first. To give them more, write `set_option maxHeartbeats 40000 in` before the declaration; `rcf (method := .nra)` then runs the method that stopped last alone.
`rcf (method := .virtualSubst)` reports the full reason.
-/
#guard_msgs in
set_option debug.moduleNameAtTimeout false in
set_option maxHeartbeats 4000 in
example (b c : ℝ) (hb₀ : 0 < b ^ 2) (hb : b ^ 2 ≤ 1) (hc : 16 * c ^ 2 ≤ 1) :
    ∀ x y : ℝ, 4 * b ^ 2 * (x - c) ^ 2 + 16 * y ^ 2 ≤ b ^ 2 → x ^ 2 + y ^ 2 ≤ 1 := by
  rcf

-- A conjunct of a split runs with what is left of the budget, for the elaborator and the
-- kernel, and keeps a lower `maxHeartbeats` option set inside the proof.
open Lean Elab Tactic in
set_option maxHeartbeats 100000 in
example : True := by
  run_tac do
    let before ← IO.getNumHeartbeats
    let seen : TacticM (Nat × Nat × Bool) := do
      let ctx ← readThe Core.Context
      return (ctx.maxHeartbeats, maxHeartbeats.get (← getOptions), ctx.initHeartbeats ≥ before)
    let left ← conjunctBudget 500000 seen
    unless left == (500000, 500, true) do throwError "conjunct with 500000 left: {left}"
    let lower ← withOptions (maxHeartbeats.set · 100) <| conjunctBudget 500000 seen
    unless lower == (500000, 100, true) do throwError "under a lower option: {lower}"
  trivial

/-! ## Universal conjunctions

`∀ x₁ … xₖ : ℝ, A₁ ∧ … ∧ Aₙ` is proved one conjunct at a time (#11902). -/

/-- A hundred conjuncts: one certificate for all of them would cost the kernel about twelve
seconds, a hundred small ones well under one. -/
example : ∀ x : ℝ,
    0 < x * x + 1 ∧ 0 < x * x + 2 ∧ 0 < x * x + 3 ∧ 0 < x * x + 4 ∧ 0 < x * x + 5 ∧
    0 < x * x + 6 ∧ 0 < x * x + 7 ∧ 0 < x * x + 8 ∧ 0 < x * x + 9 ∧ 0 < x * x + 10 ∧
    0 < x * x + 11 ∧ 0 < x * x + 12 ∧ 0 < x * x + 13 ∧ 0 < x * x + 14 ∧ 0 < x * x + 15 ∧
    0 < x * x + 16 ∧ 0 < x * x + 17 ∧ 0 < x * x + 18 ∧ 0 < x * x + 19 ∧ 0 < x * x + 20 ∧
    0 < x * x + 21 ∧ 0 < x * x + 22 ∧ 0 < x * x + 23 ∧ 0 < x * x + 24 ∧ 0 < x * x + 25 ∧
    0 < x * x + 26 ∧ 0 < x * x + 27 ∧ 0 < x * x + 28 ∧ 0 < x * x + 29 ∧ 0 < x * x + 30 ∧
    0 < x * x + 31 ∧ 0 < x * x + 32 ∧ 0 < x * x + 33 ∧ 0 < x * x + 34 ∧ 0 < x * x + 35 ∧
    0 < x * x + 36 ∧ 0 < x * x + 37 ∧ 0 < x * x + 38 ∧ 0 < x * x + 39 ∧ 0 < x * x + 40 ∧
    0 < x * x + 41 ∧ 0 < x * x + 42 ∧ 0 < x * x + 43 ∧ 0 < x * x + 44 ∧ 0 < x * x + 45 ∧
    0 < x * x + 46 ∧ 0 < x * x + 47 ∧ 0 < x * x + 48 ∧ 0 < x * x + 49 ∧ 0 < x * x + 50 ∧
    0 < x * x + 51 ∧ 0 < x * x + 52 ∧ 0 < x * x + 53 ∧ 0 < x * x + 54 ∧ 0 < x * x + 55 ∧
    0 < x * x + 56 ∧ 0 < x * x + 57 ∧ 0 < x * x + 58 ∧ 0 < x * x + 59 ∧ 0 < x * x + 60 ∧
    0 < x * x + 61 ∧ 0 < x * x + 62 ∧ 0 < x * x + 63 ∧ 0 < x * x + 64 ∧ 0 < x * x + 65 ∧
    0 < x * x + 66 ∧ 0 < x * x + 67 ∧ 0 < x * x + 68 ∧ 0 < x * x + 69 ∧ 0 < x * x + 70 ∧
    0 < x * x + 71 ∧ 0 < x * x + 72 ∧ 0 < x * x + 73 ∧ 0 < x * x + 74 ∧ 0 < x * x + 75 ∧
    0 < x * x + 76 ∧ 0 < x * x + 77 ∧ 0 < x * x + 78 ∧ 0 < x * x + 79 ∧ 0 < x * x + 80 ∧
    0 < x * x + 81 ∧ 0 < x * x + 82 ∧ 0 < x * x + 83 ∧ 0 < x * x + 84 ∧ 0 < x * x + 85 ∧
    0 < x * x + 86 ∧ 0 < x * x + 87 ∧ 0 < x * x + 88 ∧ 0 < x * x + 89 ∧ 0 < x * x + 90 ∧
    0 < x * x + 91 ∧ 0 < x * x + 92 ∧ 0 < x * x + 93 ∧ 0 < x * x + 94 ∧ 0 < x * x + 95 ∧
    0 < x * x + 96 ∧ 0 < x * x + 97 ∧ 0 < x * x + 98 ∧ 0 < x * x + 99 ∧ 0 < x * x + 100 := by rcf

example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y ∧ x ^ 2 + 1 > 0 := by rcf
/-- A conjunct that is again a universal conjunction is split too. -/
example : ∀ x : ℝ, x ^ 2 + 1 > 0 ∧ ∀ y : ℝ, (x - y) ^ 2 ≥ 0 ∧ y ^ 2 + 1 > 0 := by rcf
/-- A goal that is not a conjunction is unchanged. -/
example : ∀ x : ℝ, (x ^ 2 - 2) ^ 8 + (x - 1) ^ 6 + 1 > 0 := by rcf

-- A false conjunct is the error, by its position.
/--
error: rcf: conjunct 2 of 3 is false, so the goal is false:
  ∀ (x : ℝ), x ^ 2 > 0
rcf: the goal is false, so no further method was tried.
  univariate  the universal sentence is false on the root cell isolated in (-2, 2]
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 > 0 ∧ x ^ 2 > 0 ∧ x ^ 2 + 2 > 0 := by rcf

-- A conjunct with a quantifier of its own, here `∃`, leaves the goal whole.
/--
error: rcf: the goal is false, so no further method was tried.
  virtual_subst  the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 > 0 ∧ ∃ y : ℝ, y * y < x := by rcf

-- A failing conjunct of a nested block is named with the binders of both blocks.
/--
error: rcf: conjunct 3 of 3 is false, so the goal is false:
  ∀ (x y : ℝ), y ^ 2 > 0
rcf: the goal is false, so no further method was tried.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 > 0 ∧ ∀ y : ℝ, (x - y) ^ 2 ≥ 0 ∧ y ^ 2 > 0 := by rcf

-- With a hypothesis, a conjunct's false verdict does not decide it, and the head says so.
/--
error: rcf: conjunct 2 of 2 is not proved:
  ∀ (x : ℝ), x ^ 2 > a
rcf: no method proved the goal.
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  the closed computation is false; the goal is not proved (a false verdict is diagnostic only)
  nra            the goal is false; the search found a counterexample: a = 1, x = 0
  cad            the goal is false for some value of the parameters
  univariate     not applicable: the goal mentions 1 real variable(s) of the local context
The goal may be false: nra reports a false verdict under the hypotheses it reads. With hypotheses or hints, `rcf` does not take one method's false verdict as final.
-/
#guard_msgs in
example (a : ℝ) (_h : a > 0) : ∀ x : ℝ, x ^ 2 + a > 0 ∧ x ^ 2 > a := by rcf

/-- The conjuncts see the local context. -/
example (a : ℝ) (h : a > 0) : ∀ x : ℝ, x ^ 2 + a > 0 ∧ a * x ^ 2 ≥ 0 := by rcf

/-- The other goals are kept. -/
example : (∀ x : ℝ, x ^ 2 + 1 > 0 ∧ x ^ 2 + 2 > 0) ∧ True := by
  constructor
  rcf
  trivial

open Lean Meta in
/-- `∀ x : ℝ, Pₙ` with `P₀ := 0 < x * x + 1` and `Pᵢ₊₁ := Pᵢ ∧ Pᵢ`, built with sharing. -/
meta def sharedConjunction (n : Nat) : MetaM Expr :=
  withLocalDeclD `x (mkConst ``Real) fun x => do
    let real := mkConst ``Real
    let zero ← mkAppOptM ``OfNat.ofNat #[real, mkRawNatLit 0, none]
    let one ← mkAppOptM ``OfNat.ofNat #[real, mkRawNatLit 1, none]
    let mut p ← mkAppM ``LT.lt #[zero, ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[x, x], one]]
    for _ in [0:n] do p := mkAnd p p
    mkForallFVars #[x] p

open Lean Elab Term in
elab "shared_conjunction% " d:num : term => sharedConjunction d.getNat

/-- `2 ^ 40` conjuncts, one of them distinct: the split reads the shared goal once and proves
the conjunct once. -/
example : shared_conjunction% 40 := by rcf

/-- So does an antecedent: the conjunction is not the body of the block. -/
example : ∀ x : ℝ, x > 0 → x ^ 2 > 0 ∧ x + 1 > 0 := by rcf

/-- A purified goal that needs only the product of its two hypotheses (#12172, from Mathlib's
`Hurwitz.lean`): `psatz` finds it on the purified goal, where the certificate of
`virtual_subst` takes about 20 s to check. Only `psatz` is enabled, so the test needs the purified
`psatz` attempt. -/
example (v1 t1 t2 : ℝ) (hmul : |t1 * v1 - t2| * t1 * √5 < 1) (hposR : 0 < t1) :
    |t1 * v1 - t2| * (√5 * t1 ^ 2) < 1 * t1 := by
  rcf (methods := [.psatz])

-- The same goal as stated in Mathlib, with a hypothesis `h` whose purified variables, the two
-- quotients, are not in the target (#12188). Their constraints exhaust the first `psatz` search.
-- The retry clears `h`, the two quotient variables and their two constraints, five locals, and
-- keeps `hmul` and `hposR`, whose product is the certificate.
/--
[rcf.dispatch] psatz after purification: again without 5 local(s) that only constrain
purified variables absent from the target
-/
#guard_msgs (whitespace := lax, substring := true) in
set_option trace.rcf.dispatch true in
example (v1 t1 t2 : ℝ) (hmul : |t1 * v1 - t2| * t1 * √5 < 1) (hposR : 0 < t1)
    (_h : v1 - t2 / t1 = (t1 * v1 - t2) / t1) :
    |t1 * v1 - t2| * (√5 * t1 ^ 2) < 1 * t1 := by
  rcf (methods := [.psatz])

/-- No retry when every hypothesis that mentions a purified variable shares one with the
target: `h` is needed here, so `Purify.Result.unrelated` is empty. -/
example (x : ℝ) (hx : 0 < x) (h : 2 ≤ √x) : 4 ≤ √x * √x := by
  rcf (methods := [.psatz])

/-- info: unrelated: 0 -/
#guard_msgs in
set_option linter.unusedTactic false in
example (x : ℝ) (hx : 0 < x) (h : 2 ≤ √x) : 4 ≤ √x * √x := by
  run_tac do
    let saved ← Lean.Elab.Tactic.saveState
    let some r ← Hex.RealTactic.Purify.purify (← Lean.Elab.Tactic.getMainGoal) none
      | throwError "nothing purified"
    let n := (← r.unrelated).size
    saved.restore
    Lean.logInfo m!"unrelated: {n}"
  rcf (methods := [.psatz])

end Hex.RealTactic.Tests
