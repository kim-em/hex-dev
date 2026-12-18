/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Tactic
meta import Lean.Elab.Term

/-! Examples of the `nra` tactic. -/

example : ∃ x : ℝ, x * x = 2 := by nra

-- The existential predicate need not be a syntactic `fun`.
example : ∃ x : ℝ, 0 < x := by nra
example : Exists (LT.lt (0 : ℝ)) := by nra
example : ∃ x : ℝ, Exists (LT.lt x) := by nra

example : ∀ x : ℝ, x * x + 1 > 0 := by nra

example : ∀ x y : ℝ, x * x + y * y + 1 > 0 := by nra

example : ∃ x y : ℝ, x * x + y * y < 1 ∧ x * y > 0 := by nra

example : ∀ x y : ℝ, x * x + y * y = 1 → x < 2 := by nra

example : ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0 := by nra

example : ∀ x y : ℝ, x * x + y * y ≥ 2 * x * y := by nra

example (x : ℝ) : x * x + 1 > 0 := by nra

example (x : ℝ) (hx : x > 0) : x * x * x > 0 := by nra

example : ∀ x : ℝ, x > 1 → x * x > 1 := by
  intro x hx
  nra

example (x : ℝ) (hx : x * x = 1) : ∀ y : ℝ, y * y = 1 → x * y ≤ 1 := by nra

example (x : ℝ) : ∃ y : ℝ, y * y = 2 := by nra

example (h : (1 : ℝ) < 0) : (2 : ℝ) < 0 := by nra

example (n : Nat) (hn : n = 0) (x : ℝ) (hx : x * x < 0) : x > 5 := by nra

/-- error: nra: an existential goal may not mention real variables of the local context -/
#guard_msgs in
example (x : ℝ) : ∃ y : ℝ, y > x := by nra

/-- error: nra: the goal is false; the search found a counterexample: x = 0 -/
#guard_msgs in
example : ∀ x : ℝ, x * x > 0 := by nra

-- The covering of `x₀` has no stored projection.
example : ∀ x : ℝ, x * x * x * x * x * x + 2 > 0 := by nra

/-- error: nra: the goal is false; the formula has no real solution -/
#guard_msgs in
example : ∃ x : ℝ, x * x < 0 := by nra

-- No budget refuses a literal exponent: the search on `a ^ 2025` runs until
-- `maxHeartbeats`. The statement itself trips a core linter.
/--
error: (deterministic) timeout at `whnf`, maximum number of heartbeats (20000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
set_option linter.constructorNameAsVariable false in
example : ∀ a : ℝ, a ^ 2025 < 1 → a > 2 → a < 0 := by nra

-- A false verdict reached without a dropped hypothesis leaves the goal undecided.
/--
error: nra: could not decide the goal: without the hypotheses it did not use, the search found a counterexample: x = 0. The goal may hold under them. Not used:
h : |x| < 1
  unsupported polynomial expression: `abs` is not a polynomial operation
    |x|
-/
#guard_msgs in
example (x : ℝ) (h : |x| < 1) : x * x > 0 := by nra

/--
error: nra: could not decide the goal: without the hypotheses it did not use, the formula has no real solution. The goal may hold under them. Not used:
h : 1 < 0
  an existential goal is decided without hypotheses
-/
#guard_msgs in
example (h : (1 : ℝ) < 0) : ∃ x : ℝ, x * x < 0 := by nra

-- An export that stops at one of its uninterruptible-evaluation guards names the guard and its
-- value. Front ends set the guards through the entry point.
/--
error: nra: failed: model export failed: sample field degree (uninterruptible-evaluation guard) exportDegree = 1 exceeded: a sample's coordinate degrees have product 2
-/
#guard_msgs in
example : ∃ x : ℝ, x * x = 2 := by
  run_tac Hex.Coverings.Tactic.nra (← Lean.Elab.Tactic.getMainGoal) { exportDegree := 1 }

/--
error: nra: failed: model export failed: isolation precision (uninterruptible-evaluation guard) exportFuel = 0 exhausted: isolating a sample's primitive element
-/
#guard_msgs in
example : ∃ x : ℝ, x * x = 2 := by
  run_tac Hex.Coverings.Tactic.nra (← Lean.Elab.Tactic.getMainGoal) { exportFuel := 0 }

/--
error: nra: failed: refutation export failed: isolation precision (uninterruptible-evaluation guard) exportFuel = 0 exhausted: bracketing a sample coordinate
-/
#guard_msgs in
example : ∀ x y : ℝ, x * x + y * y = 1 → x < 2 := by
  run_tac Hex.Coverings.Tactic.nra (← Lean.Elab.Tactic.getMainGoal) { exportFuel := 0 }

-- A front end may retry a goal from a saved state after the entry point failed on it: here the
-- first attempt stops at its first heartbeat check.
example : ∀ x y : ℝ, x * y = 1 → x * x + y * y ≥ 2 := by
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let saved ← Lean.Elab.Tactic.saveState
    let stopped ← Lean.tryCatchRuntimeEx
      (do
        withTheReader Lean.Core.Context (fun ctx => { ctx with maxHeartbeats := 1 })
          (Hex.Coverings.Tactic.nra goal)
        pure false)
      fun ex => do
        unless ex.isMaxHeartbeat do throw ex
        saved.restore
        pure true
    unless stopped do throwError "the first attempt did not stop at the heartbeat limit"
    Hex.Coverings.Tactic.nra goal

-- The model is the irrational root of a quintic; the atom's sign there is computed in the
-- root's number field.
set_option maxHeartbeats 10000 in
example : ∃ x : ℝ, x ^ 5 - x - 1 = 0 := by nra

-- A projection factor of degree 12 has no real roots; its Sturm count skips its complex
-- root isolation.
set_option maxHeartbeats 10000 in
example : ∀ x y : ℝ, x ^ 4 + y ^ 4 + 1 > x * y := by nra

open Lean Meta Elab Term in
/-- `∀ x : ℝ, 0 < s` where `s` squares `x * x + 1` repeatedly, sharing each
square: `d` distinct products, an unshared tree of about `2 ^ d` of them. -/
elab "dag_goal% " d:num : term => do
  withLocalDeclD `x (mkConst ``Real) fun x => do
    let one ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 1, none]
    let mut s ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[x, x], one]
    for _ in [0:d.getNat] do
      s ← mkAppM ``HMul.hMul #[s, s]
    let zero ← mkAppOptM ``OfNat.ofNat #[mkConst ``Real, mkRawNatLit 0, none]
    mkForallFVars #[x] (← mkAppM ``LT.lt #[zero, s])

example : dag_goal% 2 := by nra

-- Sixty nested squarings expand to `2 ^ 60 + 1` monomials, so no method can decide the goal
-- by expansion. The ring reifier walks the unshared tree, polling `Core.checkSystem`, so the
-- goal fails at `maxHeartbeats`.
/--
error: (deterministic) timeout at `«hex-reflect reifier»`, maximum number of heartbeats (2000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
example : dag_goal% 60 := by nra

/-! # The projection-coefficients guard

A projection can raise degrees far above its input's, `Res_x(x - z^a, y - x^b) = ±(y - z^(ab))`,
so `nra` also compares every raw projection with `Hex.Reflect.denseLimit` before it is factored
(`Budget.projectionSize`). These cases run the compiled search with a small limit: a tactic run
needs `maxHeartbeats` of at least 3000 to reach a projection, which puts the limit at `3 · 10^6`
or more. Each pair pins both sides of the boundary: the largest raw projection polynomial has
`M` dense coefficients, so a limit of `M - 1` declines and `M` decides. -/

section ProjectionGuard
open Hex Hex.RealFormula

private meta def poly {n : Nat} (ts : List (List Nat × Int)) : Poly n :=
  MvPoly.ofTerms (ts.filterMap fun (e, c) =>
    if h : e.toArray.size = n then some (⟨e.toArray, h⟩, c) else none)

/-- `x - z^a = 0 ∧ y - x^b = 0 ∧ y + 1 ≤ 0` over `(z, y, x)`, unsat for `a` even and `b` odd. -/
private meta def chain (a b : Nat) : QF 3 :=
  .and (.atom ⟨poly [([0, 0, 1], 1), ([a, 0, 0], -1)], .eq⟩)
    (.and (.atom ⟨poly [([0, 1, 0], 1), ([0, 0, b], -1)], .eq⟩)
      (.atom ⟨poly [([0, 1, 0], 1), ([0, 0, 0], 1)], .le⟩))

/-- `w - z^a = 0 ∧ x - w^b = 0 ∧ y - x^c = 0 ∧ y + 1 ≤ 0` over `(z, y, x, w)`. -/
private meta def chain3 (a b c : Nat) : QF 4 :=
  .and (.atom ⟨poly [([0, 0, 0, 1], 1), ([a, 0, 0, 0], -1)], .eq⟩)
    (.and (.atom ⟨poly [([0, 0, 1, 0], 1), ([0, 0, 0, b], -1)], .eq⟩)
      (.and (.atom ⟨poly [([0, 1, 0, 0], 1), ([0, 0, c, 0], -1)], .eq⟩)
        (.atom ⟨poly [([0, 1, 0, 0], 1), ([0, 0, 0, 0], 1)], .le⟩)))

/-- `y^2 + (x^d + 1) y + (2 x^d + 1) < 0` over `(x, y)`: the input has `d + 1` dense
coefficients, its discriminant in `y` has `2 d + 1`. -/
private meta def quad (d : Nat) : QF 2 :=
  .atom ⟨poly [([0, 2], 1), ([d, 1], 1), ([0, 1], 1), ([d, 0], 2), ([0, 0], 1)], .lt⟩

/-- `y^d = 2 ∧ y = x^d` over `(x, y)`: the resultant in `y` is `x^(d²) - 2`. -/
private meta def eis (d : Nat) : QF 2 :=
  .and (.atom ⟨poly [([0, d], 1), ([0, 0], -2)], .eq⟩) (.atom ⟨poly [([0, 1], 1), ([d, 0], -1)], .eq⟩)

/-- The outcome of the compiled search with the projection guard at `limit`. -/
private meta def searchAt {n : Nat} (φ : QF n) (limit : Nat) : Lean.Meta.MetaM Unit := do
  let budget : Coverings.Budget :=
    { projectionSize := limit, projectionRemedy := Reflect.denseRemedy }
  match ← (Coverings.solveEIO (← Reify.tickEIO "nra") φ budget : EIO Lean.Exception _) with
  | .sat _ => Lean.logInfo "sat"
  | .unsat _ _ => Lean.logInfo "unsat"
  | .unknown r => Lean.logInfo m!"unknown: {r}"

end ProjectionGuard

/--
info: unknown: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 20, requested 21; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta searchAt (chain 4 5) 20

/-- info: unsat -/
#guard_msgs in
run_meta searchAt (chain 4 5) 21

/--
info: unknown: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 6, requested 7; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta searchAt (quad 3) 6

/-- info: sat -/
#guard_msgs in
run_meta searchAt (quad 3) 7

/--
info: unknown: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 9, requested 10; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta searchAt (eis 3) 9

/-- info: sat -/
#guard_msgs in
run_meta searchAt (eis 3) 10

/--
info: unknown: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 6, requested 7; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta searchAt (chain3 2 3 3) 6

/-- info: unsat -/
#guard_msgs in
run_meta searchAt (chain3 2 3 3) 7

-- The tactic sets the guard to `Hex.Reflect.denseLimit` of the current `maxHeartbeats`, far above
-- the largest projection of this chain (`M = 7`), and decides it.
example : ∀ z y x : ℝ, x - z ^ 2 = 0 → y - x ^ 3 = 0 → 0 < y + 1 := by nra


public theorem circle_bound : ∀ x y : ℝ, x * x + y * y = 1 → x < 2 := by nra

public theorem two_circles : ∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 := by nra

/-- info: 'circle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circle_bound

/-- info: 'two_circles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_circles

-- `nra`'s search, through its `EIO` entry point, ticks `Core.checkSystem "nra"` on each level
-- and sample, so it stops at the heartbeat limit. Spending the budget first makes the test
-- independent of the search's cost.
/--
error: (deterministic) timeout at `nra`, maximum number of heartbeats (100000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 100000 in
run_meta do
  IO.addHeartbeats 1000000000000
  let x : Hex.RealFormula.Poly 1 := Hex.MvPoly.X 0
  let tick ← Hex.RealFormula.Reify.tickEIO "nra"
  let _ ← (Hex.Coverings.solveEIO tick
    (.atom ⟨x * x + Hex.MvPoly.C 1, .gt⟩ : Hex.RealFormula.QF 1) : EIO Lean.Exception _)

-- The compiled resultant checks tick `Core.checkSystem` too: at a point of `2^28` bits, where
-- compiled `Kron.check` of `Res(x¹⁶ + y·x + z, (y + z + 1)·x² + x + 1)` takes about 19 s, the
-- ticked check stops at the heartbeat limit, as does the packed check.
/--
error: (deterministic) timeout at `nra`, maximum number of heartbeats (100000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 100000 in
run_meta do
  IO.addHeartbeats 1000000000000
  let y : Hex.RealFormula.Poly 2 := Hex.MvPoly.X 0
  let z : Hex.RealFormula.Poly 2 := Hex.MvPoly.X 1
  let f : Hex.DensePoly (Hex.RealFormula.Poly 2) :=
    Hex.DensePoly.ofList ([z, y] ++ List.replicate 14 0 ++ [1])
  let g : Hex.DensePoly (Hex.RealFormula.Poly 2) := Hex.DensePoly.ofList [1, 1, y + z + 1]
  let cf := Hex.Coverings.Chain.coeffLists f
  let cg := Hex.Coverings.Chain.coeffLists g
  let c := Hex.Coverings.Chain.produce f g
  let pt := Hex.Coverings.Chain.Kron.pointFor 2 cf cg c
  let pt := { pt with W := 2 ^ 28 / (pt.vars.map Prod.snd).foldl (· * ·) 1 }
  let tick ← Hex.RealFormula.Reify.tickEIO "nra"
  let _ ← (Hex.Coverings.Chain.Kron.checkM tick 2 pt cf cg c : EIO Lean.Exception _)

/--
error: (deterministic) timeout at `nra`, maximum number of heartbeats (100000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 100000 in
run_meta do
  IO.addHeartbeats 1000000000000
  let y : Hex.RealFormula.Poly 2 := Hex.MvPoly.X 0
  let z : Hex.RealFormula.Poly 2 := Hex.MvPoly.X 1
  let f : Hex.DensePoly (Hex.RealFormula.Poly 2) :=
    Hex.DensePoly.ofList ([z, y] ++ List.replicate 14 0 ++ [1])
  let g : Hex.DensePoly (Hex.RealFormula.Poly 2) := Hex.DensePoly.ofList [1, 1, y + z + 1]
  let cf := Hex.Coverings.Chain.coeffLists f
  let cg := Hex.Coverings.Chain.coeffLists g
  let c := Hex.Coverings.Chain.produce f g
  let tick ← Hex.RealFormula.Reify.tickEIO "nra"
  let _ ← (Hex.Coverings.Chain.checkM tick 2 cf cg c : EIO Lean.Exception _)

/-! A rational coordinate is printed exactly while its numerator and denominator bit lengths sum to
at most `printBits`, and approximately beyond. -/

#guard (Hex.Coverings.Tactic.rational ((2 : Rat) ^ 32767 - 1)).startsWith "= 7077"
#guard Hex.Coverings.Tactic.rational ((2 : Rat) ^ 32767) =
  "≈ 2^32767 (approximately; the exact value is too large to print)"
#guard Hex.Coverings.Tactic.rational (-(2 : Rat) ^ 32769) =
  "≈ -2^32769 (approximately; the exact value is too large to print)"
#guard Hex.Coverings.Tactic.rational ((2 : Rat) ^ 20000 / 3 ^ 9000) =
  "≈ 2^5736 (approximately; the exact value is too large to print)"
#guard Hex.Coverings.Tactic.rational (1 / (2 : Rat) ^ 40000) =
  "≈ 2^-40000 (approximately; the exact value is too large to print)"

-- The real-root isolation of the covering search's lifting (`ZPoly.realAlgebraicRootsM`,
-- through hex-roots' ticked isolation driver) ticks inside a single polynomial's isolation:
-- on `x⁹³⁰ + 1`, whose pure isolation runs for minutes, it stops at the heartbeat limit.
/--
error: (deterministic) timeout at `nra`, maximum number of heartbeats (100000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 100000 in
run_meta do
  let p : Hex.ZPoly := Hex.DensePoly.ofCoeffs (#[1] ++ Array.replicate 929 0 ++ #[1])
  let tick ← Hex.RealFormula.Reify.tickEIO "nra"
  let _ ← (Hex.ZPoly.realAlgebraicRootsM tick p : EIO Lean.Exception _)

/-! # The dense-coefficients guard

`Poly.coeffsIn` allocates `degIn k p + 1` dense coefficients in one step, which no heartbeat
check interrupts, so `nra` declines an input past `Hex.Reflect.denseLimit` before it searches. -/

/-- `x₀ ^ e + x₁ < 0` in two coordinates. -/
def sparseAtom (e : Nat) : Hex.RealFormula.QF 2 :=
  .atom ⟨Hex.MvPoly.ofTerms [(⟨#[e, 0], rfl⟩, 1), (⟨#[0, 1], rfl⟩, 1)], .lt⟩

#guard Hex.Coverings.denseSize (sparseAtom 10000000000) == 10000000001
#guard Hex.Coverings.denseSize (sparseAtom 3) == 4
#guard Hex.Coverings.denseSize (.atom ⟨Hex.MvPoly.C 5, .lt⟩ : Hex.RealFormula.QF 2) == 0
#guard Hex.Coverings.denseDecline? 4 "r" (sparseAtom 3) == none
#guard Hex.Coverings.denseDecline? 3 "r" (sparseAtom 3) ==
  some "dense coefficients (uninterruptible-evaluation guard) exceeded: limit 3, requested 4; r"

/--
error: nra: dense coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 10000000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
example : ∃ x y : ℝ, x ^ 10000000000 + y < 0 := by nra

-- Under an unlimited `maxHeartbeats` the limit is the default's, so the guard still declines.
/--
error: nra: dense coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 10000000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
set_option maxHeartbeats 0 in
example : ∃ x y : ℝ, x ^ 10000000000 + y < 0 := by nra

-- The limit follows `maxHeartbeats`: at 2000 (2·10⁶ in Core's units) a degree of 2·10⁶
-- declines, and one degree less is not declined: it stops at the heartbeat limit instead.
/--
error: nra: dense coefficients (uninterruptible-evaluation guard) exceeded: limit 2000000, requested 2000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
example : ∀ x y : ℝ, x ^ 2000000 + y ^ 2 + 1 > 0 := by nra

/-- error: (deterministic) timeout -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 2000 in
example : ∀ x y : ℝ, x ^ 1999999 + y ^ 2 + 1 > 0 := by nra

-- The same shape below the limit runs.
example : ∃ x y : ℝ, x ^ 3 + y < 0 := by nra

/-! The resultant of the projection charges its big-integer work: with 4000-bit
coefficients the charged run through the tactics' tick costs about 27000 raw
heartbeats, the same run with the uncharged fallback instance about 4000. -/

/-- Run `x` with a fresh budget of `n` heartbeats (in thousands), as `maxHeartbeats n` would
give a tactic. -/
meta def withBudget {α : Type} (n : Nat) (x : Lean.Meta.MetaM α) : Lean.Meta.MetaM α := do
  let h ← IO.getNumHeartbeats
  withTheReader Lean.Core.Context
    (fun c => { c with maxHeartbeats := n * 1000, initHeartbeats := h }) x

/-- The resultant in `x₀` of two bivariate polynomials with 4000-bit coefficients, through
`Hex.Coverings.Poly.resultantM` with the tactics' tick and a budget of `n` thousand heartbeats;
with `forced` the uncharged fallback `Hex.instChargeNone` is used instead of the instance the
tick's monad provides. -/
meta def bigResultant (forced : Bool) (n : Nat) : Lean.Meta.MetaM Nat := do
  let x : Hex.RealFormula.Poly 2 := Hex.MvPoly.X 0
  let y : Hex.RealFormula.Poly 2 := Hex.MvPoly.X 1
  let c : Int → Hex.RealFormula.Poly 2 := Hex.MvPoly.C
  let b : Int := 2 ^ 4000 + 12345
  let f := x * x * x * x * x + c b * x * x * y + c (b + 7) * y * y * x + c 3 * y + c (5 * b)
  let g := x * x * x * x + c (b - 11) * x * y * y + c 2 * x * y + c (b + 1)
  let f' := Hex.Coverings.Poly.toDense 0 f
  let g' := Hex.Coverings.Poly.toDense 0 g
  withBudget n do
    let tick ← Hex.RealFormula.Reify.tickEIO "nra"
    let r : Hex.RealFormula.Poly 2 ← if forced then
        letI : Hex.MonadCharge (EIO Lean.Exception) := Hex.instChargeNone
        (Hex.Coverings.Poly.resultantM tick f' g' : EIO Lean.Exception _)
      else (Hex.Coverings.Poly.resultantM tick f' g' : EIO Lean.Exception _)
    return r.terms.size

/--
error: (deterministic) timeout at `nra`, maximum number of heartbeats (10) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
run_meta discard (bigResultant false 10)

/-- info: 12 -/
#guard_msgs in
run_meta Lean.logInfo m!"{← bigResultant true 10}"

/-- info: 12 -/
#guard_msgs in
run_meta Lean.logInfo m!"{← bigResultant false 60}"
