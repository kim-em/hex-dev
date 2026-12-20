/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCADTheory.Tactic
public import HexCADTheory.Formula

/-!
Conformance checks for the `HexCADTheory` runtime contract: the `cad` tactic, which runs the
compiled elimination and export of `HexCAD`, vets the certificate with the compiled checker,
has the kernel evaluate `Hex.CAD.Cert.checkQE` and concludes with
`HexCADTheory.checkQE_sound_prenex`.

Oracle: none. Every accepted goal is certified by the kernel (the `#print axioms` checks pin
the foundations), so the checked artifact is the kernel-verified proof term itself. The
compiled elimination that `cad` uses as untrusted search is oracle-checked against Z3 in the
computational sibling's profile (`conformance/HexCAD/`, `scripts/oracle/cad_z3.py`); the
expected answers and verdicts here are hand-derived. Kernel replay of exported certificates
under each operator independently of the tactic is `HexCADTheory.Replay` (`HexCADTheoryReplay`).
Mode: `always`.

Covered operations:
- `cad` on a goal `P ↔ R` with `R` quantifier-free: quantifier elimination of `P` with the
  stated answer `R`, with and without free parameters, and, when an atom of `R` is not a
  product of projection factors of `P`, a proof of the whole equivalence as true
- `cad` on any other goal: proved true at every value of the parameters
- hypotheses of the local context that reify quantifier-free, used as antecedents in both
  modes; hypotheses that do not reify, dropped, and named when the verdict without them is
  false
- `cad (operator := op)` for `op` in Collins', McCallum's and Lazard's operators, with the
  fallback to Collins'
- `HexCADTheory.checkQE_formula`, the first-order form of quantifier elimination, applied to
  `cad`'s kernel-checked certificate (`cad_formula`)

Covered properties (each an elaboration outcome, so each is checked by a kernel-checked
`by cad` proof or a `#guard_msgs` block, named in parentheses; none is a Bool value for `#guard`):
- every named emitted proof depends on exactly `[propext, Classical.choice, Quot.sound]`
  (`#guard_msgs` on `#print axioms` of `sqrt_exists`, `sqrt_lazard`, `sqrt_mcCallum`)
- a false goal, a goal false for some value of the parameters, and a wrong stated answer are
  reported by name, never proved (`#guard_msgs` on the errors `the goal is false`, `the goal
  is false for some value of the parameters`, `the stated answer disagrees with the
  elimination`)
- a false verdict reached after dropping a hypothesis reports the goal undecided and names
  the hypothesis with the reifier's reason (`#guard_msgs` on `could not decide the goal`, for
  `h : |x| < 1` and `h : |x| > 0`); a goal that holds without the dropped hypothesis is proved
  (the `by cad` proofs with `_h : |x| < 1` and with `h : 0 < x`, `_h' : |x| < 1`)
- an equivalence whose answer has atoms that are not products of projection factors is proved
  true instead (the `by cad` proofs of `(∃ y, y * y = a) ↔ a * (a ^ 2 + 1) ≥ 0`, with and
  without a hypothesis, and the `trace.cad` line naming the fallback), and a wrong such answer
  is reported (`#guard_msgs` on the answer `a * (a ^ 2 + 1) * (a - 3) ≤ 0`)
- an export limit that is hit is named (`#guard_msgs` on `certificate export failed`, for
  `exportDegree` under the default and Collins' operator)
- the final operator, as traced, is the requested one on inputs where it applies (Lazard's
  and Collins' on a nullified factor, McCallum's on a well-oriented family and on a leading
  coefficient that vanishes) and Collins' on inputs where McCallum's lifting refuses a
  nullified factor or Lazard's certificate cannot state an answer outside its projection
  factors; a fallback is traced with its possible causes (`fell back from …`), and the specific
  cause is inferred from the input (`#guard_msgs` on the `trace.cad` lines `fell back from …`
  and `certified under …` of each `by cad` proof in the operator section); an export failure
  after a fallback names the operator it fell back to (`#guard_msgs` on `exportDegree` under
  the default operator)
- with a small `maxHeartbeats`, `cad` reports the timeout at `cad` (`#guard_msgs` on the
  deterministic-timeout error)
- with `maxHeartbeats` 0 (no heartbeat limit), `cad` still decides a goal (the `by cad` proof of
  `x ^ 2 + y ^ 2 ≥ 2 * x * y` under `set_option maxHeartbeats 0`)
- `checkQE_formula` applied to the checked certificate of an elimination type-checks as a
  first-order equivalence of `Prenex.formula` and `QF.formula` (the `by cad_formula` proofs)

Covered edge cases:
- sentences (no parameters), true and false, and a sentence eliminated to a quantifier-free
  answer
- a goal with a free parameter and no hypothesis, proved true
- an equivalence whose right-hand side is quantified, proved true rather than eliminated
- a hypothesis under which the answer is `True`
- a false goal whose decomposition has the irrational sections `x = ±√2`
-/

/-- An alternating sentence, out of reach of `nra`: every nonnegative real has a square root. -/
public theorem sqrt_exists : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by cad

/-- `∃ ∀`: the squares are bounded below. -/
example : ∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2 := by cad

/-- A quantifier elimination with a free parameter. -/
example (a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by cad

/-- A goal over a free parameter, with no hypothesis. -/
example (x : ℝ) : ∃ y : ℝ, y = x := by cad

/-- A sentence eliminated to a quantifier-free answer. -/
example : (∃ x : ℝ, x * x = 0) ↔ (0 : ℝ) ≤ 0 := by cad

/-- A hypothesis over the parameters is an antecedent. -/
example (x : ℝ) (h : 0 < x) : ∃ y : ℝ, x * y = 1 := by cad

/-- A hypothesis that does not reify is dropped; the goal holds without it. -/
example (x : ℝ) (_h : |x| < 1) : ∃ y : ℝ, y * y = x * x := by cad

/-- The antecedent that reifies is used and the one that does not is dropped. -/
example (x : ℝ) (h : 0 < x) (_h' : |x| < 1) : ∃ y : ℝ, x * y = 1 := by cad

/-- Hypotheses are used in an elimination too: under `a ≥ 0` the answer is `True`. -/
example (a : ℝ) (h : a ≥ 0) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ (0 : ℝ) ≤ 0 := by cad

/-- An equivalence with a quantified right-hand side is proved true, not eliminated. -/
example : (∃ x : ℝ, x * x = 2) ↔ ∃ y : ℝ, y > 0 := by cad

/-- An answer whose atoms are not products of the projection factors of the left side cannot be
stated by an elimination certificate, so the equivalence is proved true instead. -/
example (a : ℝ) : (∃ y : ℝ, y * y = a) ↔ a * (a ^ 2 + 1) ≥ 0 := by cad

/--
trace: [cad] fell back from Lazard's operator to Collins': a projection level is not a certified squarefree basis (or a coefficient's degree in a base variable exceeds replayDetSize / 2 = 4), McCallum's lifting refuses a nullified factor, the answer is not definable by the projection factors, or the certificate fails to export or check
[cad] the answer's atoms are not products of projection factors; proving the equivalence true
[cad] certified under Hex.CAD.Operator.lazard
-/
#guard_msgs in
set_option trace.cad true in
example (a : ℝ) : (∃ y : ℝ, y * y = a) ↔ a * (a ^ 2 + 1) ≥ 0 := by cad

/-- The fallback keeps the hypotheses: this answer is right only under `h`. -/
example (a : ℝ) (h : a ≤ 3) : (∃ y : ℝ, y * y = a) ↔ a * (a ^ 2 + 1) * (a - 3) ≤ 0 := by cad

-- A wrong answer that the elimination cannot state is reported false by the fallback.
/-- error: cad: the goal is false for some value of the parameters -/
#guard_msgs in
example (a : ℝ) : (∃ y : ℝ, y * y = a) ↔ a * (a ^ 2 + 1) * (a - 3) ≤ 0 := by cad

-- Export stops at its sample degree limit, which it names, with the operator it fell back to.
/--
error: cad: certificate export failed: sample field degree (uninterruptible-evaluation guard) exportDegree = 64 exceeded: a sample's coordinate degrees have product 75 (under Collins' operator, the fallback from Lazard's)
-/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, y ^ 5 + x * y + 1 = 0 := by cad

/--
error: cad: certificate export failed: sample field degree (uninterruptible-evaluation guard) exportDegree = 64 exceeded: a sample's coordinate degrees have product 75
-/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, y ^ 5 + x * y + 1 = 0 := by cad (operator := .collins)

/-- error: cad: the goal is false -/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, x * y = 1 := by cad

-- The false verdict is reported once a certificate of the elimination's answer `False` checks;
-- the decomposition of the line has the irrational sections `x = ±√2`.
/-- error: cad: the goal is false -/
#guard_msgs in
example : ∀ x : ℝ, x * x > 2 := by cad

-- Under McCallum's operator as well.
/-- error: cad: the goal is false -/
#guard_msgs in
example : ∀ x : ℝ, ∃ y : ℝ, y * y = x := by cad (operator := .mcCallum)

/-- error: cad: the goal is false for some value of the parameters -/
#guard_msgs in
example (x : ℝ) : ∃ y : ℝ, x * y = 1 := by cad

-- A false verdict reached without a dropped hypothesis leaves the goal undecided.
/--
error: cad: could not decide the goal: without the hypotheses it did not use, the goal is false for some value of the parameters. The goal may hold under them. Not used:
h : |x| < 1
  unsupported polynomial expression: `abs` is not a polynomial operation
    |x|
-/
#guard_msgs in
example (x : ℝ) (h : |x| < 1) : ∃ y : ℝ, x * y = 1 := by cad

-- Also when the dropped hypothesis would suffice.
/--
error: cad: could not decide the goal: without the hypotheses it did not use, the goal is false for some value of the parameters. The goal may hold under them. Not used:
h : |x| > 0
  unsupported polynomial expression: `abs` is not a polynomial operation
    |x|
-/
#guard_msgs in
example (x : ℝ) (h : |x| > 0) : ∃ y : ℝ, x * y = 1 := by cad

/-- error: cad: the stated answer disagrees with the elimination -/
#guard_msgs in
example (a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a > 0 := by cad

/-- info: 'sqrt_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_exists

/-! The projection operator. Lazard's is the default and certifies these goals; McCallum's and
Collins' can be chosen. In `∃ z, x * z + y = 0` the factor `x * z + y` vanishes identically over
`x = y = 0`, a cell of the decomposition: McCallum's lifting refuses it and the run falls back
to Collins', while Lazard's evaluates it there. -/

/-- trace: [cad] certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
set_option trace.cad true in
public theorem sqrt_lazard (a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by
  cad

/-- trace: [cad] certified under Hex.CAD.Operator.mcCallum -/
#guard_msgs in
set_option trace.cad true in
public theorem sqrt_mcCallum (a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by
  cad (operator := .mcCallum)

/-- trace: [cad] certified under Hex.CAD.Operator.collins -/
#guard_msgs in
set_option trace.cad true in
example (a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by
  cad (operator := .collins)

/-- trace: [cad] certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
set_option trace.cad true in
example (a : ℝ) : (∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0) ↔ a ≥ 0 := by
  cad (operator := .lazard)

/--
trace: [cad] fell back from McCallum's operator to Collins': a projection level is not a certified squarefree basis (or a coefficient's degree in a base variable exceeds replayDetSize / 2 = 4), McCallum's lifting refuses a nullified factor, the answer is not definable by the projection factors, or the certificate fails to export or check
[cad] certified under Hex.CAD.Operator.collins
-/
#guard_msgs in
set_option trace.cad true in
example (x y : ℝ) : (∃ z : ℝ, x * z + y = 0) ↔ (x ≠ 0 ∨ y = 0) := by
  cad (operator := .mcCallum)

/-- trace: [cad] certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
set_option trace.cad true in
example (x y : ℝ) : (∃ z : ℝ, x * z + y = 0) ↔ (x ≠ 0 ∨ y = 0) := by
  cad (operator := .lazard)

/-- trace: [cad] certified under Hex.CAD.Operator.collins -/
#guard_msgs in
set_option trace.cad true in
example (x y : ℝ) : (∃ z : ℝ, x * z + y = 0) ↔ (x ≠ 0 ∨ y = 0) := by
  cad (operator := .collins)

-- The leading coefficient `a` of `a * z ^ 2 + z + 1` vanishes at `a = 0`, where the degree drops;
-- the polynomial, `z + 1` there, does not vanish identically, so McCallum's operator applies.
/-- trace: [cad] certified under Hex.CAD.Operator.mcCallum -/
#guard_msgs in
set_option trace.cad true in
example (a : ℝ) : (∃ z : ℝ, a * z ^ 2 + z + 1 = 0) ↔ 4 * a - 1 ≤ 0 := by
  cad (operator := .mcCallum)

/-- trace: [cad] certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
set_option trace.cad true in
example (x y : ℝ) : (∃ z : ℝ, x * z ^ 2 + y = 0) ↔ (x ≠ 0 ∧ x * y ≤ 0 ∨ y = 0) := by cad

/-! A stated answer must be a combination of projection factors. Lazard's projection of
`z ^ 2 + a * z + 1` is the discriminant `a ^ 2 - 4`, whose factors `a ± 2` do not include the `a`
of the stated answer below, so its certificate does not export and the run falls back to
Collins', whose projection also has the middle coefficient `a`. -/

/--
trace: [cad] fell back from Lazard's operator to Collins': a projection level is not a certified squarefree basis (or a coefficient's degree in a base variable exceeds replayDetSize / 2 = 4), McCallum's lifting refuses a nullified factor, the answer is not definable by the projection factors, or the certificate fails to export or check
[cad] certified under Hex.CAD.Operator.collins
-/
#guard_msgs in
set_option trace.cad true in
example (a : ℝ) : (∀ z : ℝ, z ^ 2 + a * z + 1 ≥ 0) ↔ a ^ 2 * (4 - a ^ 2) ≥ 0 := by cad

-- Also when Lazard's operator is requested explicitly.
/--
trace: [cad] fell back from Lazard's operator to Collins': a projection level is not a certified squarefree basis (or a coefficient's degree in a base variable exceeds replayDetSize / 2 = 4), McCallum's lifting refuses a nullified factor, the answer is not definable by the projection factors, or the certificate fails to export or check
[cad] certified under Hex.CAD.Operator.collins
-/
#guard_msgs in
set_option trace.cad true in
example (a : ℝ) : (∀ z : ℝ, z ^ 2 + a * z + 1 ≥ 0) ↔ a ^ 2 * (4 - a ^ 2) ≥ 0 := by
  cad (operator := .lazard)

/-- info: 'sqrt_lazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_lazard

/-- info: 'sqrt_mcCallum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_mcCallum

/-! The first-order form `HexCADTheory.checkQE_formula`, applied to the certificate that `cad`
quotes. `cad_formula` runs `cad`'s elimination on a goal `P ↔ R`, applies `checkQE_formula` to
the kernel-checked certificate, and proves the goal from its first-order equivalence
`∀ v, φ.formula.Realize v ↔ ψ.formula.Realize v` through `Prenex.realize_formula` and
`QF.realize_formula`. -/

section FirstOrder

open Lean Meta Elab Tactic Hex Hex.RealFormula

private meta unsafe def evalPrenexUnsafe (n : Nat) (e : Expr) : MetaM (Prenex n) :=
  evalExpr (Prenex n) (mkApp (mkConst ``Prenex) (toExpr n)) e

@[implemented_by evalPrenexUnsafe]
private meta opaque evalPrenex (n : Nat) (e : Expr) : MetaM (Prenex n)

private meta unsafe def evalQFUnsafe (n : Nat) (e : Expr) : MetaM (QF n) :=
  evalExpr (QF n) (mkApp (mkConst ``QF) (toExpr n)) e

@[implemented_by evalQFUnsafe]
private meta opaque evalQF (n : Nat) (e : Expr) : MetaM (QF n)

/-- Prove the goal `P ↔ R` over the real variables of the context from `checkQE_formula` applied
to `cad`'s certificate. -/
elab "cad_formula" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let some (p, r) := (← instantiateMVars (← goal.getType)).iff?
      | throwError "cad_formula: the goal is not an equivalence"
    let params ← Hex.Coverings.Tactic.localReals
    let n := params.size
    let rp ← Reify.reify! p params #[]
    let rr ← Reify.reify! r params #[]
    let some ψE := rr.qf? | throwError "cad_formula: the right-hand side is not quantifier-free"
    let tick ← Reify.tickEIO "cad"
    let (_, outcome) ← match ← (Hex.CAD.Cert.proveEIO tick (← evalPrenex n rp.formula)
        (← evalQF n ψE) : EIO Exception _) with
      | .ok x => pure x
      | .error e => throwError "cad_formula: {e}"
    let .certified S cert := outcome | throwError "cad_formula: no certificate"
    let sound ← Hex.CAD.Tactic.soundness n rp.formula ψE S.operator cert
    -- `soundness` ends in `checkQE_sound_prenex … checked`; reuse the kernel-checked `checked`.
    let fo ← mkAppM ``HexCADTheory.checkQE_formula #[sound.appArg!]
    let some hψ := rr.qfProof? | throwError "cad_formula: no quantifier-free proof"
    let ρ ← Reify.valuation params
    -- `P ↔ φ ↔ φ.formula ↔ ψ.formula ↔ ψ ↔ R` at the valuation of the variables
    let first ← mkAppM ``Iff.trans #[
      ← mkAppM ``Iff.symm #[← mkAppM ``Hex.RealFormula.Prenex.realize_formula #[rp.formula, ρ]],
      ← mkAppM ``Iff.trans #[mkApp (← mkAppM ``And.right #[fo]) ρ,
        ← mkAppM ``Hex.RealFormula.QF.realize_formula #[ψE, ρ]]]
    let proof ← mkAppM ``Iff.trans #[← mkAppM ``Iff.symm #[mkApp rp.proof ρ],
      ← mkAppM ``Iff.trans #[first, mkApp hψ ρ]]
    unless ← isDefEq (← inferType proof) (← goal.getType) do
      throwError "cad_formula: the proof does not match the goal"
    goal.assign proof
  replaceMainGoal []

example (a : ℝ) : (∃ y : ℝ, y * y = a) ↔ a ≥ 0 := by cad_formula

example (a b : ℝ) : (∃ x : ℝ, x ^ 2 + a * x + b = 0) ↔ a ^ 2 - 4 * b ≥ 0 := by cad_formula

end FirstOrder

/-! The compiled elimination checks heartbeats and cancellation between projection steps and
lifted cells. This goal decides in about 1.3 s, and its search alone costs about 9000
heartbeats, so with a budget of 2000 the search stops and reports the timeout at `cad`. -/

/--
error: (deterministic) timeout at `cad`, maximum number of heartbeats (2000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
example : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 → x * y * z ≤ 1 := by cad

/-! Under `maxHeartbeats 0` `cad` runs without a heartbeat limit, and still decides the goal; its
only limit derived from `maxHeartbeats` is the dense-coefficients guard below. -/
set_option maxHeartbeats 0 in
example : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y := by cad

/-! `cad` declines an input whose dense coefficients exceed `Hex.Reflect.denseLimit` before it
projects; under an unlimited `maxHeartbeats` the limit is the default's. -/
/--
error: cad: dense coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 10000000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
example : ∃ x y : ℝ, x ^ 10000000000 + y < 0 := by cad

/--
error: cad: dense coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 10000000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
set_option maxHeartbeats 0 in
example : ∃ x y : ℝ, x ^ 10000000000 + y < 0 := by cad

example : ∃ x y : ℝ, x ^ 3 + y < 0 := by cad
