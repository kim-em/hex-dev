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

Covered operations, each with its typical, edge and adversarial cases:
- `cad` on a goal `P ↔ R` with `R` quantifier-free (`HexCADTheory.checkQE_sound_prenex`, which
  every `by cad` proof ends in): typical `(∃ x, ∀ y, y² - x y + a ≥ 0) ↔ a ≥ 0`, edge the
  sentence `(∃ x, x x = 0) ↔ 0 ≤ 0`, adversarial an answer whose atoms are not products of
  projection factors (`(∃ y, y y = a) ↔ a (a² + 1) ≥ 0`, proved true) and the wrong answers
  `a > 0` and `a (a² + 1) (a - 3) ≤ 0`, reported.
- `cad` on any other goal: typical `sqrt_exists`, edge `∃ y, y = x` over a parameter and the
  equivalence with a quantified right-hand side, adversarial the false `∀ x, x x > 2`, whose
  decomposition has the irrational sections `x = ±√2`, and the tower sample of
  `∃ x y, y⁹ = 2 ∧ x = y²`.
- Hypotheses of the local context: typical `h : 0 < x`, edge `h : a ≥ 0`, under which the answer
  is `True`, adversarial the unreifiable `h : |x| < 1` and `h : |x| > 0`, dropped, alone and
  next to a used one, with the goal proved without them or reported undecided.
- `cad (operator := .collins)`: typical the `√` elimination, edge the factor `x z + y` nullified
  at `x = y = 0`, which Collins' operator projects, adversarial the export limit `exportDegree`.
- `cad (operator := .mcCallum)`: typical `sqrt_mcCallum`, edge the leading coefficient `a` of
  `a z² + z + 1`, which vanishes at `a = 0`, adversarial the nullified `x z + y`, where McCallum's
  lifting refuses and the run falls back to Collins'; also the false `∀ x, ∃ y, y y = x`.
- `cad` under Lazard's operator, the default, and `cad (operator := .lazard)`: typical
  `sqrt_lazard`, edge the nullified `x z + y` and `x z² + y`, certified with Lazard evaluations,
  adversarial the answer `a² (4 - a²) ≥ 0`, outside Lazard's projection factors, where the run
  falls back to Collins'; also the export limit after that fallback.
- `HexCADTheory.checkQE_formula`, with `Prenex.formula`, `QF.formula` and their
  `realize_formula` (`cad_formula`, which uses its equivalence; the `IsQF` conjunct is used
  through `exists_isQF_realize_iff_of_checkQE` below): typical one parameter, edge a sentence,
  adversarial two parameters and a wrong answer, which gets no certificate.
- `HexCADTheory.checkQE_sound`, with `toProp_iff_holds` and `QF.kernel_correct` (`cad_sound`):
  typical one parameter, edge a sentence (`S.n = 0`), adversarial the nullified `x z + y` over two
  parameters, a certificate under the fallback operator, and a wrong answer.
- `HexCADTheory.exists_isQF_realize_iff_of_checkQE` (`cad_qf`): typical one parameter, edge a
  sentence (valuations over `Fin 0`), adversarial the nullified `x z + y` over two parameters and
  a wrong answer.
- The projection-coefficients decline (`Options.projectionSize`), run through the compiled
  elimination `qeRunEIO` directly, since a tactic run reaches a projection only at limits of
  `10⁷` and more: typical the discriminant of
  `quad 3`, edge `eis 3`, adversarial the chains `chain 4 5` and `chain3 2 3 3`, each at limits
  `M - 1` and `M`, under Collins' operator, and `quad 3` under McCallum's and Lazard's; and the
  tactic's own limit, far above the chain's.
- The dense-coefficients decline: typical a degree `10¹⁰` input at the default limit, edge the
  same under `maxHeartbeats 0`, adversarial degree `2·10⁶` at `maxHeartbeats 2000`, which
  declines, against one degree less, which ends at the heartbeat limit.
- The heartbeat limit: typical a goal that `cad` decides within the default, edge a goal decided
  under `maxHeartbeats 0`, adversarial a goal that reaches `maxHeartbeats 2000`, reported as a
  timeout at `cad`.

Covered properties (each an elaboration outcome, so each is checked by a kernel-checked
`by cad` proof or a `#guard_msgs` block, named in parentheses; none is a Bool value for `#guard`):
- every named emitted proof depends on exactly `[propext, Classical.choice, Quot.sound]`
  (`#guard_msgs` on `#print axioms` of `sqrt_exists`, `sqrt_lazard`, `sqrt_mcCallum`), and so
  does every theorem of the SPEC's surface (the `#print axioms` guards at the end)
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
  `exportDegree` under the default and Collins' operator), and a tower sample whose coordinate
  degrees have a product above `exportDegree` but whose field degree is below it exports (the
  `by cad` proof of `∃ x y, y ^ 9 = 2 ∧ x = y ^ 2`)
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
  deterministic-timeout error); the check observes the timeout, not the stage the run reached
- the dense-coefficients limit follows `maxHeartbeats` (`#guard_msgs` on the decline at
  `maxHeartbeats 2000`, limit `2·10⁶`)
- the theorem cases are certified under the operator they claim: Lazard's, or Collins' after the
  fallback (`#guard_msgs` on the `certified under …` information of each `cad_formula`,
  `cad_sound` and `cad_qf` case)
- a projection polynomial past the projection-coefficients limit declines the elimination with
  the guard's name, the limit, the requested size and the remedy, and one at the limit is
  eliminated, under Collins' operator for four families and under McCallum's and Lazard's
  (`#guard_msgs` on `eliminateAt` at limits `M - 1` and `M`)
- with `maxHeartbeats` 0 (no heartbeat limit), `cad` still decides a goal (the `by cad` proof of
  `x ^ 2 + y ^ 2 ≥ 2 * x * y` under `set_option maxHeartbeats 0`)
- `checkQE_formula` applied to the checked certificate of an elimination type-checks as a
  first-order equivalence of `Prenex.formula` and `QF.formula` (the `by cad_formula` proofs,
  with one and two parameters and for a sentence), and a wrong answer gets no certificate
  (`#guard_msgs` on `cad_formula: no certificate`)
- `checkQE_sound` applied to the checked certificate, composed with `toProp_iff_holds` and
  `QF.kernel_correct`, proves the goal `P ↔ R` (the `by cad_sound` proofs), and a wrong answer
  gets no certificate (`#guard_msgs` on `cad_sound: no certificate`)
- `exists_isQF_realize_iff_of_checkQE` applied to the checked certificate gives a
  quantifier-free formula of `ℒ` equivalent to the source at every valuation (the `by cad_qf`
  proofs), and a wrong answer gets no certificate (`#guard_msgs` on `cad_qf: no certificate`)

Covered edge cases:
- sentences (no parameters), true and false, and a sentence eliminated to a quantifier-free
  answer
- a goal with a free parameter and no hypothesis, proved true
- an equivalence whose right-hand side is quantified, proved true rather than eliminated
- a hypothesis under which the answer is `True`
- a false goal whose decomposition has the irrational sections `x = ±√2`

Not covered by a concrete test:
- `checkQE_sound_of`, `checkCover_sound`, `levelSound_collins`, `levelSound_mcCallum`,
  `levelSound_lazard`, `sampleIn_of_linked`, `lazardOf_sound`, `lazardFibre_eq` and
  `LazardDelineation.isStackCell` are the steps of `checkQE_sound`'s proof, exercised only through
  it and audited by their `#print axioms` guards at the end of this module.
- The deferred T7, the soundness of a decomposition certificate (#11096), has no declaration.

Sizes: every accepted goal is replayed by the kernel, whose cost grows with the projected degrees,
so the tactic cases stay at zero to three parameters, at most three bound variables and sample
fields of degree at most nine; the compiled projection cases reach four bound variables. The guard cases reach an input of degree `10¹⁰` and the search's heartbeat
limit. Kernel replay of corpus certificates under each operator is `HexCADTheoryReplay`, and
Kahan's ellipse problem, which takes the kernel several minutes, is the manual target
`HexCADTheoryKahan`.
-/

/-! Goals that several cases share, each stated once. -/

/-- An `∃ ∀` formula with a free parameter. -/
public abbrev elimSource (a : ℝ) : Prop := ∃ x : ℝ, ∀ y : ℝ, y ^ 2 - x * y + a ≥ 0

/-- An inverse, which exists exactly when `x ≠ 0`. -/
public abbrev invGoal (x : ℝ) : Prop := ∃ y : ℝ, x * y = 1

/-- `a` has a real square root. -/
public abbrev rootSource (a : ℝ) : Prop := ∃ y : ℝ, y * y = a

/-- `a ≥ 0`, the answer of `rootSource` and of `elimSource`. -/
public abbrev rootAnswer (a : ℝ) : Prop := a ≥ 0

/-- A wrong answer for `rootSource` and `elimSource`, false at `a = 0`. -/
public abbrev rootWrongAnswer (a : ℝ) : Prop := a > 0

/-- The elimination of `elimSource`. -/
public abbrev elimGoal (a : ℝ) : Prop := elimSource a ↔ rootAnswer a

/-- The factor `x z + y`, nullified at `x = y = 0`, has a root `z`. -/
public abbrev linearSource (x y : ℝ) : Prop := ∃ z : ℝ, x * z + y = 0

/-- The answer of `linearSource`. -/
public abbrev linearAnswer (x y : ℝ) : Prop := x ≠ 0 ∨ y = 0

/-- `2` has a real square root, a sentence with an irrational witness. -/
public abbrev sqrtTwoSource : Prop := ∃ x : ℝ, x * x = 2

/-- The answer `True` of a true sentence. -/
public abbrev trueAnswer : Prop := (0 : ℝ) ≤ 0

/-- An answer with the atom `a (a² + 1)`, not a product of projection factors. -/
public abbrev unfactoredGoal (a : ℝ) : Prop := rootSource a ↔ a * (a ^ 2 + 1) ≥ 0

/-- An answer with an unfactored atom, right only under `a ≤ 3`. -/
public abbrev cubicGoal (a : ℝ) : Prop := rootSource a ↔ a * (a ^ 2 + 1) * (a - 3) ≤ 0

/-- The nullified factor `x z + y` with its answer. -/
public abbrev linearGoal (x y : ℝ) : Prop := linearSource x y ↔ linearAnswer x y

/-- An answer outside Lazard's projection factors. -/
public abbrev outsideGoal (a : ℝ) : Prop :=
  (∀ z : ℝ, z ^ 2 + a * z + 1 ≥ 0) ↔ a ^ 2 * (4 - a ^ 2) ≥ 0

/-- The square roots with their answer. -/
public abbrev rootGoal (a : ℝ) : Prop := rootSource a ↔ rootAnswer a

/-- The square roots with a wrong answer. -/
public abbrev rootWrongGoal (a : ℝ) : Prop := rootSource a ↔ rootWrongAnswer a

/-- The sentence `sqrtTwoSource` with its answer. -/
public abbrev sqrtTwoGoal : Prop := sqrtTwoSource ↔ trueAnswer

/-- A sample whose coordinate fields do not contain each other. -/
public abbrev fieldsGoal : Prop := ∃ x y : ℝ, x ^ 9 = 2 ∧ y ^ 8 = 3

/-- An input of degree `10¹⁰`. -/
public abbrev hugeGoal : Prop := ∃ x y : ℝ, x ^ 10000000000 + y < 0

/-- An alternating sentence, out of reach of `nra`: every nonnegative real has a square root. -/
public theorem sqrt_exists : ∀ x : ℝ, ∃ y : ℝ, y * y = x ∨ x < 0 := by cad

/-- `∃ ∀`: the squares are bounded below. -/
example : ∃ x : ℝ, ∀ y : ℝ, x ≤ y ^ 2 := by cad

/-- A quantifier elimination with a free parameter. -/
example (a : ℝ) : elimGoal a := by unfold elimGoal elimSource rootAnswer; cad

/-- A goal over a free parameter, with no hypothesis. -/
example (x : ℝ) : ∃ y : ℝ, y = x := by cad

/-- A sentence eliminated to a quantifier-free answer. -/
example : (∃ x : ℝ, x * x = 0) ↔ trueAnswer := by unfold trueAnswer; cad

/-- A hypothesis over the parameters is an antecedent. -/
example (x : ℝ) (h : 0 < x) : invGoal x := by unfold invGoal; cad

/-- A hypothesis that does not reify is dropped; the goal holds without it. -/
example (x : ℝ) (_h : |x| < 1) : ∃ y : ℝ, y * y = x * x := by cad

/-- The antecedent that reifies is used and the one that does not is dropped. -/
example (x : ℝ) (h : 0 < x) (_h' : |x| < 1) : invGoal x := by unfold invGoal; cad

/-- Hypotheses are used in an elimination too: under `a ≥ 0` the answer is `True`. -/
example (a : ℝ) (h : a ≥ 0) : elimSource a ↔ trueAnswer := by
  unfold elimSource trueAnswer; cad

/-- An equivalence with a quantified right-hand side is proved true, not eliminated. -/
example : sqrtTwoSource ↔ ∃ y : ℝ, y > 0 := by unfold sqrtTwoSource; cad

-- An answer whose atoms are not products of the projection factors of the left side cannot be
-- stated by an elimination certificate, so the equivalence is proved true instead.
/--
trace: [cad] fell back from Lazard's operator to Collins': a projection level is not a certified squarefree basis (or a coefficient's degree in a base variable exceeds replayDetSize / 2 = 4), McCallum's lifting refuses a nullified factor, the answer is not definable by the projection factors, or the certificate fails to export or check
[cad] the answer's atoms are not products of projection factors; proving the equivalence true
[cad] certified under Hex.CAD.Operator.lazard
-/
#guard_msgs in
set_option trace.cad true in
example (a : ℝ) : unfactoredGoal a := by unfold unfactoredGoal rootSource; cad

/-- The fallback keeps the hypotheses: this answer is right only under `h`. -/
example (a : ℝ) (h : a ≤ 3) : cubicGoal a := by unfold cubicGoal rootSource; cad

-- A wrong answer that the elimination cannot state is reported false by the fallback.
/-- error: cad: the goal is false for some value of the parameters -/
#guard_msgs in
example (a : ℝ) : cubicGoal a := by unfold cubicGoal rootSource; cad

-- Export stops at its sample degree limit, which it names, with the operator it fell back to.
-- Neither coordinate's field contains the other (the degrees 9 and 8 do not divide), so the
-- product of the degrees bounds the field's.
/--
error: cad: certificate export failed: sample field degree (uninterruptible-evaluation guard) exportDegree = 64 exceeded: no sample coordinate's field contains the others, and their degrees have product 72 (under Collins' operator, the fallback from Lazard's)
-/
#guard_msgs in
example : fieldsGoal := by unfold fieldsGoal; cad

/--
error: cad: certificate export failed: sample field degree (uninterruptible-evaluation guard) exportDegree = 64 exceeded: no sample coordinate's field contains the others, and their degrees have product 72
-/
#guard_msgs in
example : fieldsGoal := by unfold fieldsGoal; cad (operator := .collins)

-- A tower sample is bounded by the degree of the field it lies in, not by the product of its
-- coordinate degrees: `x = 2^(2/9)` lies in `ℚ(2^(1/9))`, so the field has degree 9 although
-- the product is 81.
example : ∃ x y : ℝ, y ^ 9 = 2 ∧ x = y ^ 2 := by cad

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
example (x : ℝ) : invGoal x := by unfold invGoal; cad

-- A false verdict reached without a dropped hypothesis leaves the goal undecided.
/--
error: cad: could not decide the goal: without the hypotheses it did not use, the goal is false for some value of the parameters. The goal may hold under them. Not used:
h : |x| < 1
  unsupported polynomial expression: `abs` is not a polynomial operation
    |x|
-/
#guard_msgs in
example (x : ℝ) (h : |x| < 1) : invGoal x := by unfold invGoal; cad

-- Also when the dropped hypothesis would suffice.
/--
error: cad: could not decide the goal: without the hypotheses it did not use, the goal is false for some value of the parameters. The goal may hold under them. Not used:
h : |x| > 0
  unsupported polynomial expression: `abs` is not a polynomial operation
    |x|
-/
#guard_msgs in
example (x : ℝ) (h : |x| > 0) : invGoal x := by unfold invGoal; cad

/-- error: cad: the stated answer disagrees with the elimination -/
#guard_msgs in
example (a : ℝ) : elimSource a ↔ rootWrongAnswer a := by
  unfold elimSource rootWrongAnswer; cad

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
public theorem sqrt_lazard (a : ℝ) : elimGoal a := by
  unfold elimGoal elimSource rootAnswer; cad

/-- trace: [cad] certified under Hex.CAD.Operator.mcCallum -/
#guard_msgs in
set_option trace.cad true in
public theorem sqrt_mcCallum (a : ℝ) : elimGoal a := by
  unfold elimGoal elimSource rootAnswer; cad (operator := .mcCallum)

/-- trace: [cad] certified under Hex.CAD.Operator.collins -/
#guard_msgs in
set_option trace.cad true in
example (a : ℝ) : elimGoal a := by
  unfold elimGoal elimSource rootAnswer; cad (operator := .collins)

/-- trace: [cad] certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
set_option trace.cad true in
example (a : ℝ) : elimGoal a := by
  unfold elimGoal elimSource rootAnswer; cad (operator := .lazard)

/--
trace: [cad] fell back from McCallum's operator to Collins': a projection level is not a certified squarefree basis (or a coefficient's degree in a base variable exceeds replayDetSize / 2 = 4), McCallum's lifting refuses a nullified factor, the answer is not definable by the projection factors, or the certificate fails to export or check
[cad] certified under Hex.CAD.Operator.collins
-/
#guard_msgs in
set_option trace.cad true in
example (x y : ℝ) : linearGoal x y := by
  unfold linearGoal linearSource linearAnswer; cad (operator := .mcCallum)

/-- trace: [cad] certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
set_option trace.cad true in
example (x y : ℝ) : linearGoal x y := by
  unfold linearGoal linearSource linearAnswer; cad (operator := .lazard)

/-- trace: [cad] certified under Hex.CAD.Operator.collins -/
#guard_msgs in
set_option trace.cad true in
example (x y : ℝ) : linearGoal x y := by
  unfold linearGoal linearSource linearAnswer; cad (operator := .collins)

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
example (a : ℝ) : outsideGoal a := by unfold outsideGoal; cad

-- Also when Lazard's operator is requested explicitly.
/--
trace: [cad] fell back from Lazard's operator to Collins': a projection level is not a certified squarefree basis (or a coefficient's degree in a base variable exceeds replayDetSize / 2 = 4), McCallum's lifting refuses a nullified factor, the answer is not definable by the projection factors, or the certificate fails to export or check
[cad] certified under Hex.CAD.Operator.collins
-/
#guard_msgs in
set_option trace.cad true in
example (a : ℝ) : outsideGoal a := by
  unfold outsideGoal; cad (operator := .lazard)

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

/-- `e` with the definitions of this module, the shared goals above, unfolded. -/
private meta def expandLocal (e : Expr) : MetaM Expr := do
  let env ← getEnv
  deltaExpand e fun n => (env.getModuleIdxFor? n).isNone

/-- `cad`'s elimination of the goal `P ↔ R` over the real variables of the context, run by the
tactic `name` under Lazard's operator first, as `cad` runs it, with the fallback to Collins': the
reifications of `P` and `R`, the quantifier-free reification of `R`, the valuation of the
variables, and the kernel-checked `checkQE … cert = true`. It reports the operator of the
certificate as information, which each case asserts. -/
private meta def certified (name : String) (p r : Expr) :
    TacticM (Reify.Result × Reify.Result × Expr × Expr × Expr) := do
  let params ← Hex.Coverings.Tactic.localReals
  let n := params.size
  let rp ← Reify.reify! p params #[]
  let rr ← Reify.reify! r params #[]
  let some ψE := rr.qf? | throwError "{name}: the right-hand side is not quantifier-free"
  let tick ← Reify.tickEIO "cad"
  let (_, outcome) ← match ← (Hex.CAD.Cert.proveEIO tick (← evalPrenex n rp.formula)
      (← evalQF n ψE) { operator := .lazard } : EIO Exception _) with
    | .ok x => pure x
    | .error e => throwError "{name}: {e}"
  let .certified S cert := outcome | throwError "{name}: no certificate"
  let sound ← Hex.CAD.Tactic.soundness n rp.formula ψE S.operator cert
  logInfo m!"{name}: certified under {repr S.operator}"
  -- `soundness` ends in `checkQE_sound_prenex … checked`; reuse the kernel-checked `checked`.
  return (rp, rr, ψE, ← Reify.valuation params, sound.appArg!)

/-- Close `goal` with `proof` after checking that it proves the goal. -/
private meta def close (name : String) (goal : MVarId) (proof : Expr) : TacticM Unit := do
  unless ← isDefEq (← inferType proof) (← goal.getType) do
    throwError "{name}: the proof does not match the goal"
  goal.assign proof
  replaceMainGoal []

/-- Prove the goal `P ↔ R` over the real variables of the context from `checkQE_formula` applied
to `cad`'s certificate. -/
elab "cad_formula" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let some (p, r) := (← expandLocal (← instantiateMVars (← goal.getType))).iff?
      | throwError "cad_formula: the goal is not an equivalence"
    let (rp, rr, ψE, ρ, checked) ← certified "cad_formula" p r
    let fo ← mkAppM ``HexCADTheory.checkQE_formula #[checked]
    let some hψ := rr.qfProof? | throwError "cad_formula: no quantifier-free proof"
    -- `P ↔ φ ↔ φ.formula ↔ ψ.formula ↔ ψ ↔ R` at the valuation of the variables
    let first ← mkAppM ``Iff.trans #[
      ← mkAppM ``Iff.symm #[← mkAppM ``Hex.RealFormula.Prenex.realize_formula #[rp.formula, ρ]],
      ← mkAppM ``Iff.trans #[mkApp (← mkAppM ``And.right #[fo]) ρ,
        ← mkAppM ``Hex.RealFormula.QF.realize_formula #[ψE, ρ]]]
    close "cad_formula" goal (← mkAppM ``Iff.trans #[← mkAppM ``Iff.symm #[mkApp rp.proof ρ],
      ← mkAppM ``Iff.trans #[first, mkApp hψ ρ]])

/-- Prove the goal `P ↔ R` over the real variables of the context from `checkQE_sound`, the
soundness of the checker for a `Statement`, applied to `cad`'s certificate: `P ↔ φ ↔ Holds … ↔
ψ.toKernel ↔ ψ ↔ R` through `toProp_iff_holds`, `checkQE_sound` and `QF.kernel_correct`. -/
elab "cad_sound" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let some (p, r) := (← expandLocal (← instantiateMVars (← goal.getType))).iff?
      | throwError "cad_sound: the goal is not an equivalence"
    let (rp, rr, ψE, ρ, checked) ← certified "cad_sound" p r
    let some hψ := rr.qfProof? | throwError "cad_sound: no quantifier-free proof"
    let mid ← mkAppM ``Iff.trans #[← mkAppM ``HexCADTheory.toProp_iff_holds #[rp.formula, ρ],
      ← mkAppM ``Iff.trans #[← mkAppM ``HexCADTheory.checkQE_sound #[checked, ρ],
        ← mkAppM ``Hex.RealFormula.QF.kernel_correct #[ψE, ρ]]]
    close "cad_sound" goal (← mkAppM ``Iff.trans #[← mkAppM ``Iff.symm #[mkApp rp.proof ρ],
      ← mkAppM ``Iff.trans #[mid, mkApp hψ ρ]])

/-- info: cad_formula: certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
example (a : ℝ) : rootGoal a := by cad_formula

/-- info: cad_formula: certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
example (a b : ℝ) : (∃ x : ℝ, x ^ 2 + a * x + b = 0) ↔ a ^ 2 - 4 * b ≥ 0 := by cad_formula

-- A sentence, over no free variable: `x = √2` is a root of `x² - 2`, so the left side is true.
/-- info: cad_formula: certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
example : sqrtTwoGoal := by cad_formula

-- A wrong answer has no certificate: at `a = 0` the left side holds with `y = 0` and `a > 0`
-- fails, so the elimination's outcome is not `certified`.
/-- error: cad_formula: no certificate -/
#guard_msgs in
example (a : ℝ) : rootWrongGoal a := by cad_formula

-- `checkQE_sound`: a typical elimination with one parameter, under Lazard's operator.
/-- info: cad_sound: certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
example (a : ℝ) : rootGoal a := by cad_sound

-- A sentence, `S.n = 0`, so the theorem is applied at the empty valuation.
/-- info: cad_sound: certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
example : sqrtTwoGoal := by cad_sound

-- Two parameters, over a factor `x * z + y` nullified at `x = y = 0`: a certificate under Lazard's
-- operator, with a Lazard evaluation in its fibre evidence.
/-- info: cad_sound: certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
example (x y : ℝ) : linearGoal x y := by cad_sound

-- An answer outside Lazard's projection factors (`a` does not divide the discriminant `a ^ 2 - 4`):
-- the run falls back to Collins', so this is `checkQE_sound` under the fallback operator. `z ^ 2 + a z + 1`
-- is nonnegative for every `z` exactly when its discriminant `a ^ 2 - 4` is at most `0`, that is
-- when `a ^ 2 (4 - a ^ 2) ≥ 0`.
/-- info: cad_sound: certified under Hex.CAD.Operator.collins -/
#guard_msgs in
example (a : ℝ) : outsideGoal a := by cad_sound

/-- error: cad_sound: no certificate -/
#guard_msgs in
example (a : ℝ) : rootWrongGoal a := by cad_sound

end FirstOrder

/-! `HexCADTheory.exists_isQF_realize_iff_of_checkQE`, the shape of Tau Ceti's
`exists_isQF_realize_iff`: a checked certificate for `φ` gives a quantifier-free formula of `ℒ`,
with no parameters from `ℝ`, equivalent to `φ` at every valuation. `cad_qf R` proves a goal
`∃ χ, χ.IsQF ∧ ∀ v, P v ↔ χ.Realize (Sum.elim id v)` from that theorem, applied to the certificate
of the elimination of `P` with the answer `R`, a function of the same valuation. -/

section ExistsQF

open Lean Meta Elab Tactic Hex Hex.RealFormula FirstOrder FirstOrder.Language
open scoped HexCADTheory

/-- The first-order language of ordered rings. -/
local notation "ℒ" => Language.ring.sum Language.order

/-- The witness of `exists_isQF_realize_iff_of_checkQE` for `φ`, read at a source `P` that `φ`
denotes at every valuation. -/
private theorem exists_qf_of {n : ℕ} {φ : Prenex n} {P : (Fin n → ℝ) → Prop}
    (hP : ∀ ρ, φ.toProp ρ ↔ P ρ)
    (h : ∃ χ : Formula ℒ (ℝ ⊕ Fin n), χ.IsQF ∧ ∀ v : Fin n → ℝ,
      (φ.formula.relabel Sum.inr).Realize (Sum.elim id v) ↔ χ.Realize (Sum.elim id v)) :
    ∃ χ : Formula ℒ (ℝ ⊕ Fin n), χ.IsQF ∧ ∀ v : Fin n → ℝ, P v ↔ χ.Realize (Sum.elim id v) := by
  obtain ⟨χ, hq, hχ⟩ := h
  refine ⟨χ, hq, fun v ↦ ?_⟩
  rw [← hP v, ← Prenex.realize_formula, ← hχ v, Formula.realize_relabel, Sum.elim_comp_inr]

/-- `e` with each application `v i` of the valuation `v` to a literal `i` replaced by `xs[i]`. -/
private meta def localize (v : Expr) (xs : Array Expr) (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun t => do
    if t.isApp && t.appFn! == v then
      if let some ⟨_, i⟩ ← getFinValue? t.appArg! then
        if h : i.val < xs.size then return .done xs[i.val]
    return .continue)

elab "cad_qf " r:term : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let some (_, body) := (← expandLocal (← instantiateMVars (← goal.getType))).app2? ``Exists
      | throwError "cad_qf: the goal is not an existential"
    lambdaTelescope body fun _ conj => do
    let some (_, all) := conj.and? | throwError "cad_qf: the goal is not `χ.IsQF ∧ ∀ v, …`"
    forallTelescope all fun vs iff => do
    let #[v] := vs | throwError "cad_qf: expected one valuation"
    let some (pv, _) := iff.iff? | throwError "cad_qf: expected `P v ↔ χ.Realize …`"
    let vT ← inferType v
    let some n ← evalNat vT.bindingDomain!.appArg! |>.run
      | throwError "cad_qf: the valuation's arity is not a literal"
    let rv ← Term.elabTerm r (some (← mkArrow vT (mkSort 0)))
    let rv ← expandLocal ((← instantiateMVars rv).beta #[v])
    let decls := (List.range n).toArray.map fun i =>
      ((`x).appendIndexAfter i, fun _ => pure (mkConst ``Real))
    withLocalDeclsD decls fun xs => do
      let p ← localize v xs pv
      let r ← localize v xs rv
      let (rp, _, _, _, checked) ← certified "cad_qf" p r
      let w ← mkAppM ``HexCADTheory.exists_isQF_realize_iff_of_checkQE #[checked]
      close "cad_qf" goal (← mkAppM ``exists_qf_of #[rp.proof, w])

-- A typical elimination with one parameter.
/-- info: cad_qf: certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
example : ∃ χ : Formula ℒ (ℝ ⊕ Fin 1), χ.IsQF ∧
    ∀ v : Fin 1 → ℝ, rootSource (v 0) ↔ χ.Realize (Sum.elim id v) := by
  cad_qf fun v ↦ rootAnswer (v 0)

-- A sentence: the valuation is over `Fin 0`.
/-- info: cad_qf: certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
example : ∃ χ : Formula ℒ (ℝ ⊕ Fin 0), χ.IsQF ∧
    ∀ v : Fin 0 → ℝ, sqrtTwoSource ↔ χ.Realize (Sum.elim id v) := by
  cad_qf fun _ ↦ trueAnswer

-- Two parameters, over the nullified factor `x * z + y`.
/-- info: cad_qf: certified under Hex.CAD.Operator.lazard -/
#guard_msgs in
example : ∃ χ : Formula ℒ (ℝ ⊕ Fin 2), χ.IsQF ∧
    ∀ v : Fin 2 → ℝ, linearSource (v 0) (v 1) ↔ χ.Realize (Sum.elim id v) := by
  cad_qf fun v ↦ linearAnswer (v 0) (v 1)

/-- error: cad_qf: no certificate -/
#guard_msgs in
example : ∃ χ : Formula ℒ (ℝ ⊕ Fin 1), χ.IsQF ∧
    ∀ v : Fin 1 → ℝ, rootSource (v 0) ↔ χ.Realize (Sum.elim id v) := by
  cad_qf fun v ↦ rootWrongAnswer (v 0)

end ExistsQF

/-! `cad` also compares every raw projection with `Hex.Reflect.denseLimit` before it is factored
(`Options.projectionSize`, `Projection.buildFromM`), since a projection can raise degrees far
above its input's. These cases run the compiled elimination with a small limit: a tactic run
needs `maxHeartbeats` of at least 10000 to reach a projection, which puts the limit at `10^7` or
more. Each pair pins both sides of the boundary: the largest raw projection polynomial has `M`
dense coefficients, so a limit of `M - 1` declines and `M` eliminates. -/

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

/-- The outcome of the compiled elimination of the sentence `qs. φ` under `op` with the
projection guard at `limit`: the answer and the operator that produced it, or the decline. -/
private meta def eliminateAt {n : Nat} (qs : Array Quantifier) (φ : QF n) (limit : Nat)
    (op : CAD.Operator := .collins) : Lean.Meta.MetaM Unit := do
  let opts : CAD.Options :=
    { operator := op, projectionSize := limit, projectionRemedy := Reflect.denseRemedy }
  match ← (CAD.qeRunEIO (← Reify.tickEIO "cad") 0 qs φ opts : EIO Lean.Exception _) with
  | .ok r =>
    let answer := match r.result.formula with | .tt => "true" | .ff => "false" | _ => "other"
    Lean.logInfo m!"eliminated: {answer} under {repr r.result.operator}"
  | .error e => Lean.logInfo m!"declined: {e}"

end ProjectionGuard

/--
info: declined: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 20, requested 21; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta eliminateAt #[.forallReal, .forallReal, .forallReal] (.not (chain 4 5)) 20

/-- info: eliminated: true under Hex.CAD.Operator.collins -/
#guard_msgs in
run_meta eliminateAt #[.forallReal, .forallReal, .forallReal] (.not (chain 4 5)) 21

/--
info: declined: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 6, requested 7; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta eliminateAt #[.existsReal, .existsReal] (quad 3) 6

/-- info: eliminated: true under Hex.CAD.Operator.collins -/
#guard_msgs in
run_meta eliminateAt #[.existsReal, .existsReal] (quad 3) 7

/--
info: declined: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 9, requested 10; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta eliminateAt #[.existsReal, .existsReal] (eis 3) 9

/-- info: eliminated: true under Hex.CAD.Operator.collins -/
#guard_msgs in
run_meta eliminateAt #[.existsReal, .existsReal] (eis 3) 10

/--
info: declined: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 18, requested 19; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta eliminateAt #[.forallReal, .forallReal, .forallReal, .forallReal] (.not (chain3 2 3 3)) 18

/-- info: eliminated: true under Hex.CAD.Operator.collins -/
#guard_msgs in
run_meta eliminateAt #[.forallReal, .forallReal, .forallReal, .forallReal] (.not (chain3 2 3 3)) 19

/--
info: declined: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 6, requested 7; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta eliminateAt #[.existsReal, .existsReal] (quad 3) 6 .mcCallum

/-- info: eliminated: true under Hex.CAD.Operator.mcCallum -/
#guard_msgs in
run_meta eliminateAt #[.existsReal, .existsReal] (quad 3) 7 .mcCallum

/--
info: declined: projection coefficients (uninterruptible-evaluation guard) exceeded: limit 6, requested 7; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
run_meta eliminateAt #[.existsReal, .existsReal] (quad 3) 6 .lazard

/-- info: eliminated: true under Hex.CAD.Operator.lazard -/
#guard_msgs in
run_meta eliminateAt #[.existsReal, .existsReal] (quad 3) 7 .lazard

-- The tactic sets the guard to `Hex.Reflect.denseLimit` of the current `maxHeartbeats`, far above
-- the largest projection of this chain (`M = 7`), and decides it.
example : ∀ z y x : ℝ, x - z ^ 2 = 0 → y - x ^ 3 = 0 → 0 < y + 1 := by cad

/-! `cad` runs under the heartbeat limit: the compiled elimination ticks `Core.checkSystem`
between its steps. This goal decides in about 1.3 s at the default limit; with a budget of 2000
`cad` stops with the deterministic timeout at `cad`, which is what the check observes, not the
stage the run reached. -/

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
example : hugeGoal := by unfold hugeGoal; cad

/--
error: cad: dense coefficients (uninterruptible-evaluation guard) exceeded: limit 200000000, requested 10000000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
set_option maxHeartbeats 0 in
example : hugeGoal := by unfold hugeGoal; cad

-- The limit follows `maxHeartbeats`: at 2000 (2·10⁶ in Core's units) the input `x ^ 2000000 + y`,
-- with `2·10⁶ + 1` dense coefficients in `x`, declines. One degree less is within the limit and
-- stops at the heartbeat limit instead; the check matches any timeout and does not show which
-- stage the run reached.
/--
error: cad: dense coefficients (uninterruptible-evaluation guard) exceeded: limit 2000000, requested 2000001; the limit is `maxHeartbeats` * 1000, so a larger `maxHeartbeats` raises it; `maxHeartbeats 0` counts as 200000, so a larger limit needs a value above 200000
-/
#guard_msgs in
set_option maxHeartbeats 2000 in
example : ∃ x y : ℝ, x ^ 2000000 + y < 0 := by cad

/-- error: (deterministic) timeout -/
#guard_msgs (substring := true) in
set_option maxHeartbeats 2000 in
example : ∃ x y : ℝ, x ^ 1999999 + y < 0 := by cad

example : ∃ x y : ℝ, x ^ 3 + y < 0 := by cad

/-! The theorem surface of `HexCADTheory/SPEC/hex-cad-theory.md`: the checker soundness theorems,
the first-order forms, and the per-operator level soundness and lemmas they are proved from. -/

/-- info: 'HexCADTheory.checkQE_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.checkQE_sound

/-- info: 'HexCADTheory.checkQE_sound_prenex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.checkQE_sound_prenex

/-- info: 'HexCADTheory.checkQE_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.checkQE_formula

/-- info: 'HexCADTheory.exists_isQF_realize_iff_of_checkQE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.exists_isQF_realize_iff_of_checkQE

/-- info: 'HexCADTheory.checkQE_sound_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.checkQE_sound_of

/-- info: 'HexCADTheory.checkCover_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.checkCover_sound

/-- info: 'HexCADTheory.levelSound_collins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.levelSound_collins

/-- info: 'HexCADTheory.levelSound_mcCallum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.levelSound_mcCallum

/-- info: 'HexCADTheory.levelSound_lazard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.levelSound_lazard

/-- info: 'HexCADTheory.toProp_iff_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.toProp_iff_holds

/-- info: 'HexCADTheory.sampleIn_of_linked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.sampleIn_of_linked

/-- info: 'HexCADTheory.lazardOf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.lazardOf_sound

/-- info: 'HexCADTheory.lazardFibre_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.lazardFibre_eq

/-- info: 'HexCADTheory.LazardDelineation.isStackCell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HexCADTheory.LazardDelineation.isStackCell

/-- info: 'Hex.RealFormula.Prenex.realize_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealFormula.Prenex.realize_formula

/-- info: 'Hex.RealFormula.QF.realize_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealFormula.QF.realize_formula
