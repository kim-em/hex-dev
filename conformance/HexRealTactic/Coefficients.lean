/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealTactic
public import HexRealCoefficients.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

public section

/-! The `rcf` front-end on goals with closed real coefficients. The univariate method reads them,
through the handlers of `HexRealCoefficients.Basic`; the polynomial methods see them only after
purification, as variables. -/

namespace Hex.RealTactic.Coefficients

open Hex.RCF.RealCoefficients Hex.OrderedFn.Oracle

set_option rcf.times false

example : ∀ x : ℝ, x ^ 2 + Real.sqrt 2 > 0 := by rcf
example : ∀ x : ℝ, (x - Real.sqrt 2) ^ 2 ≥ 0 := by rcf

/-- A caller-supplied enclosure of `π`, as in `conformance/HexRCF/NamedConstants.lean`. -/
@[expose] def piBounds (_ : Rat) : Bounds := ⟨3, mkRat 63 20, by norm_num⟩

@[rcf_constant, expose] def piRegistration : Registration Real.pi where
  version := 1
  approximation := piBounds
  containment δ _ := by
    norm_num [Contains, piBounds]
    constructor
    · exact Real.pi_gt_three.le
    · linarith [Real.pi_lt_d2]

public theorem pi_square : ∀ x : ℝ, x ^ 2 > Real.pi - 4 := by rcf
example : ∀ x : ℝ, x ^ 2 + 1 / (4 - Real.pi) > 0 := by rcf

/--
error: rcf: no method proved the goal.
  univariate     not applicable: it needs exactly one quantified real variable, and the goal has 2
  psatz          not applicable: the goal is not polynomial: it contains Real.pi
  virtual_subst  not applicable: the goal is not polynomial: it contains Real.pi
  nra            not applicable: the goal is not polynomial: it contains Real.pi
  cad            not applicable: the goal is not polynomial: it contains Real.pi
After purification (ρ₁ := Real.pi (opaque terms generalized)):
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  the formula it read from the purified goal is false, which does not decide the goal
  nra            the formula it read from the purified goal is false, which does not decide the goal
  cad            the formula it read from the purified goal is false, which does not decide the goal
Try: state what the proof needs about the purified terms as hypotheses, with `have`, and run `rcf` again without hints: the methods then use them, purified with the goal.
-/
#guard_msgs in
example : ∀ x y : ℝ, x * Real.pi + y ^ 2 + 4 > 0 := by rcf

/-! Closed goals reach the univariate method under a dummy quantifier. -/

public theorem sqrt_two_lt : √2 < 1.4143 := by rcf
example : (1 + √5) / 2 < 2 := by rcf
example : ((1 + √5) / 2) ^ 2 = (1 + √5) / 2 + 1 := by rcf
example : 3 < Real.pi := by rcf

/-! A closed comparison of two coordinates is separated by a rational, here `3.151`, so that
each side is decided alone instead of in their common field of degree 8. -/

public theorem sqrt_sum_lt : √2 + √3 < √10 := by rcf
example : √10 ≥ √2 + √3 := by rcf
example : √10 ≠ √2 + √3 := by rcf

-- `(separate := false)` keeps the closed-goal rule and turns separation off (hex-real-tactic
-- § Options, lines 62–64). The verdict `the closed comparison is false: it proves …` comes only
-- from separation (§ Purification, lines 669–671). Each goal below is false, since
-- `(√2 + √3)² = 5 + 2√6 < 10`. By default separation refutes it with that verdict; with separation
-- off it goes whole to the univariate method, whose false verdict still ends dispatch (§ Dispatch,
-- line 445), and the separation verdict is absent.
open Lean Elab Command in
run_cmd do
  let messages (cmd : TSyntax `command) : CommandElabM (List String) := do
    let saved ← get
    elabCommand cmd
    let texts ← (← get).messages.toList.mapM fun m => m.toString
    set saved
    return texts
  let header := "rcf: the goal is false, so no further method was tried."
  let separated := "the closed comparison is false"
  let cases : List (TSyntax `command × TSyntax `command) := [
    (← `(command| example : √10 < √2 + √3 := by rcf),
     ← `(command| example : √10 < √2 + √3 := by rcf (separate := false))),
    (← `(command| example : √10 ≤ √2 + √3 := by rcf),
     ← `(command| example : √10 ≤ √2 + √3 := by rcf (separate := false))),
    (← `(command| example : √2 + √3 > √10 := by rcf),
     ← `(command| example : √2 + √3 > √10 := by rcf (separate := false)))]
  for (byDefault, unseparated) in cases do
    let d ← messages byDefault
    unless d.any (·.contains separated) do throwError "default did not separate: {d}"
    let u ← messages unseparated
    unless u.any (·.contains header) do throwError "no false verdict ending dispatch: {u}"
    if u.any (·.contains separated) then throwError "separation ran: {u}"

-- On a proved goal the path is visible in the proof: separation closes the comparison from its two
-- halves with `Purify.Standard.lt_trans` (§ Purification, lines 666–667), which the proof of the
-- same goal with `(separate := false)` does not use.
-- Under `maxHeartbeats 50000` (§ Purification): the whole comparison, unseparated, fits this
-- budget, and heartbeats are deterministic, so this pins the SPEC's figure.
set_option maxHeartbeats 50000 in
private theorem sqrt_sum_lt_whole : √2 + √3 < √10 := by rcf (separate := false)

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

#guard_msgs in
run_meta do
  unless ← proofUses ``sqrt_sum_lt ``Hex.RealTactic.Purify.Standard.lt_trans do
    throwError "the default proof is not separated"
  if ← proofUses ``sqrt_sum_lt_whole ``Hex.RealTactic.Purify.Standard.lt_trans then
    throwError "the proof with separate := false is separated"

/--
error: rcf: the goal is false, so no further method was tried.
  univariate  the closed comparison is false: it proves √2 + √3 < √10
-/
#guard_msgs in
example : √10 < √2 + √3 := by rcf

-- With a hypothesis the false verdict does not decide the goal, and the other methods run.
example (h : (1 : ℝ) = 2) : √10 < √2 + √3 := by rcf

/-! After purification `√2` is a variable `ρ` with `0 ≤ ρ` and `ρ ^ 2 = 2`. -/

example (x : ℝ) (h : x = Real.sqrt 2) : x ^ 2 = 2 := by rcf
example (x : ℝ) (h : x ^ 2 = 2) (hx : 0 < x) : x = Real.sqrt 2 := by rcf

/-! A goal without quantifiers whose variables equal closed coefficients goes to the univariate
method under a dummy quantifier. -/

example (a : ℝ) (h : a = 2) : a < 3 := by rcf (methods := [.rcf])
example (a : ℝ) (h : a = Real.sqrt 2 + 1) : a * a < 6 := by rcf (methods := [.rcf])

-- The alias is used, so a false verdict lists only the other hypotheses as unused, and with
-- no other hypothesis the verdict is the method's own. The sentence is the goal under the dummy
-- quantifier.
/--
error: rcf: no method proved the goal.
  univariate  could not decide the goal: without the hypotheses it did not use, the universal sentence is false on the sole open cell at dyadic sample 0. The goal may hold under them. Not used:
              g : 0 < a
                the univariate method reads only the goal and one coefficient alias of each of its variables
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example (a : ℝ) (h : a = 2) (g : 0 < a) : a > 3 := by rcf (methods := [.rcf])

-- The method reads the first alias of `a`, so a second one is unused.
/--
error: rcf: no method proved the goal.
  univariate  could not decide the goal: without the hypotheses it did not use, the universal sentence is false on the sole open cell at dyadic sample 0. The goal may hold under them. Not used:
              k : a = 4
                the univariate method reads only the goal and one coefficient alias of each of its variables
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example (a : ℝ) (h : a = 2) (k : a = 4) : a > 3 := by rcf (methods := [.rcf])

/-- A closed comparison behind a name that takes a variable. -/
private abbrev SumBelow (_ : ℝ) : Prop := √10 < √2 + √3

-- A separated comparison is closed, so it reads no alias.
/--
error: rcf: no method proved the goal.
  univariate  could not decide the goal: without the hypotheses it did not use, the closed comparison is false: it proves √2 + √3 < √10. The goal may hold under them. Not used:
              h : a = 2
                the univariate method reads only the goal and one coefficient alias of each of its variables
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example (a : ℝ) (h : a = 2) : SumBelow a := by rcf (methods := [.rcf])

/-- `ℝ` behind a name that takes a variable. -/
private abbrev RealAt (_ : ℝ) : Type := ℝ

-- A variable only in a binder type is not read as a coefficient, so its alias is unused.
/--
error: rcf: no method proved the goal.
  univariate  could not decide the goal: without the hypotheses it did not use, the universal sentence is false on the sole open cell at dyadic sample 0. The goal may hold under them. Not used:
              h : a = 2
                the univariate method reads only the goal and one coefficient alias of each of its variables
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example (a : ℝ) (h : a = 2) : ∀ _ : RealAt a, False := by rcf (methods := [.rcf])

/--
error: rcf: no method proved the goal.
  univariate  the universal sentence is false on the sole open cell at dyadic sample 0
  not allowed by `methods`: psatz, virtual_subst, nra, cad
The goal may be false: univariate reports a false verdict under the hypotheses it reads. With hypotheses or hints, `rcf` does not take one method's false verdict as final.
-/
#guard_msgs in
example (a : ℝ) (h : a = 2) : a > 3 := by rcf (methods := [.rcf])

/-! A natural exponent is read when its type is `ℕ` up to reducible unfolding: `Count` is
admitted, while `Exponent`, an ordinary `def` equal to `ℕ`, is not unfolded and its power is declined. -/

private abbrev Count := ℕ

example : ∀ x : ℝ, x ^ 2 + Real.sqrt 2 ^ (3 : Count) > 0 := by rcf (methods := [.rcf])
example : Real.sqrt 2 ^ (3 : Count) < 3 := by rcf (methods := [.rcf])
example : Real.sqrt 2 ^ (3 : Count) < Real.sqrt 10 := by rcf

/--
error: rcf: the goal is false, so no further method was tried.
  univariate  the closed comparison is false: it proves √2 ^ 3 < √10
-/
#guard_msgs in
example : Real.sqrt 10 < Real.sqrt 2 ^ (3 : Count) := by rcf

private def Exponent := ℕ
private instance : OfNat Exponent n := inferInstanceAs (OfNat ℕ n)
private instance : HPow ℝ Exponent ℝ := inferInstanceAs (HPow ℝ ℕ ℝ)

/--
error: rcf: no method proved the goal.
  univariate  symbolic or non-rational coefficient
                √2 ^ 3
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.sqrt 2 ^ (3 : Exponent) > 0 := by rcf (methods := [.rcf])

/-! A real exponent is read when its type is `ℝ` up to reducible unfolding, by the same rule:
the root `2 ^ (1 / 2 : RealExponent)` is admitted as `√2`. -/

private abbrev RealExponent := ℝ

example : ∀ x : ℝ, x ^ 2 + (2 : ℝ) ^ (1 / 2 : RealExponent) > 0 := by rcf (methods := [.rcf])
example : (2 : ℝ) ^ (1 / 2 : RealExponent) < 3 / 2 := by rcf (methods := [.rcf])
example : (2 : ℝ) ^ (1 / 2 : RealExponent) < Real.sqrt 3 := by rcf

open Lean Meta Elab in
/-- Elaborate a term. -/
private meta def elabRead (stx : Term) : MetaM Expr := Term.TermElabM.run' do
  let e ← Term.elabTerm stx none
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

open Lean in
run_meta do
  unless (← natExponent? (← elabRead (← `((3 : Count))))) == some 3 do
    throwError "`(3 : Count)` is not read as the exponent 3"

open Lean Meta in
run_meta do
  let power ← elabRead (← `((2 : ℝ) ^ (1 / 2 : RealExponent)))
  let exponent := power.getAppArgs[5]!
  unless (← inferType exponent).isConstOf ``RealExponent do
    throwError "the exponent of `2 ^ (1 / 2 : RealExponent)` is not typed by the alias"
  unless ← isRealExponent exponent do
    throwError "`(1 / 2 : RealExponent)` is not read as a real exponent"
  unless ← RationalRoot.isNotation power do
    throwError "`2 ^ (1 / 2 : RealExponent)` is not read as root notation"

section

/-! `Wide`'s numeral `3` is `65`, so its index is not read as the exponent. The instance is
local: under reducible unfolding it would also serve `(3 : ℕ)`. -/
private abbrev Wide := ℕ
private def wideThree : OfNat Wide 3 := ⟨(65 : ℕ)⟩
attribute [local instance high] wideThree

/--
error: rcf: no method proved the goal.
  univariate  symbolic or non-rational coefficient
                √2 ^ 3
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.sqrt 2 ^ (3 : Wide) > 0 := by rcf (methods := [.rcf])

open Lean in
run_meta do
  unless (← natExponent? (← elabRead (← `((3 : Wide))))) == none do
    throwError "`(3 : Wide)` is read as an exponent"

end

/-! Comparison collection expands a natural power only under the standard power instance:
`√2 ^ 2 - 2` is zero over `Count`, but not under `oddPow`, whose power is `π`. -/

/-- The polynomial `x - 2` of one coordinate. -/
private meta def minusTwo : List (List Nat × Rat) := [([1], 1), ([0], -2)]

open Lean in
run_meta do
  let count ← elabRead (← `(Real.sqrt 2 ^ (2 : Count)))
  unless ← Relations.zero? #[] #[count] #[minusTwo] do
    throwError "`√2 ^ (2 : Count) - 2` is not collected as zero"

private abbrev Skew := ℕ
/-- A power instance that is never registered, so the check cannot rebuild a power with it. -/
private noncomputable def oddPow : HPow ℝ Skew ℝ := ⟨fun _ _ => Real.pi⟩

open Lean in
run_meta do
  let odd ← elabRead (← `(@HPow.hPow ℝ Skew ℝ oddPow (Real.sqrt 2) (2 : Skew)))
  if ← Relations.zero? #[] #[odd] #[minusTwo] then
    throwError "a nonstandard power instance is expanded"

/-! A closed divisor equal to zero. Only the univariate method refuses it, in the cast
rational, real-algebraic and supplied-bound components alike. The later methods run under Lean's
total division, `q / 0 = 0`, directly or after purification, and the refusal is reported only
when every method fails. -/

example : ∀ x : ℝ, x ^ 2 + ((1 / 0 : ℚ) : ℝ) ≥ 0 := by rcf
example : ∀ x : ℝ, x ^ 2 + 1 / (0 : ℝ) ≥ 0 := by rcf
example : ∀ x : ℝ, x ^ 2 + 1 / (1 - 1 : ℝ) ≥ 0 := by rcf
example : ∀ x : ℝ, x ^ 2 + (0 : ℝ)⁻¹ ≥ 0 := by rcf
example : ∀ x : ℝ, x ^ 2 + x / (1 - 1) ≥ 0 := by rcf
example : ∀ x : ℝ, x ^ 2 + Real.sqrt (2 + 0 / (1 - 1)) > 0 := by rcf
example : ∀ x : ℝ, x + (0 : ℝ)⁻¹ + Real.sqrt 2 > x := by rcf
example : ∀ x : ℝ, x ^ 2 + 0 * (1 / (0 : ℝ)) ≥ 0 := by rcf
example : ∀ x : ℝ, x ^ 2 + 1 / ((1 / 0 : ℚ) : ℝ) ≥ 0 := by rcf
example : ∀ x : ℝ, x ^ 2 + 1 / (Real.pi - Real.pi) ≥ 0 := by rcf

/--
error: rcf: no method proved the goal.
  univariate  original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + ((1 / 0 : ℚ) : ℝ) ≥ 0 := by rcf (methods := [.rcf])

/--
error: rcf: no method proved the goal.
  univariate  original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / (0 : ℝ) ≥ 0 := by rcf (methods := [.rcf])

/--
error: rcf: no method proved the goal.
  univariate  original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / (1 - 1 : ℝ) ≥ 0 := by rcf (methods := [.rcf])

/--
error: rcf: no method proved the goal.
  univariate  original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + (0 : ℝ)⁻¹ ≥ 0 := by rcf (methods := [.rcf])

/--
error: rcf: no method proved the goal.
  univariate  original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + x / (1 - 1) ≥ 0 := by rcf (methods := [.rcf])

/--
error: rcf: no method proved the goal.
  univariate  original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.sqrt (2 + 0 / (1 - 1)) > 0 := by rcf (methods := [.rcf])

/--
error: rcf: no method proved the goal.
  univariate  original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example : ∀ x : ℝ, x + (0 : ℝ)⁻¹ + Real.sqrt 2 > x := by rcf (methods := [.rcf])

/--
error: rcf: no method proved the goal.
  univariate  original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 0 * (1 / (0 : ℝ)) ≥ 0 := by rcf (methods := [.rcf])

/--
error: rcf: no method proved the goal.
  univariate  original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / ((1 / 0 : ℚ) : ℝ) ≥ 0 := by rcf (methods := [.rcf])

/--
error: rcf: no method proved the goal.
  univariate  original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / (Real.pi - Real.pi) ≥ 0 := by rcf (methods := [.rcf])

-- `1 / (1 / (π - π))` is `0` under total division, so this goal is false. The univariate
-- refusal is final: it is no retryable failure to separate the divisor from zero.
/--
error: rcf: no method proved the goal.
  univariate     original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf
  psatz          not applicable: the goal is not polynomial: it contains Real.pi
  virtual_subst  not applicable: the goal is not polynomial: it contains Real.pi
  nra            not applicable: the goal is not polynomial: it contains Real.pi
  cad            not applicable: the goal is not polynomial: it contains Real.pi
After purification (ρ₁ := Real.pi, ρ₂ := 1 / (ρ₁ - ρ₁), ρ₃ := 1 / ρ₂ (opaque terms generalized)):
  psatz          work units exceeded: limit 40000000; no Positivstellensatz certificate
  virtual_subst  branch ρ₁ - ρ₁ = 0, ρ₂ = 0 (3 of 4 branches proved before it): the formula it read from the purified goal is false, which does not decide the goal
  nra            branch ρ₁ - ρ₁ = 0, ρ₂ = 0 (3 of 4 branches proved before it): the formula it read from the purified goal is false, which does not decide the goal
  cad            branch ρ₁ - ρ₁ = 0, ρ₂ = 0 (3 of 4 branches proved before it): the formula it read from the purified goal is false, which does not decide the goal
Try: state what the proof needs about the purified terms as hypotheses, with `have`, and run `rcf` again without hints: the methods then use them, purified with the goal.
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + 1 / (1 / (Real.pi - Real.pi)) > 0 := by rcf

-- Plain `rcf` proves these after the univariate refusal, as before it: purification reads the
-- zero divisor as a variable (`ρ₁ := 0⁻¹`, `ρ₁ := 1 / 0`), under total division.
example : ∀ x : ℝ, x + 1 / (0 : ℝ) + Real.sqrt 2 > x := by rcf

-- When no method proves the goal, the univariate row is the zero-divisor refusal with its hint.
/--
error: rcf: no method proved the goal.
  univariate     original closed divisor is zero; rewrite it with `div_zero` or `inv_zero` (Lean's x / 0 = 0) before calling rcf
  psatz          not applicable: the goal is not polynomial: it contains √2
  virtual_subst  not applicable: the goal is not polynomial: it contains √2
  nra            not applicable: the goal is not polynomial: it contains √2
  cad            not applicable: the goal is not polynomial: it contains √2
After purification (ρ₁ := 0⁻¹, ρ₂ := √2):
  psatz          ladder exhausted at (k, D) = (4, 4); no Positivstellensatz certificate
  virtual_subst  branch 0 = 0 (1 of 2 branches proved before it): the formula it read from the purified goal is false, which does not decide the goal
  nra            branch 0 = 0 (1 of 2 branches proved before it): the formula it read from the purified goal is false, which does not decide the goal
  cad            branch 0 = 0 (1 of 2 branches proved before it): the formula it read from the purified goal is false, which does not decide the goal
Try: state what the proof needs about the purified terms as hypotheses, with `have`, and run `rcf` again without hints: the methods then use them, purified with the goal.
-/
#guard_msgs in
example : ∀ x : ℝ, x + (0 : ℝ)⁻¹ + Real.sqrt 2 < x := by rcf

/-! A divisor that is a rational literal has its guard decided exactly, even when a provider is
registered for the literal with bounds that do not separate it from zero; the rewrite into
polynomial relations keeps the division by a registered literal. A root of a rational is no
rational literal. -/

/-- Bounds for `7` that do not separate it from zero. -/
@[expose] def sevenBounds (_ : Rat) : Bounds := ⟨0, 8, by norm_num⟩

@[rcf_constant, expose] def sevenRegistration : Registration (7 : ℝ) where
  version := 1
  approximation := sevenBounds
  containment _ _ := by norm_num [Contains, sevenBounds]

example : ∀ x : ℝ, x ^ 2 + Real.pi / 7 > 0 := by rcf (methods := [.rcf])
example : ∀ x : ℝ, x ^ 2 + Real.pi * (1 / (7 : ℝ)) > 0 := by rcf (methods := [.rcf])
example : ∀ x : ℝ, x ^ 2 + 1 / (7 : ℝ) > 0 := by rcf (methods := [.rcf])
example : ∀ x : ℝ, x ^ 2 + Real.pi / 7 > 0 := by rcf
example : ∀ x : ℝ, x ^ 2 + 1 / Real.sqrt 4 > 0 := by rcf (methods := [.rcf])

-- The collector folds `-(1 / 7) + 1 / 7` to zero, except when `7` is registered: then the
-- divisions below the negation and the sum are kept.
open Lean in
run_meta do
  let e ← elabRead (← `(-(1 / (7 : ℝ)) + 1 / 7))
  let entries := #[(``sevenRegistration, ← elabRead (← `((7 : ℝ))))]
  unless ← Relations.zero? #[] #[e] #[[([1], 1)]] (formal := true) do
    throwError "`-(1 / 7) + 1 / 7` is not collected as zero"
  if ← Relations.zero? entries #[e] #[[([1], 1)]] (formal := true) then
    throwError "a division by the registered `7` is folded"

/-- info: 'Hex.RealTactic.Coefficients.sqrt_two_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_two_lt

/-- info: 'Hex.RealTactic.Coefficients.sqrt_sum_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_sum_lt

/-- info: 'Hex.RealTactic.Coefficients.pi_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pi_square

/-! A refutation sample of more than 4096 bits is shown by approximate leading digits and its bit
length: the decimal conversion of this `2 ^ 21`-bit sample is quadratic, takes minutes and does
not poll. -/

/--
error: rcf: the goal is false, so no further method was tried.
  univariate  the universal sentence is false on the open cell at dyadic sample ≈ -9.0886e631305 (2097154-bit integer)
-/
#guard_msgs in
example : ∀ x : ℝ, x + Real.sqrt ((Real.sqrt 4 ^ 256) ^ 256) ^ 64 ≥ 0 := by
  rcf (methods := [.rcf])

-- A rejected non-dyadic endpoint is abbreviated the same way.
/--
error: rcf: no method proved the goal.
  univariate  bounded endpoints must be dyadic rationals. Got ≈ 4.5443e631305 (2097154-bit numerator, 2-bit denominator)
  not allowed by `methods`: psatz, virtual_subst, nra, cad
-/
#guard_msgs in
example : ∀ x : ℝ, x ∈ Set.Ioc (0 : ℝ) (Real.sqrt ((Real.sqrt 4 ^ 256) ^ 256) ^ 64 + 1 / 3) →
    x > 0 := by
  rcf (methods := [.rcf])

-- So are the endpoints of a root cell.
/--
error: rcf: the goal is false, so no further method was tried.
  univariate  the universal sentence is false on the root cell isolated in (≈ -9.0886e631305 (2097154-bit integer), ≈ 9.0886e631305 (2097154-bit integer)]
-/
#guard_msgs in
example : ∀ x : ℝ, x ≠ Real.sqrt ((Real.sqrt 4 ^ 256) ^ 256) ^ 64 := by
  rcf (methods := [.rcf])

/-! A false verdict of the fixed-field method is reported only once the kernel has checked its
refutation; the front-end then classes it as a verdict and ends dispatch. Single generator: -/

/--
error: rcf: the goal is false, so no further method was tried.
  univariate  the universal sentence is false on the prepared cells
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 < Real.sqrt 2 := by rcf

-- A common field of two generators.
/--
error: rcf: the goal is false, so no further method was tried.
  univariate  the existential sentence is false on the prepared cells
-/
#guard_msgs in
example : ∃ x : ℝ, x ^ 2 + Real.sqrt 3 - Real.sqrt 2 < 0 := by rcf

end Hex.RealTactic.Coefficients
