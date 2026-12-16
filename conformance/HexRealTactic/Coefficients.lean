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

/-- error: rcf: no method proved the goal.
rcf: not applicable: it needs exactly one quantified real variable, and the goal has 2
psatz: not applicable: the goal is not polynomial: it contains Real.pi
virtual_subst: not applicable: the goal is not polynomial: it contains Real.pi
nra: not applicable: the goal is not polynomial: it contains Real.pi
cad: not applicable: the goal is not polynomial: it contains Real.pi
purified: ρ₁ := Real.pi (opaque terms generalized)
virtual_subst after purification: could not decide: the formula it read from the purified goal is false, which does not decide the goal
nra after purification: could not decide: the formula it read from the purified goal is false, which does not decide the goal
cad after purification: could not decide: the formula it read from the purified goal is false, which does not decide the goal -/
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

/-- error: rcf: the goal is false, so no other method was tried.
rcf: failed: rcf: the closed comparison is false: it proves √2 + √3 < √10 -/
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
rcf: failed: rcf: could not decide the goal: without the hypotheses it did not use, the universal sentence is false on the sole open cell at dyadic sample 0. The goal may hold under them. Not used:
g : 0 < a
  the univariate method reads only the goal and one coefficient alias of each of its variables
psatz: not allowed by `methods`
virtual_subst: not allowed by `methods`
nra: not allowed by `methods`
cad: not allowed by `methods`
-/
#guard_msgs in
example (a : ℝ) (h : a = 2) (g : 0 < a) : a > 3 := by rcf (methods := [.rcf])

-- The method reads the first alias of `a`, so a second one is unused.
/--
error: rcf: no method proved the goal.
rcf: failed: rcf: could not decide the goal: without the hypotheses it did not use, the universal sentence is false on the sole open cell at dyadic sample 0. The goal may hold under them. Not used:
k : a = 4
  the univariate method reads only the goal and one coefficient alias of each of its variables
psatz: not allowed by `methods`
virtual_subst: not allowed by `methods`
nra: not allowed by `methods`
cad: not allowed by `methods`
-/
#guard_msgs in
example (a : ℝ) (h : a = 2) (k : a = 4) : a > 3 := by rcf (methods := [.rcf])

/-- A closed comparison behind a name that takes a variable. -/
private abbrev SumBelow (_ : ℝ) : Prop := √10 < √2 + √3

-- A separated comparison is closed, so it reads no alias.
/--
error: rcf: no method proved the goal.
rcf: failed: rcf: could not decide the goal: without the hypotheses it did not use, the closed comparison is false: it proves √2 + √3 < √10. The goal may hold under them. Not used:
h : a = 2
  the univariate method reads only the goal and one coefficient alias of each of its variables
psatz: not allowed by `methods`
virtual_subst: not allowed by `methods`
nra: not allowed by `methods`
cad: not allowed by `methods`
-/
#guard_msgs in
example (a : ℝ) (h : a = 2) : SumBelow a := by rcf (methods := [.rcf])

/-- `ℝ` behind a name that takes a variable. -/
private abbrev RealAt (_ : ℝ) : Type := ℝ

-- A variable only in a binder type is not read as a coefficient, so its alias is unused.
/--
error: rcf: no method proved the goal.
rcf: failed: rcf: could not decide the goal: without the hypotheses it did not use, the universal sentence is false on the sole open cell at dyadic sample 0. The goal may hold under them. Not used:
h : a = 2
  the univariate method reads only the goal and one coefficient alias of each of its variables
psatz: not allowed by `methods`
virtual_subst: not allowed by `methods`
nra: not allowed by `methods`
cad: not allowed by `methods`
-/
#guard_msgs in
example (a : ℝ) (h : a = 2) : ∀ _ : RealAt a, False := by rcf (methods := [.rcf])

/--
error: rcf: no method proved the goal.
rcf: failed: rcf: the universal sentence is false on the sole open cell at dyadic sample 0
psatz: not allowed by `methods`
virtual_subst: not allowed by `methods`
nra: not allowed by `methods`
cad: not allowed by `methods`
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
error: rcf: the goal is false, so no other method was tried.
rcf: failed: rcf: the closed comparison is false: it proves √2 ^ 3 < √10
-/
#guard_msgs in
example : Real.sqrt 10 < Real.sqrt 2 ^ (3 : Count) := by rcf

private def Exponent := ℕ
private instance : OfNat Exponent n := inferInstanceAs (OfNat ℕ n)
private instance : HPow ℝ Exponent ℝ := inferInstanceAs (HPow ℝ ℕ ℝ)

/--
error: rcf: no method proved the goal.
rcf: failed: rcf: symbolic or non-rational coefficient
  √2 ^ 3
psatz: not allowed by `methods`
virtual_subst: not allowed by `methods`
nra: not allowed by `methods`
cad: not allowed by `methods`
-/
#guard_msgs in
example : ∀ x : ℝ, x ^ 2 + Real.sqrt 2 ^ (3 : Exponent) > 0 := by rcf (methods := [.rcf])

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

section

/-! `Wide`'s numeral `3` is `65`, so its index is not read as the exponent. The instance is
local: under reducible unfolding it would also serve `(3 : ℕ)`. -/
private abbrev Wide := ℕ
private def wideThree : OfNat Wide 3 := ⟨(65 : ℕ)⟩
attribute [local instance high] wideThree

/--
error: rcf: no method proved the goal.
rcf: failed: rcf: symbolic or non-rational coefficient
  √2 ^ 3
psatz: not allowed by `methods`
virtual_subst: not allowed by `methods`
nra: not allowed by `methods`
cad: not allowed by `methods`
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

/-- info: 'Hex.RealTactic.Coefficients.sqrt_two_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_two_lt

/-- info: 'Hex.RealTactic.Coefficients.sqrt_sum_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sqrt_sum_lt

/-- info: 'Hex.RealTactic.Coefficients.pi_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pi_square

end Hex.RealTactic.Coefficients
