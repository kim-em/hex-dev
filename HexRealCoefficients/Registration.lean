/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexOrderedFnTheory.Oracle
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public meta import Lean
public meta import Lean.Meta.Sym.ExprPtr
public meta import HexRCF.Reify
public meta import HexReflect.Budget
public meta import HexRealCoefficients.EvalGuard

public section
/-! A `Registration` supplies rational enclosures for one closed real subject.
`Contains.sqrt` and `Contains.rpow` transport bounds to square roots and to
reciprocal real powers. `entries` validates the
full registry. `matching` finds providers in the input expressions and
`used` validates that subset, rejecting duplicate subjects. `exactSyntax`
and `deferExact` help choose the exact algebraic handler. -/

namespace Hex.RCF.RealCoefficients

open Hex.OrderedFn.Oracle

/-- Rational bounds for a square root from bounds for its radicand. The side
conditions are decidable rational facts. -/
theorem Contains.sqrt {a : Bounds} {x : ℝ} (h : Contains a x) (b : Bounds)
    (lower : b.lower ≤ 0 ∨ b.lower * b.lower ≤ a.lower)
    (upper : 0 ≤ b.upper ∧ a.upper ≤ b.upper * b.upper) :
    Contains b (Real.sqrt x) := by
  obtain ⟨hlo, hhi⟩ := h
  constructor
  · rcases lower with hl | hl
    · exact le_trans (by exact_mod_cast hl) (Real.sqrt_nonneg x)
    · rcases le_or_gt (b.lower : ℝ) 0 with h0 | h0
      · exact le_trans h0 (Real.sqrt_nonneg x)
      · have hsq : (b.lower : ℝ) ^ 2 ≤ x :=
          calc (b.lower : ℝ) ^ 2 = ((b.lower * b.lower : ℚ) : ℝ) := by push_cast; ring
            _ ≤ a.lower := by exact_mod_cast hl
            _ ≤ x := hlo
        rw [Real.le_sqrt h0.le (le_trans (sq_nonneg _) hsq)]
        exact hsq
  · rw [Real.sqrt_le_iff]
    refine ⟨by exact_mod_cast upper.1, le_trans hhi ?_⟩
    calc (a.upper : ℝ) ≤ ((b.upper * b.upper : ℚ) : ℝ) := by exact_mod_cast upper.2
      _ = (b.upper : ℝ) ^ 2 := by push_cast; ring

/-- Rational bounds for `x ^ (1 / n : ℝ)` from nonnegative bounds for `x`. The side
conditions are decidable rational facts. -/
theorem Contains.rpow {a : Bounds} {x : ℝ} (h : Contains a x) {n : ℕ} (hn : 0 < n)
    (b : Bounds) (base : 0 ≤ a.lower) (lower : 0 ≤ b.lower ∧ b.lower ^ n ≤ a.lower)
    (upper : 0 ≤ b.upper ∧ a.upper ≤ b.upper ^ n) :
    Contains b (x ^ (1 / (n : ℝ))) := by
  obtain ⟨hlo, hhi⟩ := h
  have hx : 0 ≤ x := le_trans (by exact_mod_cast base) hlo
  have hn' : (0 : ℝ) < 1 / (n : ℝ) := by positivity
  have root : ∀ q : ℚ, 0 ≤ q → ((q : ℝ) ^ n) ^ (1 / (n : ℝ)) = q := fun q hq => by
    rw [one_div, Real.pow_rpow_inv_natCast (by exact_mod_cast hq) hn.ne']
  constructor
  · rw [← root b.lower lower.1]
    exact Real.rpow_le_rpow (pow_nonneg (by exact_mod_cast lower.1) n)
      (le_trans (by exact_mod_cast lower.2) hlo) hn'.le
  · rw [← root b.upper upper.1]
    exact Real.rpow_le_rpow hx (le_trans hhi (by exact_mod_cast upper.2)) hn'.le

/-- A caller's finite bounds for one exact closed real subject. Containment is
required; requested-width and progress proofs remain separate. A fixed wide
bound is therefore a valid registration, but may not settle a tactic goal.
In Lean modules, expose the computational definitions needed to prove the
callback's frozen-result equality, and meta-import them in consumers that
execute the callback. The containment theorem itself remains ordinary proof. -/
structure Registration (subject : ℝ) where
  /-- Version included in the finite evidence binding. -/
  version : Nat
  /-- The executable approximation. `HexRealCoefficients.Pi` provides one for `π`. -/
  approximation : Rat → Bounds
  /-- Ordinary proof for this exact subject, procedure and positive request. -/
  containment : ∀ δ, 0 < δ → Contains (approximation δ) subject

end Hex.RCF.RealCoefficients

public meta section

namespace Hex.RCF.RealCoefficients.Registration

open Lean Meta Qq

private initialize registry :
    SimplePersistentEnvExtension (Name × Expr) (Array (Name × Expr)) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.flatten
    addEntryFn := fun entries entry => entries.push entry
  }

/-- Read the indexed subject without evaluating the approximation procedure. -/
def subject (name : Name) : MetaM Expr := do
  let info ← getConstInfo name
  unless info.levelParams.isEmpty do
    throwError "rcf_constant: {name} must be monomorphic"
  let type ← whnf info.type
  unless type.isAppOfArity ``Registration 1 do
    throwError "rcf_constant: {name} must have type Registration subject"
  let value := type.appArg!
  if value.hasFVar || value.hasMVar || value.hasLooseBVars then
    throwError "rcf_constant: {name} needs a closed real subject"
  return value

initialize registerBuiltinAttribute {
  name := `rcf_constant
  descr := "register caller-supplied authenticated finite bounds for rcf"
  applicationTime := .afterCompilation
  add := fun name stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    unless kind == .global do throwAttrMustBeGlobal `rcf_constant kind
    let value ← MetaM.run' (subject name)
    modifyEnv fun env => registry.addEntry env (name, value)
}

/-- Deterministic declaration order, independent of import/attribute order. -/
def names : CoreM (Array Name) := do
  return (registry.getState (← getEnv)).map Prod.fst |>.qsort Name.lt |>.eraseReps

/-- Matching uses reducible definitional equality without assigning caller
metavariables. Every duplicate match is rejected, even if the bounds agree. -/
def sameSubject (left right : Expr) : MetaM Bool := do
  withNewMCtxDepth <| withTransparency .reducible <| isDefEq left right

/-- Read checked candidate signatures without executing unrelated providers. -/
def candidates : MetaM (Array (Name × Expr)) := do
  -- Store the normalized subject at registration time: an unrelated imported
  -- type alias need not expose its body merely to participate in lookup.
  let entries := (registry.getState (← getEnv)).qsort (fun a b => Name.lt a.1 b.1)
  return entries.foldl (fun result entry =>
    if result.any (fun previous => previous.1 == entry.1) then result else result.push entry) #[]

/-- Throw when two entries register the same subject (`sameSubject`), naming both
registrations. -/
private def validate (entries : Array (Name × Expr)) : MetaM Unit := do
  for i in [:entries.size] do
    for j in [:i] do
      if ← sameSubject entries[i]!.2 entries[j]!.2 then
        throwError "rcf: duplicate constant registrations {entries[j]!.1} and {entries[i]!.1}"

/-- Full registry validation, useful for explicit diagnostics. Tactic consumers
use `used` instead so an unrelated duplicate cannot take over another goal. -/
def entries : MetaM (Array (Name × Expr)) := do
  let entries ← candidates
  validate entries
  return entries

/-- Providers occurring in the supplied sources, in registry order. Whole-subject
matching precedes descent; validation is separate so eligibility stays read-only. -/
def matching (entries : Array (Name × Expr)) (sources : Array Expr) :
    MetaM (Array (Name × Expr)) := do
  let mut names : Array Name := #[]
  for source in sources do
    let (_, found) ← (Meta.transformWithCache (m := StateRefT (Array Name) MetaM)
      source {} (pre := fun e => do
        let matching ← entries.filterM fun (_, subject) => Registration.sameSubject e subject
        if matching.isEmpty then return .continue
        modify fun names => names ++ matching.map Prod.fst
        return .done e) (skipInstances := true)).run names
    names := found
  return entries.filter fun entry => names.contains entry.1

/-- Validate just the matched provider subset. -/
def used (entries : Array (Name × Expr)) (sources : Array Expr) :
    MetaM (Array (Name × Expr)) := do
  let result ← matching entries sources
  validate result
  return result

/-- Whether `e` is within the resource guards of rational recognition
(`Reify.checkClosed`) and fully modelled by its bit bound
(`Reify.closedModelled`), so `norm_num` may evaluate it. An unmodelled head
declines. -/
private def withinGuards (e : Expr) : MetaM Bool := do
  unless Hex.RCF.Reify.closedModelled e do return false
  try
    Hex.RCF.Reify.checkClosed e
    return true
  catch error =>
    if error.isInterrupt || error.isRuntime then throw error
    return false

/-- Whether `exponent` is within the rational guards and evaluates to `1 / n` with
`n` at most `EvalGuard.maxExponent`, the root exponents that the exact handlers
parse. -/
private def exactRoot (exponent : Expr) : MetaM Bool := do
  unless ← withinGuards exponent do return false
  let exponent : Q(ℝ) := exponent
  let result ← observing? do
    let ⟨value, _, _, _⟩ ← Mathlib.Meta.NormNum.deriveRat exponent
      (_inst := q(inferInstance))
    return value
  let some value := result | return false
  return value.num == 1 && value.den ≤ EvalGuard.maxExponent

/-- Whether `value` is within the rational guards and evaluates to a rational whose
numerator and denominator together fit the default coefficient bit budget. -/
private def exactLiteral (value : Expr) : MetaM Bool := do
  unless ← withinGuards value do return false
  let value : Q(ℝ) := value
  let result ← observing? do
    let ⟨value, _, _, _⟩ ← Mathlib.Meta.NormNum.deriveRat value
      (_inst := q(inferInstance))
    return value
  let some value := result | return false
  return value.num.natAbs.log2 + 1 + value.den.log2 + 1 ≤
    (Hex.Reflect.Budget.default).coefficientBits

/-- Pointer-keyed answers of `exactSyntax` within one query. -/
private abbrev SyntaxM := StateRefT (Std.HashMap Lean.Meta.Sym.ExprPtr Bool) MetaM

/-- `exactSyntax` on one subterm, cached by expression pointer.
`RealAlgebraicNumber.toReal` is accepted directly. Square roots and arithmetic
are accepted when their operands are; a real power also needs `exactRoot`, and a
natural power a literal exponent within `EvalGuard.maxExponent`. Numerals must
fit the default bit budget, and casts and scientific literals must pass
`exactLiteral`. -/
private partial def exactSyntaxCore (source : Expr) : SyntaxM Bool := do
  if let some known := (← get)[({ expr := source } : Lean.Meta.Sym.ExprPtr)]? then
    return known
  let e := source.consumeMData
  let (op, args) := e.getAppFnArgs
  let result ← do
    if e.isAppOfArity `Hex.RealAlgebraicNumber.toReal 1 then pure true
    else if e.isAppOfArity `Real.sqrt 1 then exactSyntaxCore e.appArg!
    else if e.isAppOfArity `Real.rpow 2 then
      pure ((← exactSyntaxCore args[0]!) && (← exactRoot args[1]!))
    else if [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv].contains op &&
        args.size == 6 then
      pure ((← exactSyntaxCore args[4]!) && (← exactSyntaxCore args[5]!))
    else if [``Neg.neg, ``Inv.inv].contains op && args.size == 3 then
      exactSyntaxCore args[2]!
    else if e.isAppOfArity ``HPow.hPow 6 then
      if ← isRealExponent args[5]! then
        pure ((← exactSyntaxCore args[4]!) && (← exactRoot args[5]!))
      else if !(← isNatExponent args[5]!) then pure false
      else
        let some n ← natExponent? args[5]! | pure false
        if n > EvalGuard.maxExponent then pure false
        else exactSyntaxCore args[4]!
    else if e.isAppOfArity ``OfNat.ofNat 3 then
      let some n ← getNatValue? args[1]! | pure false
      pure (n.log2 + 1 ≤ (Hex.Reflect.Budget.default).coefficientBits)
    else if [``Nat.cast, ``Int.cast, ``Rat.cast, ``RatCast.ratCast,
        ``OfScientific.ofScientific].contains op then exactLiteral e
    else pure false
  modify (·.insert { expr := source } result)
  return result

/-- Whether `e` is syntax the exact algebraic frontends parse themselves.
Answers are cached by pointer, so the walk follows the term's DAG size. -/
def exactSyntax (e : Expr) : MetaM Bool :=
  (exactSyntaxCore e).run' {}

/-- Select the supplied frontend before exact reification for opaque registered
subjects outside its scalar syntax/envelope. This is an eligibility check, not
fallback after a solver, budget or replay failure. Small algebraic composites
retain the existing exact path. Checked alias discovery uses the base API. -/
def deferExact (target : Expr) : MetaM Bool := do
  let entries ← candidates
  if entries.isEmpty then return false
  let saved ← saveState
  try
    let mut closed := target
    for id in (Lean.collectFVars {} target).fvarIds do
      if let some binding ← Hex.RCF.Reify.closeCoefficient? (mkFVar id) then
        closed := closed.replaceFVar (mkFVar id) binding.value
    -- Reducible matching may unfold a stored alias. Eligibility must inspect
    -- the syntax in the goal, which the exact frontend will actually parse.
    let (_, defer) ← (Meta.transformWithCache (m := StateRefT Bool MetaM)
      closed {} (pre := fun e => do
        unless ← entries.anyM (fun (_, subject) => sameSubject e subject) do
          return .continue
        unless ← exactSyntax e do modify fun _ => true
        return .done e) (skipInstances := true)).run false
    return defer
  finally saved.restore

end Hex.RCF.RealCoefficients.Registration
