/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealFormulaTheory.Reify
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Lean.Elab.Command

/-!
Runtime conformance of the shared reifier `Hex.RealFormula.Reify` and the local-context
helpers its consuming tactics share.

Oracle: none. Each expected value is derived by hand from the docstring of the operation
or from the reification contract in `HexRealFormula/SPEC/hex-real-formula.md`; every
returned equivalence is type-checked.
Mode: always (`core` profile).

Covered operations:
- `Reify.reify` and `Reify.reify!`, with explicit `parameters`, selected `assumptions`
  and `Config` budgets;
- `Reify.valuation`, `Reify.valuationEq`, `Reify.scopeProjection` and `Reify.substitute`;
- `Reify.contextHyps`, `Reify.dropAll` and `Reify.undecided?`;
- `Reify.statedAs?`, `Reify.unfoldLets` and `Reify.elimLets`.

Covered properties:
- the proof type-checks, is closed over the free valuation, and the binder map agrees
  with the prefix of the returned executable formula, which is the value of the term;
- a quantifier-free input reports a quantifier-free proof, a quantified one does not;
- shadowed binders keep distinct identities, binder order is kept, and biconditional
  expansion copies each binder with its identity;
- selected assumptions become antecedents in the given order, and unselected
  hypotheses are never used;
- unsupported carriers, binders, opaque atoms and divisors decline as `unsupported`;
- `coefficientBits` and `formulaNodes` decline by name, the formula-node count expands
  a biconditional only when an operand is quantified, and proof construction stops at
  `maxHeartbeats` rather than declining;
- a valuation equality is proved once and reused, and the zero substitution of a scope
  agrees with `replaceFVars`;
- `contextHyps` splits the propositional hypotheses, in context order, into those that
  reify quantifier-free over the parameters and the dropped rest, each with its reason;
- `dropAll` drops every propositional hypothesis but the skipped ones;
- `undecided?` is `none` exactly when nothing was dropped, and otherwise names each
  dropped hypothesis, in order, with its reason;
- `statedAs?` returns the proof unchanged for a syntactic or definitional match, under a
  type hint for a match up to `unfoldLets`, and `none` otherwise;
- `unfoldLets` and `elimLets` substitute each `let` value and beta-reduce an unfolded
  function at its applications; only `unfoldLets` reads definitions of the local context.

Covered edge cases: a closed `True`, a negative divisor, interval membership of every
bound kind, a shadowed `x`, `sin x`, a symbolic exponent, an undeclared parameter, a
let-bound parameter, a higher-order predicate, a DAG-shared term with `2 ^ 61` tree
nodes, coefficient sizes at and past the default budget and the kernel's numeral limits,
an empty local context, a skipped hypothesis, a local definition and an implementation
detail among the hypotheses, a non-proof passed as an assumption, a quantified
assumption, shadowed and nested `let`s, a `let` under a binder, and a `let`-bound function.
-/

open Lean Meta Qq Hex.RealFormula

private meta unsafe def checkClosed (source : Expr) (binders : Nat) : MetaM Unit := do
  let r ← Reify.reify! source
  check r.proof
  unless r.binders.size == binders do throwError "incorrect binder map"
  if r.proof.hasFVar || r.source.hasFVar || r.formula.hasFVar then
    throwError "a closed result contains an escaped local constant"
  let formula ← evalExpr (Prenex 0) q(Prenex 0) r.formula
  unless formula.toView.prefix.toArray == r.prefixMap.map (·.2) do
    throwError "executable formula and binder map disagree"
  -- The returned executable formula is the one the reified term evaluates to.
  let scopedV ← evalExpr (Scoped 0) q(Scoped 0) r.scopedFormula
  if h : r.parameters.size = 0 then
    unless (h ▸ r.scopedValue) == scopedV && (h ▸ r.formulaValue) == formula do
      throwError "the returned executable formula differs from the reified term's value"
  else throwError "a closed result has parameters"
  if binders == 0 then
    unless r.qfProof?.isSome do throwError "quantifier-free result missing"
  else
    unless r.qfProof?.isNone do throwError "quantified input reported quantifier-free"

run_meta do
  checkClosed q(True) 0
  checkClosed q((3 : ℝ) / -2 < 0) 0
  checkClosed q(∃ x : ℝ, x * x = 2) 1
  checkClosed q(∀ x : ℝ, ∃ y : ℝ, x = y) 2
  checkClosed q(∀ x : ℝ, x = x ∧ ∃ x : ℝ, x > 0) 2
  checkClosed q((∃ x : ℝ, x < 0) ∧ (∀ x : ℝ, x = x)) 2
  checkClosed q((∃ x : ℝ, x = 0) ↔ (∀ x : ℝ, x ≤ 1)) 2
  checkClosed q(True ↔ (1 : ℝ) < 2) 0
  checkClosed q((1 : ℝ) ≤ 2 ∧ ((0 : ℝ) = 0 ↔ ¬ (3 : ℝ) < 1)) 0
  checkClosed q(¬ ∃ x : ℝ, x > 0 ∧ x ≤ 0) 1
  checkClosed q((3 : ℝ) ≠ 4 ∧ (1 : ℝ) ≤ 2) 0
  checkClosed q((1.5 : ℝ) > 0 ∧ ((-3 / 2 : ℚ) : ℝ) < 0) 0
  checkClosed q(∀ x ∈ Set.Ioc (0 : ℝ) (3 / 2), x ≥ 0) 1
  checkClosed q(∃ x ∈ Set.Icc (-1 : ℝ) 2, x < 0) 1
  -- Interval membership is rewritten to its comparisons directly: `whnf` would
  -- reduce a lone comparison past its `LT.lt` or `LE.le` head.
  checkClosed q(∃ x ∈ Set.Ioi (0 : ℝ), x < 1) 1
  checkClosed q(∀ x ∈ Set.Ici (0 : ℝ), x + 1 > 0) 1
  checkClosed q(∃ x ∈ Set.Iio (2 : ℝ), x > 1) 1
  checkClosed q(∀ x ∈ Set.Iic (-1 : ℝ), x < 0) 1
  checkClosed q(∃ x ∈ Set.Ioo (0 : ℝ) 1, x * x < x) 1
  checkClosed q(∀ x ∈ Set.Ico (0 : ℝ) 1, x ≥ 0) 1
  checkClosed q((1 : ℝ) ∈ Set.Ioi 0 ∧ (0 : ℝ) ∈ Set.Iic 0) 0

run_meta do
  withLocalDeclD `a q(ℝ) fun a => do
    let a : Q(ℝ) := a
    let tutorial ← Reify.reify! q(∃ x : ℝ, x ^ 2 / 2 + $a * x ≤ 3 / 2) #[a]
    checkWithKernel tutorial.proof
    unless tutorial.sealedMap == #[1, 0] || tutorial.sealedMap == #[0, 1] do
      throwError "tutorial coordinate map contains an unexpected atom"
    pure ()

run_meta do
  withLocalDeclD `a q(ℝ) fun a => do
    let a : Q(ℝ) := a
    let source := q(∀ x : ℝ, x > $a → x / 2 ≥ $a / 3)
    let r ← Reify.reify! source #[a]
    check r.proof
    if r.proof.hasFVar || r.source.hasFVar then
      throwError "proof was not generalized over the free valuation"
    unless r.parameters == #[a] do throwError "parameter order changed"
    unless r.prefixMap.size == 1 do throwError "incorrect normalized prefix"
    withLocalDeclD `h q($a > 0) fun h => do
      let r ← Reify.reify! q($a ≥ 0) #[a] #[h]
      check r.proof
      if r.proof.hasFVar then throwError "selected assumption became a hidden hypothesis"
      pure ()

run_meta do
  let r ← Reify.reify! q(∀ x : ℝ, x > 0 → ∃ x : ℝ, x < 0)
  unless r.sealedMap == #[0, 1] do throwError "shadowed binders were identified"
  unless r.prefixMap == #[(0, .forallReal), (1, .existsReal)] do
    throwError "binder order was changed"
  let r ← Reify.reify! q((∃ x : ℝ, x = 0) ↔ (∀ y : ℝ, y ≤ 1))
  unless r.prefixMap == #[(0, .forallReal), (1, .forallReal),
      (1, .existsReal), (0, .existsReal)] do
    throwError "biconditional binder copies lost their identities"

/-- A set constructor with three arguments that is not an interval. -/
private def threeArgSet (_ _ _ : ℕ) : Set ℝ := Set.univ

private meta def expectUnsupported (source : Expr) (params : Array Expr := #[]) : MetaM Unit := do
  match ← Reify.reify source params with
  | .error ⟨_, .unsupported _ _⟩ => pure ()
  | .error d => throwError "unexpected decline: {d.reason.toMessageData}"
  | .ok _ => throwError "unsupported input was accepted"

run_meta do
  expectUnsupported q((1 : Nat) < 2)
  expectUnsupported q(∀ _x : Nat, True)
  expectUnsupported q(∀ x : ℝ, ∀ _y : { y : ℝ // y > x }, True)
  withLocalDeclD `x q(ℝ) fun x => do
    let x : Q(ℝ) := x
    expectUnsupported q(Real.sin $x > 0) #[x]
    expectUnsupported q(1 / $x = 0) #[x]
    expectUnsupported q($x / 0 = 0) #[x]
    expectUnsupported q($x > 0) -- Undeclared free parameter.
    expectUnsupported q($x ∈ Set.ofPred (fun _ : ℝ => True)) #[x]
    -- A three-argument set constructor that is not an interval, and an interval under a
    -- nonstandard membership instance, are declined rather than rewritten.
    expectUnsupported q($x ∈ threeArgSet 0 0 0) #[x]
    expectUnsupported
      (mkApp5 (mkConst ``Membership.mem [0, 0]) q(ℝ) q(Set ℝ)
        q((⟨fun _ _ => True⟩ : Membership ℝ (Set ℝ))) q(Set.Icc (0 : ℝ) 1) x) #[x]
    withLocalDeclD `s q(Set ℝ) fun s => do
      let s : Q(Set ℝ) := s
      expectUnsupported q($x ∈ $s) #[x]
    withLocalDeclD `k q(ℕ) fun k => do
      let k : Q(ℕ) := k
      expectUnsupported q($x ^ $k = 0) #[x]
  withLetDecl `a q(ℝ) q((1 : ℝ)) fun a => do
    let a : Q(ℝ) := a
    expectUnsupported q($a = 1) #[a]
  withLocalDeclD `P q(ℝ → Prop) fun p => do
    let p : Q(ℝ → Prop) := p
    expectUnsupported q(∃ x : ℝ, $p x)

private meta def expectBudget (source : Expr) (params : Array Expr) (cfg : Reify.Config)
    (dimension : Hex.Reflect.BudgetDimension) : MetaM Unit := do
  match ← Reify.reify source params #[] cfg with
  | .error ⟨_, .budget b⟩ =>
    unless b.dimension == dimension do throwError "wrong budget dimension"
  | .error ⟨_, .providerDeclined (.budgetExhausted b) _ _⟩ =>
    unless b.dimension == dimension do throwError "wrong provider budget dimension"
  | .error d => throwError "unexpected decline: {d.reason.toMessageData}"
  | .ok _ => throwError "budget-exceeding input was accepted"

/-- Whether `x` stops at `maxHeartbeats` (here 1000 units), rather than
finishing or returning a structured decline. -/
private meta def stopsAtHeartbeats (x : MetaM Unit) : MetaM Bool :=
  tryCatchRuntimeEx
    (do
      withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 1000 * 1000 }) <|
        withCurrHeartbeats x
      pure false)
    fun ex => if ex.isMaxHeartbeat then pure true else throw ex

-- Repeated squaring shares every square: 60 distinct products, an unshared
-- tree of `2 ^ 61 - 1` nodes. The arithmetic view is cached by pointer, and the
-- ring reifier walks the unshared tree polling `Core.checkSystem`, so the
-- request stops at `maxHeartbeats`.
run_meta do
  withLocalDeclD `x q(ℝ) fun x => do
    let x : Q(ℝ) := x
    let mut s : Q(ℝ) := q($x + 1)
    for _ in [0:60] do
      s := q($s * $s)
    let e : Q(Prop) := q(0 < $s)
    unless ← stopsAtHeartbeats (discard <| Reify.reify e #[x]) do
      throwError "the DAG source did not stop at maxHeartbeats"
    -- The same squares bound by a `let` chain stay shared once instantiated.
    let rec chain : Nat → Expr → MetaM Expr
      | 0, s => pure (mkApp4 (mkConst ``LT.lt [0]) q(ℝ) q(inferInstance : LT ℝ) q(0 : ℝ) s)
      | k + 1, s => do
        let s : Q(ℝ) := s
        withLetDecl `s q(ℝ) q($s * $s) fun v => do mkLetFVars #[v] (← chain k v)
    let chained ← chain 60 q($x + 1)
    unless ← stopsAtHeartbeats (discard <| Reify.reify chained #[x]) do
      throwError "the let-chain DAG did not stop at maxHeartbeats"

run_meta do
  let _ ← Reify.reify! q(True) #[] #[]
  expectBudget q((12345 : ℝ) < 0) #[] { ring := { budget := Hex.Reflect.Budget.default.set .coefficientBits 4 } } .coefficientBits
  withLocalDeclD `x q(ℝ) fun x => do
    let x : Q(ℝ) := x
    -- Products of coefficients, powers of a base with several terms, and the
    -- squaring of a base with one term are normalized by polled steps and not
    -- charged: the coefficients of `(x + 3) ^ 4`, `x * (3 * 3 * 3 * 3)` and
    -- `x * (3 * 1) ^ 12` pass 4 bits.
    for e in [q(($x + 3) ^ 4 = 0), q($x * (3 * 3 * 3 * 3) = 0), q($x * (3 * 1) ^ 12 = 0)] do
      let .ok _ ← Reify.reify e #[x] #[]
          { ring := { budget := Hex.Reflect.Budget.default.set .coefficientBits 4 } }
        | throwError "a product of coefficients was declined"
    -- A power of a literal is one native call, so it is guarded: over `ℝ`,
    -- normalized by `toPoly`, `3 ^ 12` exceeds 4 bits.
    expectBudget q($x * 3 ^ 12 = 0) #[x]
      { ring := { budget := Hex.Reflect.Budget.default.set .coefficientBits 4 } } .coefficientBits
  -- A literal power or scientific exponent is bounded by the coefficient size it produces.
  expectBudget q(((2 ^ 100 : ℚ) : ℝ) > 0) #[]
    { ring := { budget := Hex.Reflect.Budget.default.set .coefficientBits 64 } } .coefficientBits
  expectBudget q((1e100 : ℝ) > 0) #[]
    { ring := { budget := Hex.Reflect.Budget.default.set .coefficientBits 64 } } .coefficientBits
  withLocalDeclD `x q(ℝ) fun x => do
    let x : Q(ℝ) := x
    -- A power of a variable normalizes to one monomial at any exponent, and a
    -- power of a sum is bounded by heartbeats, not by a guard: normalization
    -- polls `maxHeartbeats` at every term of every product.
    let .ok _ ← Reify.reify q($x ^ 5000 + 1 > 0) #[x] #[]
      | throwError "a power of a variable was declined"
    let .ok _ ← Reify.reify q(($x ^ 2 + 1) ^ 1000 > 0) #[x] #[]
      | throwError "a power of a sum was declined"
    unless ← stopsAtHeartbeats (discard <| Reify.reify q(($x ^ 2 + 1) ^ 6000 > 0) #[x] #[]) do
      throwError "normalizing a large power of a sum did not stop at maxHeartbeats"
  -- A local definition counts as its expansion: `p ∧ p` has 3 nodes and its expansion 7, so
  -- the guard declines at a limit of 6. The reported count is the number of nodes visited when
  -- the guard declines, so a limit of 1 reports 2.
  let .error ⟨_, .exceeded _ 6 0 7⟩ ←
      Reify.reify q(let p : Prop := True ∧ True; p ∧ p) #[] #[] { formulaNodes := 6 }
    | throwError "the formula-node guard did not count the expanded local definition"
  let .error ⟨_, .exceeded _ 1 0 2⟩ ←
      Reify.reify q(let p : Prop := True ∧ True; p ∧ p) #[] #[] { formulaNodes := 1 }
    | throwError "the formula-node guard did not decline at the first node past its limit"
  let .error ⟨_, .exceeded _ 2 0 3⟩ ← Reify.reify q(True ∧ False) #[] #[] { formulaNodes := 2 }
    | throwError "the formula-node guard was ignored"
  let .error ⟨_, .exceeded _ 4 0 5⟩ ←
      Reify.reify q((True ↔ False) ↔ True) #[] #[] { formulaNodes := 4 }
    | throwError "the formula-node guard did not count a quantifier-free biconditional as one node"
  let .ok _ ← Reify.reify q((True ↔ False) ↔ True) #[] #[] { formulaNodes := 5 }
    | throwError "the formula-node guard counted a quantifier-free biconditional as its expansion"
  let .error ⟨_, .exceeded _ 10 0 11⟩ ←
      Reify.reify q((∀ y : ℝ, y > 0) ↔ True) #[] #[] { formulaNodes := 10 }
    | throwError "the formula-node guard did not count a quantified biconditional's expansion"
  let .error ⟨_, .exceeded _ 12 0 13⟩ ←
      Reify.reify q((¬ ∀ y : ℝ, y > 0) ↔ True) #[] #[] { formulaNodes := 12 }
    | throwError "the formula-node guard lost a binder under a negation"
  let .error ⟨_, .exceeded _ 16 0 17⟩ ←
      Reify.reify q(((∀ y : ℝ, y > 0) → True) ↔ True) #[] #[] { formulaNodes := 16 }
    | throwError "the formula-node guard lost a binder under an implication"
  pure ()

/-! Proof construction has no budget dimension: it is bounded by heartbeats. Under
a tiny `maxHeartbeats` the reifier stops with the heartbeat error, rather than
returning a result or a structured decline. -/
run_meta do
  let source := q(∀ x y : ℝ, (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 ∧ x * y ≤ x * y)
  let _ ← Reify.reify! source #[] #[]
  let tiny : MetaM Unit :=
    withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 1000 }) <|
      withCurrHeartbeats do
        match ← Reify.reify source #[] #[] with
        | .ok _ => throwError "the reifier finished within one heartbeat unit"
        | .error _ => throwError "the reifier reported a structured error, not a heartbeat timeout"
  let stopped ← tryCatchRuntimeEx (do tiny; pure false) fun ex =>
    if ex.isMaxHeartbeat then pure true else throw ex
  unless stopped do throwError "the reifier ignored maxHeartbeats"

/-! A valuation equality is proved once per pair of valuations and reused, and
it checks in the kernel for atoms in and out of the scope. -/
run_meta do
  withLocalDeclD `x q(ℝ) fun x => withLocalDeclD `y q(ℝ) fun y => do
  let x : Q(ℝ) := x; let y : Q(ℝ) := y
  let ρ : Q(Fin 2 → ℝ) ← Reify.valuation #[x, y]
  let σ : Q(Fin 3 → Option (Fin 2)) := q(![some 1, none, some 0])
  let F := q(fun i : Fin 3 => (($σ i).elim 0 $ρ : ℝ))
  let V := q(fun i : Fin 3 => (![$y, 0, $x] i : ℝ))
  let state : Reify.State := { config := {}, budget := .ofBudget Hex.Reflect.Budget.default }
  let twice : Reify.ReifyM (Expr × Expr) := do
    pure (← Reify.valuationEq F V, ← Reify.valuationEq F V)
  match ← (twice.run state).run with
  | .ok ((h₁, h₂), s) =>
    unless h₁ == h₂ && s.coordinates.size == 1 do
      throwError "a valuation equality was proved again"
    unless ← isDefEq (← inferType h₁) (← mkEq F V) do
      throwError "the valuation equality has the wrong statement"
    checkWithKernel (← mkLambdaFVars #[x, y] h₁)
  | .error _ => throwError "the valuation equality was not proved"

/-! A comparison of a nonlinear polynomial over many coordinates is composed with
its atom semantics by a stated lemma; a definitional-equality search here unfolds
the polynomial and exceeds the default heartbeats. Atoms of one scope share one
proved valuation equality. -/
run_meta do
  let r ← Reify.reify! q(∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 : ℝ,
    x9 ≥ 0 → x14 ≥ x9 * x10 →
    (x4 + ((x2 * ((x12 + ((x5 * x8) + (x10 * x13))) + ((x1 * x8) + (x6 * x13)))) +
      (x7 * ((x0 + ((x15 * x8) + (x3 * x13))) + ((x11 * x8) + (x16 * x13)))))) >
      (x4 + ((x2 * x8) + (x7 * x13))))
  checkWithKernel r.proof
  let r ← Reify.reify! q(∀ x y : ℝ, x * y > 1 → ∃ z : ℝ, z * x = y ∧ z + x * y ≤ 2 ∧ y > 0)
  checkWithKernel r.proof

/-! The zero substitution of a scope is structurally the per-atom `replaceFVars`
of the sealed atoms, with each atom outside the scope replaced by zero, on the
ring proofs of one batch, for scopes holding some, all and none of the atoms in one
state. -/
run_meta do
  withLocalDeclD `x q(ℝ) fun x => withLocalDeclD `y q(ℝ) fun y =>
  withLocalDeclD `z q(ℝ) fun z => do
    let x : Q(ℝ) := x; let y : Q(ℝ) := y; let z : Q(ℝ) := z
    let config : Reify.Config := {}
    let inputs := #[q($x * $y - $z), q($x + 1), q($y * $z * $z), q($z - $x)]
    let .success batch _ ← Hex.Reflect.run (Hex.Reflect.ringBatch inputs .lex config.ring) config.ring
      | throwError "ring batch declined"
    let atoms := batch.sealed.atoms
    let state : Reify.State := { config, budget := .ofBudget Hex.Reflect.Budget.default }
    let scopes := #[#[x, y], #[y], #[x, y, z], #[], #[x, y]]
    -- One state for every scope, so that the projection cache is shared.
    let substituted : Reify.ReifyM (Array (Array Expr)) := scopes.mapM fun scope => do
      let (_, zeros) ← Reify.scopeProjection atoms scope
      return batch.entries.map fun e => Reify.substitute zeros e.result.proof
    let .ok (results, _) ← (substituted.run state).run | throwError "scope projection failed"
    for scope in scopes, ps in results do
      let index := Reify.indexMap scope
      let values := atoms.map fun a => if index.contains a then a else Reify.realZero
      for e in batch.entries, p' in ps do
        unless p' == e.result.proof.replaceFVars atoms values do
          throwError "zero substitution differs from replaceFVars under {scope}"
      unless scope.size == atoms.size || (batch.entries.zip ps).any fun (e, p') => p' != e.result.proof do
        throwError "no ring proof mentions an atom outside {scope}"

/-! Native-power guards. Under a raised `coefficientBits` budget, a denominator
power or a closed scalar whose size bound exceeds `Hex.Reflect.kernelNumeralBits`
is declined by name before Lean computes it natively, where `Nat.pow` panics at
an exponent of `2 ^ 32`. At the default budget the largest denominator power and
scientific literal it accepts are still reified and kernel-checked, and the next
ones are declined by the budget as before. -/

private meta def raised : Reify.Config :=
  { ring := { budget := Hex.Reflect.Budget.default.set .coefficientBits (2 ^ 64) } }

/-- Reify a closed `source`, kernel-check the proof when `kernel`, and log the outcome. -/
private meta def report (source : Expr) (cfg : Reify.Config := {}) (kernel := true) :
    MetaM Unit := do
  match ← Reify.reify source #[] #[] cfg with
  | .ok r => if kernel then checkWithKernel r.proof
             logInfo "reified"
  | .error d => logInfo m!"{d.reason.toMessageData}"

/-- info: reified -/
#guard_msgs in
run_meta report q(∀ x : ℝ, (x / 2) ^ 131072 ≥ 0)

/--
info: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262146
-/
#guard_msgs in
run_meta report q(∀ x : ℝ, (x / 2) ^ 131073 ≥ 0)

/--
info: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 536870912, requested 8589934592 by denominator power with a 2-bit base and exponent 4294967296: its size bound exceeds 536870912 bits, past which the kernel may refuse the numeral (its LEAN_NAT_MAX_SIZE limit)
-/
#guard_msgs in
run_meta report q(∀ x : ℝ, (x / 2) ^ 4294967296 ≥ 0) raised

/--
info: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 16777216, requested 16777217 by denominator power with a 2-bit base and exponent 16777217: the kernel refuses `Nat.pow` of a base of 8 bytes past the exponent 16777216
-/
#guard_msgs in
run_meta report q(∀ x : ℝ, (x / 2) ^ 16777217 ≥ 0) raised

/--
info: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 16777216, requested 16777217 by scientific literal with exponent 16777217: the kernel refuses `Nat.pow` of a base of 8 bytes past the exponent 16777216
-/
#guard_msgs in
run_meta report q((1e16777217 : ℝ) > 0) raised

-- A product of denominators within the kernel's power limit whose size bound exceeds
-- `kernelNumeralBits`: `2 ^ (2 ^ 24)` squared five times.
/--
info: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 536870912, requested 536870914 by denominator product: its size bound exceeds 536870912 bits, past which the kernel may refuse the numeral (its LEAN_NAT_MAX_SIZE limit)
-/
#guard_msgs in
run_meta report q(∀ x : ℝ, let a := (x / 2) ^ 16777216; let b := a * a; let c := b * b;
  let d := c * c; let e := d * d; e * e ≥ 0) raised

-- A sum is cleared by the least common multiple of its denominators: `e + e` keeps
-- the 268435457-bit denominator of `e`, while the coprime `e + f` needs both.
/-- info: reified -/
#guard_msgs in
run_meta report (kernel := false) q(∀ x : ℝ, let a := (x / 2) ^ 16777216; let b := a * a;
  let c := b * b; let d := c * c; let e := d * d; e + e ≥ 0) raised

/--
info: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 536870912, requested 693895588 by least common multiple of denominators: its size bound exceeds 536870912 bits, past which the kernel may refuse the numeral (its LEAN_NAT_MAX_SIZE limit)
-/
#guard_msgs in
run_meta report q(∀ x : ℝ, let a := (x / 2) ^ 16777216; let b := a * a; let c := b * b;
  let d := c * c; let e := d * d; let a' := (x / 3) ^ 16777216; let b' := a' * a';
  let c' := b' * b'; let d' := c' * c'; let f := d' * d'; e + f ≥ 0) raised

-- `norm_num` proves the power `10 ^ k` of a negative exponent by repeated squaring,
-- so the kernel's direct `Nat.pow` limit does not decline it; under the default
-- `exponentiation.threshold`, `norm_num` itself does not evaluate it.
/--
info: expected a rational literal
  1e-16777217
-/
#guard_msgs in
run_meta report (kernel := false) q((1e-16777217 : ℝ) > 0) raised

-- At the default budget the budget declines first.
/--
info: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 67108870
-/
#guard_msgs in
run_meta report q((1e16777217 : ℝ) > 0)

/-- info: reified -/
#guard_msgs in
run_meta report q((1e65535 : ℝ) > 0)

/--
info: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 262144, requested 262146
-/
#guard_msgs in
run_meta report q((1e65536 : ℝ) > 0)

/--
info: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 536870912, requested 17179869186 by closed scalar: its size bound exceeds 536870912 bits, past which the kernel may refuse the numeral (its LEAN_NAT_MAX_SIZE limit)
-/
#guard_msgs in
run_meta report q((1e4294967296 : ℝ) > 0) raised

-- A divisor of nine factors within the kernel's power limit, a closed scalar whose
-- size bound exceeds `kernelNumeralBits`.
/--
info: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 536870912, requested 576000018 by closed scalar: its size bound exceeds 536870912 bits, past which the kernel may refuse the numeral (its LEAN_NAT_MAX_SIZE limit)
-/
#guard_msgs in
run_meta report q(∀ x : ℝ, x / (1e16000000 * 1e16000000 * 1e16000000 * 1e16000000 *
  1e16000000 * 1e16000000 * 1e16000000 * 1e16000000 * 1e16000000 : ℝ) ≥ 0) raised

/-! Selected assumptions. `reify` arrows each selected hypothesis's type in front of the
source, the first outermost, and `Result.localProof` states that proposition as given. -/

/-- The matrix of a quantifier-free result, evaluated at the rational parameter `q`. -/
private meta def evalAt (r : Reify.Result) (q : ℚ) : MetaM Bool := do
  match r.formulaValue with
  | .matrix φ => return φ.evalRat fun _ => q
  | .quant .. => throwError "expected a quantifier-free result"

/-- The right side of the statement of `Result.localProof`. -/
private meta def stated (r : Reify.Result) : MetaM Expr := do
  return (← inferType r.localProof).appArg!

run_meta do
  withLocalDeclD `a q(ℝ) fun a => do
    let a : Q(ℝ) := a
    withLocalDeclD `h q($a > 0) fun h => withLocalDeclD `k q($a < 3) fun k =>
    withLocalDeclD `hq q(∀ y : ℝ, y * y ≥ $a) fun hq => do
      let src : Q(Prop) := q($a > 5)
      -- No assumptions: the stated proposition is the source itself, `a > 5`, false at
      -- `a = 1` and true at `a = 6`.
      let bare ← Reify.reify! src #[a]
      unless (← stated bare) == src do throwError "the source gained an antecedent"
      unless !(← evalAt bare 1) && (← evalAt bare 6) do throwError "`a > 5` misread"
      -- One assumption: `a > 0 → a > 5`, true at `a = -1` (false antecedent), false at
      -- `a = 1`, true at `a = 6`.
      let one ← Reify.reify! src #[a] #[h]
      check one.proof
      check one.localProof
      unless (← stated one) == (← mkArrow q($a > 0) src) do
        throwError "the assumption is not the antecedent"
      unless (← evalAt one (-1)) && !(← evalAt one 1) && (← evalAt one 6) do
        throwError "`a > 0 → a > 5` misread"
      -- Two assumptions, first outermost: `a > 0 → a < 3 → a > 5`, true at `a = 4`
      -- (`a < 3` fails) and false at `a = 1`.
      let two ← Reify.reify! src #[a] #[h, k]
      unless (← stated two) == (← mkArrow q($a > 0) (← mkArrow q($a < 3) src)) do
        throwError "assumption order changed"
      unless (← evalAt two 4) && !(← evalAt two 1) do throwError "two antecedents misread"
      -- A quantified antecedent: `(∀ y, y * y ≥ a) → a ≤ 0` is `(∃ y, ¬ y * y ≥ a) ∨ a ≤ 0`,
      -- one existential binder, the first opened (identity 0), and no QF result.
      let quantified ← Reify.reify! q($a ≤ 0) #[a] #[hq]
      check quantified.proof
      unless quantified.prefixMap == #[(0, .existsReal)] && quantified.qf?.isNone do
        throwError "a quantified antecedent was not dualized"
      -- A real number is not a proof: `reify` declines it by that reason.
      match ← Reify.reify src #[a] #[a] with
      | .error ⟨_, .unsupported _ r⟩ =>
        unless r == "selected assumption is not a proof" do throwError "unexpected reason {r}"
      | _ => throwError "a non-proof assumption was accepted"
      -- An assumption about the undeclared `b` cannot be stated over the parameters.
      withLocalDeclD `b q(ℝ) fun b => do
        let b : Q(ℝ) := b
        withLocalDeclD `hb q($b > 0) fun hb => do
          match ← Reify.reify src #[a] #[hb] with
          | .error ⟨_, .unsupported _ _⟩ => pure ()
          | _ => throwError "an assumption over an undeclared parameter was accepted"

/-! Local-context helpers: `contextHyps`, `dropAll` and `undecided?`. -/

/-- The dropped hypotheses with their reasons as strings. -/
private meta def reasons (dropped : Array Reify.Dropped) : MetaM (Array (Expr × String)) :=
  dropped.mapM fun d => return (d.hyp, ← d.reason.toString)

run_meta do
  withLocalDeclD `x q(ℝ) fun x => withLocalDeclD `y q(ℝ) fun y =>
  withLocalDeclD `n q(ℕ) fun _ => withLocalDeclD `p q(Prop) fun p => do
    let x : Q(ℝ) := x; let y : Q(ℝ) := y; let p : Q(Prop) := p
    -- `n : ℕ` and `p : Prop` are not propositional hypotheses (their types are not
    -- propositions), so both helpers return nothing.
    let (used, dropped) ← Reify.contextHyps #[x]
    unless used.isEmpty && dropped.isEmpty do throwError "a non-hypothesis was collected"
    unless (← Reify.dropAll m!"unused").isEmpty do throwError "a non-hypothesis was dropped"
    withLocalDeclD `h1 q($x > 0) fun h1 => withLocalDeclD `h2 q($x ^ 2 ≤ 4) fun h2 =>
    withLocalDeclD `hq q(∃ z : ℝ, z > $x) fun hq =>
    withLocalDeclD `hs q(Real.sin $x > 0) fun hs =>
    withLocalDeclD `hy q($y > 0) fun hy => withLocalDeclD `hp q($p) fun hp =>
    withLetDecl `hl q($x > 0) h1 fun hl =>
    withLocalDecl `hi .default q($x ≥ 0) (kind := .implDetail) fun hi => do
      -- Over `#[x]`, `h1` and `h2` reify quantifier-free; the rest are dropped in context
      -- order: `hq` is quantified, `hs` has an opaque atom, `hy` mentions the undeclared
      -- `y`, `hp` is an opaque proposition, `hl` is a local definition, `hi` an
      -- implementation detail. A reify decline's reason ends with its indented source.
      let (used, dropped) ← Reify.contextHyps #[x]
      unless used == #[h1, h2] do throwError "used {used}"
      let dropped ← reasons dropped
      unless dropped.map (·.1) == #[hq, hs, hy, hp, hl, hi] do
        throwError "dropped {dropped.map (·.1)}"
      unless dropped[0]!.2 == "it is not quantifier-free" &&
          dropped[1]!.2.endsWith "\n  Real.sin x" && dropped[2]!.2.endsWith "\n  y" &&
          dropped[3]!.2.endsWith "\n  p" && dropped[4]!.2 == "local definitions are not used" &&
          dropped[5]!.2 == "implementation details are not used" do
        throwError "dropped reasons {dropped.map (·.2)}"
      -- A skipped hypothesis is neither used nor dropped.
      let (used, dropped) ← Reify.contextHyps #[x] (skip := #[h1.fvarId!])
      unless used == #[h2] && dropped.size == 6 do throwError "skip ignored"
      -- Declaring `y` makes `hy` usable; declaring nothing makes `h1` and `h2` mention
      -- undeclared parameters, so nothing is used.
      let (used, _) ← Reify.contextHyps #[x, y]
      unless used == #[h1, h2, hy] do throwError "with y: {used}"
      let (used, dropped) ← Reify.contextHyps #[]
      unless used.isEmpty && dropped.size == 8 do throwError "without parameters: {used}"
      -- `dropAll` drops every propositional hypothesis but the skipped `h2`, local
      -- definitions and implementation details included, all for the given reason.
      let all ← reasons (← Reify.dropAll m!"unused" (skip := #[h2.fvarId!]))
      unless all.map (·.1) == #[h1, hq, hs, hy, hp, hl, hi] && all.all (·.2 == "unused") do
        throwError "dropAll {all.map (·.1)}"
      -- `undecided?` with nothing dropped is `none`: the verdict is final.
      unless (← Reify.undecided? "t" m!"v" #[]).isNone do throwError "an empty drop undecided"
      -- With drops, the message is `{tactic}: could not decide the goal: without the
      -- hypotheses it did not use, {verdict}. The goal may hold under them. Not used:`
      -- followed, per hypothesis in order, by a line `{hyp} : {type}` and its reason
      -- indented by two.
      let some m ← Reify.undecided? "t" m!"v" #[⟨h1, m!"why"⟩] | throwError "one drop decided"
      unless (← m.toString) == "t: could not decide the goal: without the hypotheses it did \
          not use, v. The goal may hold under them. Not used:\nh1 : x > 0\n  why" do
        throwError "one drop: {m}"
      let some m ← Reify.undecided? "nra" m!"no solution" #[⟨hl, m!"a"⟩, ⟨hi, m!"b"⟩]
        | throwError "two drops decided"
      unless (← m.toString) == "nra: could not decide the goal: without the hypotheses it \
          did not use, no solution. The goal may hold under them. Not used:\nhl : x > 0\n  a\
          \nhi : x ≥ 0\n  b" do
        throwError "two drops: {m}"

/-! `statedAs?`: the proof unchanged when its type is the target, under a type hint when its
type is the target after `unfoldLets`, unchanged again when the types are only
definitionally equal, and `none` otherwise. -/

run_meta do
  let prop := mkSort .zero
  let tt := mkConst ``True
  let proof := mkConst ``True.intro
  let letTrue := Expr.letE `p prop tt (.bvar 0) false
  -- `True.intro : True` against `True`: syntactically its type, so unchanged.
  let some r ← Reify.statedAs? proof tt | throwError "own type refused"
  unless r == proof do throwError "own type changed the proof"
  -- Against `let p := True; p`, which `unfoldLets` turns into `True`: a hint stating the
  -- target.
  let some r ← Reify.statedAs? proof letTrue | throwError "let target refused"
  unless r != proof && (← inferType r) == letTrue do throwError "let target not hinted"
  check r
  -- A local definition `q := True` of the context is unfolded the same way.
  withLetDecl `q prop tt fun q => do
    let some r ← Reify.statedAs? proof q | throwError "local definition refused"
    unless r != proof && (← inferType r) == q do throwError "local definition not hinted"
  -- `id True` has no `let`, so `unfoldLets` leaves it; it is definitionally `True`, and the
  -- proof is returned unchanged.
  let some r ← Reify.statedAs? proof (← mkAppM ``id #[tt]) | throwError "defeq target refused"
  unless r == proof do throwError "defeq target changed the proof"
  -- A proof whose own type has the `let` matches `True` only definitionally.
  let hinted := mkExpectedPropHint proof letTrue
  let some r ← Reify.statedAs? hinted tt | throwError "let type refused"
  unless r == hinted do throwError "let type changed the proof"
  -- `True` is not `False` in any sense.
  unless (← Reify.statedAs? proof (mkConst ``False)).isNone do throwError "False accepted"

/-! `elimLets` and `unfoldLets`: each `let` is replaced by its value and an unfolded `fun`
is beta-reduced at its applications. `elimLets` is pure and reads only the term's own
`let`s; `unfoldLets` also unfolds the local definitions of the context, each value read over
the definitions before it. -/

run_meta do
  let real := mkConst ``Real
  withLocalDeclD `x real fun x => do
    let zero ← mkNumeral real 0
    let one ← mkNumeral real 1
    let two ← mkNumeral real 2
    let x1 ← mkAdd x one
    let succ ← withLocalDeclD `t real fun t => do mkLambdaFVars #[t] (← mkAdd t one)
    -- `let y := x + 1; y * y` becomes `(x + 1) * (x + 1)`.
    let own ← withLetDecl `y real x1 fun y => do mkLetFVars #[y] (← mkMul y y)
    unless Reify.elimLets own == (← mkMul x1 x1) do throwError "elimLets: own let"
    -- `x < 2` has no `let` and is unchanged.
    let plain ← mkLT x two
    unless Reify.elimLets plain == plain do throwError "elimLets: no let"
    -- `let a := 1; let a := a + 1; a * a`: the inner `a` is `1 + 1`, so `(1 + 1) * (1 + 1)`.
    let shadow ← withLetDecl `a real one fun a => do
      mkLetFVars #[a] (← withLetDecl `a real (← mkAdd a one) fun a' => do
        mkLetFVars #[a'] (← mkMul a' a'))
    let oneOne ← mkAdd one one
    unless Reify.elimLets shadow == (← mkMul oneOne oneOne) do throwError "elimLets: shadowed"
    -- `let a := (let b := 2; b + b); a * a` becomes `(2 + 2) * (2 + 2)`.
    let inner ← withLetDecl `b real two fun b => do mkLetFVars #[b] (← mkAdd b b)
    let outer ← withLetDecl `a real inner fun a => do mkLetFVars #[a] (← mkMul a a)
    let twoTwo ← mkAdd two two
    unless Reify.elimLets outer == (← mkMul twoTwo twoTwo) do throwError "elimLets: nested value"
    -- `let f := fun t => t + 1; f x` beta-reduces to `x + 1`.
    let applied ← withLetDecl `f (← mkArrow real real) succ fun f => do mkLetFVars #[f] (mkApp f x)
    unless Reify.elimLets applied == x1 do throwError "elimLets: let-bound function"
    -- `∀ t, let u := t + 1; 0 < u` becomes `∀ t, 0 < t + 1`, the value read under the binder.
    let under ← withLocalDeclD `t real fun t => do
      mkForallFVars #[t] (← withLetDecl `u real (← mkAdd t one) fun u => do
        mkLetFVars #[u] (← mkLT zero u))
    let expected ← withLocalDeclD `t real fun t => do mkForallFVars #[t] (← mkLT zero (← mkAdd t one))
    unless Reify.elimLets under == expected do throwError "elimLets: let under a binder"
    withLetDecl `y real x1 fun y => do
    withLetDecl `z real (← mkMul y y) fun z => do
      -- Local definitions `y := x + 1` and `z := y * y`: `elimLets` leaves `z < 2`, while
      -- `unfoldLets` reads `z` over `y` and gives `(x + 1) * (x + 1) < 2`.
      let e ← mkLT z two
      unless Reify.elimLets e == e do throwError "elimLets read the local context"
      unless (← Reify.unfoldLets e) == (← mkLT (← mkMul x1 x1) two) do
        throwError "unfoldLets: chained local definitions"
      unless (← Reify.unfoldLets plain) == plain do throwError "unfoldLets: no let"
      unless (← Reify.unfoldLets own) == (← mkMul x1 x1) do throwError "unfoldLets: own let"
      -- An own `let w := y + 1; w < z` over both: `(x + 1) + 1 < (x + 1) * (x + 1)`.
      let mixed ← withLetDecl `w real (← mkAdd y one) fun w => do mkLetFVars #[w] (← mkLT w z)
      unless (← Reify.unfoldLets mixed) == (← mkLT (← mkAdd x1 one) (← mkMul x1 x1)) do
        throwError "unfoldLets: own let over local definitions"
    -- A local definition `f := fun t => t + 1`: `f x < 2` becomes `x + 1 < 2`.
    withLetDecl `f (← mkArrow real real) succ fun f => do
      unless (← Reify.unfoldLets (← mkLT (mkApp f x) two)) == (← mkLT x1 two) do
        throwError "unfoldLets: local function not beta-reduced"
