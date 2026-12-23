/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexReflect
import HexReflect.TestProviders

/-!
# HexReflect conformance

**Oracle:** none.

**Mode:** `always`.

**Covered operations:**

* budgets: `BudgetState.charge`, `BudgetState.check`, and exhaustion reports;
* conditions: `Conditions.add`, `dedupConditions`, and `dischargeConditions`;
* result records: `PropertyResult` with each `PropertyEvidence` form;
* pure conversion: `RingExpr.size`, `RingExpr.varBound`, `RingExpr.sizeBound`, `RingExpr.satPow`,
  `normalize`, `normalizeM`, `monoOfMon?`, `polyTerms?`, `convertTerms?`, and `ofIntTerms`;
* sessions: `run`, `reifyCommRing`, `reifyCommSemiring`, `getAtom`, `sealAtoms`,
  `sealSemiring`, `selectProvider`, `convert`, `Conversion.mkProof`,
  `reflectRingBatch`, and `reflectRing`.

**Covered properties:**

* a standalone batch enters `SymM.run` once, and the same operations run
  over a richer monad without a nested run;
* canonicalization precedes classification, cache lookup, and reification,
  and unresolved metavariables decline before any view is cached;
* repeated atoms share one index, different atoms remain different, and every
  batch result uses one sealed size, and the entries of a batch over a
  nonempty sealed environment share one denotation context;
* wrong operation instances become atoms and never reuse a view cached for
  the exact instances;
* characteristic-zero, positive-characteristic, cast, literal-power,
  symbolic-power, division-as-atom, and empty-environment conversions
  produce kernel-checked interpretation proofs;
* semiring batches reify and seal without a ring conversion;
* conversion sorts terms by the requested comparator, merges translated
  collisions, and drops coefficients mapped to zero;
* conversion proofs use concrete reflected-data equality and the soundness
  theorem, never a kernel decision of symbolic evaluation;
* cache keys distinguish source, exact instances, sealed identity, and
  comparator;
* conditions preserve first-occurrence order and deduplicate by provenance;
* a DAG-shaped source stops at `maxHeartbeats` in the reifier walk, and a
  large power of a sum stops at `maxHeartbeats` during normalization;
* an invalid atom identifier is an internal failure;
* budget exhaustion is a decline with exact usage, and malformed provider
  evidence is a failure;
* importing a provider changes provider selection only, never the
  `Sym.Arith` view.

**Covered edge cases:** empty batches, constants, the zero polynomial modulo
the characteristic, out-of-range reflected variables, ambiguous, declining,
and malformed providers, a numeral with a nonstandard `OfNat` instance, a
symbolic semiring power, products of 128 and 512 atoms under the default
`maxRecDepth`, a batch mixing two carriers, a metavariable assigned between
attempts, and declines for unclassified carriers and mismatched views.
-/

namespace Hex.ReflectConformance

open Lean Meta Hex Hex.Reflect

/-! # Budgets -/

private def tight : BudgetState :=
  BudgetState.ofBudget { coefficientBits := 8 }

-- `defaultMaxHeartbeats` copies Lean's default, so a toolchain change to it fails here.
#guard Hex.Reflect.defaultMaxHeartbeats == Lean.maxHeartbeats.defValue
#guard Hex.Reflect.effectiveMaxHeartbeats 0 == Lean.maxHeartbeats.defValue * 1000
#guard Hex.Reflect.effectiveMaxHeartbeats 5 == 5

-- The guard is a limit on one operation: `charge` compares the operation
-- itself with the limit and records the largest operation seen.
#guard (tight.charge .coefficientBits 8).toOption.map (·.consumed.coefficientBits) == some 8
#guard ((tight.charge .coefficientBits 8).toOption.bind
  (·.charge .coefficientBits 3 |>.toOption)).map (·.consumed.coefficientBits) == some 8
#guard match tight.charge .coefficientBits 9 with
  | .error e => e == { dimension := .coefficientBits, limit := 8, consumed := 0, requested := 9 }
  | .ok _ => false
#guard match tight.check .coefficientBits 8 with
  | .ok () => true
  | .error _ => false
#guard match tight.check .coefficientBits 9 with
  | .error e => e.limit == 8
  | .ok _ => false
#guard match tight.check .coefficientBits 0 with
  | .ok () => true
  | .error _ => false
-- A check charges nothing: after an operation of 8, an operation of 8 still passes.
#guard match (tight.charge .coefficientBits 8).toOption.map (·.check .coefficientBits 8) with
  | some (Except.ok ()) => true
  | _ => false

/-! # Pure conversion -/

private def e1 : RingExpr := .add (.var 0) (.var 1)
private def e2 : RingExpr := .mul e1 e1
private def e3 : RingExpr := .sub e2 (.mul (.num 2) (.var 0))
private def e4 : RingExpr := .pow (.var 0) 3
private def e5 : RingExpr := .neg (.natCast 3)

#guard RingExpr.size e1 == 3
#guard RingExpr.size e3 == 11
#guard RingExpr.size (.num 0) == 1
#guard RingExpr.size (.pow e1 7) == 4
#guard RingExpr.varBound e3 == 2
#guard RingExpr.varBound e5 == 0
#guard RingExpr.varBound (.neg (.pow (.var 4) 2)) == 5
-- saturated powers, including the zero exponent and a zero cap
#guard RingExpr.satPow 100 3 4 == 81
#guard RingExpr.satPow 50 3 4 == 50
#guard RingExpr.satPow 10 0 0 == 1
#guard RingExpr.satPow 0 2 0 == 0
#guard RingExpr.satPow 10 1 5 == 1
-- square and multiply: a huge exponent costs `O(log k)` saturated products
#guard RingExpr.satPow (2 ^ 20) 2 (10 ^ 18) == 2 ^ 20
#guard RingExpr.satPow (2 ^ 64) 2 63 == 2 ^ 63
#guard RingExpr.satPow (10 ^ 30) 3 37 == 3 ^ 37
#guard (List.range 40).all fun k => RingExpr.satPow 1000000 3 k == Nat.min (3 ^ k) 1000000
-- bases 0 and 1 never reach the cap and are answered without the loop
#guard RingExpr.satPow (2 ^ 20) 0 (10 ^ 18) == 0
#guard RingExpr.satPow (2 ^ 20) 1 (10 ^ 18) == 1
#guard (RingExpr.sizeBound 100 e2).1 == 4
#guard (RingExpr.sizeBound 100 (.pow e1 5)).1 == 32
#guard (RingExpr.sizeBound 10 (.pow e1 5)).1 == 10

/-- The steps `normalizeM` passes to its guard. -/
private def guarded (char? : Option Nat) (e : RingExpr) : List NativeStep :=
  ((normalizeM (pure ()) (fun st => modify (· ++ [st])) char? e : StateM _ _).run []).2

/-- The powers `normalizeM` passes to its guard. -/
private def steps (char? : Option Nat) (e : RingExpr) : List LiteralPower :=
  (guarded char? e).filterMap fun | .power p => some p | .squaring _ => none

/-- `normalizeM` with a guard that stops at the first power above `limit`. -/
private def stopAt (limit : Nat) (char? : Option Nat) (e : RingExpr) :
    Except LiteralPower Lean.Grind.CommRing.Poly :=
  normalizeM (pure ())
    (fun | .power st => if st.bits ≤ limit then pure () else throw st | .squaring _ => pure ())
    char? e

private def big : RingExpr := .pow (.add (.mul (.num 3) (.var 0)) (.num 1)) 40

private def runPower : RingExpr := .pow (.add (.var 0) (.num 1)) 200
private def termPowers : List RingExpr :=
  [.pow (.mul (.var 0) (.var 1)) 300, .pow (.mul (.num 2) (.var 0)) 300,
    .pow (.mul (.num (-3)) (.var 1)) 77, .pow (.add (.num 2) (.num 3)) 50, .pow (.neg (.var 0)) 7]

-- `normalize` computes core's normal form: a power of a base with several terms
-- past the run length, and powers of one-term bases, which it squares.
#guard (runPower :: termPowers).all fun e =>
  normalize none e == e.toPoly && [2, 7, 101].all fun c => normalize (some c) e == e.toPolyC c

-- With pure `tick` and `guard`, `normalizeM` is `normalize`, in every mode.
#guard ([e1, e2, e3, e4, e5, big, .pow (.num 3) 100, .pow (.intCast (-3)) 7,
    .pow (.natCast 5) 4, .neg (.num 100), .pow e3 4, runPower] ++ termPowers).all fun e =>
  [none, some 0, some 2, some 7, some 101].all fun c =>
    Id.run (normalizeM (pure ()) (fun _ => pure ()) c e) == normalize c e
-- A power of a variable is one monomial, whatever its exponent: no literal power.
#guard steps none (.pow (.var 0) (10 ^ 9)) == []
-- A power of a numeral is one bignum power of the product of the sizes; modulo 7
-- it is reduced only after it is computed.
#guard (steps none (.pow (.num 3) 100)).map (fun st => (st, st.bits)) == [(⟨2, 100, true⟩, 200)]
#guard steps (some 7) (.pow (.num 3) 100) == [⟨2, 100, true⟩]
-- A literal of at most one bit keeps one bit at any power.
#guard (steps none (.pow (.intCast (-1)) (10 ^ 9))).map (·.bits) == [1]
/-- The number of polls `normalizeM` makes. -/
private def ticks (char? : Option Nat) (e : RingExpr) : Nat :=
  ((normalizeM (modify (· + 1)) (fun _ => pure ()) char? e : StateM Nat _).run 0).2

-- A product polls at every term of its left factor, a constant included, and a
-- power at every step.
#guard ticks none (.mul (.num 2) (.var 0)) == 1
#guard ticks none (.mul (.add (.var 0) (.num 1)) (.var 1)) == 2
#guard ticks (some 7) (.mul (.num 2) (.var 0)) == 1
#guard ticks none (.pow (.add (.var 0) (.num 1)) 5) == 4 + 4 * 2
-- A power of a base with one term is squared: one step, then one per bit below
-- the leading one.
#guard ticks none (.pow (.mul (.var 0) (.var 1)) 1000) == 2 + 1 + 9
#guard ticks (some 7) (.pow (.mul (.var 0) (.var 1)) 1000) == 2 + 1 + 9
#guard ticks none (.pow (.mul (.var 0) (.var 1)) (2 ^ 100)) == 2 + 1 + 100
-- Without characteristic a power of a one-term base passes its coefficient to the
-- guard, marked as not a literal; modulo the characteristic the coefficients stay
-- reduced.
#guard steps none (.pow (.mul (.num 2) (.var 0)) 100) == [⟨2, 100, false⟩]
#guard steps (some 0) (.pow (.mul (.num 2) (.var 0)) 100) == [⟨2, 100, false⟩]
-- In `((2 ^ 64) ^ 64) ^ 64` only `2 ^ 64` is a literal power; the outer two are powers of
-- the coefficient of a constant. The last has a 4097-bit coefficient: its result has at
-- least `4096 * 64 + 1` bits, which `2 ^ 262144` attains, below the upper bound.
#guard steps none (.pow (.pow (.pow (.num 2) 64) 64) 64) ==
  [⟨2, 64, true⟩, ⟨65, 64, false⟩, ⟨4097, 64, false⟩]
#guard (LiteralPower.minBits ⟨4097, 64, false⟩, LiteralPower.bits ⟨4097, 64, false⟩) ==
  (262145, 262208)
#guard intBits (2 ^ 262144) == 262145
#guard LiteralPower.minBits ⟨1, 10 ^ 12, false⟩ == 1
#guard LiteralPower.describe ⟨4097, 64, false⟩ ==
  "a power of a 4097-bit coefficient to the exponent 64"
#guard steps (some 7) (.pow (.mul (.num 2) (.var 0)) 100) == []
-- In every mode the squaring of a one-term base above the exponent `1` is passed to
-- the guard after the power of its coefficient, since the kernel replays it one level
-- per bit; a literal power and an exponent of `1` are not squarings.
#guard guarded none (.pow (.mul (.num 2) (.var 0)) 100) == [.power ⟨2, 100, false⟩, .squaring 100]
#guard guarded (some 7) (.pow (.mul (.num 2) (.var 0)) 100) == [.squaring 100]
#guard guarded (some 0) (.pow (.mul (.num 2) (.var 0)) 100) == [.power ⟨2, 100, false⟩, .squaring 100]
#guard guarded none (.pow (.mul (.num 2) (.var 0)) 1) == []
#guard guarded none (.pow (.num 3) 100) == [.power ⟨2, 100, true⟩]
#guard squaringBits 512 == 512
-- A sum of literal powers polls before each power.
#guard ticks none (.add (.pow (.num 3) 5) (.pow (.num 2) 7)) == 2
#guard ticks (some 7) (.pow (.num 3) 5) == 1
-- The charge is the size bound at any exponent; the session declines a power above
-- `kernelNumeralBits` by name, and `natPow` squares above the exponent `2 ^ 24`.
#guard LiteralPower.bits ⟨2, 2 ^ 32, true⟩ == 2 ^ 33
#guard [2, 3, 7].all fun m => [0, 1, 5, 2 ^ 24, 2 ^ 24 + 1].all fun k =>
  natPow m k == m ^ k
#guard (List.range 40).all fun k => sqPow 3 6 k == 3 ^ k
-- A literal power is `n ^ k`; a power of `0`, `1` or `-1` is computed without `Nat.pow`, so an
-- exponent of `2 ^ 32` or more, which the kernel's `Nat.pow` refuses, normalizes.
#guard [0, 1, -1, 2, -3].all fun n => (List.range 6).all fun k => litPow n k == n ^ k
#guard normalize none (.pow (.num 1) 10000000000) == .num 1
#guard normalize none (.pow (.num (-1)) 10000000001) == .num (-1)
#guard normalize none (.pow (.num 0) 10000000000) == .num 0
#guard normalize none (.pow (.intCast (-1)) 10000000000) == .num 1
#guard normalize none (.pow (.natCast 1) 10000000001) == .num 1
#guard normalize (some 7) (.pow (.num (-1)) 10000000001) == .num 6
#guard steps none (.pow (.num (-1)) 10000000001) == [⟨1, 10000000001, true⟩]
-- Products, negations and powers of sums cost time in their operands, and are
-- interrupted between steps rather than guarded.
#guard steps none big == []
#guard steps (some 101) (.neg (.num 100)) == []
-- The guard stops at the first power above the limit: `3 ^ 40` is bounded by
-- 80 bits.
#guard match stopAt 64 none (.add big (.pow (.num 3) 40)) with
  | .error st => st == ⟨2, 40, true⟩ && st.bits == 80
  | .ok _ => false
#guard match stopAt 80 none (.add big (.pow (.num 3) 40)) with
  | .ok p => p == normalize none (.add big (.pow (.num 3) 40))
  | .error _ => false

private def m2 (a b : Nat) : Mono 2 :=
  Mono.mul (Mono.scale a (Mono.unit 0)) (Mono.scale b (Mono.unit 1))

-- monomials in Grind's increasing variable order and in any other order
#guard monoOfMon? 2 (.mult ⟨0, 2⟩ (.mult ⟨1, 1⟩ .unit)) == some (m2 2 1)
#guard monoOfMon? 2 (.mult ⟨1, 1⟩ (.mult ⟨0, 2⟩ .unit)) == some (m2 2 1)
#guard monoOfMon? 2 (.mult ⟨0, 1⟩ (.mult ⟨2, 1⟩ .unit)) == none

-- polynomial translation checks every variable, including in the last term
#guard polyTerms? 2 (.add 3 (.mult ⟨0, 1⟩ .unit) (.num 2)) == some [(m2 1 0, 3), (Mono.zero, 2)]
#guard polyTerms? 2 (.num 0) == some []
#guard polyTerms? 1 (.add 1 (.mult ⟨0, 1⟩ .unit) (.add 1 (.mult ⟨1, 1⟩ .unit) (.num 0))) == none

#guard convertTerms? 2 none e1 == some [(m2 1 0, 1), (m2 0 1, 1)]
#guard convertTerms? 2 none e2 == some [(m2 2 0, 1), (m2 1 1, 2), (m2 0 2, 1)]
#guard convertTerms? 2 none e3 == some [(m2 2 0, 1), (m2 1 1, 2), (m2 0 2, 1), (m2 1 0, -2)]
#guard convertTerms? 2 none e4 == some [(m2 3 0, 1)]
#guard convertTerms? 2 none e5 == some [(Mono.zero, -3)]
#guard convertTerms? 2 none (.intCast (-4)) == some [(Mono.zero, -4)]
#guard convertTerms? 2 none (.num 0) == some []
-- an identifier outside the sealed size is an error, never reduced modulo the size
#guard convertTerms? 1 none e1 == none
-- even when normalization cancels it
#guard convertTerms? 0 none (.sub (.var 0) (.var 0)) == none
#guard convertTerms? 1 (some 3) (.mul (.num 3) (.var 1)) == none
#guard convertTerms? 0 none (.num 5) == some [(Mono.zero, 5)]
-- characteristic-aware normalization
#guard convertTerms? 2 (some 7) (.pow e1 7) == some [(m2 7 0, 1), (m2 0 7, 1)]
#guard convertTerms? 2 (some 7) (.mul (.num 7) (.var 0)) == some []
#guard convertTerms? 2 (some 0) e3 == convertTerms? 2 none e3

-- the same conversions decided by kernel reduction
example : convertTerms? 2 none (.pow (.sub (.var 0) (.var 1)) 2) =
    some [(m2 2 0, 1), (m2 1 1, -2), (m2 0 2, 1)] := by
  decide +kernel

example : convertTerms? 2 (some 5) (.pow e1 5) = some [(m2 5 0, 1), (m2 0 5, 1)] := by
  decide +kernel

-- the requested comparator orders the terms, collisions merge, mapped zeros vanish
#guard (ofIntTerms (cmp := Mono.lex) id [(m2 2 0, 1), (m2 0 3, 1)]).termsList ==
  [(m2 0 3, 1), (m2 2 0, 1)]
#guard (ofIntTerms (cmp := Mono.grevlex) id [(m2 0 3, 1), (m2 2 0, 1)]).termsList ==
  [(m2 2 0, 1), (m2 0 3, 1)]
#guard (ofIntTerms (cmp := Mono.lex) id [(m2 1 0, 1), (m2 1 0, 2)]).termsList == [(m2 1 0, 3)]
#guard (ofIntTerms (cmp := Mono.lex) id [(m2 1 0, 1), (m2 1 0, -1)]).termsList == []
#guard (ofIntTerms (cmp := Mono.lex) (fun k => (k % 2 : Int))
  [(m2 1 0, 2), (m2 0 1, 3)]).termsList == [(m2 0 1, 1)]
#guard ((convertTerms? 2 none e1).map (ofIntTerms (cmp := Mono.lex) (C := Int) id)).map (·.termsList) ==
  some [(m2 0 1, 1), (m2 1 0, 1)]
#guard ((convertTerms? 1 none e1).map (ofIntTerms (cmp := Mono.lex) (C := Int) id)).isNone
#guard ((convertTerms? 2 (some 7) (.pow e1 7)).map (ofIntTerms (cmp := Mono.lex) (C := Int) id)).map (·.termsList) ==
  some [(m2 0 7, 1), (m2 7 0, 1)]
#guard ((convertTerms? 2 none (.sub e1 e1)).map (ofIntTerms (cmp := Mono.lex) (C := Int) id)).map (·.termsList) == some []

/-! # Conditions -/

private def cond (prop : Lean.Expr) (provider : Name) (reason : String) : Condition :=
  { proposition := prop, provider := provider, source := prop, operation := "pivot",
    reason := reason }

private def propA : Lean.Expr := mkConst ``True
private def propB : Lean.Expr := mkConst ``False

#guard ((({} : Conditions).add (cond propA `p "r")).add (cond propA `p "r")).items.size == 1
#guard ((({} : Conditions).add (cond propA `p "r")).add (cond propA `p "s")).items.size == 2
#guard (((({} : Conditions).add (cond propB `p "r")).add (cond propA `p "r")).add
  (cond propB `p "r")).items.map (·.proposition.constName!) == #[``False, ``True]
#guard (dedupConditions #[cond propA `p "r", cond propA `p "r"]).size == 1
#guard (dedupConditions #[cond propA `p "r", cond propA `q "r"]).size == 2
#guard (dedupConditions #[cond propA `p "r", cond propB `p "r"]).size == 2
#guard (dedupConditions #[cond propB `p "r", cond propA `p "r", cond propB `p "r"]).map
  (·.proposition.constName!) == #[``False, ``True]

/-! # Property results -/

-- A property result of each evidence form type-checks: a direct theorem proves
-- the property, and a soundness theorem applied to a proof that the checked
-- certificate is `true` proves it.
run_meta do
  let property := mkConst ``True
  let direct : PropertyResult :=
    { value := mkNatLit 0, property, evidence := .theorem (mkConst ``True.intro),
      conditions := #[cond propA `p "r"] }
  let soundness ← Lean.Meta.withLocalDeclD `h (← Lean.Meta.mkEq (mkConst ``Bool.true)
      (mkConst ``Bool.true)) fun h => Lean.Meta.mkLambdaFVars #[h] (mkConst ``True.intro)
  let certified : PropertyResult :=
    { value := mkNatLit 0, property,
      evidence := .certificate (mkConst ``Bool.true) soundness }
  for r in [direct, certified] do
    let proof ← match r.evidence with
      | .theorem proof => pure proof
      | .certificate c soundness => do
        pure (mkApp soundness (← Lean.Meta.mkEqRefl c))
    Lean.Meta.check proof
    unless ← Lean.Meta.isDefEq (← Lean.Meta.inferType proof) r.property do
      throwError "property evidence does not prove the property"
  unless direct.conditions.size == 1 && certified.conditions.isEmpty &&
      certified.usage == Budget.zero do
    throwError "property result fields"

/-! # Sessions -/

private def expect (ok : Bool) (message : String) : MetaM Unit := do
  unless ok do throwError "conformance failure: {message}"

private def intExpr : Lean.Expr := mkConst ``Int

private def finExpr (n : Nat) : Lean.Expr := mkApp (mkConst ``Fin) (mkNatLit n)

private def natLit (n : Nat) : Lean.Expr := mkNatLit n

private def intLit (n : Nat) : MetaM Lean.Expr :=
  mkAppOptM ``OfNat.ofNat #[intExpr, mkRawNatLit n, none]

private def add (a b : Lean.Expr) : MetaM Lean.Expr := mkAppM ``HAdd.hAdd #[a, b]
private def mul (a b : Lean.Expr) : MetaM Lean.Expr := mkAppM ``HMul.hMul #[a, b]
private def sub (a b : Lean.Expr) : MetaM Lean.Expr := mkAppM ``HSub.hSub #[a, b]
private def pow (a b : Lean.Expr) : MetaM Lean.Expr := mkAppM ``HPow.hPow #[a, b]
private def div (a b : Lean.Expr) : MetaM Lean.Expr := mkAppM ``HDiv.hDiv #[a, b]

/-- Add the interpretation proof of an entry as a theorem, abstracting the
free variables, so the kernel checks it. -/
private def kernelCheck (fvars : Array Lean.Expr) (entry : RingEntry) : MetaM Unit := do
  let ty ← inferType entry.result.proof
  let ty ← mkForallFVars fvars ty
  let val ← mkLambdaFVars fvars entry.result.proof
  let name ← mkFreshUserName `Hex.ReflectConformance.proof
  addDecl (.thmDecl { name, levelParams := [], type := ty, value := val })
  -- the proof relates the interpretation of the quoted value to the caller's source
  let some (_, lhs, rhs) := (← instantiateMVars (← inferType entry.result.proof)).eq?
    | throwError "proof is not an equality"
  expect (← isDefEq lhs entry.result.interpretation) "interpretation mismatch"
  expect (← isDefEq rhs entry.input) "source mismatch"

private def terms (entry : RingEntry) : List (List Nat × Int) :=
  entry.conversion.terms.map fun t => (t.1.toList, t.2)

private def entry (bt : RingBatch) (i : Nat) : MetaM RingEntry :=
  match bt.entries[i]? with
  | some e => pure e
  | none => throwError "missing batch entry {i}"

private def showTerms (entries : Array RingEntry) : String :=
  "\n".intercalate (entries.toList.map fun e => toString (repr (terms e)))

private def checkProofs : Hex.Reflect.Config := { checkProofs := true }

-- Repeated atoms share one index, different atoms differ, division is one
-- atom, and every proof is kernel-checked against the caller's source.
/--
info: batch over Int: sealed 3 entries 5
[([1, 0, 0], 1), ([0, 1, 0], 1)]
[([2, 0, 0], 1), ([1, 1, 0], 2), ([0, 2, 0], 1)]
[([2, 0, 0], 1), ([1, 1, 0], 2), ([0, 2, 0], 1), ([1, 0, 0], -2)]
[([3, 0, 0], 1)]
[([0, 1, 0], 1), ([0, 0, 1], 1)]
-/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
  withLocalDeclD `y intExpr fun y => do
    let s1 ← add x y
    let s2 ← mul s1 s1
    let s3 ← sub s2 (← mul (← intLit 2) x)
    let s4 ← pow x (natLit 3)
    let s5 ← add (← div x y) y
    match ← reflectRingBatch #[s1, s2, s3, s4, s5] .grevlex checkProofs with
    | .success bt _ =>
      logInfo m!"batch over Int: sealed {bt.sealed.n} entries {bt.entries.size}\n\
        {showTerms bt.entries}"
      expect (bt.sealed.atoms.size == 3) "three atoms"
      expect (bt.sealed.atoms[0]! == x && bt.sealed.atoms[1]! == y) "atom order"
      for e in bt.entries do
        expect (e.conversion.sealed.n == 3) "one sealed size"
        expect (e.conversion.char? == none)
          "characteristic 0 normalizes without characteristic evidence"
        expect (e.reflected.charInst?.map (·.2) == some 0)
          "the reified view keeps the characteristic evidence 0"
        kernelCheck #[x, y] e
      let ctxs := bt.entries.filterMap fun e =>
        (e.result.proof.find? (·.isAppOf ``Hex.Reflect.eval₂_normalize_ctx)).map
          fun t => t.getAppArgs[t.getAppNumArgs - 5]!
      expect (ctxs.size == bt.entries.size && ctxs.all (Lean.Meta.Sym.isSameExpr · ctxs[0]!))
        "every entry shares one denotation context"
    | o => throwError (o.toMessageData fun _ => m!"?")

-- Characteristic 7: the freshman's dream, and the zero polynomial.
/--
info: batch over Fin 7: sealed 2
[([7, 0], 1), ([0, 7], 1)]
[]
-/
#guard_msgs in
run_meta do
  withLocalDeclD `a (finExpr 7) fun a => do
  withLocalDeclD `b (finExpr 7) fun b => do
    let s1 ← pow (← add a b) (natLit 7)
    let seven ← mkAppOptM ``OfNat.ofNat #[finExpr 7, mkRawNatLit 7, none]
    let s2 ← mul seven a
    match ← reflectRingBatch #[s1, s2] .lex checkProofs with
    | .success bt _ =>
      logInfo m!"batch over Fin 7: sealed {bt.sealed.n}\n{showTerms bt.entries}"
      for e in bt.entries do
        expect (e.conversion.char? == some 7) "characteristic 7"
        kernelCheck #[a, b] e
    | o => throwError (o.toMessageData fun _ => m!"?")

-- Casts, a symbolic exponent as an atom, and an empty environment.
/--
info: casts and atoms: sealed 2
[([1, 0], 1), ([0, 0], 3)]
[([0, 0], -2)]
[([0, 1], 1)]
---
info: constant batch: sealed 0
[([], 5)]
-/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    let three ← mkAppOptM ``NatCast.natCast #[intExpr, none, natLit 3]
    let s1 ← add x three
    let minusTwo ← mkAppOptM ``IntCast.intCast
      #[intExpr, none, ← mkAppM ``Neg.neg #[← intLit 2]]
    let s3 ← pow x k
    match ← reflectRingBatch #[s1, minusTwo, s3] .lex checkProofs with
    | .success bt _ =>
      logInfo m!"casts and atoms: sealed {bt.sealed.n}\n{showTerms bt.entries}"
      expect ((← entry bt 2).reflected.expr == .var 1) "symbolic power is one atom"
      for e in bt.entries do kernelCheck #[x, k] e
    | o => throwError (o.toMessageData fun _ => m!"?")
    match ← reflectRingBatch #[← intLit 5] .lex checkProofs with
    | .success bt _ =>
      logInfo m!"constant batch: sealed {bt.sealed.n}\n{showTerms bt.entries}"
      kernelCheck #[] (← entry bt 0)
    | o => throwError (o.toMessageData fun _ => m!"?")

-- The empty batch seals at size zero.
/-- info: empty batch: sealed 0, entries 0 -/
#guard_msgs in
run_meta do
  match ← reflectRingBatch #[] .lex with
  | .success bt _ => logInfo m!"empty batch: sealed {bt.sealed.n}, entries {bt.entries.size}"
  | o => throwError (o.toMessageData fun _ => m!"?")

-- A wrong addition instance makes the application one atom and does not
-- reuse the view cached for the exact instance.
/-- info: wrong instance: views 2, atoms 3 -/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
  withLocalDeclD `y intExpr fun y => do
    let good ← add x y
    let weird := mkApp2 (mkConst ``instHAdd [.zero]) intExpr
      (mkApp2 (mkConst ``Add.mk [.zero]) intExpr
        (mkLambda `a .default intExpr (mkLambda `b .default intExpr
          (mkApp2 (mkConst ``Int.mul) (.bvar 1) (.bvar 0)))))
    let bad := mkAppN (mkConst ``HAdd.hAdd [.zero, .zero, .zero])
      #[intExpr, intExpr, intExpr, weird, x, y]
    Hex.Reflect.run do
      let .success r1 _ ← reifyCommRing good | throwError "good input declined"
      let .success r2 _ ← reifyCommRing bad | throwError "bad input declined"
      expect (r1.expr == .add (.var 0) (.var 1)) "exact instance is recognized"
      expect (r2.expr == .var 2) "wrong instance is one atom"
      let st ← getThe Hex.Reflect.State
      logInfo m!"wrong instance: views {st.views.ring.size}, atoms {st.vars.atoms.size}"

-- Unresolved metavariables decline before any view is cached; unclassified
-- carriers and mismatched views decline.
/--
info: unresolved metavariable in
  x + ?m
---
info: views cached: 0
---
info: no supported algebraic structure on carrier
  String
---
info: requested a commutative ring view but the carrier classifies as commutative semiring
---
info: requested a commutative semiring view but the carrier classifies as commutative ring
-/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
  withLocalDeclD `s (mkConst ``String) fun s => do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let m ← mkFreshExprMVar intExpr (userName := `m)
    let hole ← add x m
    Hex.Reflect.run do
      let first ← reifyCommRing hole
      let .declined d _ := first | throwError "expected a decline"
      expect (first.usage == Budget.zero) "a reification decline consumes no budget"
      logInfo d.toMessageData
      logInfo m!"views cached: {(← getThe Hex.Reflect.State).views.ring.size}"
      let .declined d _ ← reifyCommRing (← mkAppM ``String.append #[s, s])
        | throwError "expected a decline"
      logInfo d.toMessageData
      let .declined d _ ← reifyCommRing (← add n n) | throwError "expected a decline"
      logInfo d.toMessageData
      let .declined d _ ← reifyCommSemiring (← add x x) | throwError "expected a decline"
      logInfo d.toMessageData
      expect ((← declines).size == 4 && (← failures).isEmpty)
        "the session records every decline and no failure"

-- Semiring batches reify and seal, retaining the reflected expression and
-- the atom array, and offer no ring conversion. A symbolic top-level power,
-- which the pinned semiring reifier does not accept, is one atom.
/--
info: semiring: sealed 3, reflected Lean.Grind.CommRing.Expr.add
  (Lean.Grind.CommRing.Expr.mul (Lean.Grind.CommRing.Expr.var 0) (Lean.Grind.CommRing.Expr.var 1))
  (Lean.Grind.CommRing.Expr.num 3)
---
info: symbolic semiring power: Lean.Grind.CommRing.Expr.var 2
-/
#guard_msgs in
run_meta do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
  withLocalDeclD `k (mkConst ``Nat) fun k => do
    let e ← add (← mul n k) (natLit 3)
    let p ← pow n k
    Hex.Reflect.run do
      let .success r _ ← reifyCommSemiring e | throwError "semiring input declined"
      let .success rp _ ← reifyCommSemiring p | throwError "symbolic power declined"
      let s ← sealAtoms
      let .success sr _ ← sealSemiring r s | throwError "sealing failed"
      logInfo m!"semiring: sealed {sr.sealed.n}, reflected {repr sr.reflected.expr}"
      logInfo m!"symbolic semiring power: {repr rp.expr}"
      expect (sr.sealed.atoms == #[n, k, p]) "atoms retained"
      if h : 2 < sr.sealed.n then
        expect (sr.sealed.atom ⟨2, h⟩ == p) "the atom at a sealed index"
      else throwError "sealed size"

-- One seal serves every semiring input reified before it; an input naming a
-- variable outside the seal, reification after sealing, and a seal taken in
-- another session are rejected.
/--
info: semiring seal: both inputs sealed 3, out-of-range rejected true, reification after sealing rejected true, foreign seal rejected true
-/
#guard_msgs in
run_meta do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
  withLocalDeclD `k (mkConst ``Nat) fun k => do
  withLocalDeclD `m (mkConst ``Nat) fun m => do
    let e ← add (← mul n k) (natLit 3)
    let foreign ← Hex.Reflect.run do
      let .success _ _ ← reifyCommSemiring e | throwError "declined"
      sealAtoms
    Hex.Reflect.run do
      let .success r _ ← reifyCommSemiring e | throwError "declined"
      let .success r2 _ ← reifyCommSemiring (← add (← mul k m) n) | throwError "declined"
      let s ← sealAtoms
      let .success sr _ ← sealSemiring r s | throwError "first input not sealed"
      let .success sr2 _ ← sealSemiring r2 s | throwError "second input not sealed"
      let outside ← sealSemiring { r with expr := .var 3 } s
      let late ← reifyCommSemiring (← add (← mul n m) (← mul m m))
      let foreignOutcome ← sealSemiring r foreign
      expect (sr.sealed.n == sr2.sealed.n) "one seal"
      logInfo m!"semiring seal: both inputs sealed {sr2.sealed.n}, out-of-range rejected \
        {outside.isFailure}, reification after sealing rejected {!late.isSuccess}, \
        foreign seal rejected {foreignOutcome.isFailure}"

-- Cache identity: the same canonical source is one view; each requested
-- comparator is one conversion, keyed by the quoted comparator rather than
-- by its name, so an order renamed to `lex` but comparing by `grevlex` hits
-- the `grevlex` conversion; and a different carrier is a different provider
-- selection.
/-- info: cache: views 2, conversions 3, provider selections 2 -/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
  withLocalDeclD `y intExpr fun y => do
  withLocalDeclD `a (finExpr 7) fun a => do
    let e ← add x y
    Hex.Reflect.run do
      let .success r _ ← reifyCommRing e | throwError "declined"
      let .success r' _ ← reifyCommRing (← add x y) | throwError "declined"
      let .success ra _ ← reifyCommRing (← add a a) | throwError "declined"
      expect (r.expr == r'.expr) "same view"
      let s ← sealAtoms
      let .success c1 _ ← convert r s .lex | throwError "conversion declined"
      let .success c2 _ ← convert r s .grevlex | throwError "conversion declined"
      let .success c3 _ ← convert r' s .lex | throwError "conversion declined"
      let impostor : MonoOrder := { MonoOrder.grevlex with name := MonoOrder.lex.name }
      let .success c4 _ ← convert r s impostor | throwError "conversion declined"
      let .success ca _ ← convert ra s .lex | throwError "conversion declined"
      expect (c1.key.cmp == MonoOrder.lex.quoteCmp 3 && c2.key.cmp == MonoOrder.grevlex.quoteCmp 3)
        "comparator quotations"
      expect (c4.key.cmp == c2.key.cmp && c4.key.cmp != c1.key.cmp)
        "a renamed comparator is keyed by its quotation"
      expect (c1.terms.map (fun t => (t.1.toList, t.2)) ==
        c3.terms.map (fun t => (t.1.toList, t.2))) "cached conversion"
      expect (c1.key.char? == none && ca.key.char? == some 7) "characteristic in the key"
      let st ← getThe Hex.Reflect.State
      logInfo m!"cache: views {st.views.ring.size}, conversions {st.converted.size}, \
        provider selections {st.providers.size}"
      let .success cg _ ← convert r s .grlex | throwError "conversion declined"
      expect (cg.key.cmp == mkApp (mkConst ``Hex.Mono.grlex) (mkNatLit 3))
        "the graded lexicographic comparator"

-- The coefficient interpretation is part of the conversion key: an explicit
-- provider whose interpretation is a different, definitionally equal term is a
-- separate conversion, and the first provider again is a cache hit.
/-- info: interpretation in the key: conversions 2 -/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
    Hex.Reflect.run do
      let .success r _ ← reifyCommRing (← add x x) | throwError "declined"
      let s ← sealAtoms
      let p ← intCoeffProvider (← ringOf r)
      let p' := { p with interp := .lam `z (mkConst ``Int) (mkApp p.interp (.bvar 0)) .default }
      let .success c1 _ ← convert r s .lex (some p) | throwError "declined"
      let .success c2 _ ← convert r s .lex (some p') | throwError "declined"
      let .success _ _ ← convert r s .lex (some p) | throwError "declined"
      expect (c1.key.interp != c2.key.interp) "the keys differ in the interpretation"
      logInfo m!"interpretation in the key: conversions {(← getThe Hex.Reflect.State).converted.size}"

-- The provider's auxiliary instances are part of the conversion key: a provider
-- differing only in them is a separate conversion that returns its own.
/-- info: auxiliary instances in the key: conversions 2, returned true -/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
    Hex.Reflect.run do
      let .success r _ ← reifyCommRing (← add x x) | throwError "declined"
      let s ← sealAtoms
      let p ← intCoeffProvider (← ringOf r)
      let p' := { p with auxInstances := #[p.zeroInst] }
      let .success _ _ ← convert r s .lex (some p) | throwError "declined"
      let .success c' _ ← convert r s .lex (some p') | throwError "declined"
      logInfo m!"auxiliary instances in the key: conversions \
        {(← getThe Hex.Reflect.State).converted.size}, returned \
        {c'.provider.auxInstances.size == 1}"

-- Seals of different sessions never coincide, even when both seal an empty
-- environment as their first seal: a constant reified in one session does not
-- accept the other's seal, for semiring sealing or ring conversion.
/-- info: empty foreign seal: semiring rejected true, conversion rejected true, own accepted true -/
#guard_msgs in
run_meta do
  let foreign ← Hex.Reflect.run sealAtoms
  Hex.Reflect.run do
    let .success sr _ ← reifyCommSemiring (← add (natLit 3) (natLit 4)) | throwError "declined"
    let .success r _ ← reifyCommRing (← add (← intLit 3) (← intLit 4)) | throwError "declined"
    let own ← sealAtoms
    expect (own.n == foreign.n && own.epoch == foreign.epoch) "same size and seal count"
    let semi ← sealSemiring sr foreign
    let conv ← convert r foreign .lex
    let mine ← convert r own .lex
    logInfo m!"empty foreign seal: semiring rejected {semi.isFailure}, conversion rejected \
      {conv.isFailure}, own accepted {mine.isSuccess}"

-- A reified value belongs to the session that reified it: one session's view
-- of `n`, whose variable indexes its own atoms, is rejected by another session
-- that reified `m` at the same index, with that session's own seal.
/-- info: foreign reified value: semiring rejected true, conversion rejected true -/
#guard_msgs in
run_meta do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
  withLocalDeclD `m (mkConst ``Nat) fun m => do
  withLocalDeclD `x intExpr fun x => do
  withLocalDeclD `y intExpr fun y => do
    let (sn, rx) ← Hex.Reflect.run do
      let .success sn _ ← reifyCommSemiring n | throwError "declined"
      let .success rx _ ← reifyCommRing x | throwError "declined"
      return (sn, rx)
    Hex.Reflect.run do
      let .success _ _ ← reifyCommSemiring m | throwError "declined"
      let .success _ _ ← reifyCommRing y | throwError "declined"
      let s ← sealAtoms
      let semi ← sealSemiring sn s
      let conv ← convert rx s .lex
      logInfo m!"foreign reified value: semiring rejected {semi.isFailure}, conversion rejected \
        {conv.isFailure}"

-- The session check comes before classification: a foreign ring view whose
-- classification identity is out of range in this session, and a hand-built
-- view with no session, fail with the session message rather than declining.
/--
info: out-of-range foreign view: internal error: the reified value does not belong to this session
---
info: anonymous view: internal error: the reified value does not belong to this session
-/
#guard_msgs in
run_meta do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
  withLocalDeclD `x intExpr fun x => do
    let rx ← Hex.Reflect.run do
      let .success rx _ ← reifyCommRing x | throwError "declined"
      return rx
    let report (label : String) (o : ProviderOutcome Conversion) : MetaM Unit :=
      match o with
      | .failure f => logInfo m!"{label}: {f.toMessageData}"
      | _ => logInfo m!"{label}: not a failure"
    Hex.Reflect.run do
      -- this session classifies only a semiring, so it has no ring at `rx.ringId`
      let .success _ _ ← reifyCommSemiring n | throwError "declined"
      let s ← sealAtoms
      report "out-of-range foreign view" (← convert rx s .lex)
      report "anonymous view" (← convert { rx with session := .anonymous } s .lex)

-- Every field of a conversion key takes part in cache identity: a key agrees
-- with itself, and changing any one field, including the exact characteristic
-- evidence to a definitionally equal term, gives a key that does not agree.
-- The carrier is `Fin 7`: only a positive characteristic is recorded in the key
-- (characteristic `0` normalizes without evidence), so `Int` would have no
-- evidence field to vary.
/--
info: conversion key: self true; differing in source false, carrier false, view false,
classification false, structure instances false, one structure instance false, epoch false,
size false,
characteristic false, evidence false, provider false, coefficient type false,
coefficient instances false, cast false, interpretation false,
auxiliary instances false, comparator false
-/
#guard_msgs (whitespace := lax) in
run_meta do
  withLocalDeclD `x (finExpr 7) fun x => do
  withLocalDeclD `y (finExpr 7) fun y => do
    Hex.Reflect.run do
      let .success r _ ← reifyCommRing (← add x x) | throwError "declined"
      let .success r' _ ← reifyCommRing (← add x y) | throwError "declined"
      let s ← sealAtoms
      let .success c _ ← convert r s .lex | throwError "declined"
      let .success cg _ ← convert r s .grevlex | throwError "declined"
      let k := c.key
      let some inst := k.charInst? | throwError "no characteristic evidence"
      let wrap (e : Lean.Expr) : MetaM Lean.Expr := mkAppM ``id #[e]
      let v := k.reflected
      let variants : List (String × Hex.Reflect.ConversionKey) :=
        [("source", { k with reflected := r'.key }),
         ("carrier", { k with reflected := { v with carrier := mkConst ``Nat } }),
         ("view", { k with reflected := { v with view := .commSemiring } }),
         ("classification", { k with reflected := { v with structureId := v.structureId + 1 } }),
         ("structure instances", { k with reflected := { v with instances := v.instances.pop } }),
         ("one structure instance",
           { k with reflected := { v with instances := v.instances.set! 0 (← wrap v.instances[0]!) } }),
         ("epoch", { k with epoch := k.epoch + 1 }),
         ("size", { k with n := k.n + 1 }),
         ("characteristic", { k with char? := some 5 }),
         ("evidence", { k with charInst? := some (← wrap inst) }),
         ("provider", { k with provider := { k.provider with name := `other } }),
         ("coefficient type", { k with coeffType := mkConst ``Nat }),
         ("coefficient instances", { k with coeffInstances := k.coeffInstances.pop }),
         ("cast", { k with ofInt := ← wrap k.ofInt }),
         ("interpretation", { k with interp := ← wrap k.interp }),
         ("auxiliary instances", { k with auxInstances := #[inst] }),
         ("comparator", cg.key)]
      let parts := variants.map fun (name, v) => s!"{name} {k.agrees v}"
      logInfo m!"conversion key: self {k.agrees k}; differing in {", ".intercalate parts}"

-- In characteristic `0` the key records no characteristic and no evidence,
-- while the classification keeps the exact evidence: over `Int` the key has
-- `char? = none` and `charInst? = none`, the ring's `charInst?` records `0`,
-- and every remaining field still takes part in identity. A key that claims
-- characteristic `0` or carries the classification's evidence does not agree.
/--
info: characteristic-0 key: characteristic none, evidence none, ring characteristic 0; self true;
differing in source false, carrier false, view false, classification false,
structure instances false, one structure instance false, epoch false,
size false, characteristic 0 false, evidence false, provider false, coefficient type false,
coefficient instances false, cast false, interpretation false,
auxiliary instances false, comparator false
-/
#guard_msgs (whitespace := lax) in
run_meta do
  withLocalDeclD `x intExpr fun x => do
  withLocalDeclD `y intExpr fun y => do
    Hex.Reflect.run do
      let .success r _ ← reifyCommRing (← add x x) | throwError "declined"
      let .success r' _ ← reifyCommRing (← add x y) | throwError "declined"
      let s ← sealAtoms
      let .success c _ ← convert r s .lex | throwError "declined"
      let .success cg _ ← convert r s .grevlex | throwError "declined"
      let k := c.key
      let some (inst, ringChar) := r.charInst? | throwError "no classification evidence"
      let wrap (e : Lean.Expr) : MetaM Lean.Expr := mkAppM ``id #[e]
      let v := k.reflected
      let variants : List (String × Hex.Reflect.ConversionKey) :=
        [("source", { k with reflected := r'.key }),
         ("carrier", { k with reflected := { v with carrier := mkConst ``Nat } }),
         ("view", { k with reflected := { v with view := .commSemiring } }),
         ("classification", { k with reflected := { v with structureId := v.structureId + 1 } }),
         ("structure instances", { k with reflected := { v with instances := v.instances.pop } }),
         ("one structure instance",
           { k with reflected := { v with instances := v.instances.set! 0 (← wrap v.instances[0]!) } }),
         ("epoch", { k with epoch := k.epoch + 1 }),
         ("size", { k with n := k.n + 1 }),
         ("characteristic 0", { k with char? := some 0 }),
         ("evidence", { k with charInst? := some inst }),
         ("provider", { k with provider := { k.provider with name := `other } }),
         ("coefficient type", { k with coeffType := mkConst ``Nat }),
         ("coefficient instances", { k with coeffInstances := k.coeffInstances.pop }),
         ("cast", { k with ofInt := ← wrap k.ofInt }),
         ("interpretation", { k with interp := ← wrap k.interp }),
         ("auxiliary instances", { k with auxInstances := k.auxInstances.push inst }),
         ("comparator", cg.key)]
      let parts := variants.map fun (name, v) => s!"{name} {k.agrees v}"
      let evidence := if k.charInst?.isSome then "some" else "none"
      logInfo m!"characteristic-0 key: characteristic {k.char?}, evidence {evidence}, \
        ring characteristic {ringChar}; self {k.agrees k}; differing in {", ".intercalate parts}"

-- Atom lookup: the first and the last identifier return their atoms, and the
-- first identifier past the end is an internal failure, recorded on the session.
/-- info: atom lookup: first true, last true, past the end failed true, failures 1 -/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
  withLocalDeclD `y intExpr fun y => do
    Hex.Reflect.run do
      let .success _ _ ← reifyCommRing (← add x y) | throwError "declined"
      let first := (← getAtom 0) == x
      let last := (← getAtom 1) == y
      let failed ← try discard (getAtom 2); pure false catch _ => pure true
      let failures := (← getThe Hex.Reflect.State).failures.size
      expect ((← Hex.Reflect.failures).size == failures) "the failures accessor"
      logInfo m!"atom lookup: first {first}, last {last}, past the end failed {failed}, \
        failures {failures}"

-- A guard is a decline carrying the dimension, the power that tripped it with
-- its operand sizes, and the usage of the whole batch so far. The guard is
-- checked on every power of a numeral literal before it runs.
/--
info: coefficient bits (uninterruptible-evaluation guard) exceeded: limit 16, requested 24 by a power of a 2-bit literal to the exponent 12
---
info: batch usage: coefficient bits 0
-/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
    -- `3 ^ 12` is bounded by 24 bits, above the limit of 16.
    let cfg : Hex.Reflect.Config := { budget := { coefficientBits := 16 } }
    let three ← intLit 3
    match ← reflectRingBatch #[← add x (← pow three (natLit 12))] .lex cfg with
    | .declined d u =>
      logInfo d.toMessageData
      logInfo m!"batch usage: coefficient bits {u.coefficientBits}"
    | o => throwError (o.toMessageData fun _ => m!"?")

-- After an earlier entry has charged the guard, a later decline reports that
-- charge as the usage of the batch.
/--
info: batch usage after a charged entry: coefficient bits 10
-/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
    let cfg : Hex.Reflect.Config := { budget := { coefficientBits := 16 } }
    let three ← intLit 3
    let ok ← add x (← pow three (natLit 5))
    let bad ← add x (← pow three (natLit 12))
    let outcome ← reflectRingBatch #[ok, bad] .lex cfg
    expect (outcome.usage.coefficientBits == 10) "the usage of a declined outcome"
    match outcome with
    | .declined _ u =>
      logInfo m!"batch usage after a charged entry: coefficient bits {u.coefficientBits}"
    | o => throwError (o.toMessageData fun _ => m!"?")

-- A batch mixing two carriers declines before sealing, and reports the
-- reification usage.
/--
info: a batch must use one carrier, but found both
  Int
and
  Fin 7
-/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
  withLocalDeclD `a (finExpr 7) fun a => do
    match ← reflectRingBatch #[x, a] .lex with
    | .declined d _ => logInfo d.toMessageData
    | o => throwError (o.toMessageData fun _ => m!"?")

-- A numeral with a nonstandard `OfNat` instance is accepted by the pinned
-- reifier as the literal `2`, so the denoted syntax is not the source; the
-- session reports an ill-typed proof rather than a success.
/-- info: failure: generated proof is ill-typed: the denoted reflected syntax is not definitionally the source -/
#guard_msgs in
run_meta do
  let inst37 := mkApp2 (mkConst ``OfNat.mk [.zero]) intExpr
    (mkApp3 (mkConst ``OfNat.ofNat [.zero]) intExpr (mkRawNatLit 37)
      (mkApp (mkConst ``instOfNat) (mkRawNatLit 37)))
  let e := mkApp3 (mkConst ``OfNat.ofNat [.zero]) intExpr (mkRawNatLit 2) inst37
  logInfo ((← reflectRingBatch #[e] .lex).toMessageData fun _ => m!"converted")

-- A metavariable assigned between attempts no longer declines.
/--
info: unresolved metavariable in
  x * ?m + ?m
---
info: after assignment: [([1, 1], 1), ([0, 1], 1)]
-/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
  withLocalDeclD `y intExpr fun y => do
    let m ← mkFreshExprMVar intExpr (userName := `m)
    let hole ← add (← mul x m) m
    Hex.Reflect.run do
      let .declined d _ ← reifyCommRing hole | throwError "expected a decline"
      logInfo d.toMessageData
      m.mvarId!.assign y
      let .success r _ ← reifyCommRing hole | throwError "expected a success"
      let s ← sealAtoms
      let .success c _ ← convert r s .lex | throwError "conversion declined"
      logInfo m!"after assignment: {repr (c.terms.map fun t => (t.1.toList, t.2))}"

/-! # Providers -/

-- Importing providers changes selection only: the views still reify,
-- malformed evidence is a failure, equal priorities are an ambiguity decline,
-- a recognized decline propagates, and an unclaimed carrier keeps the integer
-- provider.
/--
info: failure: invalid evidence from provider Hex.ReflectConformance.bogusCoefficients: laws is not a well-typed value of the expected type
---
info: declined: ambiguous providers for commutative-ring normalization: [Hex.ReflectConformance.rivalCoefficients,
 Hex.ReflectConformance.otherCoefficients]
---
info: failure: invalid evidence from provider Hex.ReflectConformance.malformedInstanceCoefficients: LawfulBEq instance is not a well-typed value of the expected type
---
info: declined: unsupported source type
  Fin 23
---
info: Fin 17 still converts: [([0, 0, 0, 0, 1], 1)]
-/
#guard_msgs in
run_meta do
  withLocalDeclD `a (finExpr 11) fun a => do
  withLocalDeclD `b (finExpr 13) fun b => do
  withLocalDeclD `d (finExpr 19) fun d => do
  withLocalDeclD `e (finExpr 23) fun e => do
  withLocalDeclD `c (finExpr 17) fun c => do
    Hex.Reflect.run do
      let .success ra _ ← reifyCommRing (← add a a) | throwError "view declined"
      let .success rb _ ← reifyCommRing (← add b b) | throwError "view declined"
      let .success rd _ ← reifyCommRing (← add d d) | throwError "view declined"
      let .success re _ ← reifyCommRing (← add e e) | throwError "view declined"
      let .success rc _ ← reifyCommRing c | throwError "view declined"
      let s ← sealAtoms
      logInfo ((← convert ra s .lex).toMessageData fun _ => m!"converted")
      logInfo ((← convert rb s .lex).toMessageData fun _ => m!"converted")
      logInfo ((← convert rd s .lex).toMessageData fun _ => m!"converted")
      logInfo ((← convert re s .lex).toMessageData fun _ => m!"converted")
      let .success cc _ ← convert rc s .lex | throwError "Fin 17 conversion failed"
      expect (cc.provider.id == intCoefficientsId) "integer provider"
      logInfo m!"Fin 17 still converts: {repr (cc.terms.map fun t => (t.1.toList, t.2))}"

-- A conversion cache hit returns the current selection's evidence. The first
-- reflection selects laws that mention a local `ScopeMarker` instance; once that
-- local has left scope, the second reflection of the same source in the same
-- session hits the conversion cache, and its checked proof must not mention it.
/-- info: a cached conversion is returned with the current provider evidence -/
#guard_msgs in
run_meta do
  withLocalDeclD `x (finExpr 29) fun x => do
    let source ← add x x
    let (marker, second) ← Hex.Reflect.run (cfg := checkProofs) do
      let marker ← withLocalDecl `m .instImplicit (mkConst ``ScopeMarker) fun m => do
        let .success first _ ← ringBatch #[source] .lex checkProofs
          | throwError "first reflection declined"
        let e ← entry first 0
        expect (e.conversion.provider.id.name == `Hex.ReflectConformance.scopedLawsCoefficients)
          "scoped provider"
        expect (e.conversion.provider.laws.containsFVar m.fvarId!) "laws mention the marker"
        return m.fvarId!
      let second ← match ← ringBatch #[source] .lex checkProofs with
        | .success b _ => pure b
        | o => throwError "second reflection: {o.toMessageData fun _ => "batch"}"
      -- The second conversion is the cached one.
      expect ((← getThe Hex.Reflect.State).converted.entries.size == 1) "one cached conversion"
      return (marker, second)
    let e ← entry second 0
    expect (!e.conversion.provider.laws.containsFVar marker) "fresh laws"
    expect (!e.result.proof.containsFVar marker) "proof is in scope"
    kernelCheck #[x] e
    logInfo "a cached conversion is returned with the current provider evidence"

-- A non-integer coefficient provider: rational coefficients over `Rat`. The
-- quoted value reduces to the integer terms mapped through the cast, and the proof is
-- kernel-checked against the rational interpretation.
/--
info: rational provider Hex.ReflectConformance.ratCoefficients: [([2], 1), ([1], 6), ([0], 9)]
---
info: quoted value: ofIntTerms Int.cast [(#v[2], 1), (#v[1], 6), (#v[0], 9)]
-/
#guard_msgs in
run_meta do
  withLocalDeclD `q (mkConst ``Rat) fun q => do
    let three ← mkAppOptM ``OfNat.ofNat #[mkConst ``Rat, mkRawNatLit 3, none]
    let e ← pow (← add q three) (natLit 2)
    match ← reflectRingBatch #[e] .lex checkProofs with
    | .success bt _ =>
      let en ← entry bt 0
      logInfo m!"rational provider {en.conversion.provider.id.name}: {repr (terms en)}"
      let dense := en.conversion.valueOf (quoteTerms en.conversion.sealed.n en.conversion.terms)
      expect (← isDefEq en.result.value dense) "the quoted value reduces to the term list"
      logInfo m!"quoted value: {dense}"
      kernelCheck #[q] en
    | o => throwError (o.toMessageData fun _ => m!"?")

/-! # Conditions in a session -/

-- Conditions keep first-occurrence order and deduplicate by provenance and
-- canonical proposition.
/-- info: conditions: 2, resolved 1, unresolved 1 -/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
    let zero ← intLit 0
    let ne ← mkAppM ``Ne #[x, zero]
    let ne' ← mkAppM ``Ne #[x, zero]
    let eq ← mkAppM ``Eq #[x, zero]
    withLocalDeclD `h ne fun h => do
      let mk (prop : Lean.Expr) (reason : String) : Condition :=
        { proposition := prop, provider := `p, source := x, operation := "pivot",
          reason := reason }
      let cs ← Hex.Reflect.run do
        addConditionM (mk ne "nonzero")
        addConditionM (mk eq "zero")
        addConditionM (mk ne' "nonzero")
        conditions
      let (resolved, unresolved) ← dischargeConditions cs
      expect (resolved.size == 1 && resolved[0]!.2 == h) "local hypothesis discharges"
      expect (cs[0]!.reason == "nonzero" && cs[1]!.reason == "zero") "first-occurrence order"
      logInfo m!"conditions: {cs.size}, resolved {resolved.size}, unresolved {unresolved.size}"

-- A configured normalizer discharges what no hypothesis proves; with neither,
-- every condition stays unresolved, and an empty list resolves nothing.
/-- info: normalizer resolved 1, without policy unresolved 1, empty 0 -/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
    let zero ← intLit 0
    let ne ← mkAppM ``Ne #[x, zero]
    let c : Condition :=
      { proposition := mkConst ``True, provider := `p, source := x, operation := "pivot",
        reason := "trivial" }
    let c' : Condition := { c with proposition := ne, reason := "nonzero" }
    let trivial (e : Lean.Expr) : MetaM (Option Lean.Expr) :=
      return if e.isConstOf ``True then some (mkConst ``True.intro) else none
    let policy : ConditionPolicy := { normalizers := #[trivial] }
    let (resolved, unresolved) ← dischargeConditions #[c, c'] policy
    expect (resolved.size == 1 && resolved[0]!.2.isConstOf ``True.intro) "normalizer proof"
    let (_, unresolved') ← dischargeConditions #[c'] {}
    let (resolvedEmpty, unresolvedEmpty) ← dischargeConditions #[] policy
    expect (unresolved.size == 1) "the hypothesis-free condition stays"
    logInfo m!"normalizer resolved {resolved.size}, without policy unresolved \
      {unresolved'.size}, empty {resolvedEmpty.size + unresolvedEmpty.size}"

/-! # A richer monad without a nested run -/

/-- The session operations run over a state transformer stacked on a reader
above `SymM`, inside one `SymM.run`. -/
abbrev RichM := StateRefT Hex.Reflect.State (ReaderT String Lean.Meta.Sym.SymM)

/-- info: richer monad: sealed 2 with tag batch -/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
  withLocalDeclD `y intExpr fun y => do
    let e ← mul x y
    let act : RichM Unit := do
      let .success r _ ← reifyCommRing e | throwError "declined"
      let s ← sealAtoms
      let .success c _ ← convert r s .grevlex | throwError "conversion declined"
      let tag ← (read : ReaderT String Lean.Meta.Sym.SymM String)
      logInfo m!"richer monad: sealed {s.n} with tag {tag}"
      expect (c.terms.length == 1) "one term"
    Lean.Meta.Sym.SymM.run ((act.run' (Hex.Reflect.State.init Budget.default)).run "batch")

/-! # Single-expression runner -/

/--
info: single: [([2], 1)]
---
info: single constant: [([], 6)]
---
info: single, unclassified carrier: declined
-/
#guard_msgs in
run_meta do
  withLocalDeclD `x intExpr fun x => do
    match ← reflectRing (← mul x x) .lex checkProofs with
    | .success e _ =>
      logInfo m!"single: {repr (terms e)}"
      kernelCheck #[x] e
    | o => throwError (o.toMessageData fun _ => m!"?")
    match ← reflectRing (← mul (← intLit 2) (← intLit 3)) .lex checkProofs with
    | .success e _ =>
      logInfo m!"single constant: {repr (terms e)}"
      kernelCheck #[] e
    | o => throwError (o.toMessageData fun _ => m!"?")
  withLocalDeclD `b (mkConst ``Bool) fun b => do
    let o ← reflectRing b .lex
    logInfo m!"single, unclassified carrier: {if o.isDeclined then "declined" else "not declined"}"

/-! # DAG-shaped sources

Repeated squaring shares each square, so the source has 60 distinct product
nodes but an unshared tree of `2 ^ 61 - 1` nodes. Lean's reifier walks the tree
and polls `Core.checkSystem` at every node it visits, so the request stops at
`maxHeartbeats`. A later request in the same elaboration is unaffected. -/

/-- The first line of an exception's message. -/
private def firstLine (e : Exception) : MetaM String :=
  return ((← e.toMessageData.toString).splitOn "\n").head!

/--
info: (deterministic) timeout at `«hex-reflect reifier»`, maximum number of heartbeats (1000) has been reached
---
info: (deterministic) timeout at `«hex-reflect reifier»`, maximum number of heartbeats (1000) has been reached
-/
#guard_msgs in
run_meta do
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 1000 * 1000 }) do
  withLocalDeclD `x intExpr fun x => do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let mut s := x
    let mut t := n
    for _ in [0:60] do
      s ← mul s s
      t ← mul t t
    withCurrHeartbeats do
      tryCatchRuntimeEx (do discard <| reflectRing s .lex; logInfo "finished")
        fun e => do logInfo (← firstLine e)
    -- The semiring reifier is bounded the same way.
    withCurrHeartbeats do
      tryCatchRuntimeEx (do discard <| Hex.Reflect.run (reifyCommSemiring t); logInfo "finished")
        fun e => do logInfo (← firstLine e)
    withCurrHeartbeats do
      Hex.Reflect.run do
        let .success r _ ← reifyCommSemiring (← add n n) | throwError "small input declined"
        expect (RingExpr.size r.expr == 3) "small input reified"

-- Normalization polls between its steps: a large power of a sum, which the
-- reifier walks in a few nodes, stops at `maxHeartbeats` while it is expanded.
/--
info: (deterministic) timeout at `«hex-reflect normalization»`, maximum number of heartbeats (1000) has been reached
-/
#guard_msgs in
run_meta do
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 1000 * 1000 }) do
  withLocalDeclD `x intExpr fun x => do
    let e ← pow (← add x (← intLit 1)) (natLit 20000)
    withCurrHeartbeats do
      tryCatchRuntimeEx (do discard <| reflectRing e .lex; logInfo "finished")
        fun e => do logInfo (← firstLine e)

-- A product of many atoms converts under the default `maxRecDepth`, and its proof is
-- kernel-checked: the session relates the theorem's denotation to the denoted syntax in the
-- kernel once `Meta.isDefEq` reaches `maxRecDepth` along the product's spine.
set_option maxRecDepth 512 in
run_meta do
  for n in [128, 512] do
    let decls := (Array.range n).map fun i => (Name.mkSimple s!"x{i}", fun _ => pure intExpr)
    withLocalDeclsD decls fun xs => do
      let mut p := xs[0]!
      for i in [1:n] do p ← mul p xs[i]!
      match ← reflectRing p .lex with
      | .success e _ =>
        expect (terms e == [(List.replicate n 1, 1)]) s!"the product of {n} atoms"
        kernelCheck xs e
      | o => throwError (o.toMessageData fun _ => m!"?")

-- `kernelCheck` passes `maxHeartbeats`, `maxRecDepth` and the cancellation token to the
-- kernel. It accepts a closed proof and a well-typed proof with local variables,
-- leaves the environment unchanged, and reports an ill-typed term in the same
-- shape as `checkWithKernel`.
run_meta do
  Hex.Reflect.kernelCheck (← mkEqRefl (mkNatLit 4))
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let before := (← getEnv).constants.map₂.toList.length
    Hex.Reflect.kernelCheck (← mkEqRefl n)
    expect ((← getEnv).constants.map₂.toList.length == before) "kernelCheck kept its declaration"
  let bad := mkApp (mkConst ``Nat.succ) (mkConst ``Bool.true)
  let message ← try
      Hex.Reflect.kernelCheck bad
      pure none
    catch ex => pure (some (← ex.toMessageData.toString))
  let some message := message | throwError "kernelCheck accepted an ill-typed term"
  expect (message.startsWith "kernel type checker failed at" &&
      (message.splitOn "(kernel) application type mismatch").length > 1)
    s!"kernelCheck reported an unexpected failure: {message}"

-- The kernel's own limits are reported as the kernel reports them, not as a rejection.
run_meta do
  let ty ← mkEq (← mkAppM ``List.length #[← mkAppM ``List.range #[mkNatLit 5000]]) (mkNatLit 5000)
  let proof ← mkExpectedTypeHint (← mkEqRefl (mkNatLit 5000)) ty
  let message ← withOptions (maxHeartbeats.set · 1) do
    try
      Hex.Reflect.kernelCheck proof
      pure none
    catch ex => pure (some (← ex.toMessageData.toString))
  expect (message == some "(kernel) deterministic timeout")
    s!"kernelCheck reported an unexpected kernel limit: {message}"

end Hex.ReflectConformance
