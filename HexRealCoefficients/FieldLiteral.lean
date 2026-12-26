/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRealCoefficients.FieldDecisionProgress
public meta import HexRealCoefficients.FieldBuildBudget
public meta import HexRealCoefficients.FieldStages
public meta import HexRealCoefficients.FieldLimit
public meta import HexRealCoefficients.FiniteReplay
public meta import HexRealCoefficients.FieldRefinement
public meta import HexRealCoefficients.FieldCells
public meta import HexRealCoefficients.FieldIndex
public meta import HexRealAlgebraicTheory.Laws
public meta import Lean
public meta import HexRCF.Tactic

public meta section

/-! Embed computed fixed-field certificates as literal Lean expressions. -/

namespace Hex.RCF.RealCoefficients.FieldLiteral

open Hex Lean Meta

/-- Maximum bisection depth for direct isolation of algebraic intervals. -/
register_option rcf.algebraic.directDepth : Nat := {
  defValue := 256
  descr := "maximum direct algebraic interval bisection depth"
}

/-- Budget of fallback fixed-field root enclosure attempts at precisions 1, 2, 4, ... bits.
After an exhausted attempt the tactic retries with twice the previous budget, and at least
one; prepared finite replay uses the configured budget for a single production run. -/
register_option rcf.algebraic.maxDoublings : Nat := {
  defValue := 10
  descr := "initial fallback fixed-field enclosure attempts at precisions 1, 2, 4, ... bits; the tactic retries with twice the budget, at least one, after exhaustion"
}

/-- Maximum number of checked refinements of the generator window when a Horner sign
evaluation is inconclusive. -/
register_option rcf.algebraic.signRefinements : Nat := {
  defValue := 0
  descr := "maximum checked generator-window refinement steps for inconclusive Horner signs"
}

/-- Maximum number of sign keys, duplicates included, that fixed-field certificate
production through `produceRefining` may need: the tactic, and the prepared
`Coordinates.build`, `Coordinates.prove` and `Environment.prove`. Supplied frozen
evidence, `Environment.proveReplay` and the total producers are not limited. Building
the sign table deduplicates the keys, and checking keys against it looks each one up in
a list of entries, so the work grows roughly quadratically in the key count. Building
the table, and the verdict and evidence checks over it, are native work that polls
nothing and counts few heartbeats, so `maxHeartbeats` does not stop them once they
start; the check that every key is recorded polls every 256 keys. On this host,
with K≈16k keys, deduplication took 3.7 s and one check of the keys against the table
8.6 s; with K≈44k, that check took 70 s. -/
register_option rcf.algebraic.maxSignKeys : Nat := {
  defValue := 32768
  descr := "maximum number of sign keys that fixed-field certificate production may need; building its sign table and the verdict and evidence checks over it grow quadratically in the key count, and maxHeartbeats does not stop that native work once it starts"
}

/-- Decline `count` sign keys above `rcf.algebraic.maxSignKeys` before `stage` builds or
checks a sign table over them. -/
private meta def checkKeys (stage : String) (count : Nat) : MetaM Unit := do
  let limit := rcf.algebraic.maxSignKeys.get (← getOptions)
  if count > limit then
    throwError "rcf: the fixed-field certificate needs {count} sign keys at {stage}, \
      above rcf.algebraic.maxSignKeys ({limit}); building and checking its sign table \
      grows quadratically in the key count. To allow it, write \
      `set_option rcf.algebraic.maxSignKeys {count} in` before the declaration (it may \
      also need more maxHeartbeats)."

/-- Whether `table` records every key, polling heartbeats and cancellation every 256
keys; with `limit`, the key count is checked by `checkKeys` first. -/
private meta def recordsAll {D : Type} [DecidableEq D] (stage : String)
    (table : LiteralSign.Table D) (keys : List D) (limit : Bool) : MetaM Bool := do
  if limit then checkKeys stage keys.length
  let mut index := 0
  for key in keys do
    if index % 256 == 0 then Core.checkSystem "rcf sign-key check"
    index := index + 1
    if (table.lookup? key).isNone then return false
  return true

/-- Run the native value `stage ()` under `FieldLimit.limited`. `IO.lazyPure` delays
the evaluation until the limit is installed. -/
private meta def limitedStage {α : Type} (stage : Unit → α) : MetaM α :=
  FieldLimit.limited (IO.lazyPure stage : IO α)

/-- Quote a `LiteralSign.Index` tree as a Lean expression. -/
meta def indexExpr : LiteralSign.Index → Expr
  | .empty => mkConst ``LiteralSign.Index.empty
  | .node position left right =>
      mkApp3 (mkConst ``LiteralSign.Index.node) (mkNatLit position)
        (indexExpr left) (indexExpr right)

private def arrayLit (ty : Expr) (xs : List Expr) : Expr :=
  let nil := mkApp (mkConst ``List.nil [Level.zero]) ty
  let list := xs.foldr
    (fun x rest => mkApp3 (mkConst ``List.cons [Level.zero]) ty x rest) nil
  mkApp2 (mkConst ``List.toArray [Level.zero]) ty list

private def listLit (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x rest => mkApp3 (mkConst ``List.cons [Level.zero]) ty x rest)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

private def optionLit (ty : Expr) : Option Expr → Expr
  | none => mkApp (mkConst ``Option.none [Level.zero]) ty
  | some value => mkApp2 (mkConst ``Option.some [Level.zero]) ty value

/-- Quote a literal vector and its exact constructor length. -/
meta def vectorLit (ty : Expr) {n : Nat} (xs : Vector Expr n) : MetaM Expr := do
  let data := arrayLit ty xs.toArray.toList
  let proof ← mkAppM ``Eq.refl #[mkNatLit n]
  mkAppM ``Vector.mk #[data, proof]

/-- Shared literal evidence reductions for tactic and explicit finite replay.
Each caller supplies its own envelope and verdict equations. -/
meta def evidenceLemmas : MetaM (TSyntaxArray ``Parser.Tactic.simpLemma) := do
  return #[← `(Parser.Tactic.simpLemma| FieldCells.checkWith),
    ← `(Parser.Tactic.simpLemma| QueryCells.check),
    ← `(Parser.Tactic.simpLemma| QueryCells.checkRows),
    ← `(Parser.Tactic.simpLemma| IsolationTransport.check),
    ← `(Parser.Tactic.simpLemma| FieldIsolation.checkWith),
    ← `(Parser.Tactic.simpLemma| FieldRootSigns.Table.checkTransportWith),
    ← `(Parser.Tactic.simpLemma| FieldQuery.checkWith),
    ← `(Parser.Tactic.simpLemma| FieldQuery.coveredWith),
    ← `(Parser.Tactic.simpLemma| FieldTransport.leadingWith),
    ← `(Parser.Tactic.simpLemma| QueryReplay.check),
    ← `(Parser.Tactic.simpLemma| QueryReplay.covered),
    ← `(Parser.Tactic.simpLemma| QueryReplay.leading),
    ← `(Parser.Tactic.simpLemma| Field.checkSignTable),
    ← `(Parser.Tactic.simpLemma| LiteralSign.Table.check),
    ← `(Parser.Tactic.simpLemma| LiteralSign.Window.check),
    ← `(Parser.Tactic.simpLemma| LiteralSign.Entry.check),
    ← `(Parser.Tactic.simpLemma| RadicalCert.check),
    ← `(Parser.Tactic.simpLemma| FieldRootSigns.Table.check),
    ← `(Parser.Tactic.simpLemma| FieldRootSigns.Table.checkWith),
    ← `(Parser.Tactic.simpLemma| IsolationReplay.check),
    ← `(Parser.Tactic.simpLemma| Sturm.check),
    ← `(Parser.Tactic.simpLemma| TarskiCertificate.check_eq),
    ← `(Parser.Tactic.simpLemma| ← SignedRemainderChain.checkList_eq_check),
    ← `(Parser.Tactic.simpLemma| SignedRemainderChain.checkList),
    ← `(Parser.Tactic.simpLemma| ← Array.all_toList),
    ← `(Parser.Tactic.simpLemma| Array.toList_range)]

private def ratExpr (q : Rat) : MetaM Expr :=
  mkAppM ``mkRat #[mkIntLit q.num, mkNatLit q.den]

/-- Quote a dyadic as `Dyadic.ofInt num >>> k`, where `2 ^ k` is its denominator,
or as `Dyadic.ofInt num` when it is an integer. -/
private def dyadicExpr (d : Dyadic) : MetaM Expr := do
  let q := d.toRat
  let base ← mkAppM ``Dyadic.ofInt #[mkIntLit q.num]
  if q.den = 1 then return base
  mkAppM ``HShiftRight.hShiftRight #[base, mkIntLit (Int.ofNat q.den.log2)]

/-- Quote a dyadic interval. Its order proof is frozen as a cached auxiliary
declaration whose axioms are checked. -/
private def intervalExpr (interval : DyadicInterval) : MetaM Expr := do
  let lower ← dyadicExpr interval.lower
  let upper ← dyadicExpr interval.upper
  let orderTy ← mkAppM ``LT.lt #[lower, upper]
  let order ← mkDecideProof orderTy
  -- An opaque kernel-checked proof keeps dependent interval projections stable
  -- under implicit transparency when the enclosing literal is simplified in
  -- replay. It is cached by its closed statement, so quoting the same interval
  -- twice yields the same constant: quotation stays a function of its data.
  let order ← withOptions (fun opts => debug.skipKernelTC.set (Elab.async.set opts false) false) do
    mkAuxTheorem orderTy order (cache := true)
  Hex.RCF.checkAxioms `Hex.RCF.RealCoefficients.FieldLiteral.intervalExpr order
  mkAppM ``DyadicInterval.mk #[lower, upper, order]

/-- Quote the coefficients in order as `DensePoly.ofCoeffs`. The element type is
inferred from `elem 0`, which is called even for an empty coefficient array. -/
private def denseExpr {E : Type} [Zero E] [DecidableEq E]
    (elem : E → MetaM Expr) (poly : DensePoly E) : MetaM Expr := do
  let coeffs ← poly.toArray.toList.mapM elem
  let ty ← inferType (← elem (0 : E))
  mkAppM ``DensePoly.ofCoeffs #[arrayLit ty coeffs]

/-- Quote a reduced field coordinate as literal rational coefficients. -/
meta def fieldExpr {p : ZPoly} {root : SimpleRoot p}
    (pExpr rootExpr : Expr) (value : PolyQuot p root) : MetaM Expr := do
  let coeffs ← denseExpr ratExpr value.coeffs
  mkAppM ``PolyQuot.reduce #[pExpr, rootExpr, coeffs]

/-- The defining integer polynomial as printable coefficient data. -/
meta def zpolyExpr (p : ZPoly) : MetaM Expr :=
  denseExpr (fun (z : Int) => pure (mkIntLit z)) p

/-- A rational coordinate polynomial as printable coefficient data. -/
meta def ratPolyExpr (p : DensePoly Rat) : MetaM Expr :=
  denseExpr ratExpr p

/-- The selected dyadic square as printable data. -/
meta def squareExpr (s : DyadicSquare) : MetaM Expr := do
  mkAppM ``DyadicSquare.mk
    #[← dyadicExpr s.re, ← dyadicExpr s.im, mkIntLit s.prec]

/-- A literal finite coefficient valuation. The default is never selected by
a `Fin n` argument; it makes the expression total without a proof-bearing
array lookup in every formula occurrence. -/
meta def valuesExpr {p : ZPoly} {root : SimpleRoot p} {n : Nat}
    (pExpr rootExpr : Expr) (values : Fin n → PolyQuot p root) : MetaM Expr := do
  let ty ← inferType (← fieldExpr pExpr rootExpr (0 : PolyQuot p root))
  let entries ← (List.finRange n).mapM fun i => fieldExpr pExpr rootExpr (values i)
  let literals := listLit ty entries
  let fallback ← fieldExpr pExpr rootExpr (0 : PolyQuot p root)
  withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit n)) fun i => do
    let index ← mkAppM ``Fin.val #[i]
    let body ← mkAppM ``List.getD #[literals, index, fallback]
    mkLambdaFVars #[i] body

/-- Reify an ordered finite family as printable entries. The fallback cannot
be selected by a `Fin n` index. -/
meta def finiteExpr (ty : Expr) (entries : Array Expr) (fallback : Expr) : MetaM Expr := do
  let literals := listLit ty entries.toList
  withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit entries.size)) fun i => do
    let index ← mkAppM ``Fin.val #[i]
    let body ← mkAppM ``List.getD #[literals, index, fallback]
    mkLambdaFVars #[i] body

/-- A proof that entry `index` of `finiteExpr ty entries fallback` is
`entries[index]`: `List.getD [..] i fallback = entries[index]`, where `i`
is a numeral equal to `index` (written `n + 1` when positive). It is built
from `List.getD_cons_zero` and `List.getD_cons_succ`, so the kernel never
compares the list selection with the entry by definitional unfolding, which
can unfold the entry's own operations first. -/
meta def finiteEntryEq (ty : Expr) (entries : Array Expr) (fallback : Expr)
    (index : Nat) : MetaM Expr := do
  unless index < entries.size do Hex.RCF.throwInvariant m!"rcf: finite entry index out of range"
  -- `suffixes[i]` is the literal list of the entries from position `i` on.
  let suffixes := entries.foldr (init := #[mkApp (mkConst ``List.nil [Level.zero]) ty])
    fun entry suffixes =>
      suffixes.push (mkApp3 (mkConst ``List.cons [Level.zero]) ty entry suffixes.back!)
  let suffixes := suffixes.reverse
  let mut proof := mkApp4 (mkConst ``List.getD_cons_zero [Level.zero]) ty entries[index]!
    suffixes[index+1]! fallback
  for offset in [:index] do
    let position := index - 1 - offset
    let step := mkApp5 (mkConst ``List.getD_cons_succ [Level.zero]) ty entries[position]!
      suffixes[position+1]! (mkNatLit offset) fallback
    proof ← mkEqTrans step proof
  return proof

/-- A finite iterated-quadratic-norm irreducibility certificate as constructor
data, independent of the certificate search. -/
meta def quadraticCertExpr (cert : QuadraticNormCertificate) : MetaM Expr :=
  mkAppM ``QuadraticNormCertificate.mk
    #[mkIntLit cert.translation,
      arrayLit (mkConst ``Int) (cert.radicands.toList.map mkIntLit)]

/-- Assemble index-specific ordinary proofs into an ordered `Fin n` family.
Each branch is typechecked against the original indexed proposition. -/
meta def proveFinCases (goal : Expr) (proofs : Array Expr) : MetaM Expr := do
  let candidate ← mkFreshExprMVar goal
  let cases ← Lean.Elab.runTactic' candidate.mvarId!
    (← `(tactic| intro i; fin_cases i))
  unless cases.length == proofs.size do
    Hex.RCF.throwInvariant m!"rcf: finite proof count differs from the source coefficients"
  for index in [:cases.length] do
    let caseGoal := cases[index]!
    let proof := proofs[index]!
    caseGoal.withContext do
      unless ← isDefEq (← inferType proof) (← caseGoal.getType) do
        Hex.RCF.throwInvariant m!"rcf: source proof at index {index} does not match its literal entry\nactual: {← ppExpr (← inferType proof)}\nexpected: {← ppExpr (← caseGoal.getType)}"
      caseGoal.assign proof
  return ← instantiateMVars candidate

private def endpointExpr {E : Type} (ty : Expr) (elem : E → MetaM Expr) :
    Endpoint E → MetaM Expr
  | .negInf => return mkApp (mkConst ``Endpoint.negInf [Level.zero]) ty
  | .posInf => return mkApp (mkConst ``Endpoint.posInf [Level.zero]) ty
  | .finite value => return mkApp2 (mkConst ``Endpoint.finite [Level.zero]) ty (← elem value)

private def stepExpr {E : Type} [Zero E] [DecidableEq E]
    (elem : E → MetaM Expr) (step : RemainderStep E) : MetaM Expr := do
  mkAppM ``RemainderStep.mk
    #[← elem step.leftScale, ← denseExpr elem step.quotient, ← elem step.rightScale]

private def chainExpr {E : Type} [Zero E] [DecidableEq E]
    (elem : E → MetaM Expr) (chain : SignedRemainderChain E) : MetaM Expr := do
  let ty ← inferType (← elem (0 : E))
  let polyTy ← inferType (← denseExpr elem (0 : DensePoly E))
  let stepTy ← inferType (← stepExpr elem chain.initial)
  let entries ← chain.chain.toList.mapM (denseExpr elem)
  let steps ← chain.steps.toList.mapM (stepExpr elem)
  let terminal ← chain.terminal.mapM fun pair => do
    mkAppM ``Prod.mk #[← elem pair.1, ← denseExpr elem pair.2]
  let pairTy ← mkAppM ``Prod #[ty, polyTy]
  mkAppM ``SignedRemainderChain.mk
    #[arrayLit polyTy entries,
      arrayLit (mkConst ``Nat) (chain.degrees.toList.map mkNatLit),
      ← stepExpr elem chain.initial, arrayLit stepTy steps,
      optionLit pairTy terminal]

/-- Quote supplied finite query data without invoking its producer. The caller
must separately check the exact subject and the resulting literal certificate. -/
meta def tarskiExpr {E : Type} [Zero E] [DecidableEq E]
    (elem : E → MetaM Expr) (cert : TarskiCertificate E E Unit) : MetaM Expr := do
  let ty ← inferType (← elem (0 : E))
  mkAppM ``TarskiCertificate.mk
    #[mkConst ``Unit.unit, ← denseExpr elem cert.head,
      ← denseExpr elem cert.queryPoly,
      ← endpointExpr ty elem cert.lower, ← endpointExpr ty elem cert.upper,
      ← chainExpr elem cert.squarefree, ← chainExpr elem cert.remainders,
      arrayLit (mkConst ``Int) (cert.lowerSigns.toList.map mkIntLit),
      arrayLit (mkConst ``Int) (cert.upperSigns.toList.map mkIntLit),
      mkNatLit cert.lowerVariations, mkNatLit cert.upperVariations,
      mkIntLit cert.value]

/-- Quote the proposed intervals and their stored root-count certificates. -/
meta def isolationExpr {E : Type} [Zero E] [DecidableEq E]
    (elem : E → MetaM Expr) (cert : IsolationReplay E Unit) : MetaM Expr := do
  let intervals ← cert.isolations.intervals.toList.mapM intervalExpr
  let isolation ← mkAppM ``IsolationCert.mk
    #[arrayLit (mkConst ``DyadicInterval) intervals]
  let total ← tarskiExpr elem cert.total
  let queryTy ← inferType total
  let counts ← cert.counts.mapM (tarskiExpr elem)
  mkAppM ``IsolationReplay.mk
    #[isolation, total, ← vectorLit queryTy counts]

/-- Quote the supplied root-preserving identities without invoking their producer. -/
meta def radicalExpr {E : Type} [Zero E] [DecidableEq E]
    (elem : E → MetaM Expr) (cert : RadicalCert E Unit) : MetaM Expr := do
  mkAppM ``RadicalCert.mk
    #[mkConst ``Unit.unit, ← denseExpr elem cert.core,
      ← denseExpr elem cert.quotient, ← denseExpr elem cert.cofactor,
      mkNatLit cert.exponent]

/-- Quote exactly the frozen sign table. No preparation, gcd or query producer
runs here. -/
meta def signTableExpr {p : ZPoly} {root : SimpleRoot p}
    (pExpr rootExpr : Expr) (table : LiteralSign.Table (PolyQuot p root)) : MetaM Expr := do
  let ty ← inferType (← fieldExpr pExpr rootExpr (0 : PolyQuot p root))
  let entryTy ← mkAppM ``LiteralSign.Entry #[ty]
  let evidenceTy ← inferType (← tarskiExpr ratExpr table.count)
  let entries ← table.entries.mapM fun entry => do
    let evidence ← entry.evidence.mapM (tarskiExpr ratExpr)
    mkAppM ``LiteralSign.Entry.mk
      #[← fieldExpr pExpr rootExpr entry.key, mkIntLit entry.value,
        optionLit evidenceTy evidence]
  let window ← table.refinement.mapM fun window => do
    mkAppM ``LiteralSign.Window.mk #[← ratExpr window.lower, ← ratExpr window.upper,
      ← tarskiExpr ratExpr window.count]
  mkAppM ``LiteralSign.Table.mk
    #[← denseExpr ratExpr table.head, ← ratExpr table.lower,
      ← ratExpr table.upper, ← tarskiExpr ratExpr table.count,
      listLit entryTy entries, optionLit (mkConst ``LiteralSign.Window) window]

/-- The atom expression comes from the already reflected source formula.
The default is unreachable for a row produced from that formula; replay still
checks the copied atom against every query polynomial. -/
private def atomAtExpr (formulaExpr : Expr) (n index : Nat) : MetaM Expr := do
  let polys ← mkAppM ``RealFormula.QF.polys #[formulaExpr]
  let atomTy ← mkAppM ``RealFormula.Poly #[mkNatLit n]
  let zeroInst ← synthInstance (mkApp (mkConst ``Zero [Level.zero]) atomTy)
  let fallback := mkApp2 (mkConst ``Zero.zero [Level.zero]) atomTy zeroInst
  mkAppM ``List.getD #[polys, mkNatLit index, fallback]

/-- Quote every retained atom row in its original source order. -/
meta def rowsExpr {E : Type} [Zero E] [DecidableEq E] {n roots : Nat}
    (elem : E → MetaM Expr) (formulaExpr : Expr) (polys : List (RealFormula.Poly n))
    (table : FieldRootSigns.Table E Unit n roots) : MetaM Expr := do
  unless table.entries.length = polys.length do
    throwError "rcf: root-sign row count differs from the source formula"
  let ty ← inferType (← elem (0 : E))
  let queryTy ← mkAppOptM ``TarskiCertificate
    #[some ty, some ty, some (mkConst ``Unit), none, none]
  let entryTy ← mkAppOptM ``FieldRootSigns.Entry
    #[some ty, some (mkConst ``Unit), some (mkNatLit n), some (mkNatLit roots), none, none]
  let mut rows := []
  let mut index := 0
  for row in table.entries do
    let some expected := polys[index]? |
      throwError "rcf: root-sign atom index exceeds the source formula"
    unless row.atom = expected do
      throwError "rcf: root-sign atom order differs from the source formula"
    let atom ← atomAtExpr formulaExpr n index
    let certs ← row.evidence.mapM (tarskiExpr elem)
    let evidence ← vectorLit queryTy certs
    rows := (← mkAppM ``FieldRootSigns.Entry.mk #[atom, evidence]) :: rows
    index := index + 1
  mkAppM ``FieldRootSigns.Table.mk #[listLit entryTy rows.reverse]


/-- Quote the root-sign rows in table order. The row count and each row's position
and atom are checked against `polys`, and each quoted atom is taken from
`formulaExpr` at the same position by `atomAtExpr`, whose default is zero. -/
private def rootSignsExpr {p : ZPoly} {root : SimpleRoot p} {n roots : Nat}
    (pExpr rootExpr formulaExpr : Expr) (polys : List (RealFormula.Poly n))
    (table : FieldRootSigns.Table (PolyQuot p root) Unit n roots) : MetaM Expr :=
  rowsExpr (fieldExpr pExpr rootExpr) formulaExpr polys table

/-- Embed all four parts of a successful fixed-field result without importing
the producer into the proof term. The checker independently validates every
field, query, sign and context binding after elaboration. -/
meta def resultExpr {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    {n : Nat} (pExpr rootExpr formulaExpr : Expr)
    (formula : RealFormula.QF n)
    (data : FieldBuild.Result p s hw hp Unit n) : MetaM Expr := do
  let elem := fieldExpr pExpr rootExpr
  let radical ← radicalExpr elem data.radical
  let isolation ← isolationExpr elem data.isolation
  let roots ← rootSignsExpr pExpr rootExpr formulaExpr formula.polys data.rootSigns
  let signs ← signTableExpr pExpr rootExpr data.signs
  mkAppM ``FieldBuild.Result.mk #[radical, isolation, roots, signs]

/-- Run `validate`, require every replay, cell and extra sign key to be in the
table, and compute the native verdict. For a false or unresolved verdict, the
native evidence check must also pass. Missing signs, a failed check and an
unresolved verdict are errors. Proof-producing callers replay the verdict in the
kernel; certificate production can return the evidence for later replay. With
`limitKeys`, which production passes, the number of sign keys is checked against
`rcf.algebraic.maxSignKeys` first; supplied frozen evidence is not limited. -/
private meta def checkPreview {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    {n : Nat}
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier)
    (extraSignKeys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (validate : FieldBuild.Result p s hw hp Unit (n + 1) → MetaM Unit)
    (data : FieldBuild.Result p s hw hp Unit (n + 1)) (limitKeys : Bool := false) :
    MetaM Bool := do
  let keys := FieldBuild.signKeys values formula data.radical.core data.isolation
    data.rootSigns extraSignKeys
  -- `validate` can also compare every key with the table's entries, and polls nothing.
  if limitKeys then checkKeys "sign-key check" keys.length
  Core.checkSystem "rcf sign-key check"
  validate data
  unless ← recordsAll "sign-key check" data.signs keys false do
    throwError "rcf: fixed-field sign table omitted a replay or cell sign"
  Core.checkSystem "rcf sign-key check"
  let preview := match quantifier with
    | .forallReal => data.allValue values formula
    | .existsReal => data.anyValue values formula
  -- False or unresolved previews cannot turn malformed frozen evidence into
  -- a goal diagnostic. Either verdict still undergoes kernel replay.
  if preview != some true then
    Core.checkSystem "rcf sign-key check"
    unless data.checkFinite values formula () extraSignKeys do
      throwError "rcf: fixed-field certificate evidence failed replay"
  let some value := preview | throwError "rcf: finite sign table did not decide the sentence"
  Core.checkSystem "rcf sign-key check"
  return value

/-- The diagnostic for a false fixed-field verdict whose refutation has been
kernel-checked. -/
meta def refuted : RealFormula.Quantifier → String
  | .forallReal => "rcf: the universal sentence is false on the prepared cells"
  | .existsReal => "rcf: the existential sentence is false on the prepared cells"

/-- The diagnostic for a false native verdict whose refutation did not replay.
It is not a verdict: its text does not begin as `refuted` does. -/
meta def unreplayed : RealFormula.Quantifier → String
  | .forallReal => "rcf: the universal sentence may be false on the prepared cells, \
      but its refutation was not replayed"
  | .existsReal => "rcf: the existential sentence may be false on the prepared cells, \
      but its refutation was not replayed"

/-- Raise `refuted` once `refutation` has kernel-checked a refutation of
the sentence; the state it leaves is discarded. When the replay fails or exhausts
a fresh allowance, raise `unreplayed` with its error instead. Interruption,
exhaustion of the caller's heartbeats and a failed invariant propagate. -/
meta def throwRefuted {α : Type} (quantifier : RealFormula.Quantifier)
    (refutation : MetaM Unit) : MetaM α := do
  let failure ← tryCatchRuntimeEx (withoutModifyingState refutation *> pure none) fun error => do
    if error.isInterrupt || error.isMaxHeartbeat || Hex.RCF.invariant error then throw error
    Core.checkMaxHeartbeats "rcf"
    pure (some error)
  match failure with
  | none => throwError (refuted quantifier)
  | some error => throwError "{unreplayed quantifier}\n{error.toMessageData}"

/-- Kernel-check that quoted fixed-field evidence refutes the sentence: the
indexed evidence envelope checks and its strict fold is not `some true`. The
caller's context must supply the common field's irreducibility instance. -/
private meta def refuteCore {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec} {n : Nat}
    (pExpr rootExpr valuesExpr formulaExpr : Expr)
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier)
    (data : FieldBuild.Result p s hw hp Unit (n + 1)) : MetaM Unit :=
    withNewMCtxDepth <| withOptions (fun options =>
      debug.skipKernelTC.set (Elab.async.set options false) false) do
    let certificate ← resultExpr pExpr rootExpr formulaExpr formula data
    let index := LiteralSign.Index.build data.signs.entries.toArray Field.keyOrder
    let routing ← mkAppOptM ``Field.keyOrder #[some pExpr, some rootExpr]
    let arguments :=
      #[certificate, routing, indexExpr index, valuesExpr, formulaExpr, mkConst ``Unit.unit]
    let evidence ← mkAppM ``FieldBuild.Result.checkEvidenceIndex arguments
    let candidate ← mkFreshExprMVar (← mkEq evidence (mkConst ``Bool.true))
    let checker := mkIdent ``FieldBuild.Result.checkEvidenceIndex
    let lemmas ← evidenceLemmas
    let script ← `(tactic|
        (simp only [$checker:ident, $lemmas,*, Bool.and_eq_true];
          repeat' (any_goals (apply And.intro)); all_goals try (decide +kernel)))
    let remaining ← profileitM Exception "rcf literal refutation" (← getOptions) do
      Lean.Elab.runTactic' candidate.mvarId! script
    unless remaining.isEmpty do
      throwError "rcf: fixed-field certificate evidence did not replay"
    let lawName := match quantifier with
      | .forallReal => ``FieldBuild.Result.forall_formula
      | .existsReal => ``FieldBuild.Result.exists_formula
    let law ← mkAppM lawName (arguments.push (← instantiateMVars candidate))
    let some (verdict, _) := (← inferType law).iff? |
      Hex.RCF.throwInvariant m!"rcf: fixed-field cell law is not an equivalence"
    let decision ← mkFreshExprMVar (mkNot verdict)
    let remaining ← profileitM Exception "rcf literal refutation" (← getOptions) do
      Lean.Elab.runTactic' decision.mvarId! (← `(tactic| decide +kernel))
    unless remaining.isEmpty do
      throwError "rcf: fixed-field false verdict did not replay"
    let proof ← mkAppM ``mt #[← mkAppM ``Iff.mpr #[law], ← instantiateMVars decision]
    let _ ← Hex.RCF.checkProof `Hex.RCF.RealCoefficients.FieldLiteral.refute
      (← inferType proof) proof

/-- Report the false verdict of supplied fixed-field data once its refutation
has been kernel-checked (`throwRefuted`); otherwise report that the sentence may
be false but its refutation was not replayed. This operation never returns and
leaves no state. The caller's context must supply the common field's
irreducibility instance. -/
meta def refute {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec} {n : Nat} {α : Type}
    (pExpr rootExpr valuesExpr formulaExpr : Expr)
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier)
    (data : FieldBuild.Result p s hw hp Unit (n + 1)) : MetaM α :=
  throwRefuted quantifier
    (refuteCore pExpr rootExpr valuesExpr formulaExpr formula quantifier data)

/-- Refinement changes producer evidence only after the original finite
certificate passes. Frozen replay never invokes this optimization. -/
private meta def refineCertificate {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    {n : Nat}
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier)
    (extraSignKeys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (validate : FieldBuild.Result p s hw hp Unit (n + 1) → MetaM Unit)
    (data : FieldBuild.Result p s hw hp Unit (n + 1)) :
    MetaM (FieldBuild.Result p s hw hp Unit (n + 1)) := do
  let options ← getOptions
  let steps := rcf.algebraic.signRefinements.get options
  if steps = 0 then return data
  let _ ← checkPreview values formula quantifier extraSignKeys validate data (limitKeys := true)
  Core.checkSystem "rcf sign-key check"
  unless data.checkFinite values formula () extraSignKeys do
    throwError "rcf: original fixed-field certificate evidence failed replay"
  Core.checkSystem "rcf generator refinement"
  match profileit "rcf generator refinement" options (fun _ =>
      FieldBuild.refineSigns p s hw hp data.signs steps) with
  | .error _ =>
      Core.checkSystem "rcf generator refinement"
      throwError "rcf: generator sign-window refinement produced invalid replay"
  | .ok signs =>
      Core.checkSystem "rcf generator refinement"
      let result := {data with signs := signs.val}
      validate result
      return result

/-- Quote and replay one fixed-field certificate. Search is already complete.
The native verdict is computed before any kernel replay. With `preview` (the
default), `checkPreview` validates the data, requires every needed sign key, and
runs the native evidence check when the verdict is not `true`. With
`preview := false`, used only by a producer whose data has just passed
`checkPreview`, the verdict is evaluated directly over the cells from the sign
table and root signs. A false verdict is raised only after its refutation is
kernel-checked (`throwRefuted`); a true one is quoted and replayed by the
kernel. -/
private meta def quoteCertificate {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    {n : Nat}
    (pExpr rootExpr valuesExpr formulaExpr : Expr)
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier)
    (extraSignKeys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (validate : FieldBuild.Result p s hw hp Unit (n + 1) → MetaM Unit)
    (data : FieldBuild.Result p s hw hp Unit (n + 1)) (preview : Bool := true) :
    MetaM (Expr × Expr × FieldBuild.Result p s hw hp Unit (n + 1) × Expr) := do
  let value ← if preview then
      checkPreview values formula quantifier extraSignKeys validate data
    else
      let value := match quantifier with
        | .forallReal => data.allValue values formula
        | .existsReal => data.anyValue values formula
      let some value := value | throwError "rcf: finite sign table did not decide the sentence"
      pure value
  unless value do
    refute pExpr rootExpr valuesExpr formulaExpr formula quantifier data
  let certificate ← profileitM Exception "rcf literal quotation" (← getOptions) do
    resultExpr pExpr rootExpr formulaExpr formula data
  let index := LiteralSign.Index.build data.signs.entries.toArray Field.keyOrder
  let routing ← mkAppOptM ``Field.keyOrder #[some pExpr, some rootExpr]
  let quotedIndex := indexExpr index
  let checkerName := match quantifier with
    | .forallReal => ``FieldBuild.Result.checkForallIndex
    | .existsReal => ``FieldBuild.Result.checkExistsIndex
  let soundName := match quantifier with
    | .forallReal => ``FieldBuild.Result.checkForall_sound
    | .existsReal => ``FieldBuild.Result.checkExists_sound
  let arguments :=
    #[certificate, routing, quotedIndex, valuesExpr, formulaExpr, mkConst ``Unit.unit]
  let verdict ← mkAppM checkerName arguments
  let proofType ← mkAppM ``Eq #[verdict, mkConst ``Bool.true]
  let candidate ← mkFreshExprMVar proofType
  let checker := mkIdent checkerName
  let evidence := mkIdent ``FieldBuild.Result.checkEvidenceIndex
  let lemmas ← evidenceLemmas
  let script ← `(tactic|
      (simp only [$checker:ident, $evidence:ident,
        $lemmas,*, Bool.and_eq_true];
        repeat' (any_goals (apply And.intro)); all_goals try (decide +kernel)))
  let remaining ← profileitM Exception "rcf literal replay" (← getOptions) do
    Lean.Elab.runTactic' candidate.mvarId! script
  unless remaining.isEmpty do
    throwError "rcf: fixed-field certificate replay did not prove a true verdict"
  let checked ← instantiateMVars candidate
  let signTableName := match quantifier with
    | .forallReal => ``FieldBuild.Result.checkForallIndex_signTable
    | .existsReal => ``FieldBuild.Result.checkExistsIndex_signTable
  let sameName := match quantifier with
    | .forallReal => ``FieldBuild.Result.checkForallIndex_eq
    | .existsReal => ``FieldBuild.Result.checkExistsIndex_eq
  let signed ← mkAppM signTableName (arguments.push checked)
  let same ← mkAppM sameName (arguments.push signed)
  let reverse ← mkAppM ``Eq.symm #[same]
  let checked ← mkAppM ``Eq.trans #[reverse, checked]
  let proof ← mkAppM soundName
    #[certificate, valuesExpr, formulaExpr, mkConst ``Unit.unit, checked]
  check proof
  return (proof, certificate, data, checked)

/-- Replay a supplied frozen result without production. Original extra operands
must already be recorded. Errors restore caller state and remain terminal;
accepted false is diagnostic. The returned fixed-field proof is checked in the
ordinary kernel and rejects every nonstandard axiom dependency. The quoted
soundness and refutation lemmas need a `ZPoly.CheckedIrreducible` instance for
`pExpr` that Lean can synthesize in the caller's context. -/
meta def replay {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    {n : Nat}
    (pExpr rootExpr valuesExpr formulaExpr : Expr)
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier)
    (data : FieldBuild.Result p s hw hp Unit (n + 1))
    (extraSignKeys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) := []) : MetaM Expr := do
  let saved ← saveState
  let (proof, _) ← tryFinally' (withOptions (fun options =>
      debug.skipKernelTC.set (Elab.async.set options false) false) do
    let (proof, _, _, _) ← quoteCertificate pExpr rootExpr valuesExpr formulaExpr
      values formula quantifier extraSignKeys (fun _ => pure ()) data
    let proof := ShareCommon.shareCommon' proof
    Hex.RCF.checkAxioms `Hex.RCF.RealCoefficients.FieldLiteral.replay proof
    Hex.Reflect.kernelCheck proof
    return proof)
    (fun result => unless result.isSome do saved.restore)
  return proof

/-- Produce a fixed-field certificate with the bounded producer, starting at the
`rcf.algebraic.maxDoublings` budget and doubling it after each exhausted
attempt until production succeeds, heartbeats run out, or a named limit stops it. The result can carry a
false verdict; the caller replays its refutation before reporting it. Invalid
replay is terminal. Search is absent from proofs.
Each attempt runs `FieldBuild.produceWithin` in its two stages
(`FieldBuild.produceWithin_eq_cellsWithin`), each under `FieldLimit.limited`, so the
fixed-field powers and inverses they perform poll heartbeats and cancellation; one
that is refused returns a substitute and the stage runs on until it returns, and its
value is then discarded. Their other work polls nothing and counts few heartbeats. The
sign-key count, which drives the quadratic part of it, is checked against
`rcf.algebraic.maxSignKeys` before the sign table is built and before keys are checked
against it, and that stop is reported by name; heartbeats and cancellation are checked
before each of those steps, between attempts, and every 256 keys of a key check.
`required` names further keys the table must record; when one is missing, the table
is rebuilt over them. -/
meta def produceRefining {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    [ZPoly.CheckedIrreducible p] {n : Nat}
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier)
    (extraSignKeys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) := [])
    (validate : FieldBuild.Result p s hw hp Unit (n + 1) → MetaM Unit := fun _ => pure ())
    (required : FieldBuild.Result p s hw hp Unit (n + 1) →
      List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) := fun _ => []) :
    MetaM (FieldBuild.Result p s hw hp Unit (n + 1)) := do
  if real : s.meetsRealAxis = true then
    let options ← getOptions
    Core.checkInterrupted
    let depth := rcf.algebraic.directDepth.get options
    let produce (doublings : Nat) :=
      profileitM Exception "rcf certificate production" options do
        match ← limitedStage fun _ => FieldBuild.cellsWithin p s hw hp real values formula ()
            depth doublings extraSignKeys true with
        | .error error => return .error error
        | .ok cells =>
          checkKeys "sign-table construction" cells.keys.length
          Core.checkSystem "rcf sign-table construction"
          limitedStage fun _ => cells.finish
    -- `FieldBuild.produceWithin_eventually`: some budget succeeds, so an
    -- exhausted attempt is retried with twice the budget. Heartbeats and
    -- cancellation are checked after every attempt, on each of its outcomes, so a
    -- heartbeat stop is reported as such.
    let mut doublings := rcf.algebraic.maxDoublings.get options
    let mut result ← produce doublings
    while result matches .error .exhausted do
      Core.checkSystem "rcf algebraic interval refinement"
      doublings := Nat.max 1 (2 * doublings)
      result ← produce doublings
    match result with
    | .error _ =>
        Core.checkSystem "rcf algebraic interval refinement"
        throwError "rcf: algebraic certificate construction or replay failed"
    | .ok data =>
        Core.checkSystem "rcf algebraic interval refinement"
        let requiredKeys := required data
        let data ← if ← recordsAll "required-key check" data.signs requiredKeys true then
            pure data
          else do
            let keys := data.signs.entries.map (·.key) ++ extraSignKeys ++ requiredKeys
            checkKeys "sign-table construction" keys.length
            Core.checkSystem "rcf sign-table construction"
            let some signs ← limitedStage fun _ => FieldBuild.buildTable p s hw hp keys |
              throwError "rcf: additional finite sign production failed"
            pure {data with signs}
        let data ← refineCertificate values formula quantifier extraSignKeys validate data
        Core.checkInterrupted
        let _ ← checkPreview values formula quantifier extraSignKeys validate data
          (limitKeys := true)
        return data
  else throwError "rcf: selected square does not name a real coefficient field"

/-- Produce a refined certificate and quote it through the fixed-field
interpretation laws. -/
meta def proveRefiningWithCertificate {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    [ZPoly.CheckedIrreducible p] {n : Nat}
    (pExpr rootExpr valuesExpr formulaExpr : Expr)
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier)
    (extraSignKeys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) := [])
    (validate : FieldBuild.Result p s hw hp Unit (n + 1) → MetaM Unit := fun _ => pure ()) :
    MetaM (Expr × Expr × FieldBuild.Result p s hw hp Unit (n + 1) × Expr) := do
  let data ← produceRefining values formula quantifier extraSignKeys validate
  -- The exact returned data has just passed the producer's final preview.
  -- Supplied frozen results still use quoteCertificate's mandatory default.
  -- A false verdict is refuted in the kernel before it is reported.
  quoteCertificate pExpr rootExpr valuesExpr formulaExpr values formula
    quantifier extraSignKeys (fun _ => pure ()) data (preview := false)

/-- Quote a refining algebraic field search with no extra presentation keys. -/
meta def proveRefining {p : ZPoly} {s : DyadicSquare}
    {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
    [ZPoly.CheckedIrreducible p] {n : Nat}
    (pExpr rootExpr valuesExpr formulaExpr : Expr)
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (quantifier : RealFormula.Quantifier) : MetaM Expr := do
  return (← proveRefiningWithCertificate pExpr rootExpr valuesExpr formulaExpr values formula quantifier).1

end Hex.RCF.RealCoefficients.FieldLiteral
