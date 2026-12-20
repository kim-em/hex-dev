/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Hex.Conformance.Emit
public import HexGroebner.F4Fixtures

public section

/-! Oracle profile: Singular reduced bases, `if_available` by default and
`required` for manual validation with `--require-oracles` or
`HEX_REQUIRE_ORACLES=1`. SymPy F5B provides an additional always-run oracle.
The core profile in F4Conformance has no external oracle. -/

namespace Hex.Groebner.EmitF4

private def array (values : Array String) : String :=
  "[" ++ String.intercalate "," values.toList ++ "]"

private def term (term : RawTerm) : String :=
  "[" ++ array (term.exponents.map toString) ++ "," ++ toString term.coefficient.toNat ++ "]"

private def polynomial (p : RawPolynomial) : String := array (p.map term)

private def orderName (order : TermOrder) : String := order.name

/-- Global orders, including elimination block orders matching Singular's
`(dp(1),dp(n-1))`, `(lp(1),Dp(n-1))` and a three-block `(lp(1),Dp(1),dp(n-2))`. -/
private def orders : List TermOrder :=
  [.lex, .grlex, .grevlex, .block [(.grevlex, 1)] .grevlex, .block [(.lex, 1)] .grlex,
    .block [(.lex, 1), (.grlex, 1)] .grevlex]

private def canonical (p : Nat) (raw : RawPolynomial) : Certificate.Polynomial :=
  raw.foldl (fun f term => if term.coefficient == 0 then f else
    Hex.MvPoly.Kernel.addMod p f [(term.exponents.toList,term.coefficient.toNat)]) []

private def matrixCounts (s : Statistics) : Array Nat :=
  #[s.matrixCalls,s.matrixRows,s.matrixEntries,s.matrixTargets,s.matrixReductions,
    s.matrixZeroRows,s.peakMatrixRows,s.peakMatrixEntries]

private def emit : IO Unit := do
  for field in Fixtures.fields do
    for order in orders do
      for scheduling in [Scheduling.degree,.sugar] do
        -- The fixtures pin plain F4's counters.
        let limits : Limits := { scheduling, route := .f4 }
        for c in F4Fixtures.cases field do
          let context : Context := ⟨field, c.variables, order⟩
          let (candidate, stats) ← match computeWith context limits c.generators with
            | .candidate candidate stats => pure (candidate, stats)
            | .internal e _ => throw (IO.userError s!"{c.name}: internal {reprStr e}")
            | .invalid e _ => throw (IO.userError s!"{c.name}: {reprStr e}")
            | .exhausted r _ => throw (IO.userError s!"{c.name}: exhausted {reprStr r}")
            | .representation e _ => throw (IO.userError s!"{c.name}: representation {reprStr e}")
          if candidate.scheduling != scheduling then throw (IO.userError "scheduling metadata mismatch")
          let original := c.generators.map (canonical field.modulus.toNat)
          let checked ← match basisWith context { computation := limits } original with
            | .success value _ => pure value
            | _ => throw (IO.userError s!"{c.name}: checked F4 computation failed")
          if checked.history.scheduling != scheduling then throw (IO.userError "checked scheduling metadata mismatch")
          if matrixCounts checked.history.statistics != matrixCounts stats then
            throw (IO.userError s!"{c.name}: traced/candidate matrix counters mismatch")
          if checked.value.polynomials != candidate.polynomials.map (canonical field.modulus.toNat) then
            throw (IO.userError s!"{c.name}: checked/candidate reduced basis mismatch")
          let (serial, serialStats) ← match computeWith context { limits with batchSize := 1, batchProbe := 0 } c.generators with
            | .candidate candidate stats => pure (candidate, stats)
            | .internal e _ => throw (IO.userError s!"{c.name}: internal {reprStr e}")
            | .invalid e _ => throw (IO.userError s!"{c.name}: {reprStr e}")
            | .exhausted r _ => throw (IO.userError s!"{c.name}: serial exhausted {reprStr r}")
            | .representation e _ => throw (IO.userError s!"{c.name}: serial representation {reprStr e}")
          if candidate.polynomials != serial.polynomials then
            throw (IO.userError s!"{c.name}: batch-size-dependent reduced basis")
          let (scalar, scalarStats) ← match computeWith context { limits with nativeRows := false } c.generators with
            | .candidate candidate stats => pure (candidate, stats)
            | .internal e _ => throw (IO.userError s!"{c.name}: scalar internal {reprStr e}")
            | .invalid e _ => throw (IO.userError s!"{c.name}: {reprStr e}")
            | .exhausted r _ => throw (IO.userError s!"{c.name}: scalar exhausted {reprStr r}")
            | .representation e _ => throw (IO.userError s!"{c.name}: scalar representation {reprStr e}")
          if candidate.polynomials != scalar.polynomials || stats != scalarStats then
            throw (IO.userError s!"{c.name}: native/scalar candidate or counter mismatch")
          if stats.matrixZeroRows > stats.matrixTargets || serialStats.matrixZeroRows > serialStats.matrixTargets then
            throw (IO.userError s!"{c.name}: zero rows exceed F4 targets")
          let (reference, referenceStats) ← match computeWith context { limits with gebauerMoller := false } c.generators with
            | .candidate candidate stats => pure (candidate, stats)
            | .internal e _ => throw (IO.userError s!"{c.name}: reference internal {reprStr e}")
            | .invalid e _ => throw (IO.userError s!"{c.name}: reference {reprStr e}")
            | .exhausted r _ => throw (IO.userError s!"{c.name}: reference exhausted {reprStr r}")
            | .representation e _ => throw (IO.userError s!"{c.name}: reference representation {reprStr e}")
          if candidate.polynomials != reference.polynomials then
            throw (IO.userError s!"{c.name}: Gebauer–Möller/reference candidate mismatch")
          let (portableMonomials, monomialStats) ← match computeWith context { limits with nativeMonomials := false } c.generators with
            | .candidate candidate statistics => pure (candidate, statistics)
            | _ => throw (IO.userError s!"{c.name}: portable monomial computation failed")
          if candidate.polynomials != portableMonomials.polynomials || stats != monomialStats then
            throw (IO.userError s!"{c.name}: packed/portable monomial or counter mismatch")
          let separate ← match computeWith context { limits with batchInterreduce := false } c.generators with
            | .candidate candidate _ => pure candidate
            | _ => throw (IO.userError s!"{c.name}: separate tail reduction failed")
          if candidate.polynomials != separate.polynomials then
            throw (IO.userError s!"{c.name}: shared/separate tail reduction mismatch")
          let schedulingName := match scheduling with | .degree => "degree" | .sugar => "sugar"
          let value := "{" ++ s!"\"p\":{field.modulus.toNat},\"variables\":{c.variables}," ++
            "\"scheduling\":\"" ++ schedulingName ++ "\",\"order\":\"" ++ orderName order ++ "\",\"generators\":" ++
            array (c.generators.map polynomial) ++ ",\"basis\":" ++
            array (candidate.polynomials.map polynomial) ++
            s!",\"rounds\":{stats.rounds},\"pairs\":{stats.pairs},\"work\":{stats.work}," ++
            s!"\"batchSize\":{candidate.batchSize},\"largestBatch\":{stats.largestBatch}," ++
            s!"\"peakMatrixRows\":{stats.peakMatrixRows},\"peakMatrixEntries\":{stats.peakMatrixEntries}," ++
            s!"\"matrixTargets\":{stats.matrixTargets},\"matrixReductions\":{stats.matrixReductions},\"matrixZeroRows\":{stats.matrixZeroRows}," ++
            s!"\"serialMatrixTargets\":{serialStats.matrixTargets},\"serialMatrixReductions\":{serialStats.matrixReductions},\"serialMatrixZeroRows\":{serialStats.matrixZeroRows}," ++
            s!"\"productPairs\":{stats.productPairs},\"chainPairs\":{stats.chainPairs},\"gmPairs\":{stats.gmPairs}," ++
            s!"\"serialChainPairs\":{serialStats.chainPairs},\"serialWork\":{serialStats.work}," ++
            s!"\"serialRounds\":{serialStats.rounds},\"referenceWork\":{referenceStats.work}," ++
            s!"\"referenceMatrixEntries\":{referenceStats.matrixEntries},\"matrixEntries\":{stats.matrixEntries}" ++ "}"
          let suffix := if scheduling == .degree then "" else "/sugar"
          Hex.Conformance.Emit.emitResult "HexGroebner" s!"p{field.modulus.toNat}/{orderName order}/{c.name}{suffix}" "f4" value

end Hex.Groebner.EmitF4

def main : IO Unit := Hex.Groebner.EmitF4.emit
