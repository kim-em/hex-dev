/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoveringsTheory

/-!
Search-side measurement of the covering characterization.

`hexcoverings_characterization <proposition file> <full|covering> [detSize]`
elaborates one proposition over `ℝ`, reifies its negation as the `nra` tactic
does, and runs `Hex.Coverings.searchWithStats` with the chosen
`Budget.characterization`. It prints one JSON line: the search outcome, its
wall time, and the search counters (projections, projected boundary
polynomials, pairs whose cross terms were computed, and the number and
largest size of the principal subresultant coefficient determinants).

Only the search runs: a covering found with `covering` is not certifiable
yet, so no certificate is exported or checked. A wall-clock timeout is the
driver's responsibility.
-/

open Lean Meta Elab Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Tactic

namespace Hex.Coverings.CharacterizationProbe

unsafe def run (args : List String) : IO UInt32 := do
  let (path, mode, detSize) ← match args with
    | [path, mode] => pure (path, mode, 8)
    | [path, mode, d] => pure (path, mode, d.toNat!)
    | _ => throw <| IO.userError <|
        "usage: hexcoverings_characterization <proposition file> <full|covering> [detSize]"
  let characterization ← match mode with
    | "full" => pure Characterization.full
    | "covering" => pure Characterization.covering
    | _ => throw <| IO.userError s!"unknown characterization {mode}"
  let src ← IO.FS.readFile path
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `HexCoveringsTheory }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := path, fileMap := default, maxHeartbeats := 0 }
  let _ ← (Term.TermElabM.run' (do
      let stx ← IO.ofExcept (Parser.runParserCategory (← getEnv) `term src.trimAscii.toString)
      let prop ← Term.elabTerm stx (some (.sort .zero))
      Term.synthesizeSyntheticMVarsNoPostponing
      let goal ← mkFreshExprMVar (← instantiateMVars prop)
      let (fvars, g) ← goal.mvarId!.intros
      g.withContext do
        let params ← localReals
        let mut hyps := #[]
        for x in fvars do
          if ← isProp (← inferType (.fvar x)) then hyps := hyps.push (.fvar x)
        let (_, _, φ) ← reifyQF (← instantiateMVars (← g.getType)) params hyps
        let budget : Budget := { characterization, detSize, countWork := true }
        let t0 ← IO.monoNanosNow
        let (o, st) ← IO.lazyPure fun _ => searchWithStats (QF.not φ) budget
        let t1 ← IO.monoNanosNow
        let (outcome, reason) := match o with
          | .sat _ => ("sat", "") | .unsat _ => ("unsat", "") | .unknown r => ("unknown", r)
        let json := Json.mkObj [("mode", mode), ("outcome", outcome), ("reason", reason),
          ("search_ns", toJson (t1 - t0)), ("cells", toJson st.cells),
          ("projections", toJson st.projections), ("members", toJson st.members),
          ("pairs", toJson st.pairs), ("determinants", toJson st.determinants),
          ("max_determinant", toJson st.maxDeterminant)]
        IO.println json.compress) : MetaM _).toIO ctx { env }
  return 0

end Hex.Coverings.CharacterizationProbe

unsafe def main (args : List String) : IO UInt32 :=
  Hex.Coverings.CharacterizationProbe.run args
