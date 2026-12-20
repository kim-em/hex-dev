/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCADTheory
import HexCAD.Corpus

/-!
Census of the kernel Laplace work of `cad` certificates on the HexCAD corpus (measurement only,
not a library target; built with `harness-lakefile.patch`).

`hexcad_laplace_census <case> <operator>` certifies the corpus case under the requested operator
(`Cert.certify`, the `cad` tactic's certificate runs) and prints one JSON line: the operator
certified, why a McCallum or Lazard request fell back to Collins' (`primIn degree` when the run
under the requested operator succeeds without the primitivity degree bound, `refused or not
definable` otherwise), the estimated work of the whole certificate (`LaplaceWork.qe`), and for
every distinct cover family the level, the number of covers with it, the estimated work of its projection and the kernel nanoseconds of
checking that projection alone (`Cert.projection`, `mcProjection` or `lzProjection` of the
family with its chain certificates, against the compiled value).

`hexcad_laplace_census kissing <D> <K> <maxPairs>` prints, for the SMT-LIB instance
`kissing_D_K`, the estimated kernel Laplace work at each projection level (`kissingLevels`); no
kissing goal reaches certificate export within the sweep's budgets, so this is an estimate only.
-/

open Lean Meta Hex Hex.RealFormula Hex.Coverings Hex.CAD Hex.CAD.Cert

namespace Hex.CAD.LaplaceCensus

/-- Every `(level, family, chain certificates)` of a certificate. -/
partial def covers (k : Nat) : Cover → List (Nat × List Hex.Coverings.KPoly × ResCerts)
  | .mk fam _ _ _ children _ _ _ rc =>
    (k, fam, rc) :: children.flatMap fun
      | .split _ _ _ c _ => covers (k + 1) c
      | .leaf .. => []

/-- The kernel's projection of one cover under `op`, compared with the compiled value. -/
def projectionCheck (q : Hex.Coverings.Tactic.Quote) (op : Operator) (k : Nat) (fam : List Hex.Coverings.KPoly)
    (rc : ResCerts) : MetaM Expr := do
  let lhs ← match op with
    | .collins =>
      let expected := Hex.Coverings.Cert.projection k fam
      mkAppM ``BEq.beq #[mkApp2 (mkConst ``Hex.Coverings.Cert.projection) (toExpr k) (toExpr fam),
        toExpr expected]
    | .mcCallum | .lazard =>
      let name := if op == .mcCallum then ``Hex.CAD.Cert.mcProjection else ``Hex.CAD.Cert.lzProjection
      let expected := if op == .mcCallum then mcProjection k fam rc else lzProjection k fam rc
      mkAppM ``BEq.beq #[mkApp3 (mkConst name) (toExpr k) (toExpr fam)
        (Hex.Coverings.Tactic.Quote.resCerts rc), toExpr expected]
  mkEq lhs (mkConst ``Bool.true)

/-- Kernel nanoseconds to check `ty` by `rfl`. -/
def kernelTime (env : Environment) (ty : Expr) (index : Nat) : IO Nat := do
  let decl := Declaration.thmDecl {
    name := Name.mkSimple s!"__census{index}", levelParams := [], type := ty
    value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) }
  let t0 ← IO.monoNanosNow
  match env.addDeclCore 0 (100000 : Nat).toUSize decl none (doCheck := true) with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"kernel rejected: {← (e.toMessageData {}).toString}"
  let t1 ← IO.monoNanosNow
  return t1 - t0

def operator? : String → Option Operator
  | "collins" => some .collins
  | "mcCallum" => some .mcCallum
  | "lazard" => some .lazard
  | _ => none

def workJson (w : LaplaceWork.Work) : Json :=
  Json.mkObj [("nodes", toJson w.nodes), ("cost", toJson w.cost), ("products", toJson w.products),
    ("dets", toJson w.dets), ("size", toJson w.size), ("max_nodes", toJson w.maxNodes),
    ("site", toJson w.site), ("saturated", toJson w.saturated)]

/-- Coordinate `i` of `ℝᴺ`, or `0` outside it. -/
def X (N i : Nat) : Poly N := if h : i < N then MvPoly.X ⟨i, h⟩ else 0

/-- The polynomials of the SMT-LIB kissing instance `kissing_D_K`: `K` points `x_i` on the unit
sphere of `ℝᴰ` (`x_{i,d}` is coordinate `D i + d`), `|x_i|² - 1`, and `|x_i - x_j|² - 1` for
`i < j`. -/
def kissing (D K : Nat) : List (Poly (D * K)) :=
  let x (i d : Nat) := X (D * K) (D * i + d)
  let sq (f : Nat → Poly (D * K)) := (List.range D).foldl (fun acc d => acc + f d * f d) 0
  (List.range K).map (fun i => sq (x i) - 1) ++
    ((List.range K).flatMap fun i => ((List.range K).filter (i < ·)).map fun j =>
      sq (fun d => x i d - x j d) - 1)

/-- Projection levels of `kissing D K` from the top, under Lazard's raw projection (the `cad`
default) of the factor sets, with at each level the estimated kernel Laplace work of its Collins
projection and of its McCallum or Lazard projection with no chain certificate (every
resultant by the Laplace determinant, and of each primitivity check its first pair only, a lower
bound), stopping at the first level with more than `maxPairs` pairs of
factors or where Lazard's projection is refused. -/
def kissingLevels (D K maxPairs : Nat) : IO Unit := do
  let N := D * K
  let mut levels := Hex.CAD.Projection.file (Array.replicate N []) (factorSet (kissing D K))
  for i in [0:N] do
    let k := N - 1 - i
    if k = 0 then break
    let fam := levels.getD k []
    if fam.isEmpty then continue
    let famK := fam.map (Hex.Coverings.Cert.toK (k + 1))
    let pairs := fam.length * (fam.length - 1) / 2
    let t0 ← IO.monoNanosNow
    let collins ← IO.lazyPure fun _ => LaplaceWork.projection k famK
    let tc ← IO.monoNanosNow
    let mc ← IO.lazyPure fun _ => LaplaceWork.mcCallum k famK {}
    let t1 ← IO.monoNanosNow
    IO.println (Json.mkObj [("instance", toJson s!"kissing_{D}_{K}"), ("level", toJson k),
      ("family", toJson fam.length), ("pairs", toJson pairs),
      ("max_degree", toJson ((fam.map (Poly.degIn k)).foldl max 0)),
      ("collins", workJson collins), ("mccallum_no_certificates", workJson mc),
      ("estimate_ns", toJson (t1 - t0)), ("collins_ns", toJson (tc - t0)),
      ("mccallum_ns", toJson (t1 - tc))]).compress
    (← IO.getStdout).flush
    if pairs > maxPairs then break
    let some raw := Hex.CAD.Projection.lazardRaw k fam | break
    levels := Hex.CAD.Projection.file levels (factorSet raw)

/-- Theorems of `env` not in `base`. -/
def added (base env : Environment) : List TheoremVal :=
  env.constants.map₂.foldl (fun acc n c => match c with
    | .thmInfo v => if base.contains n then acc else v :: acc
    | _ => acc) [] |>.reverse

/-- Elaborate each line `P ::: tac` of `path` as `theorem censusGoal : P := by tac` under
`trace.cad.laplace` and `trace.nra.laplace`, and print its outcome, its trace and information
lines, its elaboration time and the kernel time of checking every theorem it added again. -/
def goals (env : Environment) (path : String) : IO Unit := do
  for line in (← IO.FS.lines path) do
    let [prop, tac] := line.splitOn " ::: " | continue
    let src := s!"open Classical in\nset_option maxHeartbeats 0 in\n\
      set_option trace.cad.laplace true in\nset_option trace.nra.laplace true in\n\
      theorem censusGoal : {prop} := by {tac}\n"
    let t0 ← IO.monoNanosNow
    let (env', log) ← Lean.Elab.process src env {} (fileName := path)
    let t1 ← IO.monoNanosNow
    let errors ← (log.toList.filter (·.severity == .error)).mapM (·.data.toString)
    let infos ← (log.toList.filter (·.severity == .information)).mapM (·.data.toString)
    let mut kernel : Array Nat := #[]
    for (v, i) in (added env env').zipIdx do
      let decl := Declaration.thmDecl { v with name := Name.mkSimple s!"__recheck{i}" }
      let a ← IO.monoNanosNow
      match env'.addDeclCore 0 (100000 : Nat).toUSize decl none (doCheck := true) with
      | .ok _ => pure ()
      | .error e => throw <| IO.userError s!"kernel rejected: {← (e.toMessageData {}).toString}"
      let b ← IO.monoNanosNow
      kernel := kernel.push (b - a)
    IO.println (Json.mkObj [("goal", toJson prop), ("tactic", toJson tac),
      ("errors", toJson errors), ("laplace", toJson infos), ("elab_ns", toJson (t1 - t0)),
      ("kernel_ns", toJson kernel)]).compress
    (← IO.getStdout).flush

/-- Kernel nanoseconds of checking `copies` separately quoted copies of the Collins projection of
the family `fam` of level `k` against the compiled value, conjoined in one theorem: whether the
kernel shares equal subterms quoted apart. -/
def shareTime (env : Environment) (k : Nat) (fam : List Hex.Coverings.KPoly) (copies : Nat)
    (index : Nat) : IO Nat := do
  let ctx : Core.Context := { fileName := "<census>", fileMap := default, maxHeartbeats := 0 }
  let expected := Hex.Coverings.Cert.projection k fam
  let (ty, _) ← (MetaM.run' (do
      let one : MetaM Expr := mkAppM ``BEq.beq
        #[mkApp2 (mkConst ``Hex.Coverings.Cert.projection) (toExpr k) (toExpr fam), toExpr expected]
      let mut e ← one
      for _ in [1:copies] do e ← mkAppM ``and #[e, ← one]
      mkEq e (mkConst ``Bool.true))).toIO ctx { env }
  kernelTime env ty index

/-- Kernel nanoseconds of one theorem conjoining the Collins projection check of every cover of
`cert` in traversal order, each family quoted apart (`all`), against one conjoining each distinct
family once: whether the kernel shares the projection of a family that recurs across cells. -/
def usesTime (env : Environment) (cert : Cover) (all : Bool) (index : Nat) : IO Nat := do
  let ctx : Core.Context := { fileName := "<census>", fileMap := default, maxHeartbeats := 0 }
  let fams := (covers 0 cert).map fun (k, fam, _) => (k, fam)
  let fams := if all then fams else fams.eraseDups
  let (ty, _) ← (MetaM.run' (do
      let mut e := mkConst ``Bool.true
      for (k, fam) in fams do
        let one ← mkAppM ``BEq.beq #[mkApp2 (mkConst ``Hex.Coverings.Cert.projection) (toExpr k)
          (toExpr fam), toExpr (Hex.Coverings.Cert.projection k fam)]
        e ← mkAppM ``and #[e, one]
      mkEq e (mkConst ``Bool.true))).toIO ctx { env }
  kernelTime env ty index

unsafe def run (args : List String) : IO UInt32 := do
  if let ["kissing", d, kk, cap] := args then
    kissingLevels d.toNat! kk.toNat! cap.toNat!
    return 0
  if let ["goals", path] := args then
    initSearchPath (← findSysroot)
    enableInitializersExecution
    goals (← importModules #[{ module := `CadCensus }] {} (loadExts := true)) path
    return 0
  if let ["uses", name] := args then
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := `CadCensus }] {} (loadExts := true)
    let some case := Corpus.all.find? (·.name == name) | return 2
    let .ok (_, _, cert) := Cert.certify case.formula { operator := .collins } | return 1
    for (all, i) in [false, true, true, false].zipIdx do
      let ns ← usesTime env cert all i
      IO.println (Json.mkObj [("case", toJson name), ("families", toJson (if all then "every use" else "distinct")),
        ("count", toJson (if all then (covers 0 cert).length else ((covers 0 cert).map fun (k, fam, _) => (k, fam)).eraseDups.length)),
        ("kernel_ns", toJson ns)]).compress
    return 0
  if let ["share", name, copies] := args then
    initSearchPath (← findSysroot)
    enableInitializersExecution
    let env ← importModules #[{ module := `CadCensus }] {} (loadExts := true)
    let some case := Corpus.all.find? (·.name == name) | return 2
    let .ok (_, _, cert) := Cert.certify case.formula { operator := .collins } | return 1
    -- The distinct family with the most estimated minors.
    let fams := (covers 0 cert).map fun (k, fam, _) => (k, fam)
    let some (k, fam) := fams.foldl (fun best (k, fam) => match best with
        | some (k', fam') =>
          if (LaplaceWork.projection k fam).nodes > (LaplaceWork.projection k' fam').nodes
          then some (k, fam) else best
        | none => some (k, fam)) none | return 1
    for (n, i) in [(1 : Nat), copies.toNat!].zipIdx do
      let ns ← shareTime env k fam n i
      IO.println (Json.mkObj [("case", toJson name), ("level", toJson k), ("copies", toJson n),
        ("nodes", toJson (LaplaceWork.projection k fam).nodes), ("kernel_ns", toJson ns)]).compress
    return 0
  let [name, opName] := args | IO.eprintln "usage: <case> <operator> | kissing <D> <K> <maxPairs>"; return 2
  let some op := operator? opName | IO.eprintln s!"unknown operator {opName}"; return 2
  let some case := (Corpus.all ++ [Corpus.kahanAxis]).find? (·.name == name)
    | IO.eprintln s!"unknown case {name}"; return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `CadCensus }] {} (loadExts := true)
  let out ← IO.getStdout
  let skipKernel := (← IO.getEnv "HEX_CENSUS_NO_KERNEL").isSome
  match Cert.certify case.formula { operator := op } with
  | .error e =>
    out.putStrLn (Json.mkObj [("case", toJson name), ("requested", toJson opName),
      ("error", toJson e)]).compress
  | .ok (_, S, cert) =>
    let trigger :=
      if op == .collins || S.operator != .collins then "" else
      let v := case.formula.toView
      match qeRun case.free v.prefix.toArray v.matrix { operator := op } with
      | .ok r => if r.result.operator != .collins then "primIn degree" else "refused or not definable"
      | .error _ => "refused or not definable"
    let w := LaplaceWork.qe S cert
    let ctx : Core.Context := { fileName := "<census>", fileMap := default, maxHeartbeats := 0 }
    let mut levels := #[]
    let all := covers 0 cert
    let mut seen : List (Nat × List Hex.Coverings.KPoly) := []
    for ((k, fam, rc), i) in all.zipIdx do
      if seen.contains (k, fam) then continue
      seen := (k, fam) :: seen
      let uses := (all.filter fun (k', fam', _) => k' == k && fam' == fam).length
      let lw := LaplaceWork.projOK S.operator k fam rc
      let (ty, _) ← (MetaM.run' (do
          projectionCheck (← Hex.Coverings.Tactic.Quote.make) S.operator k fam rc)).toIO ctx { env }
      let ns ← if skipKernel then pure 0 else kernelTime env ty i
      levels := levels.push (Json.mkObj [("level", toJson k), ("uses", toJson uses),
        ("work", workJson lw),
        ("kernel_ns", toJson ns)])
    out.putStrLn (Json.mkObj [("case", toJson name), ("requested", toJson opName),
      ("certified", toJson (reprStr S.operator)), ("trigger", toJson trigger),
      ("work", workJson w), ("covers", Json.arr levels)]).compress
  out.flush
  return 0

end Hex.CAD.LaplaceCensus

unsafe def main (args : List String) : IO UInt32 := Hex.CAD.LaplaceCensus.run args
