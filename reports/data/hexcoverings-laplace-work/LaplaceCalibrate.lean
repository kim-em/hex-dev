/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCoverings.Corpus

/-!
Calibration of the compiled Laplace work estimate (`Hex.Coverings.LaplaceWork`) against kernel
time (measurement only, not a library target; built with `harness-lakefile.patch`).

`hexcoverings_laplace_calibrate <trial> <job>` type-checks, in the kernel, the theorem that the
Collins projection of a family computed with the Laplace determinant (`Poly.detSquare`, as
`Cert.projection` does in the kernel) equals the compiled projection, and prints one CSV line per
family: `trial,job,level,size,nodes,products,dets,ns,cost`. `size` is the largest determinant.
With trial `estimate` the kernel check is skipped (`ns` is `0`). Jobs:

* `dense<d>`: `DetBench`'s dense bivariate family of main degree `d`;
* `sparse<d>`: `y^d + x y + 1`, whose coefficient matrices have mostly zero entries;
* `wide<d>`: a trivariate family of main degree `d` whose coefficients have three terms;
* `corpus`: every family projected by the Collins refutations of the unsat corpus cases.
-/

open Lean Meta Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Cert

namespace Hex.Coverings.LaplaceCalibrate

/-- `Cert.projection` with the Laplace determinant, as the kernel evaluates it. -/
noncomputable def laplace (k : Nat) (family : List KPoly) : List KPoly :=
  let views := family.map fun f =>
    MvPoly.toUnivariate 0 Mono.lex
      (MvPoly.rename Mono.lex (toFront k) (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))
  let qs := (DensePoly.collinsProjectionWith Poly.detSquare views).map MvPoly.Kernel.toList
  (qs.filter fun q => !q.isEmpty).eraseDups

/-- `∑ (b + 1 + (b % 3 - 1) x) yᵇ` (`DetBench.dense`). -/
def dense (d : Nat) : KPoly :=
  (List.range (d + 1)).flatMap fun b =>
    let c : Int := (b % 3 : Nat) - 1
    ([0, b], (b + 1 : Int)) :: (if c = 0 then [] else [([1, b], c)])

/-- `y^d + x y + 1`. -/
def sparse (d : Nat) : KPoly := [([0, 0], 1), ([1, 1], 1), ([0, d], 1)]

/-- `∑ (b + 1 + x₀ + (b % 2) x₁ - x₀ x₁) yᵇ` in `x₀, x₁, y`. -/
def wide (d : Nat) : KPoly :=
  (List.range (d + 1)).flatMap fun (b : Nat) =>
    ([([0, 0, b], (b + 1 : Int)), ([1, 0, b], 1), ([1, 1, b], -1)] : KPoly) ++
      (if b % 2 = 1 then [([0, 1, b], 1)] else [])

/-- Every `(level, family)` checked by a Collins covering. -/
partial def families (k : Nat) : Covering.Cover → List (Nat × List KPoly)
  | .mk fam _ _ children _ _ =>
    (if k == 0 then [] else [(k, fam)]) ++ children.flatMap fun
      | .split _ _ _ c => families (k + 1) c
      | .conflict .. => []

/-- Kernel nanoseconds to check `laplace k fam == expected`. -/
def kernelTime (env : Environment) (k : Nat) (fam expected : List KPoly) (index : Nat) :
    IO Nat := do
  let ctx : Core.Context := { fileName := "<calibrate>", fileMap := default, maxHeartbeats := 0 }
  let (ty, _) ← (MetaM.run' (do
      let lhs := mkApp2 (mkConst ``laplace) (toExpr k) (toExpr fam)
      let eq ← mkAppM ``BEq.beq #[lhs, toExpr expected]
      mkEq eq (mkConst ``Bool.true))).toIO ctx { env }
  let decl := Declaration.thmDecl {
    name := Name.mkSimple s!"__calibrate{index}", levelParams := [], type := ty
    value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true) }
  let t0 ← IO.monoNanosNow
  match env.addDeclCore 0 (100000 : Nat).toUSize decl none (doCheck := true) with
  | .ok _ => pure ()
  | .error e =>
    throw <| IO.userError s!"kernel rejected level {k}: {← (e.toMessageData {}).toString}"
  let t1 ← IO.monoNanosNow
  return t1 - t0

/-- The families of `job`. -/
def jobFamilies (job : String) : IO (List (Nat × List KPoly)) := do
  let deg (p : String) := (job.dropPrefix? p).bind (·.toString.toNat?)
  if let some d := deg "dense" then return [(1, [dense d])]
  if let some d := deg "sparse" then return [(1, [sparse d])]
  if let some d := deg "wide" then return [(2, [wide d])]
  unless job == "corpus" do throw <| IO.userError s!"unknown job {job}"
  let mut out := []
  for case in Corpus.all do
    if Corpus.fallback.any (·.name == case.name) then continue
    let .unsat c := search case.formula | continue
    let .ok cert := Covering.refutation case.formula c | continue
    out := out ++ families 0 cert
  return out.eraseDups

unsafe def run (args : List String) : IO UInt32 := do
  let [trial, job] := args | IO.eprintln "usage: <trial> <job>"; return 2
  let fams ← jobFamilies job
  -- Trial `estimate` records the estimate's own time in place of the kernel's, and imports no
  -- environment, so that the process's peak memory is the estimate's.
  if trial == "estimate" then
    for ((k, fam), i) in fams.zipIdx do
      let t0 ← IO.monoNanosNow
      let w ← IO.lazyPure fun _ => LaplaceWork.projection k fam
      let t1 ← IO.monoNanosNow
      IO.println s!"{trial},{job}{if fams.length > 1 then s!"#{i}" else ""},{k},{w.size},\
        {w.nodes},{w.products},{w.dets},{t1 - t0},{w.cost}"
    return 0
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `LaplaceCalibrate }] {} (loadExts := true)
  for ((k, fam), i) in fams.zipIdx do
    let w := LaplaceWork.projection k fam
    let expected := Cert.projection k fam
    let ns ← kernelTime env k fam expected i
    IO.println s!"{trial},{job}{if fams.length > 1 then s!"#{i}" else ""},{k},{w.size},\
      {w.nodes},{w.products},{w.dets},{ns},{w.cost}"
    (← IO.getStdout).flush
  return 0

end Hex.Coverings.LaplaceCalibrate

unsafe def main (args : List String) : IO UInt32 := Hex.Coverings.LaplaceCalibrate.run args
