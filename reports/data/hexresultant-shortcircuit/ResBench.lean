/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Projection

open Hex Hex.RealFormula Hex.Coverings Hex.DensePoly

/-! Measurement harness (not built by CI): time compiled `DensePoly.resultant` and `pscs` at
j = 0 on numbered pairs of a level-7 projection family. -/

def parsePoly (line : String) : Poly 10 :=
  let terms := ((line.splitOn " ").filter (· ≠ "")).map fun t =>
    match t.splitOn ":" with
    | [c, m] =>
      let es := (m.splitOn ",").map String.toNat!
      ((Vector.ofFn fun (j : Fin 10) => es.getD j.val 0 : Mono 10), c.toInt!)
    | _ => (Vector.replicate 10 0, 0)
  MvPoly.ofTerms terms

def pairsOf {α : Type} : List α → List (α × α)
  | [] => []
  | a :: r => r.map (a, ·) ++ pairsOf r

public def main (args : List String) : IO Unit := do
  let file := args.headD "w12bnd-8-42.txt"
  let which := (args.drop 1).map String.toNat!
  let fam := ((← IO.FS.lines file).filter (· ≠ "")).toList.map parsePoly
  let views := (fam.map Poly.normalize).eraseDups.map (Poly.toDense 8)
  let pairs := pairsOf views
  for i in which do
    if i == 0 then throw <| IO.userError "pairs are numbered from 1"
    let some (f, g) := pairs[i - 1]? | throw <| IO.userError s!"no pair {i}: {pairs.length} pairs"
    let (f, g) := if g.size ≤ f.size then (f, g) else (g, f)
    let t0 ← IO.monoNanosNow
    let r := DensePoly.resultant f g
    let n := r.termsList.length
    let t1 ← IO.monoNanosNow
    let ps := DensePoly.pscs f g
    let p0 := ps.getD 0 0
    let t2 ← IO.monoNanosNow
    IO.println s!"pair {i} resultant_ms {(t1 - t0).toFloat / 1e6} pscs_ms {(t2 - t1).toFloat / 1e6} terms {n} eq {r == p0}"
    (← IO.getStdout).flush
