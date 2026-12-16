/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCoverings.Corpus

/-!
Paired timing harness for the compiled principal subresultant coefficient routes
(measurement only, not a library target).

`hexcoverings_det_twin_time <trial> <order> <arm> <case> [file]` prints CSV lines
`trial,order,arm,case,ns,result`:

* `octic`: `Cert.projection 1 [y^8 - 2, 8 y^7]`;
* `dense8`: `Cert.projection 1 [dense 8]` (`DetBench`'s family);
* `w12`: `collinsRaw 8` of the 42-member level-7 family in `file`;
* `collins`: `Covering.checkRefutationWith .collins` of the exported Collins refutation of
  every unsat corpus case (one line per case; search and export are untimed);
* `cadzero`: `Poly.pscM` of a zero input against a degree-11 input at their degrees.
-/

open Hex Hex.RealFormula Hex.Coverings

namespace Hex.Coverings.DetTwinTime

def dense (d : Nat) : KPoly :=
  (List.range (d + 1)).flatMap fun b =>
    let c : Int := (b % 3 : Nat) - 1
    ([0, b], (b + 1 : Int)) :: (if c = 0 then [] else [([1, b], c)])

def parsePoly (line : String) : Poly 10 :=
  let terms := ((line.splitOn " ").filter (· ≠ "")).map fun t =>
    match t.splitOn ":" with
    | [c, m] =>
      let es := (m.splitOn ",").map String.toNat!
      ((Vector.ofFn fun (j : Fin 10) => es.getD j.val 0 : Mono 10), c.toInt!)
    | _ => (Vector.replicate 10 0, 0)
  MvPoly.ofTerms terms

def hashTerms (ps : List KPoly) : UInt64 := hash (toString (repr ps))

def timed {α} (f : Unit → α) (summary : α → String) : IO (Nat × String) := do
  let t0 ← IO.monoNanosNow
  let s ← IO.lazyPure fun _ => summary (f ())
  let t1 ← IO.monoNanosNow
  return (t1 - t0, s)

def run (args : List String) : IO UInt32 := do
  let [trial, order, arm, case] := args.take 4 | IO.eprintln "usage"; return 2
  -- A value the compiler cannot see, so the literal inputs are not hoisted to constants.
  let z : Nat := if (← IO.monoNanosNow) = 0 then 1 else 0
  let emit (name : String) (r : Nat × String) : IO Unit := do
    IO.println s!"{trial},{order},{arm},{name},{r.1},{r.2}"
    (← IO.getStdout).flush
  match case with
  | "octic" =>
    let fam : List KPoly := [[([0, 0], -2 - z), ([0, 8], 1)], [([0, 7], 8)]]
    emit case (← timed (fun _ => Cert.projection 1 fam)
      fun qs => s!"{qs.length}:{hashTerms qs}")
  | "dense8" =>
    emit case (← timed (fun _ => Cert.projection 1 [dense (8 + z)])
      fun qs => s!"{qs.length}:{hashTerms qs}")
  | "w12" =>
    let file := args.getD 4 "w12bnd-8-42.txt"
    let fam := ((← IO.FS.lines file).filter (· ≠ "")).toList.map parsePoly
    emit case (← timed (fun _ => collinsRaw 8 fam)
      fun qs => s!"{qs.length}:{hash (qs.map fun q => toString (repr q.termsList))}")
  | "collins" =>
    for c in Corpus.all do
      let φ := c.formula
      let .unsat cov := search φ | continue
      let .ok cert := Covering.refutation φ cov | continue
      emit s!"collins/{c.name}" (← timed
        (fun _ => Covering.checkRefutationWith .collins c.arity φ.kernelBody cert) toString)
  | "cadzero" =>
    let g : DensePoly (Poly 1) := DensePoly.ofCoeffs
      ((Array.range 12).map fun i => MvPoly.C (((i + 1 + z : Nat) : Int)))
    emit case (← timed (fun _ => Id.run (Poly.pscM (pure ()) 0 g 0 g.natDegree 0))
      fun r => toString (repr r.termsList))
  | _ => IO.eprintln s!"unknown case {case}"; return 2
  return 0

end Hex.Coverings.DetTwinTime

def main (args : List String) : IO UInt32 := Hex.Coverings.DetTwinTime.run args
