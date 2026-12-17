/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Projection

open Hex Hex.RealFormula Hex.Coverings

/-! Measurement harness (not built by CI; installed as `HexCoverings/PscBench.lean` with
`harness-lakefile.patch`): one principal subresultant coefficient `j` of a pair of dense
bivariate integer polynomials at their degrees, computed three ways in the same process:
`laplace`, the Laplace expansion of its coefficient matrix (`SubresultantMinor.det`);
`stopped`, `DensePoly.pscAt`, a Brown run stopped at degree `j`; `full`,
`(DensePoly.pscs f g).getD j 0`, a whole Brown run, which is what compiled `Poly.psc` ran at
the views' degrees before `DensePoly.pscAt`. -/

/-- A dense polynomial in `x₁` of degree `d` with coefficients of degree `a` in `x₀`, entries in
`[-9, 9]` from a linear congruential generator, leading coefficient nonzero. -/
def randomView (seed d a : Nat) : DensePoly (Poly 2) :=
  let step (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  let (cs, _) := (List.range (d + 1)).foldl (fun (acc, s) i =>
    let (terms, s) := (List.range (a + 1)).foldl (fun (ts, s) e =>
      let s := step s
      let c : Int := ((s / 2 ^ 33) % 19 : Nat) - 9
      let c := if i == d && e == a && c == 0 then 1 else c
      ((Vector.ofFn fun (k : Fin 2) => if k.val = 0 then e else 0, c) :: ts, s)) ([], s)
    (acc.push (MvPoly.ofTerms terms : Poly 2), s)) (#[], seed)
  DensePoly.ofCoeffs cs

def laplace (f g : DensePoly (Poly 2)) (j : Nat) : Poly 2 :=
  SubresultantMinor.det
    (DensePoly.Subresultant.coeffMatrixAt f.natDegree g.natDegree j j f g)

def runMethod (m : Nat) (f g : DensePoly (Poly 2)) (j : Nat) : Poly 2 :=
  match m with
  | 0 => laplace f g j
  | 1 => DensePoly.pscAt f g j
  | _ => (DensePoly.pscs f g).getD j 0

def methodName : Nat → String
  | 0 => "laplace" | 1 => "stopped" | _ => "full"

/-- Nanoseconds for `reps` evaluations; the input depends on the loop index so that the
evaluation is not hoisted out of the loop. -/
def timeReps (m reps : Nat) (f g : DensePoly (Poly 2)) (j : Nat) : IO (Nat × Poly 2) := do
  let t0 ← IO.monoNanosNow
  let mut last : Poly 2 := 0
  for i in [0:reps] do
    let g' := if i == 1000000007 then g + 1 else g
    last := runMethod m f g' j
    if last == 1234567 then IO.println "unreachable"
  let t1 ← IO.monoNanosNow
  return (t1 - t0, last)

/-- `psc_bench trials a df:dg:j ...`: per trial and case, the three methods in rotating order;
one CSV line per measurement, the time per evaluation in nanoseconds. -/
public def main (args : List String) : IO UInt32 := do
  let trials := (args.headD "4").toNat!
  let a := (args.getD 1 "3").toNat!
  let cases := (args.drop 2).map fun c => (c.splitOn ":").map String.toNat!
  IO.println "trial,df,dg,j,size,method,reps,ns_per_eval,agree"
  for t in [0:trials] do
    for c in cases do
      let df := c.getD 0 0
      let dg := c.getD 1 0
      let j := c.getD 2 0
      let f := randomView (17 + df * 31 + dg) df a
      let g := randomView (91 + dg * 37 + df) dg a
      -- calibration: about 20 ms per measurement, from the full run
      let (n1, ref) ← timeReps 2 1 f g j
      let reps := max 1 (20000000 / max n1 1)
      let order := [(t + 0) % 3, (t + 1) % 3, (t + 2) % 3]
      for m in order do
        let r := if m == 0 && (df - j) + (dg - j) > 7 then 1 else reps
        let (ns, v) ← timeReps m r f g j
        IO.println s!"{t},{df},{dg},{j},{(df - j) + (dg - j)},{methodName m},{r},{ns / r},{v == ref}"
        (← IO.getStdout).flush
  return 0
