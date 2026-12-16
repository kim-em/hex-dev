/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCAD
import HexCAD.Corpus
import LeanBench
import Std.Data.HashSet

/-!
Compiled quantifier elimination and full decomposition.

Fixed registrations run `qe` on the standard small CAD examples of the
committed corpus (`conformance/HexCAD/Corpus.lean`): Collins' circle and
parabola, Kahan's ellipse with free centre, the Davenport–Heintz formula,
the general quadratic and an alternating sentence, and Kahan's ellipse under
McCallum's and Lazard's operators. Each result hash covers the answer and
the cell counts of the run.

The parametric registration lifts the full decomposition of `ℝ²` for `n`
lines in general position over their prepared projection set.
-/

namespace Hex.CAD.Bench

open Hex Hex.RealFormula Hex.CAD Hex.CAD.Corpus

private def hashQF {n : Nat} : QF n → UInt64
  | .atom a => mixHash (a.p.termsList.foldl (fun h t => mixHash h (mixHash (hash t.1.toList)
      (hash t.2))) 0) (hash (reprStr a.cmp))
  | .tt => 11 | .ff => 12
  | .not p => mixHash 13 (hashQF p)
  | .and p q => mixHash 14 (mixHash (hashQF p) (hashQF q))
  | .or p q => mixHash 15 (mixHash (hashQF p) (hashQF q))

instance {n : Nat} : Hashable (RealFormula.Poly n) where
  hash p := p.termsList.foldl (fun h t => mixHash h (mixHash (hash t.1.toList) (hash t.2))) 0

private def hashResult {n : Nat} : Except String (Result n) → UInt64
  | .ok r => mixHash (hashQF r.formula) (hash r.stats.cells.toList)
  | .error e => hash e

initialize caseRef : IO.Ref (List Case) ← IO.mkRef Corpus.all

private def runCase (name : String) (opts : Options := {}) : IO UInt64 := do
  let some c := (← caseRef.get).find? (·.name == name) | return 0
  let r := qe c.formula opts
  -- A fallback to another operator is a different run: fail the hash.
  if let .ok r := r then if r.operator ≠ opts.operator then return 1
  return hashResult r

def circleParabolaQE : Unit → IO UInt64 := fun () => runCase "circle-parabola"
def kahanCentreQE : Unit → IO UInt64 := fun () => runCase "kahan-centre"
def kahanCentreMcCallumQE : Unit → IO UInt64 := fun () =>
  runCase "kahan-centre" { operator := .mcCallum }
def kahanCentreLazardQE : Unit → IO UInt64 := fun () =>
  runCase "kahan-centre" { operator := .lazard }
def davenportHeintzQE : Unit → IO UInt64 := fun () => runCase "davenport-heintz"
def quadraticRootQE : Unit → IO UInt64 := fun () => runCase "quadratic-root"
def boundedAboveQE : Unit → IO UInt64 := fun () => runCase "bounded-above"

setup_fixed_benchmark circleParabolaQE where { expectedHash := some 0xa8b9893ba6bac33d }
setup_fixed_benchmark kahanCentreQE where { expectedHash := some 0x59e6eec17903c3c3 }
setup_fixed_benchmark kahanCentreMcCallumQE where { expectedHash := some 0x727b620141ee8ae3 }
setup_fixed_benchmark kahanCentreLazardQE where { expectedHash := some 0x2a0af7b568aaa891 }
setup_fixed_benchmark davenportHeintzQE where { expectedHash := some 0x11613206215f6e8a }
setup_fixed_benchmark quadraticRootQE where { expectedHash := some 0x47fe04da73430963 }
setup_fixed_benchmark boundedAboveQE where { expectedHash := some 0x5cea962d6a9bb439 }

private def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- The reduced fraction `p / q` for `q ≠ 0`, with positive denominator. -/
private def frac (p q : Int) : Int × Int :=
  let g : Int := (Int.gcd p q : Nat)
  let s : Int := if q < 0 then -1 else 1
  (s * p / g, s * q / g)

/-- `n` lines `y = a x + b` in general position: slopes `2 i + 1` and seeded 31-bit intercepts,
an intercept redrawn until the line's crossings with the earlier lines and the root `-b / a` of
its coefficient free of `y` avoid every earlier such abscissa. Two new abscissae that agree
would mean three concurrent lines, or a root on a crossing, already recorded, so the
`n (n - 1) / 2 + n` abscissae are distinct. Two lines with one intercept cross at `x = 0`, so
the redraw terminates only for `n ≤ 2 ^ 31 + 1`; the swept sizes are far below that. -/
def prepLines (n : Nat) : List (RealFormula.Poly 2) := Id.run do
  let mut s := 20261211
  let mut out := []
  let mut prev : Array (Int × Int) := #[]
  let mut seen : Std.HashSet (Int × Int) := {}
  for i in [0:n] do
    let a : Int := 2 * i + 1
    let mut b : Int := 0
    let mut new : List (Int × Int) := []
    repeat
      s := lcg s
      b := (s / 2 ^ 33 : Nat) - 2 ^ 30
      new := frac (-b) a :: prev.toList.map fun (a', b') => frac (b' - b) (a - a')
      if new.all (!seen.contains ·) then break
    seen := seen.insertMany new
    prev := prev.push (a, b)
    out := (X 1 - K a * X 0 - K b) :: out
  return out

/-- The projection set of `n` lines, built outside the timed region. -/
def prepLineProjection (n : Nat) : Projection 2 :=
  (Projection.build (prepLines n)).getD default

instance : Hashable (Projection 2) where
  hash P := hash P.levels.toList

/-- Lift the full decomposition; any failure panics instead of returning a hash. -/
def liftLines (P : Projection 2) : UInt64 :=
  match decomposeWith P with
  | .ok D => hash D.stats.cells.toList
  | .error e => panic! s!"decomposition failed: {e}"

-- `n` lines in general position meet in `n (n - 1) / 2` points, so the
-- prepared projection has `Θ(n²)` linear factors and the base phase `Θ(n²)`
-- cells. Each cell records one sign per factor of its level: `Θ(n²)` base
-- cells times `Θ(n²)` base factors, and `Θ(n³)` cells of the stacks times
-- `n` lines. Isolating and sorting the roots of a stack costs `O(n log n)`,
-- below that. Counting rational operations as unit cost (the coefficients have
-- `O(log n)` bits), lifting does `Θ(n⁴)` work. The hash reads the per-level cell counts only.
setup_benchmark liftLines n => n * n * n * n with prep := prepLineProjection

end Hex.CAD.Bench

def main (args : List String) : IO UInt32 := LeanBench.Cli.dispatch args
