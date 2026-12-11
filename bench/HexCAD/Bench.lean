/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCAD
import HexCAD.Corpus
import LeanBench

/-!
Compiled quantifier elimination and full decomposition.

Fixed registrations run `qe` on the standard small CAD examples of the
committed corpus (`conformance/HexCAD/Corpus.lean`): Collins' circle and
parabola, Kahan's ellipse with free centre, the Davenport–Heintz formula,
the general quadratic and an alternating sentence. Each result hash covers
the answer and the cell counts of the run.

The parametric registration decomposes `ℝ²` for `n` lines in general
position.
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

private def runCase (name : String) : IO UInt64 := do
  let some c := (← caseRef.get).find? (·.name == name) | return 0
  return hashResult (qe c.formula)

def circleParabolaQE : Unit → IO UInt64 := fun () => runCase "circle-parabola"
def kahanCentreQE : Unit → IO UInt64 := fun () => runCase "kahan-centre"
def davenportHeintzQE : Unit → IO UInt64 := fun () => runCase "davenport-heintz"
def quadraticRootQE : Unit → IO UInt64 := fun () => runCase "quadratic-root"
def boundedAboveQE : Unit → IO UInt64 := fun () => runCase "bounded-above"

setup_fixed_benchmark circleParabolaQE where { expectedHash := some 0xa8b9893ba6bac33d }
setup_fixed_benchmark kahanCentreQE where { expectedHash := some 0x59e6eec17903c3c3 }
setup_fixed_benchmark davenportHeintzQE where { expectedHash := some 0x11613206215f6e8a }
setup_fixed_benchmark quadraticRootQE where { expectedHash := some 0x47fe04da73430963 }
setup_fixed_benchmark boundedAboveQE where { expectedHash := some 0x5cea962d6a9bb439 }

private def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- `n` lines `y = a x + b` with distinct seeded slopes and intercepts. -/
def prepLines (n : Nat) : List (RealFormula.Poly 2) := Id.run do
  let mut s := 20261211
  let mut out := []
  for i in [0:n] do
    s := lcg s
    let b : Int := ((s / 2 ^ 33) % 2001 : Nat) - 1000
    out := (X 1 - K (2 * i + 1) * X 0 - K b) :: out
  return out

def decomposeLines (ps : List (RealFormula.Poly 2)) : UInt64 :=
  match decompose ps with
  | .ok D => hash D.stats.cells.toList
  | .error e => hash e

-- `n` lines in general position meet in `n (n - 1) / 2` points, so the
-- projection has `Θ(n²)` linear factors and the base phase `Θ(n²)` cells.
-- Each base cell carries a stack of `2 n + 1` cells, found by isolating the
-- root of each line over a rational sample and sorting the `n` roots, so the
-- lifting phase dominates with `Θ(n³ log n)` work. The hash reads the
-- per-level cell counts only.
setup_benchmark decomposeLines n => n * n * n * (Nat.log2 n + 1) with prep := prepLines

end Hex.CAD.Bench

def main (args : List String) : IO UInt32 := LeanBench.Cli.dispatch args
