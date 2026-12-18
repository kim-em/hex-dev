/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCoverings.Corpus

/-!
Paired timing harness for the endpoint-lookup and projection-indexing changes, run identically
in two trees. Each case times the search, then the certificate export and its check
(`certify`) on its outcome. Usage: `hexcoverings_prd_time <trial> <order> <arm> [prefix]`,
running only the cases whose name starts with `prefix`; one CSV line
`trial,order,arm,case,ns,result` per case.
-/

open Hex Hex.RealFormula Hex.Coverings

namespace PrdTime

def x1 : RealFormula.Poly 1 := MvPoly.X 0

/-- `∏_{i=1}^{D} (x - 2i) - 1`: irreducible (a product of distinct linear factors minus one),
with `D` real roots in `(1, 2D + 1)`, one within distance 1 of each `2i`. -/
def schur (D : Nat) : RealFormula.Poly 1 :=
  (List.range D).foldl (fun acc (i : Nat) => acc * (x1 - MvPoly.C (2 * Int.ofNat i + 2))) 1 - 1

/-- `schur D = 0 ∧ x > 2D + 2`: unsatisfiable. The `D` roots of `schur D` share one minimal
polynomial, and the exporter looks each of them up in the chain's endpoint table; the top
covering's chain size is recorded in the result tag. -/
def shared (D : Nat) : QF 1 :=
  .and (.atom ⟨schur D, .eq⟩) (.atom ⟨x1 - MvPoly.C (2 * Int.ofNat D + 2), .gt⟩)

def x2 : RealFormula.Poly 2 := MvPoly.X 0
def y2 : RealFormula.Poly 2 := MvPoly.X 1

/-- `schur D (x) = 0 ∧ y² + x < 0`: unsatisfiable, with the `D` roots of one member
over `x`. -/
def sharedLift (D : Nat) : QF 2 :=
  let s : RealFormula.Poly 2 :=
    (List.range D).foldl (fun acc (i : Nat) => acc * (x2 - MvPoly.C (2 * Int.ofNat i + 2))) 1 - 1
  .and (.atom ⟨s, .eq⟩) (.atom ⟨y2 * y2 + x2, .lt⟩)

/-- `∧_{i ≤ m} y > i x + i ∧ x > 0 ∧ y < -1`: unsatisfiable, with many members; certified
with McCallum's projection. -/
def lines (m : Nat) : QF 2 :=
  (List.range m).foldl (fun φ (i : Nat) =>
    .and φ (.atom ⟨y2 - MvPoly.C (Int.ofNat i + 1) * x2 - MvPoly.C (Int.ofNat i + 1), .gt⟩))
    (.and (.atom ⟨x2, .gt⟩) (.atom ⟨y2 + 1, .lt⟩))

/-- `∧_{i ≤ m} y > x⁵ + i x + i ∧ x > 0 ∧ y < -1`: unsatisfiable, with many members. The
constant coefficient in `y` of each member has degree 5 in `x`, above the bound of McCallum's
replay, so the certificate uses Collins' projection (`requiredProjectionM`). -/
def quintics (m : Nat) : QF 2 :=
  let x5 := x2 * x2 * x2 * x2 * x2
  (List.range m).foldl (fun φ (i : Nat) =>
    .and φ (.atom ⟨y2 - x5 - MvPoly.C (Int.ofNat i + 1) * x2 - MvPoly.C (Int.ofNat i + 1), .gt⟩))
    (.and (.atom ⟨x2, .gt⟩) (.atom ⟨y2 + 1, .lt⟩))

/-- The number of chain points of the top covering. -/
def chainSize : Covering.RefutationCert → Nat
  | .mk _ _ chain _ _ _ => chain.length

def tag {n : Nat} : Outcome n → String
  | .sat _ => "sat"
  | .unsat op c => s!"unsat:{reprStr op}:chain {chainSize c}"
  | .unknown r => s!"unknown:{r.length}"

end PrdTime

open PrdTime

def main (args : List String) : IO UInt32 := do
  let (trial, order, arm, only) ← match args with
    | [t, o, a] => pure (t, o, a, "")
    | [t, o, a, p] => pure (t, o, a, p)
    | _ => IO.eprintln "usage: <trial> <order> <arm> [case prefix]"; return 2
  let line (case : String) (f : Unit → IO String) : IO Unit := do
    let t0 ← IO.monoNanosNow
    let r ← f ()
    let t1 ← IO.monoNanosNow
    IO.println s!"{trial},{order},{arm},{case},{t1 - t0},{r}"
    (← IO.getStdout).flush
  let run {n : Nat} (name : String) (φ : QF n) : IO Unit := do
    unless name.startsWith only do return
    let ref ← IO.mkRef (none : Option (SearchOutcome n))
    line s!"search-{name}" fun _ => do
      let o := search φ
      ref.set (some o)
      pure (match o with | .sat _ => "sat" | .unsat _ => "unsat" | .unknown _ => "unknown")
    let some o ← ref.get | throw (IO.userError "no search outcome")
    line s!"certify-{name}" fun _ => pure (tag (certify φ {} o))
  for D in [3, 4, 5] do run s!"shared-{D}" (shared D)
  for D in [3, 4] do run s!"sharedLift-{D}" (sharedLift D)
  for m in [8, 16, 32] do run s!"lines-{m}" (lines m)
  for m in [4, 8, 16] do run s!"quintics-{m}" (quintics m)
  for c in Corpus.all ++ Corpus.fallback do run s!"corpus/{c.name}" c.formula
  return 0
