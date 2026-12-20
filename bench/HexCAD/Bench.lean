/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCAD
public import HexCAD.Corpus
public import LeanBench
public import Std.Data.HashSet

public section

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

The doubly exponential stress cases of the SPEC are fixed registrations: Kahan's ellipse with
free centre and free axis (`kahan-axis` of the corpus, outside its conformance list) under
McCallum's and Lazard's operators, and the Davenport–Heintz formula `Φ_2(x, 1)` under Lazard's.
`hexcad_bench sizes <case> <operator> [proj]` prints the projection and cell inventory of one
run.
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
  | .iff p q => mixHash 18 (mixHash (hashQF p) (hashQF q))

instance {n : Nat} : Hashable (RealFormula.Poly n) where
  hash p := p.termsList.foldl (fun h t => mixHash h (mixHash (hash t.1.toList) (hash t.2))) 0

private def hashResult {n : Nat} : Except String (Result n) → UInt64
  | .ok r => mixHash (hashQF r.formula) (hash r.stats.cells.toList)
  | .error e => hash e

initialize caseRef : IO.Ref (List Case) ← IO.mkRef Corpus.all

/-- The hash of `qe` on `c`; `1` when the run fell back to another operator. -/
private def runOn (c : Case) (opts : Options := {}) : UInt64 :=
  let r := qe c.formula opts
  -- A fallback to another operator is a different run: fail the hash.
  match r with
  | .ok r' => if r'.operator ≠ opts.operator then 1 else hashResult r
  | .error _ => hashResult r

private def runCase (name : String) (opts : Options := {}) : IO UInt64 := do
  let some c := (← caseRef.get).find? (·.name == name) | return 0
  return runOn c opts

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
  (Projection.build (prepLines n)).toOption.getD default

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
-- One lift takes about 0.35 s at `n = 8` (run1 of the performance report), so the doubling
-- ladder under the default 1 s cap stops at `n = 16`; the rungs are pinned instead, with a cap
-- that admits `n = 32` (about `0.35 s · 4⁴` predicted).
setup_benchmark liftLines n => n * n * n * n with prep := prepLineProjection where {
  maxSecondsPerCall := 300.0
  paramSchedule := .custom #[8, 12, 16, 24, 32]
}

/-! # Doubly exponential stress cases -/

/-- Coordinate `i` of `ℝᴺ`, `0` when `i ≥ N`; the families below index within range. -/
private def coord {N : Nat} (i : Nat) : RealFormula.Poly N :=
  if h : i < N then MvPoly.X ⟨i, h⟩ else 0

/-- The matrix of the Davenport–Heintz formula from level `j` on, with `r` levels left, over the
pair `(u, v)`: `¬ ((a = u ∧ b = z) ∨ (a = z ∧ b = v)) ∨ Φ(a, b)` with `z, a, b` the coordinates
`3 j + 1, 3 j + 2, 3 j + 3`, and `v = u²` when no level is left. -/
private def phiMatrix {N : Nat} : Nat → Nat → RealFormula.Poly N → RealFormula.Poly N → QF N
  | 0, _, u, v => at' (u * u - v) .eq
  | r + 1, j, u, v =>
    let z := coord (3 * j + 1)
    let a := coord (3 * j + 2)
    let b := coord (3 * j + 3)
    let guard := QF.or (conj [at' (a - u) .eq, at' (b - z) .eq])
      (conj [at' (a - z) .eq, at' (b - v) .eq])
    .or (.not guard) (phiMatrix r (j + 1) a b)

/-- The Davenport–Heintz formula `Φ_k(x, 1)`, with `Φ_0(x, y) := y = x²` and
`Φ_{k+1}(x, y) := ∃ z ∀ a ∀ b. (a = x ∧ b = z) ∨ (a = z ∧ b = y) → Φ_k(a, b)`, which says
`y = x^(2^(2^k))`; so `Φ_k(x, 1)` is equivalent over `ℝ` to `x² = 1`. Coordinates: `x`, then
`z, a, b` per level, so `3 k + 1` in all; `Φ_1` is the corpus case `davenport-heintz` up to the
order of `a` and `b`. -/
def phi (k : Nat) : Case :=
  ⟨s!"phi-{k}", 1, pre 1 (List.replicate k [E, A, A]).flatten (phiMatrix k 0 (coord 0) (K 1))⟩

/-- The stress cases, `kahan-axis`, `phi-2` and `phi-3`, read through a reference like
`caseRef` so that the compiler does not evaluate a registration's elimination once as a closed
term. -/
initialize stressRef : IO.Ref (List Case) ← IO.mkRef [kahanAxis, phi 2, phi 3]

private def runStress (name : String) (op : Operator) : IO UInt64 := do
  let some c := (← stressRef.get).find? (·.name == name) | return 0
  return runOn c { operator := op }

/-- Kahan's ellipse with free centre and free axis under McCallum's operator. -/
def kahanAxisMcCallumQE : Unit → IO UInt64 := fun () => runStress "kahan-axis" .mcCallum
/-- Kahan's ellipse with free centre and free axis under Lazard's operator. -/
def kahanAxisLazardQE : Unit → IO UInt64 := fun () => runStress "kahan-axis" .lazard
/-- `Φ_2(x, 1)`, on seven coordinates, under Lazard's operator. -/
def phi2LazardQE : Unit → IO UInt64 := fun () => runStress "phi-2" .lazard

-- Representative observations of the doubly exponential stress cases, with no scaling claim
-- (reports/hexcad-performance.md). Collins' operator on `kahan-axis`, and Collins' and Lazard's
-- on `phi-3`, exceed the measurement caps, so they are not registered; `sizes` runs them.
setup_fixed_benchmark kahanAxisMcCallumQE where { expectedHash := some 0x1bd41b2a7cdc20b5 }
setup_fixed_benchmark kahanAxisLazardQE where { expectedHash := some 0x49d4e4ae54a2e755 }
setup_fixed_benchmark phi2LazardQE where { expectedHash := some 0x91b0cf6683dee310 }

private def atomCount {n : Nat} : QF n → Nat
  | .atom _ => 1
  | .tt | .ff => 0
  | .not p => atomCount p
  | .and p q | .or p q | .iff p q => atomCount p + atomCount q

/-- For the factors `ps` of level `k`: the sum of their degrees in `x_k`, which bounds the roots
of a stack of that level, then their largest total degree and coefficient bit length. -/
private def operands {N : Nat} (k : Nat) (ps : List (Poly N)) : Nat × Nat × Nat :=
  let (d, b) := ps.foldl (fun acc p => p.termsList.foldl (fun (d, b) (m, c) =>
    (max d m.toList.sum, max b (c.natAbs.log2 + 1))) acc) (0, 0)
  ((ps.map (Hex.Coverings.Poly.degIn k)).sum, d, b)

/-- `sizes <case> collins|mcCallum|lazard [proj]`, for a case of the corpus or a stress case:
time `qe` and print the operator that ran, the projection sizes, the cell counts and the
answer's atom count; with `proj`, time and print only the projection of the matrix, with the
root bound, largest total degree and coefficient bit length of the factors at each level
(`operands`). -/
def sizes (name : String) (opName : String) (projOnly : Bool) : IO UInt32 := do
  let some c := ((← caseRef.get) ++ (← stressRef.get)).find? (·.name == name)
    | IO.println s!"unknown case {name}"; return 1
  let op : Operator ← match opName with
    | "lazard" => pure .lazard | "mcCallum" => pure .mcCallum | "collins" => pure .collins
    | _ => IO.println s!"unknown operator {opName}"; return 1
  let t0 ← IO.monoNanosNow
  if projOnly then
    match Projection.build c.formula.toView.matrix.polys 0 op with
    | .ok P =>
      IO.println s!"{c.name} op={opName} proj-ms={((← IO.monoNanosNow) - t0) / 1000000} \
        projection={P.sizes} \
        roots-degree-bits={(List.range P.levels.size).map fun k => operands k (P.level k)}"
      return 0
    | .error e => IO.println s!"{c.name} op={opName} projection refused: {e}"; return 1
  match qe c.formula { operator := op } with
  | .ok r =>
    let t1 ← IO.monoNanosNow
    IO.println s!"{c.name} op={opName} used={repr r.operator} ms={(t1 - t0) / 1000000} \
      projection={r.projection} cells={r.stats.cells.toList} total={r.stats.total} \
      free={r.freeCells} augmented={r.augmented} atoms={atomCount r.formula}"
    return 0
  | .error e => IO.println s!"{c.name} op={opName} error={e}"; return 1

/-- Run `f` and return its value with the nanoseconds it took. Reading `size` of the value
before the second clock reading (an opaque call, as `timed` is not specialized) keeps the
evaluation of `f ()` inside the timed interval. -/
@[noinline] private def timed {α : Type} (f : Unit → α) (size : α → Nat) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let a := f ()
  if size a == 0xFFFFFFFFFFFFFFFF then IO.println "unreachable"
  let t1 ← IO.monoNanosNow
  return (a, t1 - t0)

/-- `phases <n>`: the full lift of `liftLines n`, then the same two levels of lifting with
each phase timed separately: building each stack (`stackOf`: specialization, root isolation and
sorting), choosing the cell samples (`cellSample`), and recording the factor signs of each cell
(`Stack.signs`). Prints the nanoseconds of each phase, their sum, the full lift, and the counts
of stacks, roots, cells and recorded signs. -/
def phases (n : Nat) : IO UInt32 := do
  let ref ← IO.mkRef n
  let P := prepLineProjection (← ref.get)
  let (full, tFull) ← timed (fun _ => liftLines P) fun h => h.toNat % 2
  let ps0 := (P.level 0).toArray
  let ps1 := (P.level 1).toArray
  let (st0, t) ← timed (fun _ => stackOf #[] ps0) (·.roots.size)
  let mut tStack := t
  let mut tSample := 0
  let mut tSigns := 0
  let mut stacks := 1
  let mut roots := st0.roots.size
  let mut cells := 0
  let mut signs := 0
  for i in [0:2 * st0.roots.size + 1] do
    let (x, t) ← timed (fun _ => cellSample st0.roots i) fun _ => 1
    tSample := tSample + t
    let (g, t) ← timed (fun _ => st0.signs ps0 i #[x]) (·.size)
    tSigns := tSigns + t
    cells := cells + 1
    signs := signs + g.size
    let (st, t) ← timed (fun _ => stackOf #[x] ps1) (·.roots.size)
    tStack := tStack + t
    stacks := stacks + 1
    roots := roots + st.roots.size
    for j in [0:2 * st.roots.size + 1] do
      let (y, t) ← timed (fun _ => cellSample st.roots j) fun _ => 1
      tSample := tSample + t
      let (g, t) ← timed (fun _ => st.signs ps1 j #[x, y]) (·.size)
      tSigns := tSigns + t
      cells := cells + 1
      signs := signs + g.size
  IO.println s!"phases n={n} stack_ns={tStack} sample_ns={tSample} signs_ns={tSigns} \
    sum_ns={tStack + tSample + tSigns} full_ns={tFull} stacks={stacks} roots={roots} \
    cells={cells} signs={signs} hash={full}"
  return 0

end Hex.CAD.Bench

def main (args : List String) : IO UInt32 :=
  match args with
  | ["sizes", name, op] => Hex.CAD.Bench.sizes name op false
  | ["sizes", name, op, "proj"] => Hex.CAD.Bench.sizes name op true
  | ["phases", n] => Hex.CAD.Bench.phases n.toNat!
  | _ => LeanBench.Cli.dispatch args
