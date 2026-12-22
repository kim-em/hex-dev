/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCAD
import HexCAD.Cert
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

The doubly exponential stress cases of the SPEC are fixed registrations: Kahan's ellipse with
free centre and free axis (`kahan-axis` of the corpus, outside its conformance list) under
McCallum's and Lazard's operators, and the Davenport–Heintz formula `Φ_2(x, 1)` under Lazard's.
`hexcad_bench sizes <case> <operator> [proj]` prints the projection and cell inventory of one
run.

The compare group `compare answersCollins answersMcCallum answersLazard` runs `qe` under each of
the SPEC's three projection operators on the committed corpus cases where none of them falls
back (all but two, stated at `compareRef`), and hashes the truth values of the answers at fixed
rational points.
The certificate registrations `certifyKahanCentre` and `certifyPhi2` time `Cert.certify`, the
`cad` tactic's compiled path, under Lazard's operator; `hexcad_bench certify <case>` times it on
any case, `kahan-axis` among them. `hexcad_bench levels <case> <operator>` prints the projection
level by level as it is built, so that a run stopped at a cap shows how far it got.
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

-- Model, from the source. `decomposeWith` (`HexCAD/QE.lean:216`) lifts in full mode through
-- `runLift` (`HexCAD/QE.lean:99`) and `liftStack` (`HexCAD/Decompose.lean:373`). Over each
-- prefix `liftStack` builds one stack (`stackOfM`, `HexCAD/Decompose.lean:140`): per factor of
-- the level, one specialization (`specializeM`, `HexCoverings/Lifting.lean:231`) and one root
-- isolation (`rootsWithM`, `HexCoverings/Lifting.lean:612`), then a merge sort and a binary
-- search per root. Each of the stack's `2 r + 1` cells then takes one sample (`cellSample`,
-- `HexCAD/Decompose.lean:191`) and one sign per factor of the level (`Stack.signsM`,
-- `HexCAD/Decompose.lean:175`), each an interval evaluation at doubling precision with an exact
-- fallback (`nonzeroSignM`, `HexCAD/Decompose.lean:65`), except a section's own factors, whose
-- sign is `0` without evaluation.
-- For `n` lines in general position the level-0 factors are the `n (n - 1) / 2` crossing
-- abscissae and the `n` roots of the coefficients free of `y` (`prepLines`), all linear and
-- distinct, so the base stack has `Θ(n²)` roots and `Θ(n²)` cells, each recording `Θ(n²)` signs.
-- Over each base cell the `n` lines give a stack with one root isolation per line, `n` in all,
-- and `n` distinct roots (`n - 1` over a crossing section, where two lines share a root), so
-- `2 n + 1` (or `2 n - 1`) cells of `n` signs each. Counting rational operations as unit cost
-- (the coefficients have `O(log n)` bits): the signs are `Θ(n²) · Θ(n²) + Θ(n²) · Θ(n) · n =
-- Θ(n⁴)`, the root-isolation calls `Θ(n²) · n = Θ(n³)` and the sorts and binary searches
-- `Θ(n³ log n)`, so lifting does `Θ(n⁴)` work. The hash reads the per-level cell counts
-- only. The two terms have very different constants (a root isolation over an algebraic sample
-- against an interval evaluation of a linear form), which the report measures by phase.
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

/-! # Projection operators compared -/

/-- The cases of the operator comparison, its common domain: the committed sentences,
eliminations and biconditionals of the corpus on which Collins', McCallum's and Lazard's
operators all run as requested. A fallback to Collins' operator fails the comparison (below).
Two eliminations are outside the domain because McCallum's operator falls back on them, refusing
a factor nullified over a sample: `product-value` (`x₁ x₂ - x₀` vanishes identically over
`x₀ = x₁ = 0`) and `quadratic-root` (`x₀ x₃² + x₁ x₃ + x₂` vanishes identically over
`x₀ = x₁ = x₂ = 0`); `hexcad_bench sizes <case> mcCallum` reports `used=Hex.CAD.Operator.collins`
on both, in run6:
https://github.com/kim-em/hex-dev/blob/41db2040c0/reports/data/hexcad-bench/run6-fallback.txt
`kahan-axis` is outside the domain because Collins' operator on it exceeds the measurement caps
(reports/hexcad-performance.md), and `Φ_2` because under the three operators its projections
have the same sizes, root bounds, degrees and bit lengths at every level and its runs the same
cell counts (the report's inventory); those matching summaries are the reason it is left out.
Every case in the domain has at most one free coordinate. -/
initialize compareRef : IO.Ref (List Case) ←
  IO.mkRef ((Corpus.all ++ Corpus.biconditionals).filter fun c =>
    c.name != "product-value" && c.name != "quadratic-root")

/-- The points at which an answer with one free coordinate is read: rationals on both sides of
and at every rational boundary of the one-variable answers of the domain. -/
private def comparePoints : List Rat :=
  [-3, -2, -3/2, -1, -3/4, -1/2, -1/4, 0, 1/4, 1/2, 3/4, 1, 3/2, 2, 3]

/-- The points at which an answer over `k ≤ 1` free coordinates is read. -/
private def pointsFor : Nat → List (List Rat)
  | 0 => [[]]
  | _ => comparePoints.map ([·])

/-- The truth values of the answer of `qe` under `op` on every comparison case: for a case
with a free coordinate, the truth of the sentence `φ(a)` at each point `a` of `pointsFor`. The
hash covers only these truth values, which the three operators share although their cells and
answer formulas differ; a run that falls back to another operator hashes its operator, so that
the comparison diverges, and an error panics. -/
private def answersUnder (op : Operator) : IO UInt64 := do
  let mut h : UInt64 := 0
  for c in ← compareRef.get do
    match qe c.formula { operator := op } with
    | .ok r =>
      if r.operator ≠ op then return mixHash 0xfa11bac4 (hash (reprStr r.operator))
      for pt in pointsFor c.free do
        h := mixHash h (hash (r.formula.evalRat fun i => pt.getD i.val 0))
    | .error e => panic! s!"{c.name}: {e}"
  return h

/-- `qe` on the comparison cases under Collins' operator. -/
def answersCollins : Unit → IO UInt64 := fun () => answersUnder .collins
/-- `qe` on the comparison cases under McCallum's operator. -/
def answersMcCallum : Unit → IO UInt64 := fun () => answersUnder .mcCallum
/-- `qe` on the comparison cases under Lazard's operator. -/
def answersLazard : Unit → IO UInt64 := fun () => answersUnder .lazard

-- The compare group `compare answersCollins answersMcCallum answersLazard`: the same semantic
-- task, the answers' truth values on the cases and points above, under the SPEC's three
-- projection operators. The per-operator timings on the larger stress inputs are the fixed
-- registrations `kahanCentre*QE` and `kahanAxis*QE`; these make no performance claim.
setup_fixed_benchmark answersCollins where { expectedHash := some 0x1147914aa0a709f1 }
setup_fixed_benchmark answersMcCallum where { expectedHash := some 0x1147914aa0a709f1 }
setup_fixed_benchmark answersLazard where { expectedHash := some 0x1147914aa0a709f1 }

/-! # Certificates for the `cad` tactic -/

/-- The hash of `Cert.certify` on `c` under Lazard's operator, the `cad` tactic's default
(`HexCADTheory/Tactic.lean`): the answer and the verdict of the compiled checker `Cert.checkQE` on
the exported certificate; the operator is not hashed, since a run that falls back to another one
panics. `certify` (`HexCAD/Cert.lean:849`) runs the elimination under `certOptions`, exports the
certificate (`exportCertM`, `HexCAD/Cert.lean:801`) and checks it natively (`checkQEM`,
`HexCAD/Cert.lean:456`) before returning it, which is the work `Cert.proveEIO` does for the tactic;
`checkQE` replays that check once more here. A fallback to Collins' operator or a failed export
panics. -/
private def certifyCase (name : String) : IO UInt64 := do
  let some c := ((← caseRef.get) ++ (← stressRef.get)).find? (·.name == name) | return 0
  match Cert.certify c.formula { operator := .lazard } with
  | .ok (r, S, cert) =>
    if r.operator ≠ .lazard then panic! s!"{name}: fell back to {reprStr r.operator}"
    return mixHash (hashQF r.formula) (hash (Cert.checkQE S cert))
  | .error e => panic! s!"{name}: {e}"

/-- `Cert.certify` on Kahan's ellipse with free centre under Lazard's operator. -/
def certifyKahanCentre : Unit → IO UInt64 := fun () => certifyCase "kahan-centre"
/-- `Cert.certify` on `Φ_2(x, 1)` under Lazard's operator. -/
def certifyPhi2 : Unit → IO UInt64 := fun () => certifyCase "phi-2"

-- Representative observations of the certificate path of the `cad` tactic, with no scaling claim.
-- Source operation bound: the run is the elimination of the `qe` registrations, whose cells over
-- one projection are at most `∏_{j ≤ k} (2 R_j + 1)` at level `k` (reports/hexcad-performance.md
-- §Stress cases). Export (`exportCoverM`, `HexCAD/Cert.lean:676`) visits each exported stack of the
-- run once, so at most one cover per cell. A cover over a family of `m` members, below the root,
-- specializes each member once to test whether it is nullified and forms its fibre evidence, with a
-- Lazard evaluation for a nullified one (`HexCAD/Cert.lean:694`); it then isolates each member's
-- (or evaluation's) roots once, `rootsOverM` specializing again (`HexCAD/Cert.lean:709`); it forms
-- one point per used chain root and one per exported cell (`pointOfM`,
-- `HexCoverings/RefuteExport.lean:220`), each with a link to the parent sample below the root
-- (`linkOfM`, `HexCAD/Cert.lean:726`); it certifies at most `m` derivative and `m (m - 1) / 2` pair
-- resultants plus the primitivity pairs of each member (`resCertsM`,
-- `HexCoverings/McCallum.lean:541`), recomputes the projection (`lzProjectionM`,
-- `HexCoverings/McCallum.lean:458`) and factors each recomputed projection polynomial over the path
-- (`prodOfM`, `HexCoverings/RefuteExport.lean:291`, `HexCAD/Cert.lean:750`); and it gives each
-- exported cell at the free level (`k + 1 = n`) one sign witness per answer atom, and each leaf
-- cell one per matrix atom, for the atoms whose level is at most the cell's, each nonempty one
-- factored over the path (`known`, `HexCAD/Cert.lean:770`). The check (`checkCoverM`,
-- `HexCAD/Cert.lean:416`) replays the same covers, projections and resultants. The cost of each of
-- these operations grows with the degrees and coefficient sizes of the members and of the sample
-- points, which no count fixes, so the registrations record time and memory at two sizes of the
-- intended use (three and seven coordinates) without a model. The four-coordinate `kahan-axis`
-- takes about 14 s, too long for every `verify`, so `hexcad_bench certify kahan-axis` times it
-- instead.
setup_fixed_benchmark certifyKahanCentre where { expectedHash := some 0xc9a0f6a5aa7510a8 }
setup_fixed_benchmark certifyPhi2 where { expectedHash := some 0x2992a20517645cd6 }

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

/-- `stacks <case> <operator>`: run `qe` on the case (`qeRun`, partial mode), then rebuild each
stack the run lifted, over its prefix, with two phases timed separately: the specialization of
every factor of the level at the prefix (`specialize`) and the stack boundaries of the
specializations (`rootsOver.rootsWith`: a rational root isolation, or the eliminant and the
isolation of its factors over an irrational prefix). Prints one line per stack whose two phases
take at least 10 ms together, with its level, the degrees of the prefix coordinates and the
nanoseconds of each phase, then the run's time, the number of stacks and the totals of each
phase, over all stacks and over the stacks above 1 s. -/
def stacks (name : String) (opName : String) : IO UInt32 := do
  let some c := ((← caseRef.get) ++ (← stressRef.get)).find? (·.name == name)
    | IO.println s!"unknown case {name}"; return 1
  let op : Operator ← match opName with
    | "lazard" => pure .lazard | "mcCallum" => pure .mcCallum | "collins" => pure .collins
    | _ => IO.println s!"unknown operator {opName}"; return 1
  let v := c.formula.toView
  let (run?, tRun) ← timed (fun _ => qeRun c.free v.prefix.toArray v.matrix { operator := op })
    fun r => match r with | .ok r => r.tree.size | .error _ => 0
  let .ok run := run? | IO.println s!"{name} op={opName} error"; return 1
  IO.println s!"{name} op={opName} used={repr run.result.operator} run_ns={tRun}"
  let proj := run.problem.projection
  let mut stackCount := 0
  let mut tSpec := 0
  let mut tRoots := 0
  let mut slowSpec := 0
  let mut slowRoots := 0
  let mut slow := 0
  -- The prefixes of the lifted stacks: the root's, then each node with children.
  let mut todo : List (Array Coverings.RAN × Array Tree) := [(#[], run.tree)]
  while !todo.isEmpty do
    let (s, ts) := todo.head!
    todo := todo.tail!
    let ps := (proj.level s.size).toArray
    let (css, t1) ← timed (fun _ => ps.map (Coverings.specialize s ·)) (·.size)
    let (rss, t2) ← timed (fun _ => (ps.zip css).map fun (p, cs) => Coverings.rootsOver.rootsWith s p cs)
      (·.size)
    stackCount := stackCount + 1
    tSpec := tSpec + t1
    tRoots := tRoots + t2
    if t1 + t2 ≥ 1000000000 then
      slow := slow + 1
      slowSpec := slowSpec + t1
      slowRoots := slowRoots + t2
    if t1 + t2 ≥ 10000000 then
      IO.println s!"stack level={s.size} degrees={s.toList.map (·.val.p.natDegree)} \
        spec_ns={t1} roots_ns={t2} roots={rss.foldl (· + ·.size) 0}"
    for t in ts do
      match t with
      | .node _ x _ _ cs => if !cs.isEmpty then todo := (s.push x, cs) :: todo
  IO.println s!"summary {name} op={opName} run_ns={tRun} stacks={stackCount} spec_ns={tSpec} \
    roots_ns={tRoots} slow_stacks={slow} slow_spec_ns={slowSpec} slow_roots_ns={slowRoots}"
  return 0

/-- `certify <case>`: time `Cert.certify` on a case of the corpus or a stress case under Lazard's
operator, as `certifyKahanCentre` does, and print the run's operator, the compiled checker's
verdict and the answer's atom count. -/
def certify (name : String) : IO UInt32 := do
  let some c := ((← caseRef.get) ++ (← stressRef.get)).find? (·.name == name)
    | IO.println s!"unknown case {name}"; return 1
  let (r, t) ← timed (fun _ => Cert.certify c.formula { operator := .lazard }) fun r =>
    match r with | .ok _ => 1 | .error _ => 0
  match r with
  | .ok (r, S, cert) =>
    IO.println s!"certify {name} used={repr r.operator} check={Cert.checkQE S cert} \
      atoms={atomCount r.formula} ms={t / 1000000}"
    return 0
  | .error e => IO.println s!"certify {name} error={e} ms={t / 1000000}"; return 1

/-- Print `s` and flush, so that a run stopped at a cap keeps every line before the stop. -/
private def say (s : String) : IO Unit := do
  let o ← IO.getStdout; o.putStrLn s; o.flush

/-- Count, largest degree in `x_k`, largest total degree, largest term count and largest
coefficient bit length of a list of polynomials. -/
private def levelStats {N : Nat} (k : Nat) (ps : List (Poly N)) : String :=
  let bits (c : Int) : Nat := if c == 0 then 0 else c.natAbs.log2 + 1
  let dk := ps.foldl (fun d p => max d (Coverings.Poly.degIn k p)) 0
  let (td, b, t) := ps.foldl (fun (td, b, t) p =>
    let (td', b') := p.termsList.foldl (fun (d, b) (m, c) =>
      (max d m.toList.sum, max b (bits c))) (td, b)
    (td', b', max t p.termsList.length)) (0, 0, 0)
  s!"count={ps.length} max_deg_x{k}={dk} max_total_deg={td} max_terms={t} max_bits={b}"

/-- `levels <case> <operator>`: the projection of the case's matrix level by level, as
`Projection.buildFromM` builds it without augmentation: the input factor set, then for each level
from the top its family, its raw projection and the factor set of that, each printed with its
sizes (`levelStats`) and milliseconds as soon as it is known. -/
def levels (name : String) (opName : String) : IO UInt32 := do
  let some c := ((← caseRef.get) ++ (← stressRef.get)).find? (·.name == name)
    | IO.println s!"unknown case {name}"; return 1
  let op : Operator ← match opName with
    | "lazard" => pure .lazard | "mcCallum" => pure .mcCallum | "collins" => pure .collins
    | _ => IO.println s!"unknown operator {opName}"; return 1
  let ps := c.formula.toView.matrix.polys
  go name opName ps op
  return 0
where
  ms (t0 : Nat) : IO Nat := return ((← IO.monoNanosNow) - t0) / 1000000
  go {N : Nat} (name opName : String) (ps : List (Poly N)) (op : Operator) : IO Unit := do
    say s!"{name} op={opName}"
    let t0 ← IO.monoNanosNow
    let fs ← IO.lazyPure fun _ => Id.run (Coverings.factorSetM (pure ()) ps)
    say s!"input factor set: {← ms t0}ms"
    let mut filed : Projection.Filed N := Projection.Filed.empty.file fs
    for i in [0:N] do
      let k := N - 1 - i
      let fam := filed.level k
      say s!"level {k}: {levelStats k fam} (elapsed {← ms t0}ms)"
      if k = 0 then break
      if fam.isEmpty then continue
      let t1 ← IO.monoNanosNow
      let raw? ← IO.lazyPure fun _ => match op with
        | .collins => some (Id.run (Coverings.collinsRawM (pure ()) k fam))
        | .mcCallum => Projection.mcCallumRaw k fam
        | .lazard => Projection.lazardRaw k fam
      let some raw := raw? | say s!"  level {k}: refused"; return
      say s!"  raw projection to level {k - 1}: {levelStats (k - 1) raw}, {← ms t1}ms"
      let t2 ← IO.monoNanosNow
      let proj ← IO.lazyPure fun _ => match op with
        | .collins => Id.run (Coverings.factorSetM (pure ()) raw)
        | _ => Id.run (Projection.factorSetDivM (pure ()) raw)
      say s!"  factor set: {levelStats (k - 1) proj}, {← ms t2}ms"
      filed := filed.file proj
    say s!"projection done {← ms t0}ms"

end Hex.CAD.Bench

def main (args : List String) : IO UInt32 :=
  match args with
  | ["sizes", name, op] => Hex.CAD.Bench.sizes name op false
  | ["sizes", name, op, "proj"] => Hex.CAD.Bench.sizes name op true
  | ["phases", n] => Hex.CAD.Bench.phases n.toNat!
  | ["stacks", name, op] => Hex.CAD.Bench.stacks name op
  | ["certify", name] => Hex.CAD.Bench.certify name
  | ["levels", name, op] => Hex.CAD.Bench.levels name op
  | _ => LeanBench.Cli.dispatch args
