/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCoverings.Literal
import LeanBench
import Lean.Data.Json

/-!
Compiled search, lifting, export, projection, projection witnesses and replay checkers
of `HexCoverings`.

Every family is built by a seed-free deterministic generator from its parameter,
outside the timed region (`with prep`). The phases of one family are separate
registrations over the same inputs: search (`search`), lifting (`atomConflicts`, the
stack of a level's atoms over one sample prefix, outside the search's recursion,
coverage and projection), export (`Covering.refutation` with the operator
`Covering.refutationAuto` chooses), and the compiled replay checkers
(`Covering.checkRefutationWith`, `checkModel`). Kernel replay is the theory library's
proof track and is not measured here.

Families:

* `atoms k`: `x ≥ 0 ∧ x ≤ k ∧ ⋀_{i<k} (x - i)(x - i - 1) > 0` over `ℝ¹`. Every unit
  interval `[i, i + 1]` is refuted by its own atom, so the covering needs all `k` atoms.
  Coefficients are at most `k²`: an atom-count ladder with bounded operands.
* `chain n`: `x₀ = 0 ∧ ⋀_{i<n-1} x_{i+1} - x_i - 1 = 0 ∧ x_{n-1} < 0` over `ℝⁿ`. Every
  level projects two linear polynomials in two coordinates: a variable-count ladder with
  bounded degree and coefficients.
* `chainReversed n`: the same constraints with the coordinates in the opposite order.
* `coefficient b`: `B x - (B + 1) ≥ 0 ∧ (B + 1) x - (B + 2) ≤ 0` with `B = 2^b + 1`, two
  linear atoms whose roots `1 + 1/B` and `1 + 1/(B + 1)` differ by about `2^{-2b}`: a
  coefficient-size ladder at fixed shape.
* `interleaved d`: `∏_{i<d} (x - 2i) = 0 ∧ ∏_{i<d} (x - 2i - 1) = 0`, a univariate degree
  ladder whose `2d` sections are rational; `interleavedAlgebraic d` uses
  `∏ (x² - (4i + 2))` and `∏ (x² - (4i + 3))`, whose sections are quadratic irrationals.
* `rationalModel d` and `algebraicModel d`: one atom of degree `d`, `Σ_{e≤d} (e + 1) xᵉ ≠ 0`
  at `x = -1` and `Σ_{e≤d} xᵉ > 0` at `x = √2`, checked by `checkModel` on the exported
  model certificate.
* `evalAt d`: the checker's homogenized evaluation `BPoly.evalAt` of a dense degree-`d`
  polynomial with coefficients in `{1, 2, 3}` at `x = 1/1`, the operation the root-count
  facts use at every bracket endpoint.
* `dense d`: the dense bivariate polynomial `Σ_{b≤d} (b + 1 + (b mod 3 - 1) x) yᵇ` of
  `hexcoverings_det_bench`, whose raw Collins projection the search computes
  (`collinsRawM`, the ticked path, here with a trivial tick).
* `densePair d`: a generic pair of degrees `d` and `d - 1` in `y` with pseudo-random
  coefficients linear in `x`, whose subresultant-chain witness (`Chain.produce`)
  McCallum export produces.
* `repeated k`: the family `{x y - (i + 1) : i < k}`, whose `Θ(k²)` raw projection
  members all normalize to `x` (repeated projection support).
* `repeatedRoots k`: `atoms k` with every atom `(x - i)³ (x - i - 1) > 0`, a triple root
  in each atom (repeated roots).
* `degreeDrop k`: `x = 0 ∧ 1 ≤ y ≤ k + 1 ∧ ⋀_{i<k} x y³ + (y - i - 1)(y - i - 2) > 0` over
  `ℝ²`: every atom has degree 3 in `y` and degree 2 over the only sample `x = 0` (degree
  drops).
* `lift k` over the rational prefix `x = 1/3` and the algebraic prefix `x = √2`: the
  atoms `y - x - i > 0`, `i < k`, of level 2, and the coefficient family's two atoms over
  `ℝ⁰` (`liftCoefficient`).

Compare groups:

* `compare refuteCollins refuteMcCallum` exports one search covering of `degreeDrop k`
  with Collins' and with McCallum's operator (`Covering.refutation`, the operator given
  directly) and replays each certificate with `Covering.checkRefutationWith` of the same
  operator, agreeing on the verdict and the refuted formula over a domain on which every input
  is well-oriented (stated at the registration).

`lake exe hexcoverings_bench sizes` prints, for every family rung of the scientific
schedules, the outcome, cell count, export operator, chain points, root-count facts and
literal certificate bytes (`Literal.Covering.cover`, the text the kernel replay
elaborates). These are deterministic counts, not timings.
-/

namespace Hex.Coverings.Bench

open Hex Hex.RealFormula Hex.Coverings

/-! # Formula builders -/

/-- Coordinate `i` of `ℝⁿ` (zero outside the arity). -/
def var (n i : Nat) : RealFormula.Poly n := if h : i < n then MvPoly.X ⟨i, h⟩ else 0

/-- An integer constant. -/
def K (n : Nat) (c : Int) : RealFormula.Poly n := MvPoly.C c

def atom (p : RealFormula.Poly n) (c : Cmp) : QF n := .atom ⟨p, c⟩

def conj : List (QF n) → QF n
  | [] => .tt
  | [p] => p
  | p :: ps => .and p (conj ps)

/-- `p ^ e` by repeated multiplication (input construction only). -/
def pw (p : RealFormula.Poly n) : Nat → RealFormula.Poly n
  | 0 => K n 1
  | e + 1 => pw p e * p

/-- A formula with its arity. -/
abbrev Formula := (n : Nat) × QF n

def atoms (k : Nat) : Formula :=
  let k := max k 1
  let x := var 1 0
  ⟨1, conj ([atom x .ge, atom (x - K 1 k) .le] ++ (List.range k).map fun (i : Nat) =>
    atom ((x - K 1 i) * (x - K 1 ((i : Int) + 1))) .gt)⟩

/-- `chain n` with coordinate `i` read through `σ`. -/
def chainWith (n : Nat) (σ : Nat → Nat) : Formula :=
  let n := max n 1
  let x (i : Nat) := var n (σ i)
  ⟨n, conj ([atom (x 0) .eq] ++ (List.range (n - 1)).map (fun i =>
    atom (x (i + 1) - x i - K n 1) .eq) ++ [atom (x (n - 1)) .lt])⟩

def chain (n : Nat) : Formula := chainWith n id

def chainReversed (n : Nat) : Formula := chainWith n fun i => n - 1 - i

def coefficient (b : Nat) : Formula :=
  let b := max b 1
  let x := var 1 0
  let B : Int := 2 ^ b + 1
  ⟨1, conj [atom (K 1 B * x - K 1 (B + 1)) .ge, atom (K 1 (B + 1) * x - K 1 (B + 2)) .le]⟩

def prodOf (fs : List (RealFormula.Poly 1)) : RealFormula.Poly 1 := fs.foldl (· * ·) (K 1 1)

def interleaved (d : Nat) : Formula :=
  let d := max d 1
  let x := var 1 0
  ⟨1, conj [atom (prodOf ((List.range d).map fun (i : Nat) => x - K 1 (2 * (i : Int)))) .eq,
    atom (prodOf ((List.range d).map fun (i : Nat) => x - K 1 (2 * (i : Int) + 1))) .eq]⟩

def interleavedAlgebraic (d : Nat) : Formula :=
  let d := max d 1
  let x := var 1 0
  ⟨1, conj [atom (prodOf ((List.range d).map fun (i : Nat) => x * x - K 1 (4 * (i : Int) + 2))) .eq,
    atom (prodOf ((List.range d).map fun (i : Nat) => x * x - K 1 (4 * (i : Int) + 3))) .eq]⟩

def repeatedRoots (k : Nat) : Formula :=
  let k := max k 1
  let x := var 1 0
  ⟨1, conj ([atom x .ge, atom (x - K 1 k) .le] ++ (List.range k).map fun (i : Nat) =>
    atom (pw (x - K 1 i) 3 * (x - K 1 ((i : Int) + 1))) .gt)⟩

def degreeDrop (k : Nat) : Formula :=
  let k := max k 2
  let x := var 2 0
  let y := var 2 1
  ⟨2, conj ([atom x .eq, atom (y - K 2 1) .ge, atom (y - K 2 ((k : Int) + 1)) .le] ++
    (List.range k).map fun (i : Nat) =>
      atom (x * pw y 3 + (y - K 2 ((i : Int) + 1)) * (y - K 2 ((i : Int) + 2))) .gt)⟩

/-- `{x y - (i + 1) : i < k}` in `ℝ²`. -/
def repeated (k : Nat) : List (RealFormula.Poly 2) :=
  (List.range (max k 2)).map fun (i : Nat) => var 2 0 * var 2 1 - K 2 ((i : Int) + 1)

/-- A level's atoms with their factors (`prepare`), over a sample prefix. -/
structure Lift where
  n : Nat
  base : Array RAN
  atoms : List (Conjunct n)

def liftOf (f : Formula) (s : Array RAN) : Lift :=
  match f with
  | ⟨n, φ⟩ => ⟨n, s, (prepare φ.nnf).conjuncts⟩

/-- `⋀_{i<k} y - x - i > 0` over `ℝ²`. -/
def lifted (k : Nat) : Formula :=
  let x := var 2 0
  let y := var 2 1
  ⟨2, conj ((List.range (max k 1)).map fun (i : Nat) => atom (y - x - K 2 i) .gt)⟩

def sqrt2 : RAN := (realRootsZ (DensePoly.ofList [-2, 0, 1]))[1]!

def liftRational (k : Nat) : Lift := liftOf (lifted k) #[RealAlgebraicNumber.ofRat (1 / 3)]
def liftAlgebraic (k : Nat) : Lift := liftOf (lifted k) #[sqrt2]

/-! # Hashes -/

instance : Hashable ZPoly where
  hash p := hash p.toArray.toList

private def hashDyadic (q : Dyadic) : UInt64 := mixHash (hash q.toRat.num) (hash q.toRat.den)

private def hashSample (s : LiteralSample) : UInt64 :=
  mixHash (hash s.m) (mixHash (mixHash (hashDyadic s.lo) (hashDyadic s.hi)) (hash s.coords))

private def hashPoint (p : Cert.Point) : UInt64 :=
  p.facts.foldl (fun h (j, f, fa) => mixHash h (mixHash (hash j) (mixHash (hash f)
    (mixHash (hash (fa.chain.head.toArray.toList.map hash)) (hash fa.chain.steps.length)))))
    (hashSample p.sample)

private def hashCell : Covering.Cell → UInt64
  | .section i => mixHash 1 (hash i)
  | .sector lo hi => mixHash 2 (mixHash (hash lo) (hash hi))

private def hashKnown : Option Cert.Known → UInt64
  | none => 3
  | some k => mixHash (hash k.sign.sign) (mixHash (hash k.sign.remainder)
      (mixHash (hash k.factors.c) (mixHash (hash k.factors.d) (hash k.factors.factors))))

mutual
/-- Structural hash of an exported covering: families, products, chain points, facts,
children and assignment. -/
partial def hashCover : Covering.Cover → UInt64
  | .mk fam req chain children assign certs =>
    let h := mixHash (hash fam) (hash (req.map fun p => (p.c, p.d, p.factors)))
    let h := chain.foldl (fun h b => mixHash h (mixHash (hash (b.member, b.index))
      (hashPoint b.point))) h
    let h := children.foldl (fun h c => mixHash h (hashNode c)) h
    mixHash h (mixHash (hash assign) (hash certs.length))

partial def hashNode : Covering.Node → UInt64
  | .conflict c m p a => mixHash (hashCell c) (mixHash (hash m) (mixHash (hashPoint p)
      (a.foldl (fun h k => mixHash h (hashKnown k)) 5)))
  | .split c m p s => mixHash (hashCell c) (mixHash (hash m) (mixHash (hashPoint p)
      (hashCover s)))
end

def hashOutcome : SearchOutcome n → UInt64
  | .sat m => mixHash 1 (hash m.size)
  | .unsat c => mixHash 2 (hash (Tree.size c))
  | .unknown r => mixHash 3 (hash r)

/-! # Phase inputs -/

/-- A refuted formula with its covering and the operator of its checked export. -/
structure Refuted where
  n : Nat
  φ : QF n
  cover : List (Tree n)
  op : Covering.Operator

/-- An exported refutation certificate with its kernel formula. -/
structure Exported where
  n : Nat
  body : Kernel.Body
  op : Covering.Operator
  cert : Covering.RefutationCert

def refuted (f : Formula) : Except String Refuted :=
  match f with
  | ⟨n, φ⟩ =>
    match search φ with
    | .unsat c => do
      let (op, _) ← Covering.refutationAuto φ c
      return ⟨n, φ, c, op⟩
    | _ => throw "the search did not refute the formula"

/-- The certificate `Covering.refutationAuto` exports and checks, with its operator. -/
def exported (f : Formula) : Except String Exported :=
  match f with
  | ⟨n, φ⟩ =>
    match search φ with
    | .unsat c => do
      let (op, cert) ← Covering.refutationAuto φ c
      return ⟨n, φ.kernelBody, op, cert⟩
    | _ => throw "the search did not refute the formula"

/-- Search, hashing the verdict and the cell count. -/
def runSearch (f : Formula) : UInt64 :=
  match f with
  | ⟨_, φ⟩ => hashOutcome (search φ)

/-- Export with the chosen operator; a failure panics instead of returning a hash. -/
def runExport : Except String Refuted → UInt64
  | .ok r => match Covering.refutation r.φ r.cover {} r.op with
    | .ok cert => hashCover cert
    | .error e => panic! s!"refutation export failed: {e}"
  | .error e => panic! e

/-- The compiled replay check; a failed preparation panics. -/
def runCheck : Except String Exported → Bool
  | .ok e => Covering.checkRefutationWith e.op e.n e.body e.cert
  | .error e => panic! e

/-! # Model certificates -/

/-- A model certificate with its kernel formula. -/
structure Model where
  body : Kernel.Body
  cert : ModelCert

def modelOf (φ : QF 1) (x : RAN) : Except String Model := do
  return ⟨φ.kernelBody, ← modelCert φ.kernelBody #[x]⟩

def rationalModel (d : Nat) : Except String Model :=
  let x := var 1 0
  let q := (List.range (d + 1)).foldl (fun acc (e : Nat) => acc + K 1 ((e : Int) + 1) * pw x e) 0
  modelOf (conj [atom (x + K 1 1) .eq, atom q .ne]) (RealAlgebraicNumber.ofRat (-1))

def algebraicModel (d : Nat) : Except String Model :=
  let x := var 1 0
  let q := (List.range (d + 1)).foldl (fun acc (e : Nat) => acc + pw x e) 0
  modelOf (conj [atom (x * x - K 1 2) .eq, atom x .gt, atom q .gt]) sqrt2

/-- The compiled model check; a failed preparation panics. -/
def runModel : Except String Model → Bool
  | .ok m => checkModel 1 m.body m.cert
  | .error e => panic! e

/-! # Checker evaluation -/

def denseB (d : Nat) : BPoly :=
  DensePoly.ofCoeffs ((Array.range (d + 1)).map fun k => LiteralSample.constZ (((k % 3 : Nat) : Int) + 1))

def runEvalAt (p : BPoly) : UInt64 := hash (BPoly.evalAt p (LiteralSample.constZ 1)
  (LiteralSample.constZ 1))

/-! # Projection and projection witnesses -/

/-- `Σ_{b≤d} (b + 1 + (b mod 3 - 1) x) yᵇ` (`hexcoverings_det_bench`'s `dense d`). -/
def dense (d : Nat) : RealFormula.Poly 2 :=
  let d := max d 1
  (List.range (d + 1)).foldl (fun acc (b : Nat) =>
    acc + (K 2 ((b : Int) + 1) + K 2 (((b % 3 : Nat) : Int) - 1) * var 2 0) * pw (var 2 1) b) 0

instance : Hashable (RealFormula.Poly n) where
  hash p := hash (MvPoly.Kernel.toList p)

/-- The search's projection path: `collinsRawM` with a trivial tick. -/
def runProjection (fs : List (RealFormula.Poly 2)) : UInt64 :=
  hash (Id.run (collinsRawM (pure ()) 1 fs))

def denseFamily (d : Nat) : List (RealFormula.Poly 2) := [dense d]

/-- One level's stack over the prefix, hashed by its cell count. -/
def runLift (l : Lift) : UInt64 := hash (Tree.size (atomConflicts l.base l.atoms))

/-- `f = Σ_{b≤d} (u_b + v_b x) yᵇ` and `g = Σ_{b<d} (u'_b + v'_b x) yᵇ`, in one variable
`x`, with pseudo-random integer coefficients in `[-5, 5]` (leading constants in `[1, 11]`) so
that the subresultant chain is normal: one step per degree, the degree-`j` subresultant of
`x`-degree at most `2(d - j) + 1` (`sizes produce` records both). -/
def densePair (d : Nat) : DensePoly (RealFormula.Poly 1) × DensePoly (RealFormula.Poly 1) :=
  let d := max d 2
  let x := var 1 0
  let r (s b : Nat) : Int := ((((1103515245 * (8 * b + s) + 12345) / 65536) % 11 : Nat) : Int) - 5
  let f := DensePoly.ofCoeffs ((Array.range (d + 1)).map fun (b : Nat) =>
    K 1 (r 3 b + if b == d then 6 else 0) + K 1 (r 5 b) * x)
  let g := DensePoly.ofCoeffs ((Array.range d).map fun (b : Nat) =>
    K 1 (r 2 b + if b + 1 == d then 6 else 0) + K 1 (r 7 b) * x)
  (f, g)

def runProduce (fg : DensePoly (RealFormula.Poly 1) × DensePoly (RealFormula.Poly 1)) :
    UInt64 :=
  let c := Chain.produce fg.1 fg.2
  mixHash (hash c.h₂) (mixHash (hash c.g₃) (hash (c.steps.map fun s => (s.h, s.next))))

/-! # Preparation -/

instance : Hashable Formula where hash f := hash f.1
instance : Hashable Lift where hash l := mixHash (hash l.base.size) (hash l.atoms.length)
instance : Hashable Refuted where hash r := mixHash (hash r.n) (hash (Tree.size r.cover))
instance : Hashable Exported where hash e := mixHash (hash e.n) (hashCover e.cert)
instance : Hashable Model where hash m := hash m.cert.signs.length
instance : Hashable BPoly where hash p := hash p.size
instance : Hashable (DensePoly (RealFormula.Poly 1) × DensePoly (RealFormula.Poly 1)) where
  hash fg := mixHash (hash fg.1.size) (hash fg.2.size)
instance [Hashable α] : Hashable (Except String α) where
  hash | .ok a => hash a | .error e => hash e

def refutedAtoms (k : Nat) := refuted (atoms k)
def exportedAtoms (k : Nat) := exported (atoms k)
def refutedChain (n : Nat) := refuted (chain n)
def exportedChain (n : Nat) := exported (chain n)
def exportedCoefficient (b : Nat) := exported (coefficient b)
def exportedInterleaved (d : Nat) := exported (interleaved d)
def exportedInterleavedAlgebraic (d : Nat) := exported (interleavedAlgebraic d)
def exportedRepeatedRoots (k : Nat) := exported (repeatedRoots k)
def refutedDegreeDrop (k : Nat) := refuted (degreeDrop k)
def exportedDegreeDrop (k : Nat) := exported (degreeDrop k)
def liftCoefficientOf (b : Nat) := liftOf (coefficient b) #[]

/-! # Registrations

Scientific settings: a fixed custom schedule, four outer trials run trial-major,
100 ms warm child-side inner batches. The spawn-floor filter is disabled
(`signalFloorMultiplier := 1.0`, SPEC/benchmarking.md §Spawn-floor filter): the timed
batches are child-side, the rungs are fixed here, and the measuring host's executable
startup floor is about 40 ms, which would exclude every batch under 400 ms. The per-call
cap also covers the child's preparation (search and export for the replay registrations),
so registrations with expensive preparation carry a larger cap; it is an operational
safeguard, not a time bound. `verify` uses its own reduced budget. -/

def searchAtoms (f : Formula) : UInt64 := runSearch f
def exportAtoms (r : Except String Refuted) : UInt64 := runExport r
def checkAtoms (e : Except String Exported) : Bool := runCheck e

-- Atom-count ladder (search). `prepare` factors each of the `k + 2` atoms once (bounded degree
-- and coefficients, `Search.lean:218`). `atomConflictsM` (`Search.lean:589`) isolates the
-- roots of each atom's factors, signs its sectors at rational samples and lists its sections:
-- `3k + O(1)` conflict cells from `Θ(k)` bounded isolations and signs. These cells already
-- cover the line, so the sample loop of `cover` (`Search.lean:652`) calls `uncovered` once and
-- takes no sample. `uncovered` and `pruneCoverM` (`Search.lean:470`, `:480`) each build
-- `coverSlots`: `sortedEndpoints` merge-sorts the `Θ(k)` endpoints (`Search.lean:346`,
-- `Θ(k log k)` comparisons of bounded rationals) and `cellSlots` places each cell by the
-- binary search `endpointRank` (`Search.lean:353`, `O(log k)` comparisons per endpoint).
-- `slotCounts` and `freeSlot` are `O(k)`; every cell spans one slot, so each of
-- `pruneCoverM`'s `Θ(k)` trials reads `O(1)` counts, after an `O(k log k)` sort of the cells
-- by cost whose comparator recomputes both cells' boundary and lower list lengths
-- (`Search.lean:487`), `O(1)` for these cells. Declared: `Θ(k log k)` comparisons from the
-- sorts and binary searches, over `Θ(k)` bounded per-atom work (isolations, signs,
-- factorizations).
setup_benchmark searchAtoms k => k * Nat.log2 k with prep := atoms
  where {
    paramSchedule := .custom #[16, 32, 64, 128, 256]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 10.0
  }

-- Atom-count ladder (export, McCallum's operator, which `refutationAuto` chooses;
-- `exportCoverM`, `CoveringExport.lean:354`). Over `ℝ⁰` no products are stored, but
-- McCallum's projection must still accept every required family: `required` (compiled as
-- `requiredImpl`, hashed, `Covering.lean:260`) lists the `Θ(k)` singletons and pairs of
-- chain-defining and bounding members, and `requiredMcProjectionM` projects each, a bounded
-- resultant of linear members, deduplicating by a hash set: `Θ(k)`. The family is the union
-- of the `Θ(k)` children's boundary factors (hashed `unionAll`, `Basic.lean:317`) and every
-- point (the `Θ(k)` chain points and children) carries one root-count fact per family
-- member: `Θ(k²)` facts, each for a linear member at a rational sample, of bounded size.
-- Each node finds its members by the hash map `indexOf` (`CoveringExport.lean:384`). Each
-- conflict node also runs over all `k + 2` atoms and factors every atom of its level to test
-- whether its factors lie in the node's boundary (`CoveringExport.lean:396`): `Θ(k)`
-- bounded factorizations per node, `Θ(k²)` in all; its own atom is signed and written as a
-- product (bounded). The facts and these factorizations are both `Θ(k²)`. The result hash
-- walks the certificate, which has `Θ(k²)` facts. Declared: `Θ(k²)`.
setup_benchmark exportAtoms k => k * k with prep := refutedAtoms
  where {
    paramSchedule := .custom #[16, 32, 64, 128, 256]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 900.0
  }

-- Atom-count ladder (compiled replay). `Point.counts` (`Refute.lean:101`) checks each
-- point's `Θ(k)` facts (bounded size), so the `Θ(k)` points cost `Θ(k²)`. Each node
-- (`checkNode`, `Covering.lean:519`) reads its `O(1)` members' and its cell bounds' counts
-- through `countOf` (`Refute.lean:152`: list indexing into the `Θ(k)`-member family, then
-- `lookup`, a linear search of its point's `Θ(k)` counts) and walks the family once in
-- `checkSectorWalk`: `Θ(k)` per node, `Θ(k²)` again. The quadratic fact checking dominates.
-- Declared: `Θ(k²)`.
setup_benchmark checkAtoms k => k * k with prep := exportedAtoms
  where {
    paramSchedule := .custom #[16, 32, 64, 128, 256]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 900.0
  }

def searchChain (f : Formula) : UInt64 := runSearch f
def exportChain (r : Except String Refuted) : UInt64 := runExport r
def checkChain (e : Except String Exported) : Bool := runCheck e
def searchChainReversed (f : Formula) : UInt64 := runSearch f

-- Variable-count ladder (search). The search descends the `n` levels with `O(1)` samples
-- and cells per level, and each level projects two linear polynomials in two coordinates
-- (bounded projection). At a sample of length `j`, `evalKM` signs every atom of level at
-- most `j`, `Θ(j)` atoms, and each sign reads all `n` exponents of a `Mono n`
-- (`Sample.monoRat`): `Θ(j · n)` per sample, so `Σ_j Θ(j n) = Θ(n³)`, which dominates the
-- `Θ(n²)` cost of the per-level polynomial operations on `Poly n` (exponent arrays of
-- length `n`) and sample copies.
setup_benchmark searchChain n => n * n * n with prep := chain
  where {
    paramSchedule := .custom #[4, 8, 16, 32, 64]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 10.0
  }

-- Variable-count ladder (export). A point at depth `j` carries a fact for each required
-- `(level, member)` pair: the bounds of the `j` ancestor cells and the level's own family,
-- `Θ(j)` facts, each specializing a linear member in `j` coordinates (`Θ(j)`), so
-- `Θ(j²)` per point and `Σ_j Θ(j²) = Θ(n³)` over the `O(1)` points per level. Each
-- conflict node also factors and signs every atom (`Θ(n)` atoms, `Θ(n)` per operation on
-- `Poly n`), `Θ(n²)` per node over `Θ(n)` nodes: `Θ(n³)`.
setup_benchmark exportChain n => n * n * n with prep := refutedChain
  where {
    paramSchedule := .custom #[4, 8, 16, 32, 64]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 900.0
  }

-- Variable-count ladder (compiled replay). Checking a depth-`j` point's `Θ(j)` facts costs
-- `Θ(j²)` (specialization of each linear member in `j` coordinates); the products of
-- every level's projection members over the path and the conflict signs of the `Θ(n)`
-- atoms at each of the `Θ(n)` conflict points, each a cleared substitution in `n`
-- coordinates, are also `Θ(n³)` in total. Declared: `Θ(n³)`.
setup_benchmark checkChain n => n * n * n with prep := exportedChain
  where {
    paramSchedule := .custom #[4, 8, 16, 32, 64]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 900.0
  }

-- Variable-order ladder (search): `chain n` with the coordinates reversed, so `x₀`'s only
-- atom is `x₀ < 0` and the equalities determine the coordinates from the last one. Same
-- derivation as `searchChain`: `O(1)` samples and bounded projections per level, `Θ(j n)`
-- atom signs at depth `j`, `Θ(n³)` in total.
setup_benchmark searchChainReversed n => n * n * n with prep := chainReversed
  where {
    paramSchedule := .custom #[4, 8, 16, 32, 64]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 10.0
  }

def searchCoefficient (f : Formula) : UInt64 := runSearch f
def checkCoefficient (e : Except String Exported) : Bool := runCheck e

-- Coefficient-size ladder (search), parameter `b` = bits of `B`. Representative observation:
-- no model is derived, and the formula is descriptive. The search path: `prepare` factors the
-- two linear atoms; `atomConflicts` lifts them (`liftCoefficient` below); `uncovered` and
-- `pruneCoverM` sort the cells' endpoints, which compares the two distinct roots `(B + 1)/B`
-- and `(B + 2)/(B + 1)`, about `2^{-2b}` apart. `realCompare`
-- (`HexNumberField/Nearest.lean:57`) first compares the stored isolations and otherwise
-- refines both on a geometric schedule (`Interval.searchTo`,
-- `HexNumberField/Interval.lean:71`) up to the separation precision of the product of their
-- minimal polynomials plus one, `O(b)` bits, so `O(log b)` rounds. Each round's `refineTo?`
-- (`HexRoots/Refine.lean:460`) tries the Newton pass first and falls back to the full driver,
-- whose subdivision descends at most the `O(b)` levels to the target, each level a bounded
-- number of operations on linear polynomials and dyadics of `O(b)` bits. If the schedule
-- reaches the cap without separating them, `realCompareExact`
-- (`HexNumberField/Nearest.lean:49`) compares approximations at the separation precision of
-- the product, `O(b)` bits; the cost of those approximations is not bounded here. Source
-- operation bound, besides the lifting and that fallback: `O(b log b)` such operations,
-- `O(b³ log b)` bit operations with schoolbook products; the Newton pass, when it succeeds,
-- does far fewer. This bounds the operations, not the measured time, and no model is declared.
setup_benchmark searchCoefficient b => b * b with prep := coefficient
  where {
    paramSchedule := .custom #[256, 1024, 4096, 16384, 65536]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 120.0
  }

-- Coefficient-size ladder (compiled replay). The certificate has a bounded number of
-- points, facts and sign witnesses (2 cells, 8 facts at every rung); the literal samples'
-- dyadic brackets around the two roots need `Θ(b)` bits, and the Sturm and Tarski checks
-- of linear members perform a bounded number of products and comparisons of `O(b)`-bit
-- integers. Cited upper bound: schoolbook multiplication and Euclidean gcd of `O(b)`-bit
-- integers take `O(b²)` bit operations (Knuth, TAOCP vol. 2, §4.3.1 Algorithm M and
-- §4.5.2), so a bounded number of them is `O(b²)`.
setup_benchmark checkCoefficient b => b * b with prep := exportedCoefficient
  where {
    paramSchedule := .custom #[128, 256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 900.0
  }

def searchInterleaved (f : Formula) : UInt64 := runSearch f
def checkInterleaved (e : Except String Exported) : Bool := runCheck e
def searchInterleavedAlgebraic (f : Formula) : UInt64 := runSearch f
def checkInterleavedAlgebraic (e : Except String Exported) : Bool := runCheck e

-- Degree ladder, rational sections (search). Representative observation: the formula is
-- an operation count with a descriptive verdict and no timing-scaling claim. `prepare`
-- factors two degree-`d` products whose coefficients have `Θ(d log d)` bits
-- (`HexBerlekampZassenhaus`, `d` linear factors each); its cost is not bounded here.
-- `atomConflicts` over `ℝ⁰` isolates the `2d` linear factors' roots on the rational path
-- (`rootsOverM`, `Lifting.lean:630`, bounded integers, no canonical number built for the
-- coefficients), sorts each atom's `d` roots (`Θ(d log d)` comparisons, decided by the
-- stored isolations), picks a rational in each of the `2(d + 1)` sectors (`ratBetween`,
-- rational endpoints, one small `ofRat`) and signs the atom there with `Sample.signM`
-- (`Lifting.lean:196`). At a rational sample that is the sign of `evalRat` (each of the
-- `d + 1` terms computes its own power `xᵉ`, `Rat.pow`, and a product with its
-- `Θ(d log d)`-bit coefficient); no canonical number is built for the value. Sections are
-- not conflicts (the equalities hold there), and the two atoms' sectors already cover the
-- line, so `uncovered` takes no sample; the endpoint sorts are `Θ(d log d)`. `pruneCoverM`
-- sorts the `Θ(d)` cells by cost, and its comparator rereads their `Θ(d)`-element boundary
-- lists (`Search.lean:487`): `O(d² log d)` list work. Partial source count: `Θ(d²)` term
-- visits and power calls, each a `Rat.pow` or a product on `O(d log d)`-bit integers, plus
-- that `O(d² log d)` list work, plus the two factorizations, which are not counted and
-- dominate at the top rungs (`splitSearch`).
setup_benchmark searchInterleaved d => d * d with prep := interleaved
  where {
    paramSchedule := .custom #[4, 8, 16, 32]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 10.0
  }

-- Degree ladder, rational sections (compiled replay). Representative observation, as for
-- `searchInterleaved`. Root-count facts: the `Θ(d)` chain points and children each carry
-- one fact per member of the `2d`-member family of linear factors, `Θ(d²)` facts of bounded
-- degree at rational samples. Conflicts: the `Θ(d)` sector nodes, all at rational samples,
-- each sign their own degree-`d` atom (one `Known` per node) by a cleared substitution
-- (`LiteralSample.clearedSubst`, compiled as `clearedSubstImpl`, `Sample.lean:200`: one
-- table of `d + 1` cleared powers, converted to an array once, then per term one product and
-- one constant-time read, `termValueArr`, so `Θ(d)` products per atom) and check its product
-- of `d` linear factors (`Prod.check`: `Kernel.mul` by one factor at a time, each a balanced
-- merge of `Θ(i)` rows, `Θ(d² log d)` term operations). Source operation bound:
-- `Θ(d³ log d)` operations on `O(d log d)`-bit integers, from the conflicts. Declared:
-- `Θ(d³ log d)`.
setup_benchmark checkInterleaved d => d * d * d * Nat.log2 d with prep := exportedInterleaved
  where {
    paramSchedule := .custom #[4, 8, 16, 32]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 900.0
  }

-- Degree ladder, quadratic irrational sections (search). Representative observation, as for
-- `searchInterleaved`, with atoms of degree `2d` and `d` irreducible quadratic factors each,
-- whose `4d` roots are quadratic irrationals. Every sample the search signs is still rational:
-- the conflict sectors' points come from `ratBetween` (dyadic bounds of the quadratic
-- endpoints, doubling the precision until the gap separates them, `O(log d)` bits here), and
-- no section is sampled because the two atoms' sectors cover the line. So the search does no
-- arithmetic in `ℚ(γ)`; each of the `Θ(d)` sector signs is the sign of `evalRat` of a
-- degree-`2d` atom with `d + 1` terms and individual powers, as in `searchInterleaved`.
-- Partial source count as for `searchInterleaved` (term visits and power calls, and the
-- pruning sort's `O(d² log d)` list work), plus `Θ(d)` quadratic isolations and `Θ(d log d)`
-- comparisons of quadratic irrationals decided by their stored isolations.
setup_benchmark searchInterleavedAlgebraic d => d * d with prep := interleavedAlgebraic
  where {
    paramSchedule := .custom #[4, 8, 16, 32]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 10.0
  }

-- Degree ladder, quadratic irrational sections (compiled replay). Representative
-- observation, as for `checkInterleaved`. The two kinds of check are separate: the `Θ(d²)`
-- root-count facts are for the quadratic family members at the `Θ(d)` algebraic chain
-- points (literal samples with a quadratic `m`, values in `ℤ[t]` of degree at most 2 before
-- the identity `c · F = m q + r`, bounded size), while the high-degree atoms are signed only
-- at the `Θ(d)` conflict sectors, whose samples are rational: a cleared substitution of a
-- degree-`2d` atom with `d + 1` terms (`Θ(d²)` products by the linear powers) and the
-- product check of its `d` quadratic factors (`Θ(d² log d)` term operations). Source
-- operation bound: `Θ(d³ log d)` operations on `O(d log d)`-bit integers from the
-- conflicts, plus `Θ(d²)` bounded fact checks. Declared: `Θ(d³ log d)`.
setup_benchmark checkInterleavedAlgebraic d => d * d * d * Nat.log2 d
  with prep := exportedInterleavedAlgebraic
  where {
    paramSchedule := .custom #[4, 8, 16, 32]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 900.0
  }

def checkRationalModel (m : Except String Model) : Bool := runModel m
def checkAlgebraicModel (m : Except String Model) : Bool := runModel m
def evalAt (p : BPoly) : UInt64 := runEvalAt p

-- Model replay, rational sample `x = -1/1` (`m = t`), atom degree `d`. `checkSign` forms the
-- cleared substitution `F = Σ_e c_e · a^e · 1^{d-e}` with `a = -1` and coefficients
-- `c_e = e + 1` (`rationalModel`). The coefficients grow with `d` but are at most
-- `d + 1 ≤ 1025` on this schedule, and the partial sums of `F` at most
-- `(d + 1)(d + 2)/2 < 2^31` in magnitude, so every operand is a scalar `Int`, and the intended
-- evaluation (Horner, or one running power) does `Θ(d)` products of scalars. `F` is a
-- constant, so the product identity with `m` and the sign of the constant remainder are
-- `O(1)`; the sample's own Tarski check is for `m = t`. The compiled `clearedSubst` is
-- `clearedSubstImpl` (`Sample.lean:200`, `@[csimp]`): it builds the one power table
-- (`clearedPowers.go`, `d` products by the constant `a`, each entry also scaled by the `Nat`
-- power `1^{d-e}` of the denominator, one runtime `lean_nat_pow` call, `lean.h:1879`, whose
-- internal cost is not bounded here), converts it to an array once, and reads it per term in
-- constant time (`termValueArr`, `Sample.lean:187`), so the `d + 1` terms cost `Θ(d)` bounded
-- products and reads. Declared: `Θ(d)`.
setup_benchmark checkRationalModel d => d with prep := rationalModel
  where {
    paramSchedule := .custom #[64, 128, 256, 512, 1024]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 10.0
  }

-- Model replay, algebraic sample `x = θ = √2` (`m = t² - 2`, coordinate `t/1`), atom
-- degree `d`. With `a = t` the intended cleared substitution (Horner, `Θ(d)` products by
-- `t`, each linear in the current length) costs `Θ(d²)` coefficient operations on bounded
-- integers. The quotient by `m` has `Θ(d)` coefficients of at most `d/2` bits, so the
-- identity `F = m q + r` costs `Θ(d)` products of `O(d)`-bit integers, and the linear
-- remainder is signed by a bounded number of bisection steps. Declared: `Θ(d²)`.
setup_benchmark checkAlgebraicModel d => d * d with prep := algebraicModel
  where {
    paramSchedule := .custom #[32, 64, 128, 256, 512]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 10.0
  }

-- Root-count endpoint evaluation `BPoly.evalAt p a d = Σ_k p_k a^k d^{deg-k}` of a dense
-- degree-`d` polynomial at `a = d = 1`: bounded operands, so the intended homogenized
-- Horner evaluation does `Θ(d)` bounded products. The result is a constant; its hash is
-- `O(1)`. Declared: `Θ(d)`.
setup_benchmark evalAt d => d with prep := denseB
  where {
    paramSchedule := .custom #[64, 128, 256, 512, 1024]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 10.0
  }

def projectDense (fs : List (RealFormula.Poly 2)) : UInt64 := runProjection fs
def projectRepeated (fs : List (RealFormula.Poly 2)) : UInt64 := runProjection fs
def produceWitness (fg : DensePoly (RealFormula.Poly 1) × DensePoly (RealFormula.Poly 1)) :
    UInt64 := runProduce fg

-- Raw Collins projection of `dense d = Σ_{b≤d} ((b + 1) + ((b mod 3) - 1) x) yᵇ` in `y`,
-- through `collinsRawM`, the path the search runs. The view's `d + 1` reducta, of degrees
-- `0, …, d`, are deduplicated by a hash set of their keys (`O(d²)` coefficient reads). Their
-- discriminant pscs and the pscs of the `Θ(d²)` pairs of reducta give `Θ(d³)` principal
-- subresultant coefficients, together with the `Θ(d²)` coefficients. Model, with the SPEC's
-- subresultant algorithm: for reducta of degrees `i > j` the chain starts with one
-- pseudo-division of degree gap `i - j` (`pseudoDivMod`, `i - j + 1` elimination rounds of
-- `O(j)` products, `HexPoly/PseudoDiv.lean`) and continues with at most `j` steps of `O(j)`
-- products, so `O((i - j + 1) j + j²) = O(i j)` coefficient products. Every intermediate
-- coefficient in `x` (subresultant coefficients, minors of order at most `i + j` whose entries
-- have `x`-degree at most 1, and the products `lc^(i - j + 1) · f` inside the first
-- pseudo-division) has `x`-degree `O(i + j)`, so a dense product is `O((i + j)²)` integer
-- products, and the pair costs `O(i j (i + j)²)`. A discriminant pairs a reductum of degree
-- `i` with its derivative (gap 1): `O(i⁴)`. Summed, `Σ_{i > j} i j (i + j)² = O(d⁶)` dominates
-- the `O(d⁵)` of the discriminants. That is the count for normal chains at unit cost. This
-- fixture's chains are not all normal (the degree-9 and degree-8 reducta skip degree 4). A
-- Brown step of degree gap `δ` (`pscsAuxM`, `HexResultant/Pscs.lean:40`) multiplies larger
-- intermediates: `pseudoDivMod` (`HexPoly/PseudoDiv.lean:80`) forms the powers `lc^k`,
-- `k ≤ δ + 1`, and `O((δ + 1) m)` coefficient products against a divisor of degree `m`, and
-- the scale `divExp` and the divisor `± lc(prev) · h^δ` are powers of degree `δ`; every
-- intermediate has `x`-degree at most `(δ + 2)(i + j)`, so a coefficient product is
-- `O(((δ + 2)(i + j))²)` integer products. Along a chain `Σ (δ + 1) ≤ 2i`, so a pair costs
-- `O(i⁴ (i + j)²)` integer products and all pairs `O(d⁸)`. Which steps of this fixture's
-- chains have gaps, and of what size, is not inventoried, so the work between the normal-chain
-- count `d⁶` and the general bound `d⁸` is not bounded more tightly here; nor does a degree
-- bound fix `mulFast`'s cost, which depends on term counts. No independently derived timing
-- model or cited timing bound for this family is available, so `d⁶` is labelled an operation
-- count of the normal chain, retained for paired sampling with a descriptive fitted verdict;
-- it makes no timing-scaling claim. Operand widths: the reductum coefficients have magnitude
-- at most `d + 2` (sum of the absolute values of the two terms) and the derivative's
-- coefficients `b ((b + 1) + |(b mod 3) - 1|)` at most `d (d + 2)`, so the entries have
-- `O(log d)` bits, not a bounded number. By the row-norm bound, a minor of order `m` has
-- coefficients below the product of its rows' absolute coefficient sums: at `d = 6` the
-- largest, the discriminant minor of order 11, is below `33⁵ · 128⁶ < 2^68`, and at `d = 24`
-- (order 47) below `342²³ · 5408²⁴ < 2^492`, so the operands grow with `d`. That bounds the
-- subresultant coefficients themselves; an intermediate of a gap-`δ` step is a sum of at most
-- `((δ + 2)(i + j) + 1)^{δ + 2}` products of at most `δ + 2` such coefficients, so it has
-- `O((δ + 2)(i + j) log d)` bits, `O(d² log d)` in the worst case. The model counts
-- coefficient products at unit cost; the representation changes between Lean's scalar `Int`
-- (signed 32-bit on 64-bit platforms, `LEAN_MAX_SMALL_INT`, `lean.h:1923`) and GMP inside the
-- range. `normSetM` normalizes each of the `Θ(d³)` members (content and sign, `O(d)` each) and
-- deduplicates them by a hash set of their term lists, `O(d)` each: `Θ(d⁴)`. Declared: `d⁶`,
-- the operation count of the normal chain sketched above. The executable (`collinsRawM`) reads
-- every psc of a pair off one Brown run (`pscsM`).
setup_benchmark projectDense d => d * d * d * d * d * d with prep := denseFamily
  where {
    paramSchedule := .custom #[4, 6, 8, 12, 16, 24]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 120.0
  }

-- Raw Collins projection of `repeated k = {x y - (i + 1) : i < k}` in `y`, through
-- `collinsRawM`: repeated projection support. The `k` normalized members are deduplicated
-- (hash set, `O(1)` terms each); their `2k` reducta are `x y - (i + 1)` and the constants
-- `-(i + 1)`. A linear reductum's psc with its derivative `x` is `x`. Of the `Θ(k²)` pairs of
-- reducta, a pair of linear reducta has two pscs (`pscsOrderedM`, `HexResultant/Pscs.lean:74`,
-- which lists indices `0, …, deg g` at `:92`): at index 0 the resultant `± x (j - i)`, a minor
-- of order 2, and at index 1 `lc^0 = 1`; a pair with a constant reductum has one, a power of
-- the constant. So the raw output has `Θ(k²)` members of bounded size with `O(log k)`-bit
-- coefficients: the resultants, all normalizing to `x`, and constants, which are dropped.
-- `normSetM` normalizes each in `O(1)` and deduplicates by hash: the `Θ(k²)` members leave
-- one. Declared: `Θ(k²)`.
setup_benchmark projectRepeated k => k * k with prep := repeated
  where {
    paramSchedule := .custom #[16, 32, 64, 128, 256]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 10.0
  }

-- Subresultant-chain witness (`Chain.produce`) for `Res(f, g)` with `deg f = d`,
-- `deg g = d - 1` and coefficients linear in `x` (`densePair`). The chain is normal (`d - 1`
-- steps, recorded by `sizes produce`), and the degree-`j` subresultant has coefficients of
-- `x`-degree at most `2(d - j) + 1`. A step from degree `j + 1` to `j` is `pseudoDivMod` with
-- `δ = 1`: two elimination rounds, `O(j)` products of coefficients of `x`-degree
-- `D = O(d - j)`. `RealFormula.Poly` multiplication of two such dense polynomials in `x`
-- accumulates into a dense coefficient array over the exponent box
-- (`mulBox`/`DenseMul.mulDense`, `Θ(D²)` integer products, no sorting). The scalar division
-- `divScalarImpl` divides each of the `O(j)` coefficients exactly by the divisor
-- `± lc(prev) · h` of `x`-degree `O(d - j)`. Division on `RealFormula.Poly` is `divExact?`
-- (`HexMvGcd/Divide.lean:1459`), compiled as heap division (`HexMvGcd/Divide.lean:992`;
-- Monagan and Pearce, `HexMvPoly/HeapDiv.lean`): each product of a quotient term and a
-- non-leading divisor term is formed once, `|q| (|g| - 1) = Θ(D²)` integer products for the
-- dense quotient and divisor, and passes through a heap of at most `|g| - 1` entries,
-- `O(log D)` comparisons of one-exponent monomials each. So a step is `Θ(j (d - j)²)` integer
-- products and `O(j (d - j)² log d)` monomial comparisons, and the chain
-- `Σ_j j (d - j)² = Θ(d⁴)` products and at most `O(d⁴ log d)` comparisons, an upper bound (the
-- heap need not be full). Counted at unit cost, the work is at least `Θ(d⁴)` and at most
-- `O(d⁴ log d)`; the declared `d⁴ log d` is that upper bound. The integers are minors of order
-- `O(d - j)` with entries of at most 4 bits, `O((d - j) log d)` bits; the count takes them at
-- unit cost (asymptotically each product gains a factor `M(d log d)`). Two effects below that
-- count change the per-product constant across the schedule and are not quantified here: the
-- integers cross from Lean's scalar `Int` (signed 32-bit on 64-bit platforms,
-- `LEAN_MAX_SMALL_INT`, `lean.h:1923`) to GMP objects, and `mulFast`
-- (`HexMvPoly/Operations.lean:143`) combines products with fewer than 32 term products, or a
-- single-term factor, through `ofTerms` (sorting) rather than the dense box, a test the small
-- coefficients of the early steps and small `d` pass. The hash walks the `Θ(d³)` terms of the
-- chain. Declared: `d⁴ log d`, an upper bound.
setup_benchmark produceWitness d => d * d * d * d * Nat.log2 d with prep := densePair
  where {
    paramSchedule := .custom #[4, 8, 16, 32]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 10.0
  }

def liftAtomsRational (l : Lift) : UInt64 := runLift l
def liftAtomsAlgebraic (l : Lift) : UInt64 := runLift l
def liftCoefficient (l : Lift) : UInt64 := runLift l

-- Lifting over the rational prefix `x = 1/3`: `atomConflicts` for the `k` level-2 atoms
-- `y - x - i > 0`, outside the search. Per atom: `rootsOverM` takes the rational path
-- (`Lifting.lean:630`), which bypasses `specialize`: `Sample.toRats?` reads the prefix as
-- `1/3`, `evalRat` evaluates the two coefficients in `y` (bounded), and `realRootsZM`
-- isolates the root of `3y - (3i + 1)` (factorization and isolation of a linear
-- polynomial with `O(log k)`-bit coefficients, bounded); one root, so the sort is trivial;
-- two sectors, each a `ratBetween` against one rational end (bounded continued fraction)
-- and a `Sample.sign` of the 3-term atom at a rational sample; the section is a conflict
-- without evaluation. Each atom is handled separately, so `Θ(k)` bounded operations.
-- Declared: `Θ(k)`.
setup_benchmark liftAtomsRational k => k with prep := liftRational
  where {
    paramSchedule := .custom #[64, 128, 256, 512, 1024]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 10.0
  }

-- Lifting over the algebraic prefix `x = √2`, the same atoms. Per atom: the prefix is not
-- rational, so `rootsOverM` (`Lifting.lean:630`) runs `specializeM`, which evaluates the
-- coefficient `-x - i` in `ℚ(√2)` (`Sample.fieldValue`, then `ofField`, which builds the
-- canonical number `-√2 - i`); the specialization is not rational, so `rootsWithM` takes the
-- eliminant path (`eliminantRootsM`): the eliminant is `(y - i)² - 2`, the resultant in `x` of
-- `y - x - i` and `x² - 2`, of degree 2 with `O(log k)`-bit coefficients. Its two real roots
-- `i ± √2` are isolated; interval evaluation of the specialization (`excludesZero`, at 64 and
-- then 512 bits) excludes `i - √2` at 64 bits, and the zero test in `ℚ(√2)` (`fieldRoot?`: a
-- gcd with the quadratic minimal polynomial of `i + √2`, then interval evaluation of the
-- proper factor and its cofactor) keeps `√2 + i`; two sectors, each a `ratBetween` against one
-- algebraic end and a `Sample.sign` in `ℚ(√2)` (`fieldValue`, powers of the generator by
-- repeated squaring, exponent at most 1 here). All of bounded degree and `O(log k)`-bit
-- coefficients: `Θ(k)` bounded operations. Declared: `Θ(k)`.
setup_benchmark liftAtomsAlgebraic k => k with prep := liftAlgebraic
  where {
    paramSchedule := .custom #[64, 128, 256, 512, 1024]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 10.0
  }

-- Lifting of the coefficient family over `ℝ⁰`, the first stage of `searchCoefficient`.
-- Representative observation, recorded to split `searchCoefficient`'s cost: no model is
-- derived and the formula is descriptive. Two atoms, each one linear factor
-- `B x - (B + 1)` or `(B + 1) x - (B + 2)` with `b`-bit coefficients, isolated separately
-- on the rational path (`rootsOverM`, `Lifting.lean:630`: `evalRat` of the two
-- coefficients, no canonical number built for them). `realRootsZM` (`Lifting.lean:262`)
-- factors the degree-1 polynomial (its content, one gcd of `b`-bit integers), counts its
-- real roots and isolates the root from its exact rational value (`Seed.linear?`,
-- `HexRoots/IsolateAll.lean`: one rounding and one atom certification, a Taylor shift of a
-- linear polynomial, at `separationDepth`, the constant 12 for degree 1), then builds the
-- canonical number of the root. The two sectors per atom take `ratBetween`
-- (`Lifting.lean:339`) against one rational end (the continued fraction stops at its first
-- step) and `RealAlgebraicNumber.ofRat` of the chosen small rational, and the sign is the
-- sign of `evalRat` of a linear atom. The two roots are never compared here. Source
-- operation bound: a bounded number of gcds, products, roundings and Taylor shifts of
-- `O(b)`-bit operands, `O(b²)` bit operations with schoolbook arithmetic and Euclid's gcd
-- (Knuth, TAOCP vol. 2, §4.3.1, §4.5.2), except the canonical-number constructions of the
-- root (`AlgebraicRoot.exactM?` on the measured ticked path, from
-- `algebraicRootsCoreM?`, `HexNumberField/Ticked.lean:49`), whose internal operation counts
-- are not bounded here.
setup_benchmark liftCoefficient b => b * b with prep := liftCoefficientOf
  where {
    paramSchedule := .custom #[256, 1024, 4096, 16384, 65536]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 120.0
  }

def searchRepeatedRoots (f : Formula) : UInt64 := runSearch f
def checkRepeatedRoots (e : Except String Exported) : Bool := runCheck e

-- Repeated roots (search): `atoms k` with each atom `(x - i)³ (x - i - 1) > 0`. `prepare`
-- factors each degree-4 atom (bounded) into `x - i` with multiplicity 3 and `x - i - 1`;
-- the factors, roots, sectors, sections and cells are those of `searchAtoms`, and each
-- sector sign evaluates a 5-term atom (bounded). Same derivation as `searchAtoms`: the
-- cells cover the line without a sample, and the merge sorts of `sortedEndpoints` and the
-- binary searches of `endpointRank` give `Θ(k log k)` comparisons over `Θ(k)` bounded
-- per-atom work. Declared: `Θ(k log k)`.
setup_benchmark searchRepeatedRoots k => k * Nat.log2 k with prep := repeatedRoots
  where {
    paramSchedule := .custom #[16, 32, 64, 128, 256]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 10.0
  }

-- Repeated roots (compiled replay). The family members are the squarefree factors, so the
-- root-count facts are those of `checkAtoms` (`Θ(k²)` bounded facts); each of the `Θ(k)`
-- conflict nodes signs its degree-4 atom (cleared substitution, bounded) and checks the
-- product `(x - i)³ (x - i - 1)` with exponent 3 (`powK`, bounded). The fact count
-- dominates. Declared: `Θ(k²)`.
setup_benchmark checkRepeatedRoots k => k * k with prep := exportedRepeatedRoots
  where {
    paramSchedule := .custom #[16, 32, 64, 128]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 900.0
  }

def searchDegreeDrop (f : Formula) : UInt64 := runSearch f
def exportDegreeDrop (r : Except String Refuted) : UInt64 := runExport r
def checkDegreeDrop (e : Except String Exported) : Bool := runCheck e

-- Degree drops (search): `degreeDrop k`. Level 1 has the atom `x = 0`, whose sectors are
-- conflicts; the section `x = 0` is the only sample. Over it every `x y³ + g_i(y)`
-- specializes to the quadratic `g_i` (degree 3 drops to 2), so level 2 is the `atoms`
-- stack of `k` quadratic atoms and two bounds: `Θ(k)` bounded isolations and signs, and,
-- as in `searchAtoms`, `Θ(k log k)` comparisons in the merge sorts of `sortedEndpoints` and
-- the binary searches of `endpointRank` (`Search.lean:346`, `:353`), with a `pruneCoverM`
-- whose cells each span one endpoint slot. The default characterization, `.covering`
-- (`Search.lean:686`), isolates the `Θ(k)` boundary members' roots over `x = 0` again,
-- projects each member alone (`collinsRawM`) and the pairs of `coveringPairs`
-- (`Search.lean:549`, `k + 2` of them for `k` from 4 to 32; `.full` would take all `Θ(k²)`
-- unordered pairs): the `k` cubics in `y` and two linear bounds, with coefficients in `x`
-- of bounded size and `O(log k)`-bit integers, each a bounded number of pscs of order at
-- most 6 read off Brown runs (`pscsM`). `coveringPairs` sorts the chain again, builds the
-- hashed `endpointTable` and finds each member's roots on the chain by `endpointIndex`
-- (`definingPolys`, `Search.lean:508`: `Θ(k)` expected hash operations), and places each
-- cell endpoint by `endpointRank`. The pair reads `bnd[ij.1]!` and `bnd[ij.2]!`
-- (`Search.lean:693`) index the `Θ(k)`-member boundary list: `Θ(k²)` list steps over the
-- `Θ(k)` pairs, the only quadratic term. The raw members are deduplicated by a hash set and
-- `factorSetCachedM` factors the `Θ(k)` of bounded degree. Explaining the section
-- (`cellAroundM`, `Search.lean:332`) isolates the level-1 members in order until one has
-- a root at `x = 0`: at most `Θ(k)` bounded isolations. Declared: `Θ(k²)`, the list steps;
-- over these rungs the `Θ(k)` bounded projections, factorizations and isolations dominate,
-- so the predicted local exponents are near 1, below the declared 2.
setup_benchmark searchDegreeDrop k => k * k with prep := degreeDrop
  where {
    paramSchedule := .custom #[4, 8, 16, 32]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 60.0
  }

-- Degree drops (export, `exportCoverM`, `CoveringExport.lean:354`). Level 1: the family is
-- `x` and the `Θ(k)` level-1 factors of the search's `.covering` projection, whose roots
-- are isolated once (bounded degree, `O(log k)`-bit coefficients); one chain point
-- (`x = 0`) and three children, each with one fact per family member: `Θ(k)` facts.
-- Level 2: the `Θ(k)`-member family (the `k` cubics and two bounds) has its roots over
-- `x = 0` isolated once; the `Θ(k)` chain points and children each carry one fact per
-- member, `Θ(k²)` facts, each for a cubic member whose specialization has dropped to
-- degree 2 (bounded size). Nodes find their members by the hash map `indexOf`
-- (`CoveringExport.lean:384`) and their cell endpoints by `endpointIndex`, and the chain is
-- merge-sorted (`Θ(k log k)`). Each of the `Θ(k)` level-2 conflict nodes runs over all
-- `k + 3` atoms, factoring each (bounded bivariate polynomials) to test whether its factors
-- lie in the node's boundary (`CoveringExport.lean:396`): `Θ(k²)` bounded factorizations.
-- McCallum's projection checks the `Θ(k)` required level-2 families (`requiredImpl`,
-- hashed; singletons and pairs, bounded), each with a chain certificate (`famCertsM`), and
-- writes every one of the `Θ(k)` projection members, and each conflict node's own atom, as
-- a product of path factors with `prodOfM` (`RefuteExport.lean:291`), which finds each
-- factor's index by `findIdx?` over its level's family (`RefuteExport.lean:299`): a linear
-- scan of the `Θ(k)`-member family per factor, `Θ(k²)` polynomial comparisons in all, each
-- stopping at the first differing term. Declared: `Θ(k²)`: the facts, the conflict
-- factorizations and the `prodOfM` scans are all quadratic.
setup_benchmark exportDegreeDrop k => k * k with prep := refutedDegreeDrop
  where {
    paramSchedule := .custom #[4, 8, 16, 32]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 900.0
  }

-- Degree drops (compiled replay): the `Θ(k²)` facts of both levels (bounded each, with the
-- degree-2 heads of the dropped members), the `Θ(k)` required products and chain
-- certificates at level 1, and the `Θ(k)` conflict signs at level 2, each bounded. The
-- fact count dominates. Declared: `Θ(k²)`.
setup_benchmark checkDegreeDrop k => k * k with prep := exportedDegreeDrop
  where {
    paramSchedule := .custom #[4, 8, 16, 32]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 900.0
  }

/-! # Operator comparison -/

/-- A covering from the search with the formula's kernel body, before any export. -/
structure Covered where
  n : Nat
  φ : QF n
  body : Kernel.Body
  cover : List (Tree n)

def covered (f : Formula) : Except String Covered :=
  match f with
  | ⟨n, φ⟩ =>
    match search φ with
    | .unsat c => return ⟨n, φ, φ.kernelBody, c⟩
    | _ => throw "the search did not refute the formula"

def coveredDegreeDrop (k : Nat) := covered (degreeDrop k)

instance : Hashable Covered where hash c := mixHash (hash c.n) (hash (Tree.size c.cover))

def hashCmp : Cmp → UInt64
  | .eq => 0 | .ne => 1 | .lt => 2 | .le => 3 | .gt => 4 | .ge => 5

/-- Structural hash of a kernel formula. -/
def hashBody : Kernel.Body → UInt64
  | .atom p c => mixHash 11 (mixHash (hash p) (hashCmp c))
  | .tt => 12
  | .ff => 13
  | .not p => mixHash 14 (hashBody p)
  | .and p q => mixHash 15 (mixHash (hashBody p) (hashBody q))
  | .or p q => mixHash 16 (mixHash (hashBody p) (hashBody q))
  | .iff p q => mixHash 17 (mixHash (hashBody p) (hashBody q))

/-- The outcome of exporting with `op` (`Covering.refutation`, never `refutationAuto`) and
replaying the certificate with `Covering.checkRefutationWith op`: `some true` when the replay
accepts, `some false` when it rejects, and `none` when the export declines, so a rejection and a
decline stay distinct. -/
def outcomeWith (op : Covering.Operator) (c : Covered) : Option Bool :=
  match Covering.refutation c.φ c.cover {} op with
  | .ok cert => some (Covering.checkRefutationWith op c.n c.body cert)
  | .error _ => none

/-- The hash of the outcome and the refuted formula, never of the certificate, so a decline or a
rejection under one operator differs from an accepted refutation under the other. A formula the
search does not refute hashes to a value that differs between the operators. -/
def refuteWith (op : Covering.Operator) : Except String Covered → UInt64
  | .ok c => mixHash (hash (outcomeWith op c)) (hashBody c.body)
  | .error _ => mixHash 99 (if op == .collins then 0 else 1)

def refuteCollins (c : Except String Covered) : UInt64 := refuteWith .collins c
def refuteMcCallum (c : Except String Covered) : UInt64 := refuteWith .mcCallum c

-- Compare group `compare refuteCollins refuteMcCallum`: export plus compiled replay of one
-- search covering of `degreeDrop k` under each operator, with the same schedule, so the
-- common parameters are the whole schedule. The certificates differ: Collins' covering
-- carries no chain certificates and its products are those of Collins' projection
-- (`requiredProjectionM`, `CoveringExport.lean:421`), while McCallum's carries a
-- subresultant-chain certificate per required family (`famCertsM`, `Covering.lean:459`) and
-- products of McCallum's projection (`CoveringExport.lean:422`). The result hash is
-- therefore the verdict and the refuted formula only.
--
-- Common domain (choice (i), well-oriented inputs). McCallum's projection is complete only on
-- well-oriented inputs; the code's criterion is `childOK` (`Covering.lean:488`), checked for
-- every child by `checkRefutationWith .mcCallum` (`checkNode`, `Covering.lean:532`): every
-- member of a child's family has a nonzero specialization over the child's base point. On
-- `degreeDrop k` it holds at every rung: each level-2 atom `x y³ + (y - i - 1)(y - i - 2)` is
-- primitive and linear in `x` with coprime coefficients `y³` and `(y - i - 1)(y - i - 2)`, so
-- it is irreducible and is its own boundary factor, with a nonzero constant `y²`-coefficient;
-- the bounds `y - 1` and `y - k - 1` have a nonzero constant `y`-coefficient. A level-2 member
-- therefore never vanishes identically over any `x`, in particular over the degree-dropping
-- sample `x = 0`, and a level-1 member is a nonzero polynomial in `x` whose specialization
-- over `ℝ⁰` is itself. Both registrations call the operator directly, so a McCallum decline is
-- never hidden by a fallback: its outcome is `none` (`outcomeWith`), and its hash then differs
-- from Collins'.
--
-- Sizes. Collins' projection of a required family is bounded by the main-variable degrees
-- (`crossImpl`, `Covering.lean:298`: principal subresultant coefficients of pairs of
-- reducta), at most 3 here, so Collins needs no smaller cap than the existing `degreeDrop`
-- schedule, whose top rung keeps both exports far below the projection guard
-- (`projectionLimit`, `Basic.lean:190`).
--
-- Model, both operators (as `exportDegreeDrop` and `checkDegreeDrop`): the export's `Θ(k²)`
-- facts (`exportCoverM`, `CoveringExport.lean:354`), the `Θ(k²)` conflict factorizations
-- (`CoveringExport.lean:396`) and the `prodOfM` scans of the `Θ(k)`-member family
-- (`RefuteExport.lean:291`) for the `Θ(k)` projection members and conflict atoms, then the
-- replay of the `Θ(k²)` facts (`checkCover`, `Covering.lean:540`). The operators differ only in
-- the `Θ(k)` required families (`required`, `Covering.lean:207`), each a bounded projection
-- (Collins: `projOK`, `Covering.lean:474`; McCallum: a bounded chain certificate and
-- `requiredMcProjection`, `Covering.lean:361`), and in McCallum's `childOK`, `O(k)` per child
-- over `Θ(k)` children. Declared: `Θ(k²)` for both.
setup_benchmark refuteCollins k => k * k with prep := coveredDegreeDrop
  where {
    paramSchedule := .custom #[4, 8, 16, 32]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 900.0
  }

-- McCallum's operator for the compare group `compare refuteCollins refuteMcCallum`; domain,
-- sizes and model as for `refuteCollins`: the facts dominate, quadratic in `k`. Declared:
-- `Θ(k²)`.
setup_benchmark refuteMcCallum k => k * k with prep := coveredDegreeDrop
  where {
    paramSchedule := .custom #[4, 8, 16, 32]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 4
    maxSecondsPerCall := 900.0
  }

/-! # Certificate sizes -/

mutual
partial def coverCounts : Covering.Cover → Nat × Nat × Nat
  | .mk _ _ chain children _ _ =>
    let c := (chain.length, 0, chain.foldl (fun a b => a + b.point.facts.length) 0)
    children.foldl (fun (a, b, f) n => let (a', b', f') := nodeCounts n; (a + a', b + b', f + f')) c

partial def nodeCounts : Covering.Node → Nat × Nat × Nat
  | .conflict _ _ p _ => (0, 1, p.facts.length)
  | .split _ _ p s => let (a, b, f) := coverCounts s; (a, b + 1, f + p.facts.length)
end

def opName : Covering.Operator → String
  | .collins => "collins" | .mcCallum => "mcCallum"

def sizeLine (family : String) (param : Nat) (f : Formula) : IO Unit := do
  match refuted f, exported f with
  | .ok r, .ok e =>
    let (points, nodes, facts) := coverCounts e.cert
    -- The literal text of the largest certificates runs to gigabytes; render only up to
    -- 20,000 facts (about 150 MB) and report `null` above.
    let bytes := if facts ≤ 20000 then toString (Literal.Covering.cover e.cert).utf8ByteSize
      else "null"
    let countBytes := match e.cert with
      | .mk _ _ (b :: _) _ _ _ => (Literal.tarski b.point.sample.count).utf8ByteSize
      | _ => 0
    IO.println s!"\{\"family\":\"{family}\",\"param\":{param},\"cells\":{Tree.size r.cover},\
\"operator\":\"{opName r.op}\",\"chain_points\":{points},\"nodes\":{nodes},\"facts\":{facts},\
\"certificate_bytes\":{bytes},\"count_certificate_bytes\":{countBytes},\
\"checked\":{runCheck (.ok e)}}"
  | .error e, _ | _, .error e =>
    IO.println s!"\{\"family\":\"{family}\",\"param\":{param},\"error\":{(Lean.Json.str e).compress}}"

def modelLine (family : String) (param : Nat) (m : Except String Model) : IO Unit := do
  match m with
  | .ok c =>
    let bytes := (Literal.model c.cert).utf8ByteSize
    IO.println s!"\{\"family\":\"{family}\",\"param\":{param},\"certificate_bytes\":{bytes},\
\"checked\":{runModel m}}"
  | .error e =>
    IO.println s!"\{\"family\":\"{family}\",\"param\":{param},\"error\":{(Lean.Json.str e).compress}}"

/-- Deterministic sizes of the family rungs, one JSON line each; `only` restricts the families. -/
def sizes (only : List String) : IO Unit := do
  let want (f : String) := only.isEmpty || only.contains f
  let out ← IO.getStdout
  let line (f : String) (k : Nat) (x : Formula) := do sizeLine f k x; out.flush
  if want "atoms" then for k in [16, 32, 64, 128, 256] do line "atoms" k (atoms k)
  if want "chain" then for n in [4, 8, 16, 32, 64] do line "chain" n (chain n)
  if want "chainReversed" then
    for n in [4, 8, 16, 32, 64] do line "chainReversed" n (chainReversed n)
  if want "coefficient" then
    for b in [128, 256, 512, 1024, 2048, 4096] do line "coefficient" b (coefficient b)
  if want "interleaved" then for d in [4, 8, 16, 32] do line "interleaved" d (interleaved d)
  if want "interleavedAlgebraic" then
    for d in [4, 8, 16, 32] do line "interleavedAlgebraic" d (interleavedAlgebraic d)
  if want "repeatedRoots" then
    for k in [16, 32, 64, 128] do line "repeatedRoots" k (repeatedRoots k)
  if want "degreeDrop" then for k in [4, 8, 16, 32] do line "degreeDrop" k (degreeDrop k)
  if want "repeated" then
    for k in [16, 32, 64, 128, 256] do
      let raw := Id.run (collinsProjectionM (pure ()) ((repeated k).map (Poly.toDense 1)))
      let ms := Id.run (collinsRawM (pure ()) 1 (repeated k))
      IO.println s!"\{\"family\":\"repeated\",\"param\":{k},\"raw\":{raw.length},\
\"members\":{ms.length}}"
      out.flush
  if want "produce" then
    for d in [4, 8, 16, 32] do
      let (f, g) := densePair d
      let c := Chain.produce f g
      let polys := c.g₃ :: c.steps.map (·.next)
      let terms := polys.map fun p => p.foldl (fun a q => a + q.length) 0
      let xdeg := polys.map fun p => p.foldl (fun a q => q.foldl (fun a t => max a (t.1.headD 0)) a) 0
      let bits := polys.foldl (fun a p => p.foldl (fun a q =>
        q.foldl (fun a t => max a (t.2.natAbs.log2 + 1)) a) a) 0
      IO.println s!"\{\"family\":\"produce\",\"param\":{d},\"steps\":{c.steps.length},\
\"terms\":{terms},\"x_degree\":{xdeg},\"max_bits\":{bits}}"
      out.flush
  if want "rationalModel" then
    for d in [64, 128, 256, 512, 1024] do modelLine "rationalModel" d (rationalModel d); out.flush
  if want "algebraicModel" then
    for d in [32, 64, 128, 256, 512] do modelLine "algebraicModel" d (algebraicModel d); out.flush

/-- One untimed evaluation of a registration's operation at a parameter, its preparation
included. -/
def onceOp (name : String) (param : Nat) : IO UInt64 :=
  match name with
    | "searchCoefficient" => pure (runSearch (coefficient param))
    | "searchAtoms" => pure (runSearch (atoms param))
    | "searchChain" => pure (runSearch (chain param))
    | "searchInterleaved" => pure (runSearch (interleaved param))
    | "searchInterleavedAlgebraic" => pure (runSearch (interleavedAlgebraic param))
    | "exportChain" => pure (runExport (refuted (chain param)))
    | "projectDense" => pure (runProjection (denseFamily param))
    | "liftCoefficient" => pure (runLift (liftCoefficientOf param))
    | "produceWitness" => pure (runProduce (densePair param))
    | "checkDegreeDrop" => do
      -- The export runs once; the check repeats so that it dominates a profile.
      let e := exportedDegreeDrop param
      let mut ok := true
      for _ in [0:40] do ok := ok && runCheck e
      pure (hash ok)
    | _ => throw <| IO.userError s!"unknown operation {name}"

/-- Manual diagnostic, not a timing: `count` untimed evaluations (default one) of a
registration's operation at a parameter, for profiling and instruction counts. The
preparation (the registration's `prep`) runs inside every evaluation, and so appears in a
profile. `checkDegreeDrop` exports once and then runs the check 40 times, so that the check
dominates. The scientific timings come only through lean-bench (`run`). -/
def once (name : String) (param : Nat) (count : Nat := 1) : IO UInt32 := do
  let mut h : UInt64 := 0
  for _ in [0:count] do
    h := mixHash h (← onceOp name param)
  IO.println s!"{name} {param} {count} {h}"
  return 0

/-- Manual diagnostic, not a timing: the literal certificate text of one family rung. -/
def literal (family : String) (param : Nat) : IO UInt32 := do
  let f ← match family with
    | "atoms" => pure (atoms param)
    | "repeatedRoots" => pure (repeatedRoots param)
    | "chain" => pure (chain param)
    | "degreeDrop" => pure (degreeDrop param)
    | _ => throw <| IO.userError s!"unknown family {family}"
  match exported f with
  | .ok e => IO.println (Literal.Covering.cover e.cert); return 0
  | .error e => IO.eprintln e; return 1

/-- Manual diagnostic: wall-clock milliseconds of the stages of `liftCoefficient`'s first
atom, one call each, for attribution. Not a lean-bench measurement; the scientific timings
come only through lean-bench (`run`). -/
def splitCoefficient (b : Nat) : IO UInt32 := do
  let B : Int := 2 ^ b + 1
  let p : ZPoly := DensePoly.ofList [-(B + 1), B]
  let q : Rat := (B + 1 : Int) / (B : Int)
  let time (label : String) (f : Unit → UInt64) : IO Unit := do
    let t0 ← IO.monoNanosNow
    let h := f ()
    let t1 ← IO.monoNanosNow
    IO.println s!"{label} {b} {(t1 - t0).toFloat / 1e6} ms {h}"
  time "factorize" fun _ => hash (ZPoly.factorize p).factors.size
  time "rootCount" fun _ => hash (ZPoly.rootCount p)
  time "realAlgebraicRoots" fun _ => hash (ZPoly.realAlgebraicRoots p).size
  time "realRootsZ" fun _ => hash (realRootsZ p).size
  time "ofRat" fun _ => hash (RealAlgebraicNumber.ofRat q).toRat?.isSome
  let P : RealFormula.Poly 1 := K 1 B * var 1 0 - K 1 (B + 1)
  time "specialize" fun _ => hash (specialize #[] P).size
  time "rootsOver" fun _ => hash (rootsOver #[] P).size
  let r := (rootsOver #[] P)[0]!
  time "ratBetweenBelow" fun _ => hash (ratBetween none (some r)).toRat?.isSome
  time "ratBetweenAbove" fun _ => hash (ratBetween (some r) none).toRat?.isSome
  time "sign" fun _ => hash (Sample.sign #[RealAlgebraicNumber.ofRat 2] P)
  time "atomConflicts" fun _ => runLift (liftCoefficientOf b)
  return 0

/-- Manual diagnostic: wall-clock milliseconds of the phases of one search of a univariate
family rung, one call each, for attribution: `prepare` (the atoms' factorizations), the
lifting of the atoms over `ℝ⁰` (`atomConflicts`) and the whole search. Not a lean-bench
measurement; the scientific timings come only through lean-bench (`run`). -/
def splitSearch (family : String) (d : Nat) : IO UInt32 := do
  let f ← match family with
    | "interleaved" => pure (interleaved d)
    | "interleavedAlgebraic" => pure (interleavedAlgebraic d)
    | "coefficient" => pure (coefficient d)
    | _ => throw <| IO.userError s!"unknown family {family}"
  let time (label : String) (g : Unit → UInt64) : IO Unit := do
    let t0 ← IO.monoNanosNow
    let h := g ()
    let t1 ← IO.monoNanosNow
    IO.println s!"{label} {family} {d} {(t1 - t0).toFloat / 1e6} ms {h}"
  match f with
  | ⟨_, φ⟩ =>
    time "prepare" fun _ => hash (prepare φ.nnf).conjuncts.length
    let atoms := (prepare φ.nnf).conjuncts
    time "atomConflicts" fun _ => hash (Tree.size (atomConflicts #[] atoms))
    time "search" fun _ => runSearch f
  return 0

end Hex.Coverings.Bench

def main (args : List String) : IO UInt32 :=
  match args with
  | "sizes" :: only => do Hex.Coverings.Bench.sizes only; return 0
  | ["once", name, param] => Hex.Coverings.Bench.once name param.toNat!
  | ["once", name, param, count] => Hex.Coverings.Bench.once name param.toNat! count.toNat!
  | ["splitSearch", family, param] => Hex.Coverings.Bench.splitSearch family param.toNat!
  | ["literal", family, param] => Hex.Coverings.Bench.literal family param.toNat!
  | ["split", param] => Hex.Coverings.Bench.splitCoefficient param.toNat!
  | _ => LeanBench.Cli.dispatch args
