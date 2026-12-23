/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexVirtualSubst
import LeanBench

/-!
Compiled quadratic virtual substitution. Each family varies one axis of the
SPEC's Phase-4 table with the others fixed: distinct affine boundaries in the
eliminated variable, distinct quadratic boundaries with a symbolic leading
coefficient, the number of terms of one atom for coefficient extraction, and
the number of distinct polynomials in the certificate checker's sign table.
Further families scale one input of a single operation: literals and
non-literal children of one chain for simplification, polynomials for
`ListPoly.distinct`, a left-deep chain of equations for `Gauss.equations`,
premises of a refutation's inequality sum, guards of a guarded rewrite, pivots
rejected by Gauss elimination's work estimate, the two numeric helpers of
that estimate (`Gauss.words`, `Gauss.capPow`), and atoms sharing a power of the
pivot's root in Gauss substitution.
Two chains grow by one literal per level, exposed only by simplification, a
third alternates connectives, the output of the affine elimination is simplified,
and an `↔` chain is decided closed. A certificate trace replays repeated local
rewrites of one atom of a large formula, one elimination substitutes many
occurrences of a few polynomials, and another substitutes many distinct
quadratics at the radical roots of each other, also through the public
`eliminate`. The Positivstellensatz search's helpers are timed one at a time: the
support of a dense polynomial, monomial enumeration and counting, products of a
pool where few items fit, an exact solve, and the `≠` split scan. Ranking the
coordinates of a block for elimination reads the equations of a formula with many
atoms once. The refutation checker runs a chain of splits over many conjuncts, products repeating one `≠` premise, and a product
with a zero factor. Both producers split a chain of disjunctions beside many conjuncts.
Result checksums traverse the whole output.
-/

namespace Hex.VirtualSubst.Bench

open Hex.RealFormula

private def hashCmp : Cmp → UInt64
  | .eq => 1 | .ne => 2 | .lt => 3 | .le => 4 | .gt => 5 | .ge => 6
private def hashBody : Formula → UInt64
  | .atom p c => mixHash (hash p) (hashCmp c)
  | .tt => 11 | .ff => 12
  | .not p => mixHash 13 (hashBody p)
  | .and p q => mixHash 14 (mixHash (hashBody p) (hashBody q))
  | .or p q => mixHash 15 (mixHash (hashBody p) (hashBody q))
  | .iff p q => mixHash 18 (mixHash (hashBody p) (hashBody q))

instance : Hashable Formula where hash := hashBody
instance : Hashable (ElimResult Formula) where
  hash | .success ψ => hashBody ψ | .declined _ => 0
private def hashTree : Kernel.Tree → UInt64
  | .body φ => mixHash 21 (hashBody φ)
  | .not t => mixHash 22 (hashTree t)
  | .and s t => mixHash 23 (mixHash (hashTree s) (hashTree t))
  | .or s t => mixHash 24 (mixHash (hashTree s) (hashTree t))
  | .iff s t => mixHash 25 (mixHash (hashTree s) (hashTree t))
  | .quant _ t => mixHash 26 (hashTree t)

instance : Hashable Kernel.Tree where hash := hashTree
instance : Hashable Product where
  hash t := mixHash (hash t.factors) (mixHash (hash t.squares) (hash t.weight))
private def hashLeaf : Leaf → UInt64
  | .absurd i => mixHash 31 (hash i)
  | .constant i => mixHash 32 (hash i)
  | .clash i j => mixHash 33 (mixHash (hash i) (hash j))
  | .combine ineqs eqs squares =>
    mixHash 34 (mixHash (hash ineqs) (mixHash (hash eqs) (hash squares)))
  | .psatz terms eqs => mixHash 35 (mixHash (hash terms) (hash eqs))
private def hashRefutation : Refutation → UInt64
  | .leaf rule => mixHash 41 (hashLeaf rule)
  | .branch i l r => mixHash 42 (mixHash (hash i) (mixHash (hashRefutation l) (hashRefutation r)))
  | .elim r => mixHash 43 (hashRefutation r)
  | .swap j r => mixHash 44 (mixHash (hash j) (hashRefutation r))
instance : Hashable Refutation where hash := hashRefutation
instance : Hashable ListPoly.Quadratic where
  hash q := mixHash (hash q.a) (mixHash (hash q.b) (hash q.c))

private def conj : List Formula → Formula
  | [] => .tt
  | p :: ps => .and p (conj ps)

/-- `⋀ᵢ x > (i+1)*y` over coordinates `(y, x)`: `k` distinct affine
boundaries, each with a nonconstant root. -/
def prepAffine (k : Nat) : Formula :=
  conj ((List.range k).map fun (i : Nat) => .atom [([1, 0], -((i : Int) + 1)), ([0, 1], 1)] .gt)

/-- `⋀ᵢ y*x² + x - (i+1) ≥ 0`: `k` distinct quadratic boundaries with the
symbolic leading coefficient `y`, so every atom contributes two quadratic
roots and a linear root. -/
def prepQuadratic (k : Nat) : Formula :=
  conj ((List.range k).map fun (i : Nat) =>
    .atom [([1, 2], 1), ([0, 1], 1), ([0, 0], -((i : Int) + 1))] .ge)

/-- One atom with `k` terms `yⁱ * x^(i mod 3)`, in canonical order. -/
def prepTerms (k : Nat) : ListPoly :=
  MvPoly.Kernel.normalize ((List.range k).map fun i => ([i, i % 3], (1 : Int)))

/-- `⋀ᵢ y > i` and its doubled copy over one coordinate: `k` distinct
polynomials, so the sign table has `3^k` rows. -/
def prepTable (k : Nat) : Formula × Formula :=
  let φ := conj ((List.range k).map fun (i : Nat) => .atom [([1], 1), ([0], -(i : Int))] .gt)
  (φ, .and φ φ)

/-- `⋀ᵢ xⁱ⁺¹ > 0`: `k` literals over distinct polynomials, in increasing
`ListPoly.cmp` order. -/
def prepLiterals (k : Nat) : Formula :=
  conj ((List.range k).map fun (i : Nat) => .atom [([i + 1], 1)] .gt)

/-- `k` distinct polynomials `xⁱ⁺¹`, in increasing `ListPoly.cmp` order, each twice. -/
def prepPolys (k : Nat) : List ListPoly :=
  (List.range k).flatMap fun (i : Nat) => [[([i + 1], 1)], [([i + 1], 1)]]

/-- The left-deep conjunction `((e₀ ∧ e₁) ∧ …) ∧ eₖ₋₁` of the equations `xⁱ⁺¹ = 0`. -/
def prepEquations (k : Nat) : Formula :=
  (List.range k).foldl (fun φ (i : Nat) => .and φ (.atom [([i + 1], 1)] .eq)) .tt

/-- The last coordinate `k` of the block and the conjunction of `x = 0` with `k` copies of
`x > 0`: `k + 1` atoms over one polynomial, one of them an equation, in a block of
`k + 1` coordinates of which only the first occurs. -/
def prepCandidates (k : Nat) : Nat × Formula :=
  (k, conj (.atom [([1], 1)] .eq :: List.replicate k (.atom [([1], 1)] .gt)))

/-- `k` premises `xⁱ⁺¹ > 0` and the combination taking each once. -/
def prepRows (k : Nat) : List Formula × List (Nat × Nat) :=
  ((List.range k).map fun (i : Nat) => .atom [([i + 1], 1)] .gt, (List.range k).map (·, 1))

/-- The `k` guards `xⁱ⁺¹ = 0` and a guard formula with all of them as conjuncts. -/
def prepGuards (k : Nat) : List (ListPoly × ListPoly) × Formula :=
  let ps : List ListPoly := (List.range k).map fun (i : Nat) => [([i + 1], 1)]
  (ps.map (·, []), conj (ps.map (.atom · .eq)))

/-- `2k` non-literal children, each of `k` distinct ones twice. -/
def prepOthers (k : Nat) : List Formula :=
  let cs := (List.range k).map fun (i : Nat) => (.not (.atom [([i + 1], 1)] .eq) : Formula)
  cs ++ cs

/-- `⋀ᵢ x + (i+1) = 0` over one coordinate: `k` linear pivots in `x`. -/
def prepPivots (k : Nat) : Formula :=
  conj ((List.range k).map fun i : Nat => .atom [([1], 1), ([0], ((i + 1 : Nat) : Int))] .eq)

/-- A number of `k + 1` 64-bit words. -/
def prepWords (k : Nat) : Nat := 2 ^ (64 * k)

/-- The capped power `2 ^ k` with cap `2 ^ k`, which saturates only past `k`. -/
def prepPowers (k : Nat) : Nat × Nat := (2 ^ k, k)

/-- `⋀ᵢ x⁸ + (i+1)*y > 0` over coordinates `(y, x)`: `k` atoms of the same degree in `x`. -/
def prepSubstitute (k : Nat) : Formula :=
  conj ((List.range k).map fun i : Nat => .atom [([1, 0], ((i + 1 : Nat) : Int)), ([0, 8], 1)] .gt)

/-- The unit exponent vector of coordinate `j` among `k`. -/
def unitExp (k j : Nat) : List Nat := (List.range k).map fun l => if l = j then 1 else 0

/-- Over `k` coordinates, the equations `x_j = x_(j-1) + 1` for `j = k-1, …, 1`, in
that order, and `k` atoms `x_0^(i+1) + 1 > 0`. -/
def prepBatch (k : Nat) : Formula :=
  conj (((List.range (k - 1)).reverse.map fun j : Nat =>
      .atom [(unitExp k (j + 1), 1), (unitExp k j, -1), (List.replicate k 0, -1)] .eq) ++
    (List.range k).map fun i : Nat =>
      .atom [((i + 1) :: List.replicate (k - 1) 0, 1), (List.replicate k 0, 1)] .gt)

def pivots (φ : Formula) := Gauss.eliminate? 0 0 (fun _ => true) φ
def batch (φ : Formula) :=
  let k := (Formula.polys φ).headD [] |>.headD ([], 0) |>.1.length
  (Gauss.batch k (List.replicate (k - 1) 0) φ).map Formula.nodeCount
def substitute (φ : Formula) := Gauss.substFormula 1 1 [([1], 1), ([0], 1)] φ
def words (v : Nat) := Gauss.words v
def powers (p : Nat × Nat) := Gauss.capPow p.1 2 p.2
/-- `cₖ` for `c₀ = x > 0`, `cᵢ₊₁ = (cᵢ ∧ ⊤) ∨ xⁱ⁺² > 0`: each level's chain is
exposed only by simplifying the conjunction below it. -/
def prepGrowing (k : Nat) : Formula :=
  (List.range k).foldl (fun c (i : Nat) => .or (.and c .tt) (.atom [([i + 2], 1)] .gt))
    (.atom [([1], 1)] .gt)

/-- `prepGrowing` with each new literal before the chain, `xⁱ⁺² > 0 ∨ (cᵢ ∧ ⊤)`. -/
def prepGrowingLeft (k : Nat) : Formula :=
  (List.range k).foldl (fun c (i : Nat) => .or (.atom [([i + 2], 1)] .gt) (.and c .tt))
    (.atom [([1], 1)] .gt)

/-- `cₖ` for `c₀ = x > 0`, `cᵢ₊₁ = cᵢ ∧ xⁱ⁺² > 0` for even `i` and `cᵢ ∨ xⁱ⁺² > 0` for
odd `i`: every level is a chain of the other connective with two children. -/
def prepAlternating (k : Nat) : Formula :=
  (List.range k).foldl (fun c (i : Nat) =>
      if i % 2 = 0 then .and c (.atom [([i + 2], 1)] .gt) else .or c (.atom [([i + 2], 1)] .gt))
    (.atom [([1], 1)] .gt)

/-- The closed tree `tₖ` for `t₀ = 1 > 0`, `tᵢ₊₁ = tᵢ ↔ ±1 > 0`, whose
`↔`-free expansion has `Θ(2ᵏ)` nodes. -/
def prepIffs (k : Nat) : Kernel.Tree :=
  (List.range k).foldl (fun t (i : Nat) => .iff t (.body (.atom [([], if i % 2 = 0 then -1 else 1)] .gt)))
    (.body (.atom [([], 1)] .gt))

def equations (φ : Formula) := (Gauss.equations false φ).length
def candidates (p : Nat × Formula) :=
  Kernel.candidates .existsReal 0 p.1 (List.range (p.1 + 1)) p.2 {}
def rows (p : List Formula × List (Nat × Nat)) := inequalitySum p.1 p.2
def guards (p : List (ListPoly × ListPoly) × Formula) :=
  ((Step.guarded [] [] p.1 []).apply (.and p.2 .tt)).isSome
def others (cs : List Formula) := Simplify.combine true cs
def elim (φ : Formula) := Kernel.elim 1 φ
def table (p : Formula × Formula) := signEquiv p.1 p.2 (3 ^ 20)
def points (φ : Formula) := (testPoints 1 φ).length
def coefficients (p : ListPoly) := ListPoly.quadratic 1 p
def literals (φ : Formula) := Formula.simplify φ
def distinct (ps : List ListPoly) := (ListPoly.distinct ps).length
def growing (φ : Formula) := Formula.simplify φ
def growingLeft (φ : Formula) := Formula.simplify φ
def alternating (φ : Formula) := Formula.simplify φ
def prepElimOut (k : Nat) : Formula :=
  match Kernel.elimCore 1 (Formula.normalizeAtoms (prepAffine k)) {} with | .success ψ => ψ | _ => .tt
def elimOut (φ : Formula) := Formula.simplify φ
def iffs (t : Kernel.Tree) := Kernel.decideTree t

/- Cost model: `k` affine atoms give `2k + 1` test points (`−∞`, and a root
and its right interval per atom), and each point substitutes into all `k` atoms
with constant-size polynomials: `Θ(k²)` work and output. -/
setup_benchmark elim k => k * k with prep := prepAffine
  where {
    paramSchedule := .custom #[8, 16, 32, 64, 128]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: generating the test points of `k` quadratic atoms deduplicates
the atom list by hash-set membership (`dedupImpl`, the compiled form of `dedup`)
and computes a constant number of points per atom: expected `Θ(k)`. -/
setup_benchmark points k => k with prep := prepQuadratic
  where {
    paramSchedule := .custom #[16, 32, 64, 128, 256]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: coefficient extraction filters the `k` terms three times and
normalizes each already ordered selection: `Θ(k)`. -/
setup_benchmark coefficients k => k with prep := prepTerms
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: each of the `3^k` rows evaluates the conjunctions left to
right, stopping at the first false atom; a row's first atom is false in two
thirds of the rows, so an expected constant number of atoms is evaluated per
row, and each sign is read from the row array at the atom's position
(`Indexed`), which the enumeration updates in place in amortized constant
time per row (`rowsFrom`): `Θ(3^k)`. -/
setup_benchmark table k => 3 ^ k with prep := prepTable
  where {
    paramSchedule := .custom #[5, 6, 7, 8, 9]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: simplifying a conjunction of `k` literals normalizes each atom
and merges it into the literal table along one path of a balanced tree
(`combineImpl`), then sorts the entries by position: `Θ(k log k)`. Increasing
polynomials are the unbalanced `Lits` tree's worst case, a path of length `k`. -/
setup_benchmark literals k => k * Nat.log2 (k + 1) with prep := prepLiterals
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: `2k` insertions into a balanced search tree of at most `k`
polynomials (`distinctImpl`): `Θ(k log k)`. Increasing polynomials are the
unbalanced `Tree`'s worst case. -/
setup_benchmark distinct k => k * Nat.log2 (k + 1) with prep := prepPolys
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: one visit per node of the chain (`equationsOnto`): `Θ(k)`. -/
setup_benchmark equations k => k with prep := prepEquations
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: ranking the `k + 1` coordinates of the block reads the restricting
equations of the formula's `k + 1` atoms once (`Gauss.equations`, `Θ(k)`), not once per
coordinate ranked and candidate tested, which would be `Θ(k²)`. The atoms share one
polynomial, whose exponent vector is shorter than the block, so for `k > 0` every pivot
test misses and every candidate reaches the point bound, each in `O(1)`; sorting the
ranks is `Θ(k log k)`. -/
setup_benchmark candidates k => k * Nat.log2 (k + 1) with prep := prepCandidates
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: `k` premise lookups in an array, then balanced merging of `k`
one-term rows over distinct monomials: `Θ(k log k)`. -/
setup_benchmark rows k => k * Nat.log2 (k + 1) with prep := prepRows
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: indexing the guard's `k` equations in a hash set, then one
expected-constant lookup per guard (`guardsInImpl`): expected `Θ(k)`. The guards
hold and the rewrite target `true` has no atom, so the step fails after the guard
test in constant time; the result is always `false`. -/
setup_benchmark guards k => k with prep := prepGuards
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: one hash-set lookup per child for repeats (`collectImpl`), then
joining the `k` kept children: expected `Θ(k)`. -/
setup_benchmark others k => k with prep := prepOthers
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: the `k` pivots of `eliminate?` with work cap `0`, each rejected by
its work estimate. The pivot-independent exponent data is computed once in
`Θ(k)` (`rowExps`), and each estimate stops at its first row, which already
passes the cap (`workOf`): `Θ(k)`. -/
setup_benchmark pivots k => k with prep := prepPivots
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: one `Nat.log2` of a `k`-word number (`wordsImpl`), which reads the
limb count and the top limb: `Θ(1)`. `Nat.log2` is the runtime's `lean_nat_log2`
(`Init/Data/Nat/Log2.lean`, `lean.h`); in the toolchain's `libleanshared.so` it loops at
most 63 times on a small value and calls `lean::mpz::log2` on a big one, which is
`mpz_sizeinbase(·, 2) - 1`, the limb count and the top limb's leading zeros. -/
setup_benchmark words _k => 1 with prep := prepWords
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: `O(log k)` squaring steps (`capPowSq`), each a division of the
`k + 1`-bit cap by the partial power and, below the cap, a multiplication, on
operands whose sizes double up to `k + 1` bits (at most 257 words here). The
steps are dominated by the last ones. An upper bound from the source, not a fit:
`Gauss.capPowSq` (`HexVirtualSubst/Gauss.lean`) makes `O(log k)` steps, each one division
`cap / s` and at most two multiplications of `Nat`s of at most `k + 1` bits, and each such GMP
operation costs at most schoolbook `O(k²)` bit operations, so the last steps bound the sum by
`O(k²)`; GMP's subquadratic algorithms do better, and a faster reading satisfies the bound.
The sequential loop it replaces made `k` such steps. -/
setup_benchmark powers k => k * k with prep := prepPowers
  where {
    paramSchedule := .custom #[1024, 2048, 4096, 8192, 16384]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: eliminating `x_(k-1), …, x_1` from `prepBatch k`, each step the first
equation. The first step bounds the atoms in `x_0` (`Gauss.top`, `Θ(k)` each over
exponent vectors of length `k`), and every later step keeps them unread; each step
substitutes into the one equation it eliminates and visits and rebuilds the `Θ(k)`
formula nodes: `Θ(k²)`. Reading every atom's degree at every step, as `substKeep`
does, is `Θ(k³)`. -/
setup_benchmark batch k => k * k with prep := prepBatch
  where {
    paramSchedule := .custom #[32, 64, 128, 256, 512]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: `x := -(y + 1)` in `k` atoms of degree 8 in `x`. The power `(-(y + 1))⁸`
and the powers it is squared from are computed once for the pivot (`powTable`); each
atom then multiplies one monomial by it and merges two rows: `Θ(k)`. -/
setup_benchmark substitute k => k with prep := prepSubstitute
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: simplifying each level returns its chain pending, and the parent
merges the new literal into it (`goImpl`): one expected-constant index update and
one `O(log k)` ordered insertion per level, `Θ(k log k)`. -/
setup_benchmark growing k => k * Nat.log2 (k + 1) with prep := prepGrowing
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: `growing` with each literal inserted at the front of the pending
chain: `Θ(k log k)`. -/
setup_benchmark growingLeft k => k * Nat.log2 (k + 1) with prep := prepGrowingLeft
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: each level writes out the chain below it as one child, its hash computed
from those of its two children, and adds it with one expected-constant hash lookup:
expected `Θ(k)`. -/
setup_benchmark alternating k => k with prep := prepAlternating
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: one visit per tree node, each node's formula built once and shared
by both uses under `↔`, its closed value computed from its children's
(`decideTreeImpl`): `Θ(k)`. -/
setup_benchmark iffs k => k with prep := prepIffs
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: `elim`'s output on the `elim` input, a chain of the `k` substituted atoms
for each of the `k` right-interval test points (the others fold to `false`): `Θ(k²)`
nodes, each child visited a bounded number of times: `Θ(k²)`. -/
setup_benchmark elimOut k => k * k with prep := prepElimOut
  where {
    paramSchedule := .custom #[4, 8, 16, 32]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- `x₀ > 0 ∧ c`, where `c` is a chain of `k` further atoms, with `k`. -/
def prepReplay (k : Nat) : Nat × Formula :=
  (k, .and (.atom [([1], 1)] .gt)
    ((List.range k).foldl (fun c (i : Nat) => .and (.atom [([1], 1), ([], ((i + 1 : Nat) : Int))] .gt) c) .tt))
/-- Replay `k` fold steps at the first conjunct. -/
def replay (p : Nat × Formula) := (applyTrace {} (List.replicate p.1 (.fold [0])) p.2).isSome

/- Cost model: the trace is built in `Θ(k)`; the formula's `Θ(k)` nodes and
terms are counted once; each step
rewrites one atom at depth one and adjusts the counts by the replaced and
replacing atoms (`applyTraceImpl`): `Θ(k)`. -/
setup_benchmark replay k => k with prep := prepReplay
  where {
    paramSchedule := .custom #[256, 512, 1024, 2048, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- `k` affine atoms over four distinct polynomials `x - (j+1)*y`, `j = i % 4`,
with comparisons cycling through `>`, `≥`, `<`, `≤`. -/
def prepRepeated (k : Nat) : Formula :=
  conj ((List.range k).map fun (i : Nat) =>
    .atom [([1, 0], -(((i % 4 : Nat) : Int) + 1)), ([0, 1], 1)]
      ([Cmp.gt, .ge, .lt, .le].getD (i / 4 % 4) .gt))
def repeated (φ : Formula) := Kernel.elim 1 φ

/- Cost model: `min k 4` distinct boundaries give at most nine test points; at
each, the sign of each distinct polynomial is computed once and each of the `k`
occurrences reads it and builds its comparison (`disjunctsImpl`): `Θ(k)`. -/
setup_benchmark repeated k => k with prep := prepRepeated
  where {
    paramSchedule := .custom #[64, 128, 256, 512, 1024]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- `k` distinct quadratics `(x₀ + i + 1)·x₁² + (x₀ + 2i + 3)·x₁ + x₀² − i − 1`, all
with a symbolic leading coefficient. -/
def prepRoots (k : Nat) : Formula :=
  conj ((List.range k).map fun (i : Nat) =>
    let i : Int := i
    .atom (MvPoly.Kernel.normalize
        [([2, 0], 1), ([1, 2], 1), ([1, 1], 1), ([0, 2], i + 1), ([0, 1], 2 * i + 3), ([0, 0], -(i + 1))])
      ([Cmp.gt, .ge, .lt, .le].getD (i.toNat % 4) .gt))
def roots (φ : Formula) : List Formula :=
  match Kernel.disjuncts 1 φ { maxNodes := 1000000000, maxTerms := 1000000000 }
      (Kernel.elimSet 1 φ) 0 0 with
  | .success ds => ds
  | .declined _ => []

/- Cost model: each atom gives up to six test points, its three finite roots (two
radical, one linear) and the three intervals right of them, so
`Θ(k)` points carry `k` distinct signs each: `Θ(k²)` sign computations over
polynomials of bounded size, and `Θ(k)` disjuncts of size `Θ(k)` for the
result hash to walk. The model counts operations: the output holds between `151k²` and `166k²`
nodes for `k = 8, …, 128`, while the time per node grows with the output's working set, which
the count does not price; see the performance report. -/
setup_benchmark roots k => k * k with prep := prepRoots
  where {
    paramSchedule := .custom #[1, 2, 4, 8, 16, 32, 64, 128]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- The `roots` output on the `roots` input, computed once as preparation. -/
def prepRootsOutput (k : Nat) : List Formula := roots (prepRoots k)
/-- The result hash of a `roots` output, the walk that `roots` ends with. -/
def rootsHash (ds : List Formula) : UInt64 := hash ds

/- Cost model: one visit per node of the precomputed `roots` output, which holds between `151k²`
and `166k²` nodes: `Θ(k²)`. The output stays resident across calls, so this is the same walk
over the same working set as the end of `roots`, without the sign computations or allocation. -/
setup_benchmark rootsHash k => k * k with prep := prepRootsOutput
  where {
    paramSchedule := .custom #[1, 2, 4, 8, 16, 32, 64, 128]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

def publicElim (φ : Formula) := eliminate 1 φ

/- Cost model: the public `eliminate` on the `roots` input, which substitutes
every test point without budgets and folds the disjunction: `Θ(k²)` signs and
an output of size `Θ(k²)`, an operation count as for `roots`. -/
setup_benchmark publicElim k => k * k with prep := prepRoots
  where {
    paramSchedule := .custom #[1, 2, 4, 8, 16, 32, 64, 128]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- `k` terms in `k` coordinates, every exponent nonzero: `x₀⋯xₖ₋₁ · xᵢ` for each `i`. -/
def prepSupport (k : Nat) : ListPoly :=
  MvPoly.Kernel.normalize ((List.range k).map fun i =>
    ((List.range k).map fun j => if j = i then 2 else 1, (1 : Int)))
def psatzSupport (p : ListPoly) := Psatz.support p

/- Cost model: one pass over the `k²` exponent entries. -/
setup_benchmark psatzSupport k => k * k with prep := prepSupport
  where {
    paramSchedule := .custom #[4, 16, 64, 128, 256]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

def psatzMonomials (k : Nat) := Psatz.monomials k 1

/- Cost model: `k + 1` exponent lists of length `k`, `Θ(k²)`. -/
setup_benchmark psatzMonomials k => k * k
  where {
    paramSchedule := .custom #[1, 4, 16, 64, 256, 1024]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

def psatzCount (k : Nat) := Psatz.monomialCount 1 k (10 ^ 12)

/- Cost model: `(1 + k choose k) = k + 1` in one step. -/
setup_benchmark psatzCount _k => 1
  where {
    paramSchedule := .custom #[1, 16, 256, 4096, 65536]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- `k` items, one of degree one and the rest of degree three, for products of degree at most
four: only the first item extends. -/
def prepItems (k : Nat) : List (ListPoly × Nat) :=
  (List.range k).map fun (i : Nat) => let d := if i = 0 then 1 else 3; ([([d], (i : Int) + 1)], d)
def psatzProducts (ps : List (ListPoly × Nat)) :=
  let items := (ps.zipIdx.map fun ((p, d), i) =>
    ({ poly := p, deg := d, strict := true, source := .inl i } : Psatz.Item)).toArray
  Psatz.products items 3 4 1000000

/- Cost model: building the `k` items and, past 32 of them, their minimum tree, then `Θ(k)`
products, each extension found through the tree in `O(log k)`: `Θ(k log k)`. -/
setup_benchmark psatzProducts k => k * Nat.log2 (k + 1) with prep := prepItems
  where {
    paramSchedule := .custom #[4, 16, 64, 256, 1024]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- The identity system on `k` of `4k` rows, each column one unit entry. -/
def prepSystem (k : Nat) : Array (List (Nat × Int)) × Array Int :=
  ((List.range k).toArray.map fun j => [(4 * j, 1)],
    (List.range (4 * k)).toArray.map fun i => if i % 4 = 0 then 1 else 0)
def psatzSolve (p : Array (List (Nat × Int)) × Array Int) :=
  Id.run (Psatz.solveExact (fun _ => pure ()) p.2.size p.1 p.2 (List.range p.1.size).toArray)

/- Cost model: `k` rows of `k + 1` entries, each pivot updating no other row: `Θ(k²)`. -/
setup_benchmark psatzSolve k => k * k with prep := prepSystem
  where {
    paramSchedule := .custom #[2, 8, 32, 128, 256]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- `k` conjuncts `x² + i + 1 ≠ 0`. -/
def prepNe (k : Nat) : List Formula :=
  (List.range k).map fun (i : Nat) => .atom [([2], 1), ([0], (i : Int) + 1)] .ne
def psatzSplit (cs : List Formula) := Psatz.splitNe cs

/- Cost model: the scan stops at the fourth conjunct: `Θ(1)`. -/
setup_benchmark psatzSplit _k => 1 with prep := prepNe
  where {
    paramSchedule := .custom #[1, 4, 64, 1024, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- `k` conjuncts `1 ≠ 0` and `false`, and the chain of `k` splits that closes each left case
by its failing constant and the last case by `false`. -/
def prepChain (k : Nat) : List Formula × Refutation :=
  (List.replicate k (.atom [([0], 1)] .ne) ++ [.ff],
    (List.range k).foldr (fun i r => .branch i (.leaf (.constant i)) r) (.leaf (.absurd k)))
def refuteChain (p : List Formula × Refutation) := Kernel.refute {} 0 p.1 p.2

/- Cost model: above 32 refutation nodes (`k ≥ 16`), each split reads and replaces one conjunct
of a balanced sequence and each leaf reads one, `O(log k)`: `Θ(k log k)`. -/
setup_benchmark refuteChain k => k * Nat.log2 (k + 1) with prep := prepChain
  where {
    paramSchedule := .custom #[4, 64, 1024, 4096, 16384]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- The premise `p ≠ 0` for a polynomial `p` of eight terms, and `k` products of it alone. -/
def prepNeProducts (k : Nat) : List Formula × List Product :=
  ([.atom ((List.range 8).map fun (i : Nat) => ([i], (i : Int) + 1)) .ne],
    List.replicate k ⟨[0], [], 1⟩)
def neProducts (p : List Formula × List Product) := productSum p.1 p.2

/- Cost model: above four products the square is computed once; each product copies it and the
`k` values are merged in balanced rounds of equal rows: `Θ(k)`. -/
setup_benchmark neProducts k => k with prep := prepNeProducts
  where {
    paramSchedule := .custom #[1, 4, 16, 256, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- The zero polynomial followed by `k` factors `x + 1`. -/
def prepZeroFactor (k : Nat) : List ListPoly := [] :: List.replicate k [([1], 1), ([0], 1)]
def prodZero (ps : List ListPoly) := prodList ps

/- Cost model: the scan for a zero factor stops at the first one: `Θ(1)`. A regression
guard for that short circuit, not evidence about the product's cost. -/
setup_benchmark prodZero _k => 1 with prep := prepZeroFactor
  where {
    paramSchedule := .custom #[1, 4, 64, 1024, 16384]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- `k` conjuncts `1 > 0` and a chain of `k` disjunctions `1 < 0 ∨ …` ending in `false`. -/
def prepOrChain (k : Nat) : List Formula :=
  List.replicate k (.atom [([0], 1)] .gt) ++
    [(List.range k).foldr (fun _ φ => .or (.atom [([0], 1)] .lt) φ) .ff]
/-- The reference producer on `cs`, at arity zero. -/
def produceChain (cs : List Formula) := produceRefute {} 0 cs 1000000

/- Cost model: above 16 conjuncts (`k ≥ 16`), each split finds the disjunction and each leaf its
failing constant in the tags at the root, and a split replaces one conjunct of a balanced
sequence, `O(log k)`: `Θ(k log k)`. -/
setup_benchmark produceChain k => k * Nat.log2 (k + 1) with prep := prepOrChain
  where {
    paramSchedule := .custom #[1, 4, 64, 512, 2048]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- The Positivstellensatz producer on `cs`, at arity zero. -/
def psatzChain (cs : List Formula) := (Psatz.produce 0 cs).toOption

/- Cost model: as for `produceChain`, a disjunction or a failing constant at the root of every
node: `Θ(k log k)`. -/
setup_benchmark psatzChain k => k * Nat.log2 (k + 1) with prep := prepOrChain
  where {
    paramSchedule := .custom #[1, 4, 64, 512, 2048]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- The exponent vector of `xⱼ ^ e` among `k` coordinates. -/
def powExp (k j e : Nat) : List Nat := (List.range k).map fun l => if l = j then e else 0

/-- Over `k` coordinates, the chain `0 < x₀ < x₁ < ⋯ < xₖ₋₁ < 1`: `k + 1` affine atoms, each
coordinate in at most two of them. -/
def prepChainVars (k : Nat) : Formula :=
  conj ([.atom [(powExp k 0 1, 1)] .gt] ++
    ((List.range (k - 1)).map fun j : Nat =>
      .atom (MvPoly.Kernel.normalize [(powExp k (j + 1) 1, 1), (powExp k j 1, -1)]) .gt) ++
    [.atom (MvPoly.Kernel.normalize [(powExp k (k - 1) 1, -1), (List.replicate k 0, 1)]) .gt])

/-- Over `k` coordinates, the independent quadratic blocks `xⱼ² < j + 1`. -/
def prepBlocks (k : Nat) : Formula :=
  conj ((List.range k).map fun j : Nat =>
    .atom [(powExp k j 2, 1), (List.replicate k 0, -((j : Int) + 1))] .lt)

/-- The `k` existential quantifiers of a sentence over `prepChainVars k` or `prepBlocks k`. -/
def existsPrefix (φ : Formula) : List Quantifier :=
  List.replicate ((Formula.polys φ).headD [] |>.headD ([], 0) |>.1.length) .existsReal

private def outcome : Kernel.Outcome → Option Formula
  | .success ψ => some ψ
  | .residual .. => none

def qeChain (φ : Formula) := outcome (Kernel.qe 0 (existsPrefix φ) φ)
def qeInner (φ : Formula) := outcome (Kernel.qe 0 (existsPrefix φ) φ { reorder := false })
def qeBlocks (φ : Formula) := outcome (Kernel.qe 0 (existsPrefix φ) φ)
/-- The reflection route: eliminate the whole prefix in the kernel and evaluate. -/
def decideReflect (φ : Formula) := Kernel.decide? (existsPrefix φ) φ
/-- The certificate route: produce one proposal per quantifier and check them. -/
def decideCertified (φ : Formula) :=
  let qs := existsPrefix φ
  (produce 0 qs φ).bind fun cert => Kernel.decideCert qs φ cert

instance : Hashable Quantifier where
  hash | .existsReal => 51 | .forallReal => 52
/-- Produced proposals carry empty traces here; the output identifies them. -/
instance : Hashable Proposal where hash p := mixHash 53 (hash p.output)

/-- The chain sentence with its produced certificate. -/
def prepCert (k : Nat) : List Quantifier × Formula × List Proposal :=
  let φ := prepChainVars k
  let qs := existsPrefix φ
  (qs, φ, (produce 0 qs φ).getD [])
def decideCert (p : List Quantifier × Formula × List Proposal) := Kernel.decideCert p.1 p.2.1 p.2.2

/-- `prepOrChain k` as one conjunction over one coordinate, with the conjuncts its refutation
reads. -/
def prepRefuteClaim (k : Nat) : Formula × List Formula :=
  let φ := conj (prepOrChain k)
  (φ, expand [nnf true φ])
/-- `prepRefuteClaim` with the reference producer's refutation. -/
def prepRefuteCert (k : Nat) : Formula × Refutation :=
  let (φ, cs) := prepRefuteClaim k
  (φ, (produceRefute {} 1 cs).getD (.leaf (.absurd 0)))
def checkRefuteChain (p : Formula × Refutation) := Kernel.checkRefute 0 p.1 p.2
/-- The same refutation as a proof of `∀ x, ¬ φ`. -/
def proveForallChain (p : Formula × Refutation) := Kernel.proveForall 1 (.not p.1) p.2
/-- Refutation by the reference producer, then the checker. -/
def refuteProduced (p : Formula × List Formula) :=
  match produceRefute {} 1 p.2 with
  | some r => Kernel.checkRefute 0 p.1 r
  | none => false
/-- Refutation by the Positivstellensatz producer, then the checker. -/
def refutePsatz (p : Formula × List Formula) :=
  match Psatz.produce 1 p.2 with
  | .ok r => Kernel.checkRefute 0 p.1 r
  | .error _ => false

/-- Over `k` coordinates, the unsatisfiable chain `0 < x₀ < x₁ < ⋯ < xₖ₋₁ < 0`, as its
conjuncts. -/
def prepUnsatChain (k : Nat) : Nat × List Formula :=
  (k, [.atom [(powExp k 0 1, 1)] .gt] ++
    ((List.range (k - 1)).map fun j : Nat =>
      .atom (MvPoly.Kernel.normalize [(powExp k (j + 1) 1, 1), (powExp k j 1, -1)]) .gt) ++
    [.atom [(powExp k (k - 1) 1, 1)] .lt])
/-- The reference producer on the chain, at arity `k`. -/
def produceRefuteChain (p : Nat × List Formula) := produceRefute {} p.1 p.2

/-- Over `(y, x)`: `x² + yᵏ = 0 ∧ x + yᵏ = 0`, whose linear pivot has a root of degree `k` in
`y`. -/
def prepParamDegree (k : Nat) : Formula :=
  .and (.atom [([k, 0], 1), ([0, 2], 1)] .eq) (.atom [([k, 0], 1), ([0, 1], 1)] .eq)
/-- Over `(y, x)`: `xᵏ⁺³ + y > 0`, of degree above two in `x` and no pivot. -/
def prepRefusal (k : Nat) : Formula := .atom [([1, 0], 1), ([0, k + 3], 1)] .gt
def paramDegree (φ : Formula) := Kernel.elim 1 φ
def refusal (φ : Formula) := Kernel.elim 1 φ

/-- Over one coordinate, `c·x² + x - c > 0 ∧ x - c < 0` for the `k`-bit `c = 2ᵏ⁻¹ + 1`. -/
def prepBits (k : Nat) : Formula :=
  let c : Int := 2 ^ (k - 1) + 1
  .and (.atom [([2], c), ([1], 1), ([0], -c)] .gt) (.atom [([1], 1), ([0], -c)] .lt)
def bits (φ : Formula) := Kernel.elim 0 φ

/-- Over `k + 1` coordinates, `x - y₀ > 0 ∧ x + y₀ - 1 < 0`, `x` the last: the other `k - 1`
parameters occur nowhere. -/
def prepArity (k : Nat) : Nat × Formula :=
  let x := powExp (k + 1) k 1
  let y := powExp (k + 1) 0 1
  (k, .and (.atom [(x, 1), (y, -1)] .gt)
    (.atom [(x, 1), (y, 1), (List.replicate (k + 1) 0, -1)] .lt))
def arity (p : Nat × Formula) := Kernel.elim p.1 p.2

/-- Over `(y, x)`, with the dense `p = 1 + y + ⋯ + yᵏ⁻¹`: `p·x² + x - p > 0 ∧ x - p < 0`. -/
def prepDense (k : Nat) : Formula :=
  let p : List (Nat × Int) := (List.range k).map (·, 1)
  .and (.atom (MvPoly.Kernel.normalize
      (p.map (fun (i, c) => ([i, 2], c)) ++ [([0, 1], 1)] ++ p.map (fun (i, c) => ([i, 0], -c)))) .gt)
    (.atom (MvPoly.Kernel.normalize ([([0, 1], 1)] ++ p.map (fun (i, c) => ([i, 0], -c)))) .lt)
def dense (φ : Formula) := Kernel.elim 1 φ

/-! The arithmetic axis splits into normalization and polynomial replay. For each of the
`bits`, `arity` and `dense` ladders, `…Normalize` normalizes the polynomials of the input and of
the substituted disjuncts (`Kernel.disjuncts`, before the output folds them) from a non-canonical form, each
written twice in reverse order, so every term is sorted and merged with its copy; `…Replay` checks the exact output as a proposal
(`Kernel.checkElim`), which replays the elimination and compares. -/

/-- The elimination output of a ladder input, or `true` when it declines. -/
def elimOutput (n : Nat) (φ : Formula) : Formula :=
  match Kernel.elim n φ with
  | .success ψ => ψ
  | .declined _ => .tt
/-- Each polynomial of `φ` and of the substituted disjuncts of eliminating coordinate `n` from
`φ`, written twice in reverse canonical order. -/
def unnormalized (n : Nat) (φ : Formula) : List ListPoly :=
  let ds := match Kernel.disjuncts n φ { maxNodes := 1000000000, maxTerms := 1000000000 }
      (Kernel.elimSet n φ) 0 0 with
    | .success ds => ds
    | .declined _ => []
  (Formula.polys φ ++ ds.flatMap Formula.polys).map fun p => (p ++ p).reverse
def normalizeAll (ps : List ListPoly) : List ListPoly := ps.map MvPoly.Kernel.normalize
/-- The input at arity `n + 1` with its exact output. -/
def replayInput (n : Nat) (φ : Formula) : Nat × Formula × Formula := (n, φ, elimOutput n φ)
def replayCheck (p : Nat × Formula × Formula) : Bool :=
  Kernel.checkElim .existsReal p.1 p.2.1 { output := p.2.2 }

def prepBitsNormalize (k : Nat) := unnormalized 0 (prepBits k)
def bitsNormalize (ps : List ListPoly) := normalizeAll ps
/- Cost model: the two input polynomials, a bounded number of terms with coefficients of
`O(k)` bits (the substituted disjuncts are constants and fold away); sorting compares exponent vectors of bounded length, and merging adds each
coefficient of `O(k)` bits to its copy, one `O(k)`-bit addition per term: `Θ(k)`. -/
setup_benchmark bitsNormalize k => k with prep := prepBitsNormalize
  where {
    paramSchedule := .custom #[1024, 4096, 16384, 65536]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

def prepBitsReplay (k : Nat) := replayInput 0 (prepBits k)
def bitsReplay (p : Nat × Formula × Formula) := replayCheck p
/- Cost model: the replay recomputes `bits`' elimination, an upper bound of `O(k²)` bit
operations as for `bits`, and compares a bounded output with `O(k)`-bit coefficients:
`O(k²)`; faster satisfies it. -/
setup_benchmark bitsReplay k => k * k with prep := prepBitsReplay
  where {
    paramSchedule := .custom #[1024, 4096, 16384, 65536]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

def prepArityNormalize (k : Nat) := unnormalized (prepArity k).1 (prepArity k).2
def arityNormalize (ps : List ListPoly) := normalizeAll ps
/- Cost model: a bounded number of polynomials of a bounded number of terms whose exponent
vectors have length `k + 1` or `k`; sorting and merging compare a bounded number of pairs of vectors,
each `O(k)`, and add small coefficients: `Θ(k)`. -/
setup_benchmark arityNormalize k => k with prep := prepArityNormalize
  where {
    paramSchedule := .custom #[16, 64, 256, 1024, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

def prepArityReplay (k : Nat) := replayInput (prepArity k).1 (prepArity k).2
def arityReplay (p : Nat × Formula × Formula) := replayCheck p
/- Cost model: the replay recomputes `arity`'s elimination, `Θ(k)`, and compares a bounded
output over exponent vectors of length `k`, `Θ(k)`: `Θ(k)`. -/
setup_benchmark arityReplay k => k with prep := prepArityReplay
  where {
    paramSchedule := .custom #[16, 64, 256, 1024, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

def prepDenseNormalize (k : Nat) := unnormalized 1 (prepDense k)
def denseNormalize (ps : List ListPoly) := normalizeAll ps
/- Cost model: a bounded number of polynomials over `y` holding `Θ(k)` terms in all (as the
`dense` output, see the performance report); the merge sort of each doubled term list makes `O(T log T)` comparisons of
exponent vectors of length one, and each merge adds two coefficients of `O(log k)` bits,
which the model prices at unit cost: `Θ(k log k)`. -/
setup_benchmark denseNormalize k => k * Nat.log2 (k + 1) with prep := prepDenseNormalize
  where {
    paramSchedule := .custom #[4, 16, 64, 256]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

def prepDenseReplay (k : Nat) := replayInput 1 (prepDense k)
def denseReplay (p : Nat × Formula × Formula) := replayCheck p
/- Cost model: the replay recomputes `dense`'s elimination, `Θ(k²)` term products with the
same unpriced coefficient growth as `dense`, and compares the `Θ(k)`-term output: `Θ(k²)`. -/
setup_benchmark denseReplay k => k * k with prep := prepDenseReplay
  where {
    paramSchedule := .custom #[4, 16, 64, 256]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- The `dense` input with its elimination output, computed and kept as `denseReplay`'s
preparation does. -/
def prepDenseAfterElim (k : Nat) : Formula × Formula := (prepDense k, elimOutput 1 (prepDense k))
def denseAfterElim (p : Formula × Formula) := Kernel.elim 1 p.1
/- Cost model: `dense`'s elimination, `Θ(k²)` term products as for `dense`, after a preparation
that has already run it once: the same-work control of `denseReplay`. -/
setup_benchmark denseAfterElim k => k * k with prep := prepDenseAfterElim
  where {
    paramSchedule := .custom #[4, 16, 64, 256]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- `⋀ᵢ (x - (i+1))² > 0` over one coordinate: `k` quadratics, each with a double root. -/
def prepDoubleRoots (k : Nat) : Formula :=
  conj ((List.range k).map fun i : Nat =>
    let r : Int := i + 1
    .atom [([2], 1), ([1], -2 * r), ([0], r * r)] .gt)
def doubleRoots (φ : Formula) := Kernel.elim 0 φ

/- Cost model: `produceRefute` on `prepUnsatChain k` eliminates one coordinate per step as
`qeChain` does, ranking the candidates through `Kernel.candidates`, whose `feasible` filter over
the `b + 1` coordinates and `Θ(b)` polynomials of arity `b` costs `Θ(b³)` per step, then closes
the constant conjuncts: `Θ(k⁴)`. `produceRefute` still filters every candidate, unlike
`Kernel.qe` since #12321; #12295 tracks the lazy test there. -/
setup_benchmark produceRefuteChain k => k ^ 4 with prep := prepUnsatChain
  where {
    paramSchedule := .custom #[4, 8, 16, 32, 64]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: `Kernel.qe` over the `k` quantifiers of `prepChainVars k`, ranking each
step's coordinates (`Budget.reorder`). A step with `b` coordinates left validates and
normalizes the `Θ(b)` atoms over exponent vectors of length `b`, `Θ(b²)`; collects their
distinct polynomials (`ListPoly.distinct`, `O(b log b)` calls of `ListPoly.cmp`, each reading
at most the `b` entries of an exponent vector: `O(b² log b)`) and their degrees, `Θ(b²)`; ranks
the `b + 1` candidates (`Order.orderBy`) and tests their feasibility only as the loop reaches
them (`elimPlanned`). The first ranked candidate succeeds here, so one `feasible` test
exchanges the coordinate into each of the `Θ(b)` distinct polynomials (`ListPoly.swap`,
`Θ(b)` each) for `pointBoundOf`: `Θ(b²)`; then one coordinate, at most two atoms of which hold
it, is eliminated into `O(1)` test points over the `Θ(b)` atoms: `Θ(b²)`. The output after
each step is again a chain, two nodes shorter. Summed over `b ≤ k`: `O(k³ log k)`, from
`ListPoly.distinct`, over a `Θ(k³)` remainder. Before #12321 `feasible` filtered every
candidate, `Θ(b³)` per step and `Θ(k⁴)` in all; see the performance report. -/
setup_benchmark qeChain k => k ^ 3 * Nat.log2 (k + 1) with prep := prepChainVars
  where {
    paramSchedule := .custom #[4, 8, 16, 32, 64]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: `qeChain` without the ranking (`reorder := false`), so each step eliminates
the innermost coordinate: `Θ(b²)` per step as there, `Θ(k³)` in all. -/
setup_benchmark qeInner k => k ^ 3 with prep := prepChainVars
  where {
    paramSchedule := .custom #[4, 8, 16, 32, 64]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: as `qeChain`, on `k` independent quadratic atoms `xⱼ² < j + 1`, one per
coordinate: each step's distinct polynomials `O(b² log b)`, one `feasible` test for the first
ranked candidate over `Θ(b)` polynomials of arity `b`, `Θ(b²)`, and the elimination of one atom
into `O(1)` points over the other `Θ(b)` atoms, `Θ(b²)`: `O(k³ log k)`. -/
setup_benchmark qeBlocks k => k ^ 3 * Nat.log2 (k + 1) with prep := prepBlocks
  where {
    paramSchedule := .custom #[4, 8, 16, 32, 64]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: `Kernel.decide?` runs `qeChain`'s ranked elimination and evaluates the closed
result: `O(k³ log k)`. Compared with `decideCertified` on the same inputs (both `Option Bool`). -/
setup_benchmark decideReflect k => k ^ 3 * Nat.log2 (k + 1) with prep := prepChainVars
  where {
    paramSchedule := .custom #[4, 8, 16, 32, 64]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: `produce` eliminates innermost first without ranking, simplifies each output and
replays it once (`checkElim`), and `Kernel.decideCert` replays each of the `k` proposals once
more: a bounded number of unranked eliminations per step, each `Θ(b²)` as in `qeInner`, and an
equality test of the `Θ(b)`-node proposal. The simplification deduplicates each node's `O(b)`
children (`Formula.dedup`) by `O(b log b)` comparisons, each of atoms whose exponent vectors
have length up to `b`, so `O(b)`: `O(b² log b)` a step. In all `O(k³ log k)`. -/
setup_benchmark decideCertified k => k ^ 3 * Nat.log2 (k + 1) with prep := prepChainVars
  where {
    paramSchedule := .custom #[4, 8, 16, 32, 64]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: the checker alone on the produced certificate: validity of the matrix,
`Θ(k²)`, then per step one unranked elimination, the empty trace and an equality test of
`Θ(b)` atoms of arity `b`: `Θ(b²)`, `Θ(k³)` in all. -/
setup_benchmark decideCert k => k ^ 3 with prep := prepCert
  where {
    paramSchedule := .custom #[4, 8, 16, 32, 64]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: `Kernel.checkRefute` end to end on the conjunction of `prepOrChain k` with the
reference producer's certificate, which is two nodes at every `k`: an exact `elim` and one
leaf. Validity, `nnf` and `expand` each visit the `Θ(k)` nodes once; the elimination has no
boundary in the coordinate (every atom is constant), so its one test point substitutes into
the `Θ(k)` nodes, and the output folds to `false`, which the leaf reads:
`Θ(k)`. -/
setup_benchmark checkRefuteChain k => k with prep := prepRefuteCert
  where {
    paramSchedule := .custom #[4, 64, 512, 2048]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: `Kernel.proveForall` on the negation, whose `nnf false` is the same
conjunct list, with the same two-node certificate: as `checkRefuteChain`, `Θ(k)`. -/
setup_benchmark proveForallChain k => k with prep := prepRefuteCert
  where {
    paramSchedule := .custom #[4, 64, 512, 2048]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: the reference producer eliminates the one coordinate exactly, a substitution of
its one test point into the `Θ(k)` conjuncts whose output folds to `false`, and closes with one
leaf; then `checkRefuteChain`'s check of that two-node certificate, `Θ(k)`: `Θ(k)`. Compared with
`refutePsatz` on the same inputs (both `Bool`). -/
setup_benchmark refuteProduced k => k with prep := prepRefuteClaim
  where {
    paramSchedule := .custom #[4, 64, 512, 2048]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: the Positivstellensatz producer, `Θ(k log k)` as in `psatzChain`, then the same
check: `Θ(k log k)`. -/
setup_benchmark refutePsatz k => k * Nat.log2 (k + 1) with prep := prepRefuteClaim
  where {
    paramSchedule := .custom #[4, 64, 512, 2048]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: the linear pivot `x + yᵏ = 0` substitutes `x = -yᵏ` into a two-term atom; the
degree `k` is one exponent entry, added and compared as a number: `Θ(1)`. A regression guard
that parameter degree alone costs nothing. -/
setup_benchmark paramDegree _k => 1 with prep := prepParamDegree
  where {
    paramSchedule := .custom #[1, 16, 256, 4096, 65536]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/-- The residual of `paramDegree`'s elimination, `y²ᵏ + yᵏ = 0` over `y`. -/
def prepResidual (k : Nat) : Formula := elimOutput 1 (prepParamDegree k)
def residualRefusal (φ : Formula) := Kernel.elim 0 φ

/- Cost model: the generated residual is one atom of degree `2k` in `y` with two terms and no
linear pivot, so `Formula.offending?` reads its degree and declines (`degreeExceeded`) before any
test point, the degree added and compared as a number: `Θ(1)`. The later degree refusal on the
generated condition, measured apart from the successful `paramDegree` and from the synthetic
`refusal`. The schedule starts at `k = 2`, where the degree first exceeds two. -/
setup_benchmark residualRefusal _k => 1 with prep := prepResidual
  where {
    paramSchedule := .custom #[2, 16, 256, 4096, 65536]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: with no pivot, `Formula.offending?` reads the one atom's degree `k + 3` in `x`
and declines before any test point: `Θ(1)`. The degree refusal, measured apart from
`paramDegree`. -/
setup_benchmark refusal _k => 1 with prep := prepRefusal
  where {
    paramSchedule := .custom #[1, 16, 256, 4096, 65536]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: a bounded number of test points and signs over constant coefficients of `k`
bits, each a bounded number of integer products (`t.2 * u.2` in `MvPoly.Kernel.mulTermImpl`,
`HexMvPoly/Kernel.lean`) and comparisons of `O(k)`-bit integers. An upper bound from the
source, not a fit: each such GMP operation costs at most schoolbook `O(k²)` bit operations.
GMP's subquadratic multiplication does better; a faster reading satisfies the bound and is not
a misfit. -/
setup_benchmark bits k => k * k with prep := prepBits
  where {
    paramSchedule := .custom #[1024, 4096, 16384, 65536]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: two affine atoms of a fixed number of terms, whose exponent vectors have length
`k + 1`: validity, coefficient extraction in `x`, the `O(1)` test points' substitutions and the
dropped coordinate each read or copy every vector once: `Θ(k)`. -/
setup_benchmark arity k => k with prep := prepArity
  where {
    paramSchedule := .custom #[16, 64, 256, 1024, 4096]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model: the symbolic coefficients of `x` are the dense `k`-term `p`; the guards,
discriminant `1 + 4p²` and substitutions form a bounded number of products of polynomials with
`O(k)` terms in `y`. Each product forms `Θ(k²)` term products, and the balanced merge of its rows
(`MvPoly.Kernel.mul`) collapses equal exponents to `O(k)` terms per row, so its rounds cost
`Θ(k²)` in all: `Θ(k²)` term products. The coefficients grow: their largest has 22, 32 and 42
bits at `k = 16, 64, 256`, so past `k = 64` many products leave Lean's small `Int` range
(`LEAN_MAX_SMALL_INT`, `INT_MAX` on 64-bit, in the toolchain's `lean.h`) and become GMP
operations, which the term count prices at unit cost. At `k = 1024` the term count predicts
about 17 s a call, past `maxSecondsPerCall`, so that rung records the cap. -/
setup_benchmark dense k => k * k with prep := prepDense
  where {
    paramSchedule := .custom #[4, 16, 64, 256, 1024]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

/- Cost model, representative observations: each of the `k` double-root quadratics has a zero
discriminant, so its boundaries are one root and the interval right of it besides `−∞`
(`testPoints`): `2k + 1` test points, each substituted into the `k` atoms: `Θ(k²)`. -/
setup_benchmark doubleRoots k => k * k with prep := prepDoubleRoots
  where {
    paramSchedule := .custom #[16, 32, 64, 128, 256]
    targetInnerNanos := 100000000
    signalFloorMultiplier := 1.0
    outerTrials := 3
    maxSecondsPerCall := 4.0
  }

end Hex.VirtualSubst.Bench

def main (args : List String) : IO UInt32 := LeanBench.Cli.dispatch args
