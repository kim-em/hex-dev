/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexBasic.Rand
public import HexBerlekampZassenhaus.Factorization
public import HexBerlekampZassenhaus.Ticked
public import HexMvFactor.Leading
public import HexPolyZGcd.SquareFree

@[expose] public section

/-!
Evaluation-point probing and shell enumeration for Wang's EEZ driver.

Degree loss is rejected before factorization, relative rational
squarefreeness is tested on the primitive image, and the complete leading
coefficient assignment is retained in an accepted probe.  Shells are visited
in increasing infinity norm; a fresh splitmix word gives every point in one
shell a deterministic random ordering key.  When no shell point is
admissible, or every admissible shell image has two or more factors,
points with distinct prime coordinates follow; `scoutPrimes` probes a few
more of them after a failed lift.  The main-variable factor degrees allowed
by every admissible probe are intersected, and an empty intersection shows
that the primitive subject is irreducible.
-/

namespace Hex.MvFactor

open Hex
open Hex.MvPoly

/-- Search budgets shared by the point layer and the downstream EEZ driver. -/
structure Config where
  /-- Initial deterministic random-generator state. -/
  rand : Rand
  /-- Maximum number of evaluation points examined. -/
  pointFuel : Nat
  /-- Maximum number of admissible probes retained. -/
  pointScouts : Nat
  /-- Maximum infinity-norm shell enumerated for evaluation points. -/
  pointShell : Nat
  /-- Maximum number of prime-coordinate points examined when no shell
  point is admissible; when every shell image has two or more factors, at
  most `scoutWidenPoints` are tried before the lift, and after a failed lift
  at most `scoutPrimePoints` (none when `primePoints = 0`). -/
  primePoints : Nat
  /-- Maximum number of candidate primes examined. -/
  primeFuel : Nat
  /-- Maximum number of reconstruction-modulus doublings. -/
  doublings : Nat
  /-- Number of grouped recombination levels attempted. -/
  recombLevels : Nat
  /-- Whether the Kronecker route may be used. -/
  kronecker : Bool
  /-- Maximum encoded univariate degree accepted by Kronecker substitution. -/
  kroneckerDeg : Nat
  deriving Repr, DecidableEq

namespace Config

/-- The reproducible default search policy: seed `0` and fixed fuel limits. -/
def default : Config :=
  { rand := Rand.ofSeed 0
    pointFuel := 256
    pointScouts := 4
    pointShell := 8
    primePoints := 32
    primeFuel := 16
    doublings := 6
    recombLevels := 3
    kronecker := false
    kroneckerDeg := 4096 }

end Config

/-- The first condition which rejected a candidate evaluation point. -/
inductive PointReject where
  | degreeDrop
  | notSquarefree
  | leadingSplit
  deriving Repr, BEq, DecidableEq

/-- Data computed once at an accepted point and consumed unchanged by input
construction and recombination.  Here `n` is the number of non-main
variables; the target itself has arity `n + 1`. -/
structure Probe (n : Nat)
    (cmp : Mono (n + 1) → Mono (n + 1) → Ordering)
    (cmp' : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp'] where
  /-- Values substituted for the non-main variables. -/
  point : Fin n → Int
  /-- Univariate image factors, rescaled so their leading coefficients match `leading`. -/
  images : List ZPoly
  /-- Multivariate leading coefficients assigned to the image factors by Wang's method. -/
  leading : List (MvPoly n Int cmp')
  /-- The primitive univariate factors of the image before rescaling. -/
  uni : List ZPoly

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp] [IsMonomialOrder cmp']

/-- The polynomial factors of a univariate factorization, provided each has multiplicity
one and positive degree; `none` indicates a repeated or constant factor. -/
def primitiveFactors : List (ZPoly × Nat) → Option (List ZPoly)
  | [] => some []
  | (h, multiplicity) :: hs => do
      if multiplicity != 1 then none else pure ()
      match h.degree? with
      | none => none
      | some 0 => none
      | some (_ + 1) =>
          let tail ← primitiveFactors hs
          some (h :: tail)

/-- Executable relative squarefreeness test through the checked integer-gcd
route.  Taking the primitive part is essential: nonunit image content is
irrelevant to multiplicities of the polynomial part. -/
def squareFreeImage (image : ZPoly) : Bool :=
  let primitive := ZPoly.primitivePart image
  let derivative := DensePoly.derivative primitive
  (ZPoly.gcd primitive derivative).size ≤ 1

/-- Probe one caller-supplied point.  Factorization is deterministic, so the
random state is returned unchanged; only shell and prime-point ordering
advance it.

A one-factor image is accepted without a leading-coefficient assignment,
which is decisive only for a subject primitive in variable `i`, as the EEZ
pipeline supplies after removing content.  On a nonprimitive subject such as
`y(x+1)` at `y = 1` the single image factor says nothing about the content. -/
def probe (_cfg : Config) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) (s : MvPoly (n + 1) Int cmp)
    (lc : Decomp n cmp') (r : Rand) :
    Except PointReject (Probe n cmp cmp' × Rand) :=
  -- Read every coordinate once: a shell point is a closure that unranks a
  -- coordinate on each read, and evaluation, distribution and the lift
  -- read them many times.  The probe keeps this point.
  let values := Vector.ofFn a
  let a : Fin n → Int := fun j => values.get j
  let leadingCoeff := MvHensel.lcIn i cmp' s
  if MvPoly.eval a leadingCoeff = 0 then
    .error .degreeDrop
  else
    let image := MvHensel.imageAt i cmp' a s
    if !squareFreeImage image then
      .error .notSquarefree
    else
      let factorization := ZPoly.factorize image
      match primitiveFactors factorization.factors.toList with
      | none => .error .notSquarefree
      | some [u] =>
          -- The leading coefficient survives at `a` and the image is
          -- squarefree with one irreducible factor, so the primitive subject
          -- is irreducible and nothing is distributed or lifted.
          .ok (⟨a, [image], [leadingCoeff], [u]⟩, r)
      | some uni =>
          match distribute? i cmp' a lc uni factorization.scalar with
          | none => .error .leadingSplit
          | some (leading, images) =>
              if MvHensel.uniProduct images != image ||
                  MvHensel.mvProduct leading != leadingCoeff then
                .error .leadingSplit
              else
                .ok (⟨a, images, leading, uni⟩, r)

/-- Ticked twin of `probe`: the image is factored by `ZPoly.factorizeM tick`, whose
recombination search ticks.  The probe is untrusted, as `probe`'s is: lifts built on it
reach users only through `checkDecomp`. -/
def probeM {m : Type → Type} [Monad m] (tick : m PUnit) (_cfg : Config) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (a : Fin n → Int) (s : MvPoly (n + 1) Int cmp)
    (lc : Decomp n cmp') (r : Rand) :
    m (Except PointReject (Probe n cmp cmp' × Rand)) :=
  let values := Vector.ofFn a
  let a : Fin n → Int := fun j => values.get j
  let leadingCoeff := MvHensel.lcIn i cmp' s
  if MvPoly.eval a leadingCoeff = 0 then
    pure (.error .degreeDrop)
  else
    let image := MvHensel.imageAt i cmp' a s
    if !squareFreeImage image then
      pure (.error .notSquarefree)
    else do
      let factorization ← ZPoly.factorizeM tick image
      pure <| match primitiveFactors factorization.factors.toList with
      | none => .error .notSquarefree
      | some [u] => .ok (⟨a, [image], [leadingCoeff], [u]⟩, r)
      | some uni =>
          match distribute? i cmp' a lc uni factorization.scalar with
          | none => .error .leadingSplit
          | some (leading, images) =>
              if MvHensel.uniProduct images != image ||
                  MvHensel.mvProduct leading != leadingCoeff then
                .error .leadingSplit
              else
                .ok (⟨a, images, leading, uni⟩, r)

/-! # Increasing-shell enumeration -/

/-- Integer coordinates from `-radius` through `radius`. -/
def shellCoordinates (radius : Nat) : List Int :=
  (List.range (2 * radius + 1)).map fun k =>
    Int.ofNat k - Int.ofNat radius

/-- Every point in the closed infinity-norm cube of the given radius. -/
def cubePoints : (dimension radius : Nat) → List (Fin dimension → Int)
  | 0, _ => [fun i => Fin.elim0 i]
  | dimension + 1, radius =>
      (shellCoordinates radius).flatMap fun head =>
        (cubePoints dimension radius).map fun tail =>
          fun i => Fin.cases head tail i

/-- Infinity norm of an integer point. -/
def pointNorm (a : Fin n → Int) : Nat :=
  (List.finRange n).foldl (fun bound i => max bound (a i).natAbs) 0

/-- Points on the shell of exact infinity norm `radius`. -/
def shellPoints (dimension radius : Nat) : List (Fin dimension → Int) :=
  (cubePoints dimension radius).filter fun a => pointNorm a = radius

/-- Insert a keyed entry into a list sorted by increasing key, after entries with an equal
key. -/
def insertKey {alpha : Type} (entry : UInt64 × alpha) :
    List (UInt64 × alpha) → List (UInt64 × alpha)
  | [] => [entry]
  | x :: xs =>
      if entry.1 < x.1 then entry :: x :: xs
      else x :: insertKey entry xs

/-- Draw one random key per element and return the elements sorted by key, together with
the advanced generator. -/
def keyPoints {alpha : Type} :
    List alpha → Rand → List (UInt64 × alpha) × Rand
  | [], r => ([], r)
  | x :: xs, r =>
      let (key, r') := r.next
      let (tail, r'') := keyPoints xs r'
      (insertKey (key, x) tail, r'')

/-- Randomized order within one shell, with explicit state advancement. -/
def orderShell (points : List (Fin n → Int)) (r : Rand) :
    List (Fin n → Int) × Rand :=
  let keyed := keyPoints points r
  (keyed.1.map Prod.snd, keyed.2)

/-- Concatenate randomly ordered shells from radius zero through `maxShell`.
The shell order itself remains deterministic and size-preferring. -/
def shellOrder (dimension : Nat) : Nat → Rand →
    List (Fin dimension → Int) × Rand
  | 0, r => orderShell (shellPoints dimension 0) r
  | maxShell + 1, r =>
      let prior := shellOrder dimension maxShell r
      let current := orderShell (shellPoints dimension (maxShell + 1)) prior.2
      (prior.1 ++ current.1, current.2)

/-! # Fuel-bounded shell enumeration

The materialized helpers above remain useful for small route tests.  Search
uses the bounded rank/unrank route below: it never constructs more points
than the caller can try and its counters saturate at that budget, so a large
arity cannot turn a small point fuel into a dense cube allocation.
-/

/-- Addition saturated at `cap`. -/
def capAdd (cap a b : Nat) : Nat :=
  min cap (a + b)

/-- Multiplication saturated at `cap`, decided by division so that no product larger
than `cap` is formed. -/
def capMul (cap a b : Nat) : Nat :=
  if a = 0 || b = 0 then 0
  else if cap / a < b then cap else min cap (a * b)

/-- Number `(2 * radius + 1) ^ dimension` of points in the closed infinity-norm cube,
saturated at `cap`. -/
def cubeCountBound (dimension radius cap : Nat) : Nat :=
  go dimension (min cap 1)
where
  /-- Multiply the running count by `2 * radius + 1` for each remaining coordinate, stopping
  once it is saturated at `cap`, which further factors leave unchanged. -/
  go : Nat → Nat → Nat
    | 0, count => count
    | dimension + 1, count =>
        if cap ≤ count then count else go dimension (capMul cap (2 * radius + 1) count)

/-- Number of exact-shell points, saturated at `cap`. -/
def shellCountBound : Nat → Nat → Nat → Nat
  | 0, 0, cap => min cap 1
  | 0, _ + 1, _ => 0
  | _dimension + 1, 0, cap => min cap 1
  | dimension + 1, radius + 1, cap =>
      let boundary := capMul cap 2
        (cubeCountBound dimension (radius + 1) cap)
      let interior := capMul cap (2 * radius + 1)
        (shellCountBound dimension (radius + 1) cap)
      capAdd cap boundary interior

/-- Unrank a point of the closed cube.  Counts are saturated at `rank + 1`:
that is enough to decide every branch while avoiding arity-sized powers. -/
def cubePointAt : (dimension radius rank : Nat) → Fin dimension → Int
  | 0, _, _ => fun i => Fin.elim0 i
  | dimension + 1, radius, rank =>
      let tailCount := cubeCountBound dimension radius (rank + 1)
      let headIndex := if tailCount = 0 then 0 else rank / tailCount
      let tailRank := if tailCount = 0 then 0 else rank % tailCount
      fun i => Fin.cases
        (Int.ofNat headIndex - Int.ofNat radius)
        (cubePointAt dimension radius tailRank) i

/-- Unrank the budget-visible prefix of an exact infinity-norm shell. -/
def shellPointAt : (dimension radius rank : Nat) → Fin dimension → Int
  | 0, _, _ => fun i => Fin.elim0 i
  | _dimension + 1, 0, _ => fun i => Fin.cases 0 (fun _ => 0) i
  | dimension + 1, radius + 1, rank =>
      let actualRadius := radius + 1
      let cap := rank + 1
      let cubeTail := cubeCountBound dimension actualRadius cap
      if rank < cubeTail then
        fun i => Fin.cases (-Int.ofNat actualRadius)
          (cubePointAt dimension actualRadius rank) i
      else
        let afterLeft := rank - cubeTail
        let shellTail := shellCountBound dimension actualRadius
          (afterLeft + 1)
        let interiorCount := capMul (afterLeft + 1) (2 * radius + 1)
          shellTail
        if afterLeft < interiorCount && shellTail != 0 then
          let headIndex := afterLeft / shellTail
          let tailRank := afterLeft % shellTail
          fun i => Fin.cases
            (Int.ofNat (headIndex + 1) - Int.ofNat actualRadius)
            (shellPointAt dimension actualRadius tailRank) i
        else
          let tailRank := afterLeft - interiorCount
          fun i => Fin.cases (Int.ofNat actualRadius)
            (cubePointAt dimension actualRadius tailRank) i

/-- `cubePointAt dimension radius rank`, coordinates appended to `acc`, unranked once. -/
def cubePointInto (radius : Nat) : (dimension rank : Nat) → Array Int → Array Int
  | 0, _, acc => acc
  | dimension + 1, rank, acc =>
      let tailCount := cubeCountBound dimension radius (rank + 1)
      let headIndex := if tailCount = 0 then 0 else rank / tailCount
      let tailRank := if tailCount = 0 then 0 else rank % tailCount
      cubePointInto radius dimension tailRank (acc.push (Int.ofNat headIndex - Int.ofNat radius))

/-- `shellPointAt dimension radius rank`, coordinates appended to `acc`, unranked once. -/
def shellPointInto : (dimension radius rank : Nat) → Array Int → Array Int
  | 0, _, _, acc => acc
  | dimension + 1, 0, _, acc =>
      if acc.isEmpty then Array.replicate (dimension + 1) 0
      else acc ++ Array.replicate (dimension + 1) 0
  | dimension + 1, radius + 1, rank, acc =>
      let actualRadius := radius + 1
      let cubeTail := cubeCountBound dimension actualRadius (rank + 1)
      if rank < cubeTail then
        cubePointInto actualRadius dimension rank (acc.push (-Int.ofNat actualRadius))
      else
        let afterLeft := rank - cubeTail
        let shellTail := shellCountBound dimension actualRadius (afterLeft + 1)
        let interiorCount := capMul (afterLeft + 1) (2 * radius + 1) shellTail
        if afterLeft < interiorCount && shellTail != 0 then
          shellPointInto dimension actualRadius (afterLeft % shellTail)
            (acc.push (Int.ofNat (afterLeft / shellTail + 1) - Int.ofNat actualRadius))
        else
          cubePointInto actualRadius dimension (afterLeft - interiorCount)
            (acc.push (Int.ofNat actualRadius))

/-- A cyclic rotation of the ranks `0, …, count - 1` determined by a random word: the word
modulo `count` gives the starting rank and its low bit the direction. -/
def rotatedRanks (count : Nat) (word : UInt64) : List Nat :=
  if count = 0 then []
  else
    let offset := word.toNat % count
    let backwards := word.toNat % 2 = 1
    (List.range count).map fun k =>
      if backwards then (offset + count - k % count) % count
      else (offset + k) % count

/-- At most `fuel` points from increasing shells through `maxShell`, running `tick`
before each point is selected; a point's coordinates are unranked (`shellPointInto`) once,
when it is first read.
Small shells are visited completely; a shell larger than the remaining
budget contributes a randomized, duplicate-free prefix.  One random word is
consumed per nonempty visited shell and zero fuel is the identity on `Rand`. -/
def boundedShellOrderM {m : Type → Type} [Monad m] (tick : m PUnit)
    (dimension maxShell fuel : Nat) (r : Rand) :
    m (List (Fin dimension → Int) × Rand) :=
  let rec
    /-- Visit shells from `radius` on, with arguments the number of shells left, the
    current radius, the remaining point budget, the reversed points so far, and the
    generator. -/
    go : Nat → Nat → Nat → List (Fin dimension → Int) →
      Rand → m (List (Fin dimension → Int) × Rand)
    | 0, _, _, acc, r => pure (acc.reverse, r)
    | shells + 1, radius, remaining, acc, r =>
      if remaining = 0 then pure (acc.reverse, r)
      else
      let count := shellCountBound dimension radius remaining
      if count = 0 then go shells (radius + 1) remaining acc r
      else do
        let next := r.next
        let points ← (rotatedRanks count next.1).mapM fun rank => do
          tick
          -- The coordinates are unranked once, when the point is first read.
          let values := Thunk.mk fun _ => shellPointInto dimension radius rank #[]
          pure fun (i : Fin dimension) => values.get.getD i 0
        go shells (radius + 1) (remaining - count)
          (points.reverse ++ acc) next.2
  go (maxShell + 1) 0 fuel [] r

/-- `boundedShellOrderM` without a tick. -/
def boundedShellOrder (dimension maxShell fuel : Nat) (r : Rand) :
    List (Fin dimension → Int) × Rand :=
  Id.run (boundedShellOrderM (pure PUnit.unit) dimension maxShell fuel r)

/-! # Prime-coordinate points -/

/-- Collect up to `count` primes from `candidate` upward, testing at most
`fuel` candidates. -/
def collectPrimes : Nat → Nat → Nat → Array Int → Array Int
  | 0, _, _, acc => acc
  | fuel + 1, count, candidate, acc =>
      if acc.size ≥ count then acc
      else if Hex.Nat.isPrimeTrial candidate then
        collectPrimes fuel count (candidate + 1) (acc.push candidate)
      else collectPrimes fuel count (candidate + 1) acc

/-- The first `dimension + 8` primes from `11`: enough for `dimension`
distinct coordinates, with spare primes so that rotation varies the set.
The `k`-th prime is below `32 k` for every `k` that fits in memory, so the
candidate budget is not what ends the scan. -/
def coordinatePrimes (dimension : Nat) : Array Int :=
  collectPrimes (32 * (dimension + 8)) (dimension + 8) 11 #[]

/-- The point whose coordinates are distinct primes from `primes`, rotated
by `offset`, with the sign of coordinate `j` given by bit `j` of `signs`. -/
def primePointAt (dimension : Nat) (primes : Array Int) (offset signs : Nat) :
    Fin dimension → Int :=
  let values := (List.range dimension).toArray.map fun j =>
    let value := primes.getD ((j + offset) % primes.size) 11
    if signs.testBit j then -value else value
  fun j => values.getD j.val 0

/-- `count` prime-coordinate points.  Point `k` rotates the primes by `k`,
so the smallest primes come first, and draws its signs from
`dimension / 64 + 1` fresh random words. -/
def primeOrder (dimension count : Nat) (r : Rand) :
    List (Fin dimension → Int) × Rand :=
  let primes := coordinatePrimes dimension
  let rec
    /-- Emit the remaining points, with arguments the number of points left, the current
    rotation offset, the reversed points so far, and the generator. -/
    go : Nat → Nat → List (Fin dimension → Int) → Rand →
      List (Fin dimension → Int) × Rand
    | 0, _, acc, r => (acc.reverse, r)
    | k + 1, offset, acc, r =>
        let signs := r.words (dimension / 64 + 1)
        go k (offset + 1)
          (primePointAt dimension primes offset signs.1 :: acc) signs.2
  go count 0 [] r

/-- Result of a bounded scouting pass, including rejection diagnostics and
the generator state after shell randomization. -/
structure PointSearchResult (n : Nat)
    (cmp : Mono (n + 1) → Mono (n + 1) → Ordering)
    (cmp' : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    [Std.TransCmp cmp'] [Std.LawfulEqCmp cmp'] where
  /-- An admissible probe with the fewest image factors, if any. -/
  best : Option (Probe n cmp cmp')
  /-- All admissible probes, ordered by increasing image-factor count. -/
  accepted : List (Probe n cmp cmp')
  /-- Number of evaluation points examined. -/
  attempts : Nat
  /-- Reason the most recently rejected point was rejected, if any was. -/
  lastReject : Option PointReject
  /-- Generator state after the scouting pass. -/
  rand : Rand
  /-- Whether the accepted probes come from prime-coordinate points, because
  no shell point was admissible. -/
  primed : Bool
  /-- Prime-coordinate points probed whose probes were not kept. -/
  tried : List (Fin n → Int)
  /-- Whether no proper factor degree in the main variable is consistent with every admissible
  probe, so that the primitive subject is irreducible. -/
  irreducible : Bool

/-- The degrees reachable as sums of a sublist of `degrees`, as a bit mask: bit `k` is set
when some sublist sums to `k`. -/
def degreeSums (degrees : List Nat) : Nat :=
  degrees.foldl (fun mask d => mask ||| (mask <<< d)) 1

/-- The main-variable degrees a factor of the subject can have according to `probe`.  The
probe keeps the subject's degree and has a squarefree image, so every factor keeps its degree
too and its image is a product of some of the image factors. -/
def Probe.degreeMask (probe : Probe n cmp cmp') : Nat :=
  degreeSums (probe.uni.map fun u => u.degree?.getD 0)

/-- Whether `mask` contains a degree strictly between `0` and `degree`. -/
def properDegree (degree mask : Nat) : Bool :=
  mask &&& ((1 <<< degree) - 2) != 0

/-- Insert a probe into a list sorted by increasing number of image factors, after probes
with equally many. -/
def insertProbe (candidate : Probe n cmp cmp') :
    List (Probe n cmp cmp') → List (Probe n cmp cmp')
  | [] => [candidate]
  | probe :: probes =>
      if candidate.images.length < probe.images.length then
        candidate :: probe :: probes
      else probe :: insertProbe candidate probes

/-- Prime-coordinate points probed by `scoutPoints` when the best shell image has two or
more factors. -/
def scoutWidenPoints : Nat := 6

/-- Enumerate bounded evaluation-point shells and retain the best probes, running `tick`
before each point is built and before each probe.
When no shell point is admissible, prime-coordinate points follow.  When
every admissible shell image has two or more factors, up to `scoutWidenPoints`
prime-coordinate points are tried for an image with fewer factors, stopping at
an irreducible one.  The result records whether the factor degrees of the
admissible probes rule out every proper factor. -/
def scoutPointsM {m : Type → Type} [Monad m] (tick : m PUnit)
    (cfg : Config) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (s : MvPoly (n + 1) Int cmp) (lc : Decomp n cmp') (r : Rand) :
    m (PointSearchResult n cmp cmp') := do
  let rec
    /-- Probe the listed points in order, keeping admissible probes until the point fuel or
    the scout budget runs out, or a probe with an irreducible image is found. -/
    go (r : Rand) (fuel scouts attempts : Nat)
      (last : Option PointReject)
      (best : Option (Probe n cmp cmp'))
      (accepted : List (Probe n cmp cmp')) :
      List (Fin n → Int) → m (PointSearchResult n cmp cmp')
    | [] => pure ⟨best, accepted, attempts, last, r, false, [], false⟩
    | a :: points =>
        if fuel = 0 || scouts = cfg.pointScouts then
          pure ⟨best, accepted, attempts, last, r, false, [], false⟩
        else do
          tick
          match ← probeM tick cfg i cmp' a s lc r with
          | .error reject =>
              go r (fuel - 1) scouts (attempts + 1) (some reject) best
                accepted points
          | .ok (candidate, _) =>
              let best := match best with
                | none => some candidate
                | some incumbent =>
                    if candidate.images.length < incumbent.images.length then
                      some candidate
                    else some incumbent
              let accepted := insertProbe candidate accepted
              if candidate.images.length = 1 then
                pure ⟨some candidate, accepted, attempts + 1, last, r, false, [], false⟩
              else
                go r (fuel - 1) (scouts + 1) (attempts + 1) last best
                  accepted points
  let degree := MvPoly.degreeOf i s
  let rec
    /-- After the shells, probe prime-coordinate points while the best image has two or
    more factors, trying at most `fuel` points.  A probe with fewer image factors than the
    best leads the kept probes, and the worst is dropped to stay within `pointScouts`; the
    search stops at an irreducible image and at the first admissible probe with no fewer
    factors than the best, since at a generic point the image of a reducible target splits
    like the target.  Every other probed point, and the point of a dropped probe, is
    recorded as tried.  `mask` accumulates the degrees consistent with every admissible probe,
    and the search also stops once it leaves no proper degree.  The flag records whether a
    probe was kept. -/
    widen (fuel : Nat) (mask : Nat) (kept : Bool) (base : PointSearchResult n cmp cmp') :
      List (Fin n → Int) → m (PointSearchResult n cmp cmp' × Nat × Bool)
    | [] => pure (base, mask, kept)
    | a :: points =>
        if fuel = 0 || !properDegree degree mask then pure (base, mask, kept)
        else do
          tick
          match ← probeM tick cfg i cmp' a s lc base.rand with
          | .ok (candidate, _) =>
              let mask := mask &&& candidate.degreeMask
              let bound := (base.best.map (·.images.length)).getD 0
              if candidate.images.length < bound then
                let kept' := candidate :: base.accepted
                let base := { base with
                  best := some candidate
                  accepted := kept'.take cfg.pointScouts
                  attempts := base.attempts + 1
                  tried := base.tried ++ (kept'.drop cfg.pointScouts).map (·.point) }
                if candidate.images.length = 1 then pure (base, mask, true)
                else widen (fuel - 1) mask true base points
              else
                pure ({ base with attempts := base.attempts + 1, tried := base.tried ++ [a] },
                  mask, kept)
          | .error reject =>
              widen (fuel - 1) mask kept
                { base with
                  attempts := base.attempts + 1
                  lastReject := some reject
                  tried := base.tried ++ [a] } points
  let common (probes : List (Probe n cmp cmp')) : Nat :=
    probes.foldl (fun mask probe => mask &&& probe.degreeMask) ((1 <<< (degree + 1)) - 1)
  let settle (result : PointSearchResult n cmp cmp') (mask : Nat) :
      PointSearchResult n cmp cmp' :=
    { result with irreducible := result.best.isSome && !properDegree degree mask }
  let shells ← boundedShellOrderM tick n cfg.pointShell cfg.pointFuel r
  let first ← go shells.2 cfg.pointFuel 0 0 none none [] shells.1
  let bestCount := (first.best.map (·.images.length)).getD 0
  if cfg.primePoints = 0 || cfg.pointScouts = 0 || n = 0 then
    pure (settle first (common first.accepted))
  else if first.accepted.isEmpty then
    let primed := primeOrder n cfg.primePoints first.rand
    let found ← go primed.2 cfg.primePoints 0 first.attempts first.lastReject first.best
      first.accepted primed.1
    pure (settle { found with primed := true } (common found.accepted))
  else if bestCount < 2 || !properDegree degree (common first.accepted) then
    pure (settle first (common first.accepted))
  else
    -- Small coordinates can make an irreducible target split at every shell
    -- point, while the image at a generic point is irreducible.  A few
    -- prime-coordinate points, whose coordinates are all nonzero, are
    -- probed before any lift, and the factor degrees of all admissible
    -- probes are intersected.  Without a kept probe the shell generator state
    -- is returned.
    let primed := primeOrder n (min cfg.primePoints scoutWidenPoints) first.rand
    let (found, mask, kept) ← widen (min cfg.primePoints scoutWidenPoints)
      (common first.accepted) false { first with rand := primed.2 } primed.1
    pure (settle { found with rand := if kept then primed.2 else first.rand } mask)

/-- `scoutPointsM` without a tick. -/
def scoutPoints (cfg : Config) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (s : MvPoly (n + 1) Int cmp) (lc : Decomp n cmp') (r : Rand) :
    PointSearchResult n cmp cmp' :=
  Id.run (scoutPointsM (pure PUnit.unit) cfg i cmp' s lc r)

/-- Prime-coordinate points probed by `scoutPrimes`. -/
def scoutPrimePoints : Nat := 4

/-- Probe at most `min cfg.primePoints scoutPrimePoints` prime-coordinate
points for an image with fewer than `bound` factors, stopping at an
irreducible image and skipping the points in `seen`; none when `n = 0`,
whose only point is the origin, or when `cfg.pointScouts = 0`.  Returns the
probe with the fewest factors, if one beats `bound`, and the generator state
after drawing the points. `tick` runs before each probe. -/
def scoutPrimesM {m : Type → Type} [Monad m] (tick : m PUnit) (cfg : Config) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (s : MvPoly (n + 1) Int cmp) (lc : Decomp n cmp') (bound : Nat)
    (seen : List (Fin n → Int)) (r : Rand) : m (Option (Probe n cmp cmp') × Rand) := do
  let count := if n = 0 || cfg.pointScouts = 0 then 0
    else min cfg.primePoints scoutPrimePoints
  let primed := primeOrder n count r
  let isSeen (a : Fin n → Int) : Bool :=
    seen.any fun b => (List.finRange n).all fun j => a j == b j
  let rec
    /-- Keep the probe with the fewest image factors below `bound`. -/
    go (found : Option (Probe n cmp cmp')) :
      List (Fin n → Int) → m (Option (Probe n cmp cmp'))
    | [] => pure found
    | a :: points =>
        if isSeen a then go found points else do
        tick
        match ← probeM tick cfg i cmp' a s lc primed.2 with
        | .error _ => go found points
        | .ok (candidate, _) =>
            let least := (found.map (·.images.length)).getD bound
            let found := if candidate.images.length < least then some candidate else found
            if candidate.images.length = 1 then pure found else go found points
  return (← go none primed.1, primed.2)

/-- `scoutPrimesM` without a tick. -/
def scoutPrimes (cfg : Config) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (s : MvPoly (n + 1) Int cmp) (lc : Decomp n cmp') (bound : Nat)
    (seen : List (Fin n → Int)) (r : Rand) : Option (Probe n cmp cmp') × Rand :=
  Id.run (scoutPrimesM (pure PUnit.unit) cfg i cmp' s lc bound seen r)

end Hex.MvFactor
