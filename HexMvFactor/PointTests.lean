/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexMvFactor.Point
public import HexMvFactor.Point

public section

namespace Hex.MvFactor

open Hex
open Hex.MvPoly

private def x : MvPoly 2 Int Mono.lex := X 0
private def y : MvPoly 2 Int Mono.lex := X 1
private def innerY : MvPoly 1 Int Mono.lex := X 0
private def zeroPoint : Fin 1 → Int := fun _ => 0
private def atFive : Fin 1 → Int := fun _ => 5

private def coordinates {n : Nat} (a : Fin n → Int) : List Int :=
  (List.finRange n).map a

private def samePointSet {n : Nat} (as bs : List (Fin n → Int)) : Bool :=
  as.length == bs.length &&
    as.all fun a => bs.any fun b => coordinates a == coordinates b

private def variableLeading : Decomp 1 Mono.lex :=
  { content := 1, factors := [⟨innerY, 1⟩] }

private def constantLeading : Decomp 1 Mono.lex :=
  { content := 1, factors := [] }

private def splitLeading : Decomp 1 Mono.lex :=
  { content := 6, factors := [⟨innerY, 1⟩] }

/- V2 is checked before either squarefreeness or univariate factorization. -/
#guard
  match probe Config.default 0 Mono.lex zeroPoint (y * x + 1)
      variableLeading (Rand.ofSeed 0) with
  | .error .degreeDrop => true
  | _ => false

/- Relative squarefreeness rejects the repeated image `(x+1)^2`. -/
#guard
  match probe Config.default 0 Mono.lex zeroPoint ((x + 1) ^ 2)
      constantLeading (Rand.ofSeed 0) with
  | .error .notSquarefree => true
  | _ => false

/- The complete point route factors the squarefree image, distributes `6y`,
   and returns the rescaled image product without recomputation. -/
#guard
  let target := (C 2 * y * x + 1) * (C 3 * x + y)
  match probe Config.default 0 Mono.lex atFive target splitLeading
      (Rand.ofSeed 9) with
  | .ok (accepted, _) =>
      accepted.images.length = 2 &&
        MvHensel.uniProduct accepted.images ==
          MvHensel.imageAt 0 Mono.lex atFive target &&
        MvHensel.mvProduct accepted.leading ==
          MvHensel.lcIn 0 Mono.lex target
  | .error _ => false

/- One irreducible image factor is decisive once the degree is preserved and
   the image is squarefree. Here the leading coefficient `y z` evaluates to the
   units `1` and `-1`, so no distribution of it could succeed. -/
#guard
  let x3 : MvPoly 3 Int Mono.lex := X 0
  let y3 : MvPoly 3 Int Mono.lex := X 1
  let z3 : MvPoly 3 Int Mono.lex := X 2
  let target := y3 * z3 * x3 + y3 + z3 + 1
  let leading : Decomp 2 Mono.lex :=
    { content := 1, factors := [⟨X 0, 1⟩, ⟨X 1, 1⟩] }
  let point : Fin 2 → Int := fun i => if i.val = 0 then 1 else -1
  match probe Config.default 0 Mono.lex point target leading (Rand.ofSeed 0) with
  | .ok (accepted, _) =>
      accepted.images.length = 1 &&
        MvHensel.uniProduct accepted.images ==
          MvHensel.imageAt 0 Mono.lex point target &&
        MvHensel.mvProduct accepted.leading == MvHensel.lcIn 0 Mono.lex target
  | .error _ => false

/- Shell zero is the origin and the one-dimensional radius-one shell has
   exactly the two endpoints. -/
#guard (shellPoints 1 0).length = 1
#guard (shellPoints 1 1).length = 2
#guard (shellPoints 2 1).length = 8

/- Full budget-visible small shells agree with the materialized reference.
   Comparing coordinate sets and lengths catches both omissions and
   duplicate ranks while allowing the intended within-shell permutation. -/
#guard
  let actual := (boundedShellOrder 1 2 5 (Rand.ofSeed 23)).1
  samePointSet (actual.filter fun a => pointNorm a == 2) (shellPoints 1 2)

#guard
  let actual := (boundedShellOrder 2 1 9 (Rand.ofSeed 29)).1
  samePointSet (actual.filter fun a => pointNorm a == 1) (shellPoints 2 1)

#guard
  let actual := (boundedShellOrder 2 2 25 (Rand.ofSeed 37)).1
  samePointSet (actual.filter fun a => pointNorm a == 2) (shellPoints 2 2)

/- The unranked coordinates agree with the reference closures `cubePointAt` and
   `shellPointAt` on every rank of small cubes and shells, and on ranks past the end; the
   saturated count agrees with `min cap ((2 * radius + 1) ^ dimension)`. -/
#guard (List.range 5).all fun d => (List.range 4).all fun r => (List.range 40).all fun cap =>
  cubeCountBound d r cap == min cap ((2 * r + 1) ^ d)

#guard (List.range 5).all fun d => (List.range 3).all fun r => (List.range 630).all fun k =>
  cubePointInto r d k #[] == Array.ofFn (cubePointAt d r k)

#guard (List.range 5).all fun d => (List.range 4).all fun r => (List.range 1780).all fun k =>
  shellPointInto d r k #[] == Array.ofFn (shellPointAt d r k)

#guard (List.range 4).all fun d => (List.range 3).all fun r => (List.range 40).all fun k =>
  shellPointInto d r k #[7] == #[7] ++ Array.ofFn (shellPointAt d r k)

#guard (shellPointInto 23 2 1000 #[]).size == 23 &&
  shellPointInto 23 2 1000 #[] == Array.ofFn (shellPointAt 23 2 1000)

/- Ordering permutes the shell and consumes one generator word per point. -/
#guard
  let r := Rand.ofSeed 17
  let points := shellPoints 1 1
  let ordered := orderShell points r
  ordered.2 == r.next.2.next.2 &&
    (ordered.1.map coordinates).isPerm (points.map coordinates)

/- The production enumerator is capped before constructing any cube. -/
#guard
  let seed := Rand.ofSeed 31
  let ordered := boundedShellOrder 512 8 0 seed
  ordered.1.isEmpty && ordered.2 == seed

#guard
  let ordered := boundedShellOrder 128 8 3 (Rand.ofSeed 31)
  ordered.1.length == 3

/- Zero fuel reaches neither shell construction nor random advancement in
   the actual scouting API. -/
#guard
  let cfg := { Config.default with pointFuel := 0, primePoints := 0 }
  let seed := Rand.ofSeed 44
  let result := scoutPoints cfg 0 Mono.lex (x + 1) constantLeading seed
  result.attempts == 0 && result.accepted.isEmpty && result.rand == seed

private def squareLeading : Decomp 1 Mono.lex :=
  { content := 1, factors := [⟨innerY, 2⟩] }

/- The origin, the only shell point here, loses degree; prime coordinates
   follow and give an admissible point. -/
#guard
  let cfg := { Config.default with pointFuel := 1, pointShell := 0 }
  let target := (y * x + 1) * (y * x + 2)
  let result := scoutPoints cfg 0 Mono.lex target squareLeading
    (Rand.ofSeed 5)
  result.lastReject == some .degreeDrop && 2 ≤ result.attempts &&
    !result.accepted.isEmpty &&
    result.accepted.all fun probe =>
      probe.images.length == 2 &&
        (coordinatePrimes 1).contains (Int.ofNat (probe.point 0).natAbs)

#guard
  let cfg := { Config.default with
    pointFuel := 1, pointShell := 0, primePoints := 0 }
  let target := (y * x + 1) * (y * x + 2)
  let result := scoutPoints cfg 0 Mono.lex target squareLeading
    (Rand.ofSeed 5)
  result.accepted.isEmpty && result.attempts == 1

private def x3 : MvPoly 3 Int Mono.lex := X 0
private def y3 : MvPoly 3 Int Mono.lex := X 1
private def z3 : MvPoly 3 Int Mono.lex := X 2

private def productLeading : Decomp 2 Mono.lex :=
  { content := 1, factors := [⟨X 0, 1⟩, ⟨X 1, 1⟩] }

/- With leading coefficient `y z`, every point of the radius-one shell is
   rejected: a zero coordinate loses degree, and at `y, z = ±1` the
   evaluated factors are units, so Wang's assignment has nothing to
   separate them by.  Prime coordinates are admissible. -/
#guard
  let cfg := { Config.default with pointFuel := 9, pointShell := 1 }
  let target := (y3 * x3 + 1) * (z3 * x3 + 2)
  let result := scoutPoints cfg 0 Mono.lex target productLeading
    (Rand.ofSeed 8)
  10 ≤ result.attempts && !result.accepted.isEmpty &&
    result.accepted.all fun probe => probe.images.length == 2

#guard
  let cfg := { Config.default with
    pointFuel := 9, pointShell := 1, primePoints := 0 }
  let target := (y3 * x3 + 1) * (z3 * x3 + 2)
  let result := scoutPoints cfg 0 Mono.lex target productLeading
    (Rand.ofSeed 8)
  result.accepted.isEmpty && result.attempts == 9

/- A genuine two-factor target ties at the first prime point, which ends the
   prime phase: the shell probes and generator state are kept, that point is
   recorded as tried, and the degrees `[1, 1]` leave a proper factor
   possible. -/
#guard
  let target := (x + y + 1) * (x + 2)
  let seed := Rand.ofSeed 12
  let withPrimes := scoutPoints Config.default 0 Mono.lex target
    constantLeading seed
  let without := scoutPoints { Config.default with primePoints := 0 } 0
    Mono.lex target constantLeading seed
  !withPrimes.accepted.isEmpty && withPrimes.rand == without.rand &&
    withPrimes.attempts == without.attempts + 1 &&
    withPrimes.accepted.length == without.accepted.length &&
    withPrimes.tried.length == 1 && !withPrimes.irreducible

/- With no variable besides the main one there is only the origin, and
   the prime phase is skipped. -/
#guard
  let u : MvPoly 1 Int Mono.lex := X 0
  let none0 : Decomp 0 Mono.lex := { content := 1, factors := [] }
  let seed := Rand.ofSeed 2
  let withPrimes := scoutPoints Config.default 0 Mono.lex (u ^ 2) none0 seed
  let without := scoutPoints { Config.default with primePoints := 0 } 0
    Mono.lex (u ^ 2) none0 seed
  withPrimes.accepted.isEmpty && withPrimes.attempts == 1 &&
    withPrimes.rand == without.rand

/- `x³ - x + y` is irreducible, but its image at the origin, the only shell
   point here, has three factors; the prime phase finds an irreducible
   image. -/
#guard
  let cfg := { Config.default with pointFuel := 1, pointShell := 0 }
  let target := x ^ 3 - x + y
  let result := scoutPoints cfg 0 Mono.lex target constantLeading
    (Rand.ofSeed 7)
  (result.best.map (·.images.length)) == some 1 &&
    result.accepted.map (·.images.length) == [1, 3] &&
    result.irreducible &&
    result.rand == (primeOrder 1 scoutWidenPoints
      (scoutPoints { cfg with primePoints := 0 } 0 Mono.lex target
        constantLeading (Rand.ofSeed 7)).rand).2

/- Degree intersection: `x⁴ - 3(y + 1)x² - 3(y + 1)x - 2y + 2` is irreducible,
   and its images at `y = 0, 1` have factor degrees `[1, 3]` and at `y = -1`
   (`x⁴ + 4`) `[2, 2]`.  No degree from `1` to `3` fits both, so the shells
   alone show irreducibility. -/
#guard
  let cfg := { Config.default with pointShell := 1, primePoints := 0 }
  let target := x ^ 4 - C 3 * (y + 1) * x ^ 2 - C 3 * (y + 1) * x - C 2 * y + 2
  let result := scoutPoints cfg 0 Mono.lex target constantLeading (Rand.ofSeed 1)
  result.irreducible && result.accepted.length == 3 &&
    result.accepted.all (·.images.length ≥ 2)

/- A genuine three-factor target ties at the first prime point: the shell
   result, generator state included, is returned with that point tried. -/
#guard
  let target := (x + 1) * (x + y) * (x - y + 2)
  let seed := Rand.ofSeed 5
  let withPrimes := scoutPoints Config.default 0 Mono.lex target
    constantLeading seed
  let without := scoutPoints { Config.default with primePoints := 0 } 0
    Mono.lex target constantLeading seed
  withPrimes.accepted.map (·.images.length) ==
      without.accepted.map (·.images.length) &&
    withPrimes.rand == without.rand &&
    (withPrimes.best.map (·.images.length)) == some 3 &&
    withPrimes.tried.length == 1 && without.tried.isEmpty

#guard
  let cfg := { Config.default with
    pointFuel := 1, pointShell := 0, primePoints := 0 }
  let target := x ^ 3 - x + y
  let result := scoutPoints cfg 0 Mono.lex target constantLeading
    (Rand.ofSeed 7)
  (result.best.map (·.images.length)) == some 3

/- `x³ - x + y` is irreducible, but its image at the origin, the only shell
   point here, has three factors; `scoutPrimes` finds an irreducible image. -/
#guard
  let cfg := { Config.default with pointFuel := 1, pointShell := 0 }
  let target := x ^ 3 - x + y
  let shell := scoutPoints { cfg with primePoints := 0 } 0 Mono.lex target
    constantLeading (Rand.ofSeed 7)
  let primed := scoutPrimes cfg 0 Mono.lex target constantLeading 3 []
    shell.rand
  (shell.best.map (·.images.length)) == some 3 &&
    (primed.1.map (·.images.length)) == some 1 &&
    primed.2 == (primeOrder 1 scoutPrimePoints shell.rand).2

/- `x³ - x + 90y` at `y = ±11` has two factors, so only a later prime
   point, `y = ±13`, gives the irreducible image that is kept; once that
   point is seen, none is. -/
#guard
  let target := x ^ 3 - x + 90 * y
  let r := Rand.ofSeed 7
  let primed := scoutPrimes Config.default 0 Mono.lex target constantLeading 3
    [] r
  let points := (primeOrder 1 scoutPrimePoints r).1
  let skipped := scoutPrimes Config.default 0 Mono.lex target constantLeading 3
    points r
  (primed.1.map (·.images.length)) == some 1 && skipped.1.isNone &&
    skipped.2 == primed.2

/- A genuine three-factor target has no prime image with fewer factors. -/
#guard
  let target := (x + 1) * (x + y) * (x - y + 2)
  let primed := scoutPrimes Config.default 0 Mono.lex target constantLeading 3
    [] (Rand.ofSeed 5)
  primed.1.isNone

/- No prime point is probed when `pointScouts = 0` or `primePoints = 0`, or
   with no variable besides the main one. -/
#guard
  let target := x ^ 3 - x + y
  let r := Rand.ofSeed 7
  let noScouts := scoutPrimes { Config.default with pointScouts := 0 } 0
    Mono.lex target constantLeading 3 [] r
  let noPrimes := scoutPrimes { Config.default with primePoints := 0 } 0
    Mono.lex target constantLeading 3 [] r
  let u : MvPoly 1 Int Mono.lex := X 0
  let none0 : Decomp 0 Mono.lex := { content := 1, factors := [] }
  let alone := scoutPrimes Config.default 0 Mono.lex (u ^ 3 - u) none0 3 [] r
  noScouts.1.isNone && noScouts.2 == r && noPrimes.1.isNone &&
    noPrimes.2 == r && alone.1.isNone && alone.2 == r

/- Prime coordinates are distinct. -/
#guard
  let points := (primeOrder 6 8 (Rand.ofSeed 3)).1
  points.length == 8 && points.all fun a =>
    let values := (List.finRange 6).map fun j => (a j).natAbs
    values.eraseDups.length == 6 &&
      values.all fun v => (coordinatePrimes 6).contains (Int.ofNat v)

/-! # Square-freeness of the image -/

/-- Integer coefficients in `[-2^(bits-1), 2^(bits-1))` from a linear congruential
generator, with a nonzero leading coefficient. -/
private def lcgPoly (seed degree bits : Nat) : ZPoly := Id.run do
  let mut x := seed * 6364136223846793005 + 1442695040888963407
  let mut cs : Array Int := #[]
  for _ in [0:degree + 1] do
    x := (x * 6364136223846793005 + 1442695040888963407) % (2 ^ 64)
    cs := cs.push (Int.ofNat (x % (2 ^ bits)) - Int.ofNat (2 ^ (bits - 1)))
  cs := cs.set! degree (if cs[degree]! = 0 then 1 else cs[degree]!)
  return DensePoly.ofCoeffs cs

/-- `squareFreeImageM` with a counting tick: the verdict and the number of ticks. -/
private def countTicks (image : ZPoly) : Bool × Nat :=
  (squareFreeImageM (m := StateM Nat) (modify (· + 1)) image).run 0

/-- The image `(c + 2) x^d + (c^2 + c + 1)` of the `nra` quadratic at `y = c`. -/
private def quadImage (d : Nat) (c : Int) : ZPoly :=
  DensePoly.ofCoeffs
    (((Array.replicate (d + 1) (0 : Int)).set! 0 (c * c + c + 1)).set! d (c + 2))

/- A non-squarefree image `a^2 b` (degrees 10 and 20, 64-bit coefficients) fails
all three modular trials and is decided by the untimed integer gcd: the ticks
are the trials' alone, with no rational gcd steps. -/
#guard
  let image := lcgPoly 17 10 64 * lcgPoly 17 10 64 * lcgPoly 29 20 64
  let (verdict, ticks) := countTicks image
  verdict == false && squareFreeImage image == false && ticks ≤ 400

/-- Ticks of one `separableTrialM` on the primitive part of `image`. -/
private def trialTicks (image : ZPoly) (p : Nat) [ZMod64.Bounds p] : Nat :=
  ((separableTrialM (m := StateM Nat) (modify (· + 1)) (ZPoly.primitivePart image) p).run 0).2

/- The `nra` quadratic image is decided by the trial at 499: the ticks are the two
setup ticks and that trial's. -/
#guard
  let image := quadImage 10000 2
  separableTrial (ZPoly.primitivePart image) 499 &&
    countTicks image == (true, 2 + trialTicks image 499) &&
    -- the modular gcd ticks, beyond the two reduction ticks
    2 < trialTicks image 499

/- `x^2 + k` with `k` divisible by the earlier trial primes: the first success is
at 503, at 509, and (for `499 * 503 * 509`) only in the integer fallback.  The
later decisions also run the failed trial at 503, so they take more ticks. -/
private def shifted (k : Int) : ZPoly := DensePoly.ofCoeffs #[k, 0, 1]

#guard
  let at503 := shifted 499
  let at509 := shifted (499 * 503)
  let fallback := shifted (499 * 503 * 509)
  let prim := ZPoly.primitivePart
  !separableTrial (prim at503) 499 && separableTrial (prim at503) 503 &&
    !separableTrial (prim at509) 503 && separableTrial (prim at509) 509 &&
    !separableTrial (prim fallback) 509 &&
    countTicks at503 == (true, 2 + trialTicks at503 499 + trialTicks at503 503) &&
    (countTicks at509).1 && (countTicks fallback).1 &&
    squareFreeImage fallback &&
    (countTicks at503).2 < (countTicks at509).2 &&
    (countTicks at503).2 < (countTicks fallback).2

end Hex.MvFactor
