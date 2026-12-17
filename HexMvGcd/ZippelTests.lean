/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexMvGcd.Brown
public meta import HexMvPoly.Operations
public import HexMvGcd.Brown

public section

/-! Regression tests for Zippel's sparse interpolation core. -/

namespace Hex.MvPoly.ZippelTests

open Hex Hex.MvPoly Hex.MvPoly.Zippel

/-- A 24-bit prime. -/
private def P : ZMod64.Prime :=
  let prime := Hex.Nat.isPrimeTrial_isPrime (n := 16777213) (by decide)
  { m := 16777213, bounds := { pPos := prime.pos, pLtR := by decide }, prime }

/-- The prime field of `P`. -/
private abbrev F := @ZMod64 P.m P.bounds

/-- The word bounds of the modulus of `P`. -/
private instance : ZMod64.Bounds P.m := P.bounds
/-- The primality of the modulus of `P`. -/
private instance : ZMod64.PrimeModulus P.m := ZMod64.primeModulusOfPrime P.prime

/-- The residue of `v` in `F`. -/
private def r (v : Nat) : F := ZMod64.ofNat P.m v

/-- The power sums `∑ᵢ cs[i] * nodes[i] ^ e` for `e < count`: the right-hand side of the
transposed Vandermonde system with unknowns `cs`. -/
private def powerSums (nodes cs : Array F) (count : Nat) : Array F :=
  (List.range count).toArray.map fun e =>
    (List.range nodes.size).foldl (fun s i => s + cs.getD i 0 * nodes.getD i 0 ^ e) 0

/- A transposed Vandermonde system recovers its unknowns. -/
#guard
  let nodes := #[r 2, r 3, r 5]
  let cs := #[r 7, r 11, r 13]
  vandermondeSolve? nodes (powerSums nodes cs 3) == some cs

/- A repeated node is singular. -/
#guard (vandermondeSolve? #[r 2, r 2] #[r 1, r 1]).isNone

/- Lagrange interpolation through three points of `4 + 5z + 6z²`. -/
#guard
  let points := #[r 1, r 2, r 9]
  let values := points.map fun z => r 4 + r 5 * z + r 6 * z * z
  interpolate? points values == some #[r 4, r 5, r 6]

/-- The variable `x = x_0` of the four-variable test polynomials. -/
private def x : MvPoly 4 Int Mono.lex := X 0
/-- The variable `y = x_1` of the four-variable test polynomials. -/
private def y : MvPoly 4 Int Mono.lex := X 1
/-- The variable `z = x_2` of the four-variable test polynomials. -/
private def z : MvPoly 4 Int Mono.lex := X 2
/-- The variable `w = x_3` of the four-variable test polynomials. -/
private def w : MvPoly 4 Int Mono.lex := X 3

/-- The coefficients of `f` in `x`, as term lists in the other three variables. -/
private def coeffsOf (f : MvPoly 4 Int Mono.lex) : Coeffs 3 :=
  (toUnivariate (0 : Fin 4) Mono.lex f).toArray.map termsList

/- Sparse interpolation of a polynomial given directly by its images. -/
#guard
  let H := x ^ 3 * y ^ 2 * w - C 5 * x ^ 2 * z ^ 4 + x * y * z * w ^ 3 + C 7
  let coeffs := coeffsOf H
  let image := fun (a : Array F) => some (coeffs.map (evalTerms a))
  match interpolateAll? (n := 3) image #[2, 4, 3] (Rand.ofSeed 1) with
  | some (skel, _) => (assemble (cmp := Mono.lex) symmetric skel) == H
  | none => false

/- With `lc(gcd) = y` dividing `γ = y`, the gcd image oracle is the image of
   the gcd itself, and interpolation recovers it. -/
#guard
  let G := x ^ 2 * y + x * (z * w - C 3) + y * w ^ 2 + C 2
  let f := G * (x * z + w + C 1)
  let h := G * (x + y * z - C 4)
  let gamma := termsList (y : MvPoly 4 Int Mono.lex)
  let gamma3 : List (Mono 3 × Int) := gamma.map fun t =>
    (((t.1.toArray.extract 1 4).toVector.cast (by simp) : Mono 3), t.2)
  let image := gcdImage? (p := P.m) (coeffsOf f) (coeffsOf h) gamma3
  match interpolateAll? (n := 3) image #[2, 2, 3] (Rand.ofSeed 4) with
  | some (skel, _) => (assemble (cmp := Mono.lex) symmetric skel) == G
  | none => false

/- No image is taken where the powered coordinates are all `1`: here
   `γ = y - 1` vanishes there. -/
#guard
  let G := (y - C 1) * x + z
  let f := G * (x + C 1)
  let h := G * (x + C 2)
  let gamma := termsList (y - C 1 : MvPoly 4 Int Mono.lex)
  let gamma3 : List (Mono 3 × Int) := gamma.map fun t =>
    (((t.1.toArray.extract 1 4).toVector.cast (by simp) : Mono 3), t.2)
  let image := gcdImage? (p := P.m) (coeffsOf f) (coeffsOf h) gamma3
  match interpolateAll? (n := 3) image #[1, 1, 0] (Rand.ofSeed 6) with
  | some (skel, _) => (assemble (cmp := Mono.lex) symmetric skel) == G
  | none => false

/- A known support is solved again from one set of power images. -/
#guard
  let H := x ^ 2 * y * z - C 9 * x * w ^ 2 + y ^ 3
  let coeffs := coeffsOf H
  let image := fun (a : Array F) => some (coeffs.map (evalTerms a))
  match interpolateAll? (n := 3) image #[3, 1, 2] (Rand.ofSeed 2) with
  | none => false
  | some (skel, _) =>
      let support := skel.map fun block => block.map (·.1)
      match solveSkeleton? image support (Rand.ofSeed 3) with
      | none => false
      | some (cs, _) =>
          cs == skel.map fun block => block.map (·.2)

/- An oracle of higher degree in `y` than its bound gives a wrong skeleton
   after `y`, and the extra image of the next variable's solve catches it. -/
#guard
  let H := x * y + z
  let coeffs := coeffsOf H
  let bad := fun (a : Array F) =>
    some ((coeffs.map (evalTerms a)).modify 0 fun c => c + a.getD 0 0 ^ 3 * a.getD 1 0)
  (interpolateAll? (n := 3) bad #[1, 1, 0] (Rand.ofSeed 5)).isNone

/-! # The integer route -/

/-- A sparse gcd whose leading coefficient in `x` is the single term `y w`. -/
private def sparseGcd : MvPoly 4 Int Mono.lex := x ^ 2 * y * w + C 3 * x * z ^ 2 - y * w ^ 3 + C 5

/-- `sparseGcd` times the cofactor `x z + w ^ 2 - 2`. -/
private def sparseLeft : MvPoly 4 Int Mono.lex := sparseGcd * (x * z + w ^ 2 - C 2)
/-- `sparseGcd` times the cofactor `x ^ 2 + y z + 1`, coprime to that of `sparseLeft`. -/
private def sparseRight : MvPoly 4 Int Mono.lex := sparseGcd * (x ^ 2 + y * z + C 1)

/- The integer route certifies the gcd of a sparse nonmonic pair. -/
#guard
  match (intZippelCert? Mono.lex zippelPrimeFuel sparseLeft sparseRight
      (Rand.ofSeed 0)).1 with
  | some cert => checkGcd sparseLeft sparseRight cert && cert.gcd == sparseGcd
  | none => false

/- The concrete integer producer reaches it: with the heuristic and Brown
   both disabled, nothing else could produce this gcd. -/
#guard
  let cfg := { GcdConfig.default with heuristicBitBudget := 0, brownPrimeFuel := 0 }
  match (intConcreteProposal Mono.lex cfg sparseLeft sparseRight).cert? with
  | some cert => cert.gcd == sparseGcd
  | none => false

/- No variable has a single-term leading coefficient in either input, but
   the gcd is monic in `x` and `w`, so the constant-leading-coefficient
   attempt finds it. -/
#guard
  let g := x ^ 2 + y * z + w + C 1
  let f := g * ((x + w) * (y + z) + C 2)
  let h := g * ((x + y) * (z + w) + C 3)
  zippelMain? f h == none &&
  match (intZippelCert? Mono.lex zippelPrimeFuel f h (Rand.ofSeed 0)).1 with
  | some cert => checkGcd f h cert && cert.gcd == g
  | none => false

/- The gcd's leading coefficient is a constant other than one in `x` and
   no constant in the other variables, so the images in `x` are scaled to the
   integer gcd `2` of the leading coefficients' contents. -/
#guard
  let g := C 2 * x + C 3 * y * z + y * w + C 1
  let f := g * ((x + w) * (y + z) + C 2)
  let h := g * (C 3 * (x + y) * (z + w) + C 5)
  zippelMain? f h == none &&
  match (intZippelCert? Mono.lex zippelPrimeFuel f h (Rand.ofSeed 0)).1 with
  | some cert => checkGcd f h cert && cert.gcd == g
  | none => false

/- No variable has a single-term leading coefficient in either input, and
   the gcd's leading coefficient is constant in none, so the
   constant-leading-coefficient attempt finds nothing and the route declines. -/
#guard
  let g := x * y + y * z + z * w + w * x + C 1
  let f := g * (x * y + z * w + C 2)
  let h := g * (x * z + y * w + C 3)
  (intZippelCert? Mono.lex zippelPrimeFuel f h (Rand.ofSeed 0)).1.isNone

/- A degree bound far beyond the input size is not sparse work. -/
#guard
  let f := (x + C 1) * (x + y ^ 200 + C 1)
  let h := (x + C 1) * (x ^ 2 + y ^ 200 + C 2)
  (intZippelCert? Mono.lex zippelPrimeFuel f h (Rand.ofSeed 0)).1.isNone

/- Dense inputs stay with Brown. -/
#guard
  let box := (x + y + C 1) * (z + w + C 1) * (x + z + C 2) * (y + w + C 3)
  let f := box * (x + C 1)
  let h := box * (y + C 2)
  (intZippelCert? Mono.lex zippelPrimeFuel f h (Rand.ofSeed 0)).1.isNone

end Hex.MvPoly.ZippelTests
