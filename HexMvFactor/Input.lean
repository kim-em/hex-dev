/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexModArith.Modulus
public import HexMvFactor.Point
public import HexMvHensel.Lift

@[expose] public section

/-!
Construction of validated multivariate-Hensel inputs.

Prime divisibility is rejected before the polynomial witness computation.
`witnessOf?` supplies V6, and the completed value is replayed through
`MvHensel.valid` before it leaves this module.  The starting exponent is a
cheap shifted-coefficient heuristic; a successful lift is still checked
exactly and never trusts this estimate.
-/

namespace Hex.MvFactor

open Hex
open Hex.MvPoly

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp] [IsMonomialOrder cmp']

/-- Why a candidate Hensel input was rejected: the prime divides a leading
coefficient, the images are not coprime modulo the prime, or the assembled
input fails validation. -/
inductive InputReject where
  /-- The prime divides the leading coefficient of some image. -/
  | primeDividesLeading
  /-- `MvHensel.witnessOf?` built no coprimality witness: the images are not pairwise
  coprime modulo the prime, or the list is empty, an image is constant, or the exponent is
  zero. Zero images and degree loss are rejected earlier, as `primeDividesLeading`. -/
  | notCoprime
  /-- The assembled input fails `MvHensel.failure?`. -/
  | invalid (failure : MvHensel.Failure)
  deriving Repr, BEq, DecidableEq

/-- Terminal result of the bounded prime loop. -/
inductive InputSearchReject where
  /-- An assembled input failed validation; the loop stops at this prime. -/
  | invalid (failure : MvHensel.Failure)
  /-- Every supplied prime was rejected. -/
  | primesExhausted
  deriving Repr, BEq, DecidableEq

/-- An upper bound on the one-norm of `shift i point target`, in one pass
over the terms: `x_j ↦ x_j + a_j` sends a term `c · ∏ x_j ^ e_j` to a
polynomial of one-norm `|c| · ∏ (1 + |a_j|) ^ e_j`. Used only as a
starting-size heuristic. -/
def shiftedNormBound (i : Fin (n + 1)) (point : Fin n → Int)
    (target : MvPoly (n + 1) Int cmp) : Nat :=
  let bases := (List.finRange n).map fun j => (MvHensel.remainingVar i j, 1 + (point j).natAbs)
  target.termsList.foldl
    (fun total term =>
      total + bases.foldl (fun acc entry => acc * entry.2 ^ term.1[entry.1]) term.2.natAbs)
    0

/-- Twice the shifted one-norm bound, floored at one. -/
def shiftedEstimate (i : Fin (n + 1)) (point : Fin n → Int)
    (target : MvPoly (n + 1) Int cmp) : Nat :=
  max 1 (2 * shiftedNormBound i point target)

/-- The least positive `k` with `p ^ k` above twice the heuristic estimate,
for a prime `p ≥ 2`. The search runs at most `log₂ (2 · estimate) + 1`
steps, the exponent that base two would need. -/
def startingExponent (p estimate : Nat) : Nat :=
  go ((2 * estimate).log2 + 1) 1 p
where
  /-- `go fuel k power` with `power = p ^ k` returns `k` once `power` exceeds
  twice the estimate, and otherwise tries `k + 1`, for at most `fuel` steps. -/
  go : Nat → Nat → Nat → Nat
    | 0, k, _ => k
    | fuel + 1, k, power => if 2 * estimate < power then k else go fuel (k + 1) (power * p)

/-- Exponents tried after reconstruction failures. -/
def exponentSchedule (initial doublings : Nat) : List Nat :=
  (List.range (doublings + 1)).map fun k => initial * 2 ^ k

/-- Whether the prime divides no image leading coefficient, tested without
building the Hensel input. -/
def primeAvoidsLeading (prime : ZMod64.Prime) (images : List ZPoly) : Bool :=
  images.all fun F => F.leadingCoeff % (prime.m : Int) != 0

/-- Build and independently validate an input at one chosen prime and
exponent. -/
def inputAtPrime (i : Fin (n + 1)) (target : MvPoly (n + 1) Int cmp)
    (probe : Probe n cmp cmp') (prime : ZMod64.Prime) (exponent : Nat) :
    Except InputReject (MvHensel.Input n cmp cmp') :=
  if !primeAvoidsLeading prime probe.images then
    .error .primeDividesLeading
  else
    let setup : MvHensel.Setup n :=
      { main := i, point := probe.point, prime, exponent }
    match MvHensel.witnessOf? setup probe.images with
    | none => .error .notCoprime
    | some witness =>
        let inp : MvHensel.Input n cmp cmp' :=
          { setup
            target
            images := probe.images
            leading := probe.leading
            witness }
        match MvHensel.failure? inp with
        | none => .ok inp
        | some failure => .error (.invalid failure)

/-- Try the supplied primes in order and retain the first fully valid input,
each at the starting exponent for its own prime. -/
def inputFromPrimes (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (probe : Probe n cmp cmp')
    (estimate : Nat) : List ZMod64.Prime →
      Except InputSearchReject (MvHensel.Input n cmp cmp')
  | [] => .error .primesExhausted
  | prime :: primes =>
      match inputAtPrime i target probe prime (startingExponent prime.m estimate) with
      | .ok inp => .ok inp
      | .error .primeDividesLeading =>
          inputFromPrimes i target probe estimate primes
      | .error .notCoprime =>
          inputFromPrimes i target probe estimate primes
      | .error (.invalid failure) => .error (.invalid failure)

/-- Small-prime-first bundled supply used by the EEZ route. -/
def factorPrimes (fuel : Nat) : List ZMod64.Prime :=
  (ZMod64.primesBelow 257 257).toList.reverse.take fuel

/-- Construct the first valid Hensel input for an accepted probe. -/
def inputForProbe? (cfg : Config) (i : Fin (n + 1))
    (target : MvPoly (n + 1) Int cmp) (probe : Probe n cmp cmp') :
    Except InputSearchReject (MvHensel.Input n cmp cmp') :=
  let estimate := shiftedEstimate i probe.point target
  inputFromPrimes i target probe estimate (factorPrimes cfg.primeFuel)

end Hex.MvFactor
