/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner.CertificateCombination
import HexGroebner.CertificateCombinations
import HexGroebner.CertificatePairBatch

/-! Native-versus-portable agreement of the sparse quotient-identity accumulator
`Certificate.combinationAttempt`: true and false identities, cancellation,
repeated indices, every supported-range boundary (modulus, arity, exponent
width, bignum scalars, index range) and every non-canonical input shape. -/

namespace Hex.Groebner.CombinationConformance
open Certificate

private abbrev Poly := Hex.MvPoly.Kernel.PolyList Nat

private def step (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

/-- A canonical polynomial with `count` pseudo-random terms (merged by `sum`). -/
private def poly (p n count maxExp : Nat) (seed : Nat) : Poly × Nat := Id.run do
  let mut s := seed
  let mut rows : List Poly := []
  for _ in [:count] do
    let mut e := []
    for _ in [:n] do
      s := step s
      e := (s / 65536 % (maxExp+1)) :: e
    s := step s
    rows := [(e, s / 65536 % (p-1) + 1)] :: rows
  return (sum (.prime p) rows, s)

private def agree (p n : Nat) (basis : Array Poly) (qs : List (Nat × Poly)) (target : Poly) : Bool :=
  combinationAttempt p n basis qs target == combinationAttemptPortable p n basis qs target

/-- The native batch agrees with its body. -/
private def agreeRows (p n : Nat) (basis : Array Poly) (rows : List Row) : Bool :=
  combinationsAttempt p n basis rows == combinationsAttemptPortable p n basis rows

private def negate (p : Nat) (f : Poly) : Poly := f.map fun t => (t.1, p - t.2)

/-- Random identities, their perturbations and malformed variants. -/
def runtimeChecks (seed : Nat) : Bool := Id.run do
  let moduli := [2, 3, 7, 32003, 2147483647, 4294967291]
  for p in moduli do
    for n in [0, 1, 3, 7] do
      for trial in [:6] do
        let mut s := seed + 1000 * trial + 17 * n + p % 1009
        let mut basis : Array Poly := #[]
        for _ in [:4] do
          let (g, s') := poly p n (trial + 2) 5 s
          basis := basis.push g
          s := s'
        let mut qs : List (Nat × Poly) := []
        for k in [:(trial % 4 + 1)] do
          let (q, s') := poly p n (k + 1) 3 s
          qs := (k * 3 % 4, q) :: qs
          s := s'
        let target := match sparseProducts (.prime p) basis qs with
          | some rows => sum (.prime p) rows
          | none => []
        let supported := combinationAttemptPortable p n basis qs target
        if n ≤ 4096 && supported != some true then return false
        if !agree p n basis qs target then return false
        -- A changed coefficient or an extra term falsifies the identity.
        let (extra, _) := poly p n 1 9 s
        if !agree p n basis qs (sum (.prime p) [target, extra]) then return false
        if !agree p n basis qs (target.map fun t => (t.1, t.2 % (p-1) + 1)) then return false
        -- Cancellation: a quotient and its negation sum to zero.
        if let some (k, q) := qs.head? then
          if combinationAttempt p n basis [(k, q), (k, negate p q)] [] != some true then return false
          if !agree p n basis [(k, q), (k, q)] [] then return false
        -- Batches of these rows, all decided, or none with one malformed row.
        let rows : List Row := [(qs, target), (qs, sum (.prime p) [target, extra]),
          (qs, target.map fun t => (t.1, t.2 % (p-1) + 1))]
        if n ≤ 4096 && (combinationsAttempt p n basis rows).isNone then return false
        if !agreeRows p n basis rows then return false
        if !agreeRows p n basis (rows ++ [((7, []) :: qs, target)]) then return false
        if !agreeRows p n basis (((qs, (List.replicate n 0, p) :: target)) :: rows) then return false
        if !agreeRows p n basis [] then return false
        -- Malformed inputs fall outside the supported range.
        if !agree p n basis ((7, []) :: qs) target then return false
        if !agree p n basis ((2^70, []) :: qs) target then return false
        if !agree p n basis qs (target.reverse) then return false
        if !agree p n basis qs ((Hex.MvPoly.Kernel.zeroExp n, 0) :: target) then return false
        if !agree p n basis qs ((Hex.MvPoly.Kernel.zeroExp (n+1), 1) :: target) then return false
        if !agree p n basis qs ((List.replicate n 2147483648, 1) :: target) then return false
        if !agree p n basis qs ((List.replicate n (2^64), 1) :: target) then return false
        if !agree p n basis qs ((List.replicate n 0, p) :: target) then return false
        if !agree p n (basis.push [([0], 1), ([1], 1)]) ((4, [(List.replicate n 0, 1)]) :: qs) target then
          return false
  -- Modulus, arity and exponent boundaries.
  let big := [([2147483647], 1)]
  if combinationAttempt 7 1 #[big] [(0, [([0], 1)])] big != some true then return false
  if combinationAttempt 7 1 #[big] [(0, [([1], 1)])] [([2147483648], 1)] != none then return false
  if combinationAttempt 7 1 #[big] [(0, [([2147483647], 1)])] [] != some false then return false
  -- Exponents sharing their low 20 bits, through several table growths.
  let strided : Poly := ((List.range 2000).reverse.map fun i => ([i * 1048576], i % 6 + 1))
  let pair : Poly := [([1], 1), ([0], 1)]
  let strideTarget := Hex.MvPoly.Kernel.mulMod 7 strided pair
  if combinationAttempt 7 1 #[pair] [(0, strided)] strideTarget != some true then return false
  if !agree 7 1 #[pair] [(0, strided)] strideTarget.tail then return false
  if !agreeRows 7 1 #[pair] [([(0, strided)], strideTarget), ([(0, strided)], strideTarget.tail)] then
    return false
  -- Seven variables pack into 9-bit fields: exponents 255 and 256 straddle the
  -- packed range, and a target exponent of 510 is the largest packed one.
  let wide (e : Nat) : Poly := [([e, 0, 0, 0, 0, 0, 0], 1)]
  for e in [254, 255, 256, 1000] do
    let rows : List Row := [([(0, wide e)], wide (2 * e)), ([(0, wide e)], wide (2 * e + 1)),
      ([(0, wide e)], [([510, 0, 0, 0, 0, 0, 0], 1)]), ([(0, wide e)], [([511, 0, 0, 0, 0, 0, 0], 1)])]
    if combinationsAttempt 7 7 #[wide e] rows !=
        some (rows.map fun r => combinationPortable (.prime 7) #[wide e] r.1 r.2) then return false
  for p in [0, 1, 4294967296, 2^64, 2^70] do
    if !agree p 1 #[[([1], 1)]] [(0, [([0], 1)])] [([1], 1)] then return false
    -- An empty batch is supported whatever the modulus and arity.
    if combinationsAttempt p 5000 #[] [] != some [] then return false
    if !agreeRows p 1 #[[([1], 1)]] [([(0, [([0], 1)])], [([1], 1)])] then return false
  -- Repeated products (p-1)^2 at one key force the lazy reduction.
  let q : Nat := 4294967291
  let unit : Poly := [([0], q - 1)]
  for count in [5, 40] do
    let entries := List.replicate count (0, unit)
    let rows : List Row := [(entries, [([0], count % q)]), (entries, [([0], count + 1)])]
    if combinationsAttempt q 1 #[unit] rows != some [true, false] then return false
    if combinationAttempt q 1 #[unit] entries [([0], count % q)] != some true then return false
  -- 32 variables pack 2-bit fields (operands at most 1, targets at most 2); 33 do not.
  for n in [32, 33] do
    for e in [1, 2] do
      let ex := (List.range n).map fun j => if j % 2 == 1 then e else 0
      let rows : List Row := [([(0, [(ex, 2)])], [(ex.map (2 * ·), 6)]),
        ([(0, [(ex, 2)])], [(ex.map (2 * ·), 5)])]
      if combinationsAttempt 7 n #[[(ex, 3)]] rows != some [true, false] then return false
  if !agree 7 4097 #[] [] [] then return false
  if combinationAttempt 7 4096 #[] [] [] != some true then return false
  if !agree 7 (2^70) #[] [] [] then return false
  return true

#guard runtimeChecks 0
#guard runtimeChecks 12345

/-- `checkPairsBatched` through its normal entry point, against `checkPairs`:
a long pair list, accepted, and the same list with a final row of more
quotients than basis members, rejected. -/
def pairChecks : Bool :=
  let C := Coefficients.prime 7
  let basis : Array Poly := #[[([1], 1)]]
  let long := List.replicate 100000 (Pair.reduce 0 0 [])
  let over := long ++ [Pair.reduce 0 0 [(0, [([0], 1)]), (0, [([0], 1)])]]
  checkPairsBatched C 1 .grevlex basis long && checkPairs C 1 .grevlex basis long &&
    !checkPairsBatched C 1 .grevlex basis over && !checkPairs C 1 .grevlex basis over

#guard pairChecks

end Hex.Groebner.CombinationConformance
