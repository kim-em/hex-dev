/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificateCombination
public import HexGroebner.CertificateCombinations
public import HexGroebner.CertificatePairBatch
public meta import HexGroebner.CertificatePairBatch
public meta import HexGroebner.Monomial

public section

/-! Native-versus-portable agreement of the sparse quotient-identity accumulator
`Certificate.combinationAttempt`: true and false identities, cancellation,
repeated indices, every supported-range boundary (modulus, arity, exponent
width, bignum scalars, index range) and every non-canonical input shape. -/

namespace Hex.Groebner.CombinationConformance
open Certificate

abbrev Poly := Hex.MvPoly.Kernel.PolyList Nat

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

/-! Native-versus-portable agreement of the divisions `dividesAttempt`: random
bases, which are rarely Gröbner bases, so that divisions fail by a missing
divisor as well as by fuel; every fuel and cap boundary around the steps taken;
and every supported-range boundary. Computed reduced bases, whose divisions all
reach zero, are checked in `BasisConformance`. -/

/-- A canonical polynomial made monic in `order` over a prime `p`. -/
def monic (p : Nat) (order : TermOrder) (f : Poly) : Poly :=
  match leading order f with
  | some (_, c) =>
    let inv := Id.run do
      -- Fermat inverse by square-and-multiply.
      let mut result := 1
      let mut base := c % p
      let mut e := p - 2
      for _ in [:64] do
        if e % 2 == 1 then result := result * base % p
        base := base * base % p
        e := e / 2
      return result
    sum (.prime p) (f.map fun t => [(t.1, t.2 * inv % p)])
  | none => f

/-- Equal native-division results, stops included. -/
def sameDivides : Option (Except (Nat × DivideCounts) (List Bool × DivideCounts)) →
    Option (Except (Nat × DivideCounts) (List Bool × DivideCounts)) → Bool
  | none, none => true
  | some (.ok a), some (.ok b) => a == b
  | some (.error a), some (.error b) => a == b
  | _, _ => false

def agreeDividesWith (p n : Nat) (order : TermOrder) (basis : Array Poly)
    (entries : List (Nat × Nat × Nat)) (caps : DivideCaps) : Bool :=
  sameDivides (dividesAttempt p n order basis entries caps)
    (dividesAttemptPortable p n order basis entries caps)

def agreeDivides (p n : Nat) (order : TermOrder) (basis : Array Poly)
    (entries : List (Nat × Nat × Nat)) (cap : Nat) : Bool :=
  agreeDividesWith p n order basis entries ⟨cap, cap, cap, cap, 1, 1, 1, 1, 1⟩

/-- Caps at the given bounds, rates 5 per step, 3 per term and 7 per new
monomial of work and 2 per term and 11 per new monomial of bytes. -/
def rated (steps pushes work bytes : Nat) : DivideCaps := ⟨steps, pushes, work, bytes, 5, 3, 7, 2, 11⟩

/-- Every ordered pair of a basis, with fuels and every cap around the counts
taken. -/
def dividesAgree (p n : Nat) (order : TermOrder) (basis : Array Poly) : Bool := Id.run do
  let pairs := (List.range basis.size).flatMap fun i => (List.range basis.size).map fun j => (i, j)
  for fuel in [0, 1, 2, 5, 1000, 2^70] do
    let entries := pairs.map fun (i, j) => (i, j, fuel)
    let c : DivideCounts := match dividesAttemptPortable p n order basis entries (.free (2^70)) with
      | some (.ok (_, c)) => c
      | _ => {}
    let around (x : Nat) := [0, x / 2, x - 1, x, x + 1, 2^63 - 1, 2^63, 2^70]
    for cap in around c.steps do
      for pcap in around c.pushes do
        if !agreeDividesWith p n order basis entries (rated cap pcap (2^70) (2^70)) then return false
    let cost := 5 * c.steps + 3 * c.terms + 7 * c.pushes
    let bytes := 2 * c.terms + 11 * c.pushes
    for work in around cost do
      if !agreeDividesWith p n order basis entries (rated (2^70) (2^70) work (2^70)) then return false
    for b in around bytes do
      if !agreeDividesWith p n order basis entries (rated (2^70) (2^70) (2^70) b) then return false
    -- Rates at the range boundary.
    for k in [0:5] do
      for r in [2^48 - 1, 2^48, 2^70] do
        let rates := (List.range 5).map fun x => if x == k then r else 1
        let caps : DivideCaps := ⟨2^70, 2^70, 2^70, 2^70, rates[0]!, rates[1]!, rates[2]!, rates[3]!,
          rates[4]!⟩
        if !agreeDividesWith p n order basis entries caps then return false
  return true

def divideChecks (seed : Nat) : Bool := Id.run do
  for p in [2, 7, 32003, 4294967291] do
    for n in [1, 2, 3, 5] do
      for order in [TermOrder.grlex, .grevlex] do
        for trial in [:4] do
          let mut s := seed + 1000 * trial + 17 * n + p % 1009
          let mut basis : Array Poly := #[]
          for _ in [:4] do
            let (g, s') := poly p n (trial + 2) 4 s
            s := s'
            if g != [] then basis := basis.push (monic p order g)
          if !(dividesAttempt p n order basis [] ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩ matches some (.ok ([], ⟨0, 0, 0⟩))) then
            return false
          if !dividesAgree p n order basis then return false
          -- Outside the range: another order, a non-monic member, a bad index.
          let entries := [(0, basis.size - 1, 100)]
          if !agreeDivides p n .lex basis entries (2^70) then return false
          if !agreeDivides p n (.block [(.grevlex, 1)] .grevlex) basis entries (2^70) then return false
          if !agreeDivides p n order (basis.push [(List.replicate n 0, p - 1)]) entries (2^70) then
            return false
          if !agreeDivides p n order basis [(0, basis.size, 100)] (2^70) then return false
          if !agreeDivides p n order basis [(2^70, 0, 100)] (2^70) then return false
          if !agreeDivides p n order (basis.push (basis[0]!.reverse)) entries (2^70) then return false
  -- Modulus and arity boundaries.
  let one : Array Poly := #[[([1], 1)], [([0], 1)]]
  for p in [0, 1, 2, 4294967291, 4294967296, 2^70] do
    if !agreeDivides p 1 .grevlex one [(0, 1, 5)] (2^70) then return false
  if !agreeDivides 7 0 .grevlex #[[([], 1)]] [(0, 0, 5)] (2^70) then return false
  -- Seven variables pack 9-bit fields: LCM degree 255 is in the range and 256 is not.
  for e in [254, 255, 256] do
    let a : Poly := [([e, 0, 0, 0, 0, 0, 0], 1), ([0, 0, 0, 0, 0, 0, 1], 1)]
    let b : Poly := [([e - 1, 0, 0, 0, 0, 0, 1], 1), ([0, 0, 0, 0, 0, 1, 0], 1)]
    for order in [TermOrder.grlex, .grevlex] do
      if !agreeDivides 7 7 order #[a, b] [(0, 1, 2^70), (1, 0, 3)] (2^70) then return false
  -- 32 variables pack 2-bit fields: LCM degree 1 is in the range, 2 is not.
  for e in [0, 1] do
    let x (j : Nat) : List Nat := (List.range 32).map fun k => if k == j then 1 else 0
    let a : Poly := [(x 0, 1)]
    let b : Poly := [(x e, 1)]
    if !agreeDivides 7 32 .grevlex #[a, b] [(0, 1, 5)] (2^70) then return false
  if !agreeDivides 7 33 .grevlex #[] [] (2^70) then return false
  return true

-- Monomials of bounded total degree, saturating at the bound.
#guard monomialsUpTo 2 2 100 == 6 && monomialsUpTo 0 5 10 == 1 && monomialsUpTo 3 0 10 == 1
#guard monomialsUpTo 7 255 (2 ^ 32 - 1) == 2 ^ 32 - 1 && monomialsUpTo 10 10 (2 ^ 32 - 1) == 184756
#guard divideColumns 2 .grevlex #[[([1, 0], 1)], [([0, 1], 1)]] [(0, 1, 5)] == some divideCeiling

#guard divideChecks 0
#guard divideChecks 98765

/-- `checkPairsBatched` with division entries, against `checkPairs`. -/
def divisionPairChecks : Bool := Id.run do
  let C := Coefficients.prime 7
  -- `x² - y`, `xy - 1`, `y² - x` is the reduced grevlex basis of its ideal.
  let basis : Array Poly := #[[([2, 0], 1), ([0, 1], 6)], [([1, 1], 1), ([0, 0], 6)],
    [([1, 0], 6), ([0, 2], 1)]]
  let accepted := [Pair.divide 0 1 100, .divide 1 2 100, .divide 0 2 100]
  let short := [Pair.divide 0 1 100, .divide 1 2 0, .divide 0 2 100]
  let missing := [Pair.divide 0 1 100, .divide 1 2 100]
  let wrong := [Pair.divide 0 1 100, .divide 1 2 100, .divide 0 3 100]
  for pairs in [accepted, short, missing, wrong] do
    if checkPairsBatched C 2 .grevlex basis pairs != checkPairs C 2 .grevlex basis pairs then return false
  if !checkPairsBatched C 2 .grevlex basis accepted then return false
  if checkPairsBatched C 2 .grevlex basis short then return false
  -- Not a Gröbner basis without its last member: `y² - x` remains.
  let smaller := basis.pop
  if checkPairsBatched C 2 .grevlex smaller [.divide 0 1 100] then return false
  return checkPairs C 2 .grevlex smaller [.divide 0 1 100] == false

#guard divisionPairChecks

end Hex.Groebner.CombinationConformance
