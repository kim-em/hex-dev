/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificateReplayNative

public section

/-! Native-versus-portable agreement of packed derivation replay
`Certificate.replayAttempt`: random derivations with true and false roots,
cancellation, exact and exceeded cost caps, every supported-range boundary
(modulus, arity, exponent width, bignum scalars and indices) and malformed
references, scalars and factors. -/

namespace Hex.Groebner.ReplayNativeConformance
open Certificate

private abbrev Poly := Hex.MvPoly.Kernel.PolyList Nat

private def step (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2^64

/-- A canonical polynomial with up to `count` pseudo-random terms. -/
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

/-- A random derivation over `g` generators with `count` nodes. -/
private def derivation (p n g count : Nat) (seed : Nat) : List Node × Nat := Id.run do
  let mut s := seed
  let mut nodes : Array Node := #[]
  for k in [:count] do
    s := step s
    let pick := s / 65536 % 6
    s := step s
    let a := if k = 0 then 0 else s / 65536 % k
    s := step s
    let b := if k = 0 then 0 else s / 65536 % k
    let (f, s') := poly p n (s % 3 + 1) 2 s
    let node := if k = 0 || pick = 0 then Node.generator (a % g)
      else match pick with
      | 1 => .zero
      | 2 | 3 => .add a b
      | 4 => .scale (s / 7 % p) a
      | _ => .multiply f a
    s := s'
    nodes := nodes.push node
  return (nodes.toList, s)

private def agree (p n : Nat) (gens : Array Poly) (nodes : List Node) (roots : Array Nat)
    (targets : Array Poly) (cap : Nat) : Bool :=
  replayAttempt p n gens nodes roots targets cap ==
    replayAttemptPortable p n gens nodes roots targets cap

/-- Random derivations, their perturbations and malformed variants. -/
def runtimeChecks (seed : Nat) : Bool := Id.run do
  for p in [2, 3, 7, 32003, 2147483647, 4294967291] do
    for n in [0, 1, 3, 7] do
      for trial in [:6] do
        let mut s := seed + 1000 * trial + 17 * n + p % 1009
        let mut gens : Array Poly := #[]
        for _ in [:3] do
          let (f, s') := poly p n (trial + 2) 4 s
          gens := gens.push f
          s := s'
        let (nodes, s') := derivation p n gens.size (4 * trial + 3) s
        s := s'
        let some values := replay (.prime p) n gens nodes #[] | return false
        let roots : Array Nat := #[values.size - 1, s % values.size, 0]
        let targets := roots.map fun r => values[r]!
        let cost := replayCost n gens targets nodes values
        if (replayAttempt p n gens nodes roots targets cost).map (·.1) != some true then return false
        if !agree p n gens nodes roots targets cost then return false
        if !agree p n gens nodes roots targets (2^70) then return false
        if cost > 0 && replayAttempt p n gens nodes roots targets (cost - 1) != none then return false
        -- A changed or extra target term falsifies the comparison.
        let (extra, _) := poly p n 1 9 s
        let wrong := targets.set! 0 (sum (.prime p) [targets[0]!, extra])
        if !agree p n gens nodes roots wrong cost then return false
        if !agree p n gens nodes #[0, 1, 2] targets cost then return false
        if !agree p n gens nodes #[0, 2^70, 1] targets cost then return false
        if !agree p n gens nodes #[0, values.size, 1] targets cost then return false
        if !agree p n gens nodes roots (targets.pop) cost then return false
        -- Cancellation: a value plus its negation.
        let neg := Node.scale (p - 1) (nodes.length - 1)
        let cancel := nodes ++ [neg, .add (nodes.length - 1) nodes.length]
        if !agree p n gens cancel #[nodes.length + 1] #[[]] (2^70) then return false
        -- Malformed references, scalars and factors.
        for bad in [Node.add nodes.length 0, .add 0 (2^70), .scale 0 nodes.length,
            .scale p 0, .scale (2^70) 0, .generator gens.size, .generator (2^70),
            .multiply [] nodes.length, .multiply [(Hex.MvPoly.Kernel.zeroExp n, 0)] 0,
            .multiply [(Hex.MvPoly.Kernel.zeroExp n, p)] 0,
            .multiply [(Hex.MvPoly.Kernel.zeroExp (n+1), 1)] 0,
            .multiply [(List.replicate n 2147483648, 1)] 0,
            .multiply [(List.replicate n (2^64), 1)] 0,
            .multiply [(Hex.MvPoly.Kernel.zeroExp n, 1), (Hex.MvPoly.Kernel.zeroExp n, 1)] 0] do
          if !agree p n gens (nodes ++ [bad]) roots targets (2^70) then return false
        -- Non-canonical generators and targets.
        if !agree p n (gens.push (extra ++ extra)) nodes roots targets (2^70) then return false
        if !agree p n gens nodes roots (targets.set! 1 (targets[1]!.reverse)) (2^70) then return false
  -- Exponent boundaries: products reaching 2^31 are refused, those below are not.
  let top : Poly := [([2147483646], 1)]
  let one : Poly := [([1], 1)]
  let two : Poly := [([2], 1)]
  if replayAttempt 7 1 #[top] [.generator 0, .multiply one 0] #[1] #[[([2147483647], 1)]] (2^70)
      != some (true, #[1, 1], #[0, 31]) then return false
  if replayAttempt 7 1 #[top] [.generator 0, .multiply two 0] #[1] #[[]] (2^70) != none then
    return false
  if !agree 7 1 #[top] [.generator 0, .multiply two 0] #[1] #[[]] (2^70) then return false
  -- A product of the zero value with any canonical factor is zero.
  if replayAttempt 7 1 #[] [.zero, .multiply two 0] #[1] #[[]] (2^70) != some (true, #[0, 0], #[0, 0]) then
    return false
  -- A wide intermediate exponent that cancels modulo a composite modulus.
  let wide : Poly := [([2147483647], 2), ([1], 1)]
  for cap in [0, 19, 20, 21, 2^62, 2^63, 2^70] do
    if !agree 4 1 #[wide] [.generator 0, .multiply wide 0] #[1] #[[([2], 1)]] cap then return false
  if replayAttempt 4 1 #[wide] [.generator 0, .multiply wide 0] #[1] #[[([2], 1)]] (2^70) |>.isNone then
    return false
  -- Unused values, a long cheap derivation and the input part of the cost.
  let chain : List Node := .generator 0 :: (List.range 200).map fun k => Node.scale 3 k
  if !agree 7 1 #[one] chain #[0] #[one] (2^70) then return false
  let some chainValues := replay (.prime 7) 1 #[one] chain #[] | return false
  let cost := replayCost 1 #[one] #[one] chain chainValues
  for cap in [0, 2, cost - 1, cost, cost + 1, 2^62] do
    if !agree 7 1 #[one] chain #[0] #[one] cap then return false
  if replayAttempt 7 1 #[one] chain #[0] #[one] cost |>.isNone then return false
  if !agree 7 1 #[one] (List.replicate 1000 .zero) #[0] #[[]] 999 then return false
  if !agree 7 1 #[one] (List.replicate 1000 .zero) #[0] #[[]] 1002 then return false
  for p in [0, 1, 4294967296, 2^64, 2^70] do
    if !agree p 1 #[one] [.generator 0] #[0] #[one] (2^70) then return false
  if !agree 7 4097 #[] [.zero] #[0] #[[]] 0 then return false
  let cost := replayCost 4096 #[] #[[]] [.zero] #[[]]
  if replayAttempt 7 4096 #[] [.zero] #[0] #[[]] cost != some (true, #[0], #[0]) then return false
  if replayAttempt 7 4096 #[] [.zero] #[0] #[[]] (cost - 1) != none then return false
  -- Empty generators still cost their entries.
  let empties : Array Poly := Array.replicate 100 []
  let cost := replayCost 1 empties #[[]] [.generator 99] #[[]]
  if replayAttempt 7 1 empties [.generator 99] #[0] #[[]] cost != some (true, #[0], #[0]) then return false
  if replayAttempt 7 1 empties [.generator 99] #[0] #[[]] (cost - 1) != none then return false
  if !agree 7 (2^70) #[] [.zero] #[0] #[[]] 0 then return false
  return true

#guard runtimeChecks 0
#guard runtimeChecks 12345

end Hex.Groebner.ReplayNativeConformance
