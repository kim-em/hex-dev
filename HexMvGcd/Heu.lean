/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexModular.SymMod
public import HexMvGcd.Fast

@[expose] public section

/-! Bounded route-2 proposal and concrete coefficient backends. -/

namespace Hex.MvPoly

universe u

/-- Mixed-radix stride of variable `i`. -/
def heuristicStride {n : Nat} (degrees : Mono n) (i : Fin n) : Nat :=
  (List.finRange n).foldl
    (fun stride j =>
      if j.val < i.val then stride * (degrees[j] + 1) else stride) 1

/-- Number of collision-free mixed-radix coefficient slots. -/
def heuristicSlots {n : Nat} (degrees : Mono n) : Nat :=
  (List.finRange n).foldl (fun slots i => slots * (degrees[i] + 1)) 1

/-- Decode a Kronecker digit position back to its exponent vector. -/
def heuristicDecode {n : Nat} (degrees : Mono n) (index : Nat) : Mono n :=
  Hex.Vector.ofFn' fun i =>
    index / heuristicStride degrees i % (degrees[i] + 1)

/-- The nonzero symmetric base-`base` digits of `value` at positions
`offset, …, offset + count - 1`, low first, one division per digit and
stopping once the value is exhausted. -/
def heuristicDigitsLoop (base : Nat) : Int → Nat → Nat → List (Nat × Int)
  | _, _, 0 => []
  | value, offset, count + 1 =>
      if value = 0 then []
      else
        let digit := Modular.symMod value base
        let rest := heuristicDigitsLoop base ((value - digit) / Int.ofNat base)
          (offset + 1) count
        if digit = 0 then rest else (offset, digit) :: rest

/-- The same digits as `heuristicDigitsLoop`. For odd `base ≥ 3` a long range
is split in half at `base ^ (count / 2)`: the low half is exactly the
symmetric residue modulo that power, so the work is a few big multiplications
and divisions rather than one division of the whole value per digit. The
count is first cut to the number of digits the value can have, which also
bounds the powers. -/
def heuristicDigits (base : Nat) (value : Int) (offset count : Nat) :
    List (Nat × Int) :=
  if base < 3 || base % 2 = 0 then heuristicDigitsLoop base value offset count
  else
    let count := min count ((value.natAbs.log2 + 1) / base.log2 + 2)
    if value = 0 then []
    else if count ≤ 16 then heuristicDigitsLoop base value offset count
    else
      let half := count / 2
      let modulus := base ^ half
      let low := Modular.symMod value modulus
      heuristicDigits base low offset half ++
        heuristicDigits base ((value - low) / Int.ofNat modulus) (offset + half)
          (count - half)
termination_by count
decreasing_by all_goals omega

/-- Largest absolute input coefficient. -/
def heuristicCoeffNorm {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (p : MvPoly n Int cmp) : Nat :=
  p.termsList.foldl (fun bound term => max bound term.2.natAbs) 0

/-- Collision-free mixed-radix evaluation. -/
def heuristicEval {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (degrees : Mono n) (base : Nat) (p : MvPoly n Int cmp) : Int :=
  eval (fun i => Int.ofNat base ^ heuristicStride degrees i) p

/-- Reconstruct a sparse integer polynomial from symmetric Kronecker digits.
Positions beyond the mixed-radix box are ignored. -/
def heuristicReconstruct {n : Nat}
    {cmp : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp] (degrees : Mono n) (base : Nat)
    (value : Int) : MvPoly n Int cmp :=
  ofTerms <| (heuristicDigits base value 0 (heuristicSlots degrees)).map
    fun entry => (heuristicDecode degrees entry.1, entry.2)

/-- One genuine GCDHEU candidate over integers.  Accidental factors in the
evaluated cofactors remain possible and are intentionally left for
`intCheckedCandidate?` to reject. -/
def intHeuristicCandidateAt {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (f h : MvPoly n Int cmp) (base : Nat) : MvPoly n Int cmp :=
  let fPrimitive := primPart f
  let hPrimitive := primPart h
  let degrees := Mono.lcm fPrimitive.degrees hPrimitive.degrees
  let fValue := heuristicEval degrees base fPrimitive
  let hValue := heuristicEval degrees base hPrimitive
  let value : Int := Int.ofNat (Int.gcd fValue hValue)
  let raw := heuristicReconstruct (cmp := cmp) degrees base value
  let commonContent := GcdOps.gcd (content f) (content h)
  polyNormalize (C commonContent * primPart raw)

/-- Projected bit cost of one mixed-radix evaluation. -/
def intHeuristicCost {n : Nat}
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (f h : MvPoly n Int cmp) (base : Nat) : Nat :=
  let degrees := Mono.lcm f.degrees h.degrees
  let coeffBits := Nat.log2
    (max 2 (max (heuristicCoeffNorm f) (heuristicCoeffNorm h))) + 1
  coeffBits + heuristicSlots degrees * (Nat.log2 (max 2 base) + 1)

/-- Retry GCDHEU while charging every growing evaluation against the caller's
projected-bit budget. `tick` runs before each evaluation, so a caller in
`CoreM` can raise the heartbeat error between them; candidates are accepted
only through `intCheckedCandidateM`. -/
def intHeuristicLoopM {m : Type → Type v} [Monad m] (tick : m PUnit) {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (f h : MvPoly n Int cmp) : Nat → Nat → m (Option (GcdCert n Int cmp))
  | _, 0 => pure none
  | base, remaining + 1 => do
      tick
      let cost := intHeuristicCost f h base
      if cost > remaining + 1 then pure none
      else
        match ← intCheckedCandidateM tick f h (intHeuristicCandidateAt f h base) with
        | some cert => pure (some cert)
        | none =>
            intHeuristicLoopM tick f h (2 * base + 1)
              (remaining + 1 - max 1 cost)
termination_by _ remaining => remaining
decreasing_by
  omega

/-- Route 2 over integers, ticking once per evaluation. -/
def intHeuristicCertM {m : Type → Type v} [Monad m] (tick : m PUnit) {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (cfg : GcdConfig) (f h : MvPoly n Int cmp) :
    m (Option (GcdCert n Int cmp)) :=
  let norm := max (heuristicCoeffNorm f) (heuristicCoeffNorm h)
  let base := max 3 (2 * norm + 1)
  intHeuristicLoopM tick f h base cfg.heuristicBitBudget

/-- Route 2 over integers: `intHeuristicCertM` with no tick. -/
def intHeuristicCert? {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [IsMonomialOrder cmp]
    (cfg : GcdConfig) (f h : MvPoly n Int cmp) :
    Option (GcdCert n Int cmp) :=
  Id.run (intHeuristicCertM (pure PUnit.unit) cfg f h)

/-- The gcd producer over `FpPoly p` coefficients: route 1 through `fpFastProposal`. -/
instance fpPolyProducer {p : Nat} [hp : ZMod64.Bounds p]
    [ZMod64.PrimeModulus p] : GcdProducer (@FpPoly p hp) where
  propose := fun cmp _ cfg f h => fpFastProposal cmp cfg f h

end Hex.MvPoly
