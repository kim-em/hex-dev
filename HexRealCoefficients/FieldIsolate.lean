/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.IsolationCheck

public section

/-! Propose ordered dyadic root intervals from the shared prepared Tarski query.
Every proposal is later checked by `IsolationReplay.build`; this search carries
no semantic proof obligation. -/

namespace Hex.RCF.RealCoefficients.FieldIsolate

variable {E : Type u} [Zero E] [DecidableEq E] [One E] [Add E] [Sub E]
  [Mul E] [NatCast E]

/-- The Tarski query value of the constant query `1` on `(lower, upper)`, from the
remainder chains of `total`. It is the number of distinct roots of `head` there
when the chains are valid for `head` and `point` and `sign` are exact. `none`
when `lower ≥ upper` or `sign` gives zero at either endpoint. -/
private def count? (sign : E → Int) (point : Dyadic → E)
    (head : DensePoly E) (total : TarskiCertificate E E Unit)
    (lower upper : Dyadic) : Option Int := do
  if !(decide (lower < upper)) || sign (head.eval (point lower)) == 0 ||
      sign (head.eval (point upper)) == 0 then
    none
  else
    some <| (TarskiCertificate.fromChains sign (EndpointSigns.ofSign sign) ()
      head 1 (.finite (point lower)) (.finite (point upper))
      total.squarefree total.remainders).value

/-- Try `(-2 ^ e, 2 ^ e)` for increasing `e` from `exponent` and return the first
bracket whose computed count is `total.value`. An unavailable count is skipped;
`none` when no bracket matches within the fuel. -/
private def bracket? (sign : E → Int) (point : Dyadic → E)
    (head : DensePoly E) (total : TarskiCertificate E E Unit) :
    Nat → Nat → Option (Dyadic × Dyadic)
  | 0, _ => none
  | fuel + 1, exponent =>
      let bound := Dyadic.ofInt ((2 : Int) ^ exponent)
      let lower := -bound
      match count? sign point head total lower bound with
      | some n =>
          if n == total.value then some (lower, bound)
          else bracket? sign point head total fuel (exponent + 1)
      | none => bracket? sign point head total fuel (exponent + 1)

/-- Whether `sign` shows `|c| < 2 ^ exponent * lead` for a positive `lead`.
An undetermined sign counts as failure. -/
private def dominates (sign : E → Int) (point : Dyadic → E) (lead : E)
    (exponent : Nat) (c : E) : Bool :=
  let scaled := point (Dyadic.ofInt ((2 : Int) ^ exponent)) * lead
  sign (scaled - c) > 0 && sign (scaled + c) > 0

/-- The first exponent `e, 2e + 1, …` from `exponent` that passes `test`. Each
step doubles the bit length of `2 ^ e`, so the fuel cannot run out before the
exponent outgrows memory. -/
private def grow? (test : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, exponent =>
      if test exponent then some exponent else grow? test fuel (2 * exponent + 1)

/-- The least exponent in `(lower, upper]` passing `test`, given that `upper`
passes, `test` is monotone and the fuel is at least `⌈log₂ (upper - lower)⌉`;
otherwise only some passing exponent. -/
private def least (test : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, upper => upper
  | fuel + 1, lower, upper =>
      if upper ≤ lower + 1 then upper
      else
        let mid := (lower + upper) / 2
        if test mid then least test fuel lower mid else least test fuel mid upper

/-- A Fujiwara bound for `head`: an `e` with `|aᵢ| < 2 ^ (e * (n - i)) * |aₙ|`
for every lower coefficient, as decided by `sign`, and the least one when that
test is monotone in `e`, as it is for an exact sign. Every real root then lies
strictly inside `(-2 ^ (e + 1), 2 ^ (e + 1))`. -/
private def fujiwara? (sign : E → Int) (point : Dyadic → E) (head : DensePoly E) :
    Option Nat :=
  let n := head.natDegree
  let leading := head.coeff n
  let lead := if sign leading < 0 then 0 - leading else leading
  if n == 0 || sign lead ≤ 0 then none
  else
    let test := fun exponent =>
      (List.range n).all fun i =>
        dominates sign point lead (exponent * (n - i)) (head.coeff i)
    if test 0 then some 0
    else do
      let upper ← grow? test 64 1
      some (least test 64 (upper / 2) upper)

/-- A dyadic point strictly inside `(lower, upper)` at which `sign` of `head` is
nonzero, trying the midpoint of `(lower, upper)`, then of `(lower, mid)`, and so
on toward `lower`; `none` when the fuel runs out first. -/
private def pivot? (sign : E → Int) (point : Dyadic → E)
    (head : DensePoly E) (lower upper : Dyadic) : Nat → Option Dyadic
  | 0 => none
  | fuel + 1 =>
      let mid := (lower + upper) >>> (1 : Int)
      if decide (lower < mid) && decide (mid < upper) &&
          sign (head.eval (point mid)) != 0 then
        some mid
      else pivot? sign point head lower mid fuel

/-- Propose isolating intervals in `(lower, upper)` from the supplied count `n`,
which is taken on trust. At any fuel, zero gives no intervals and one gives the
interval itself when its endpoints are strictly ordered. A larger count tries at
most `head.natDegree + 1` pivots, requires the two computed counts to add up to
`n`, and visits the left half before the right with one less unit of fuel.
`none` for a negative count, an unordered singleton, exhausted fuel for a split,
an unavailable pivot or count, or inconsistent counts. -/
private def visit? (sign : E → Int) (point : Dyadic → E)
    (head : DensePoly E) (total : TarskiCertificate E E Unit) :
    Nat → Dyadic → Dyadic → Int → Option (List DyadicInterval)
  | _, _, _, 0 => some []
  | _, lower, upper, 1 =>
      if h : lower < upper then some [⟨lower, upper, h⟩] else none
  | 0, _, _, _ => none
  | fuel + 1, lower, upper, n => do
      if n < 0 then none
      else
        let mid ← pivot? sign point head lower upper (head.natDegree + 1)
        let left ← count? sign point head total lower mid
        let right ← count? sign point head total mid upper
        if left + right != n then none
        else
          let before ← visit? sign point head total fuel lower mid left
          let after ← visit? sign point head total fuel mid upper right
          some (before ++ after)

/-- Separate two adjacent isolating intervals. With positive fuel, a pair with
`left.upper < right.lower` is returned unchanged. When the endpoints touch, both
intervals are pulled inward by `2 ^ (-shift)` times the smaller width, halving
the displacement on each retry, and the pair is accepted when both counts are
one. `none` for overlap, reversed order or exhausted fuel. -/
private def gap? (sign : E → Int) (point : Dyadic → E)
    (head : DensePoly E) (total : TarskiCertificate E E Unit)
    (left right : DyadicInterval) : Nat → Nat → Option (DyadicInterval × DyadicInterval)
  | 0, _ => none
  | fuel + 1, shift =>
      if left.upper < right.lower then some (left, right)
      else if left.upper != right.lower then none
      else
        let width := if left.width ≤ right.width then left.width else right.width
        let delta := width >>> (Int.ofNat shift)
        let upper := left.upper - delta
        let lower := right.lower + delta
        if hu : left.lower < upper then
          if hl : lower < right.upper then
            if count? sign point head total left.lower upper == some 1 &&
                count? sign point head total lower right.upper == some 1 then
              some (⟨left.lower, upper, hu⟩, ⟨lower, right.upper, hl⟩)
            else gap? sign point head total left right fuel (shift + 1)
          else gap? sign point head total left right fuel (shift + 1)
        else gap? sign point head total left right fuel (shift + 1)

/-- Separate adjacent isolating intervals from left to right, carrying the
adjusted right interval into the next pair. Each pair costs one unit of fuel and
calls `gap?` with 64 attempts starting at shift two. `none` when a pair fails or
the fuel runs out before an empty or single-interval tail. -/
private def separate? (sign : E → Int) (point : Dyadic → E)
    (head : DensePoly E) (total : TarskiCertificate E E Unit) :
    Nat → List DyadicInterval → Option (List DyadicInterval)
  | _, [] => some []
  | _, [single] => some [single]
  | 0, _ => none
  | fuel + 1, left :: right :: rest => do
      let (left', right') ← gap? sign point head total left right 64 2
      let tail ← separate? sign point head total fuel (right' :: rest)
      some (left' :: tail)

/-- Continue bounded bisection from a proposed total root-count query.
The bracket tries `±2 ^ e` for `e < 32`, then shrinks the Fujiwara bound of
`head` to a `±2 ^ e` holding every real root, the least one when `sign` is exact.
The caller checks the resulting isolation and every required sign separately. -/
def fromQuery? (sign : E → Int) (point : Dyadic → E)
    (head : DensePoly E) (total : TarskiCertificate E E Unit)
    (depth : Nat := 128) : Option IsolationCert :=
  if total.value < 0 then none
  else if total.value == 0 then some ⟨#[]⟩
  else do
    let (lower, upper) ← (bracket? sign point head total 32 0).orElse fun _ => do
      let exponent ← fujiwara? sign point head
      let holds := fun k =>
        let bound := Dyadic.ofInt ((2 : Int) ^ k)
        count? sign point head total (-bound) bound == some total.value
      if holds (exponent + 1) then
        let bound := Dyadic.ofInt ((2 : Int) ^ least holds 64 31 (exponent + 1))
        some (-bound, bound)
      else none
    let intervals ← visit? sign point head total depth lower upper total.value
    let intervals ← separate? sign point head total intervals.length intervals
    some ⟨intervals.toArray⟩

/-- Fraction-free root-interval proposals over ordinary coefficient-ring
arithmetic. The normalizer is explicit; no inverse operation is required.
Missing or unresolved signs must be rejected by the enclosing finite replay. -/
def proposeWith? [Neg E] (sign : E → Int) (point : Dyadic → E)
    (normalize : DensePoly E → E × DensePoly E)
    (head : DensePoly E) (depth : Nat := 128) : Option IsolationCert :=
  match TarskiCertificate.certify sign (EndpointSigns.ofSign sign) normalize
      () head (1 : DensePoly E) .negInf .posInf with
  | none => none
  | some total => fromQuery? sign point head total depth

/-- A bounded bisection search over exact root counts. `depth` bounds nested
bisection; the default preserves the existing 128-level attempt. Failure
returns no proposal. Every returned interval is still checked by replay. -/
def propose? [Neg E] [Inv E] (sign : E → Int) (point : Dyadic → E)
    (head : DensePoly E) (depth : Nat := 128) : Option IsolationCert :=
  match Sturm.prepare sign head .negInf .posInf with
  | none => none
  | some domain =>
      let total : TarskiCertificate E E Unit :=
        Sturm.certifyPrepared () domain (1 : DensePoly E)
      fromQuery? sign point head total depth

end Hex.RCF.RealCoefficients.FieldIsolate
