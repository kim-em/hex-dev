/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexPoly.Euclid.DivGcd
import all HexPoly.Euclid.DivGcd

public section

/-!
Interruptible forms of multiplication, composition, long division, the
remainder, the Euclidean gcd and the extended gcd. Each `fooM` runs in a
caller's monad and calls the caller's `tick` once per row of a product, per
Horner step, per elimination step of long division and per Euclidean step
(whose Bézout products go through `mulM`), and `fooM_id` states that at `Id`
with the trivial tick it is the pure `foo`. A tactic passes `Core.checkSystem`,
so one long polynomial operation stops at the heartbeat limit or on
cancellation. Polling is cooperative: between two ticks there is one row of a
product, one Horner step (a product with the inner polynomial) or one
elimination step with its degree scan, and a run can exceed its budget by that
much before it stops. The pure definitions, their compiled implementations and
their proofs are unchanged.
-/
namespace Hex


namespace DensePoly

variable {R : Type} [Zero R] [DecidableEq R] {m : Type → Type} [Monad m]

/-- `p * q` by the schoolbook convolution of `mulImpl`, running `tick` before
each row and once after the last, so the work between ticks is one row: a
coefficient of `p` times all of `q`. -/
@[expose] def mulM [Add R] [Mul R] (tick : m Unit) (p q : DensePoly R) :
    m (DensePoly R) := do
  if p.isZero || q.isZero then pure 0 else
    let size := p.size + q.size - 1
    let coeffs ← (List.range p.size).foldlM
      (fun acc i => do
        tick
        let pi := p.coeff i
        pure <| (List.range q.size).foldl
          (fun acc j =>
            let k := i + j
            acc.set! k (acc.getD k (Zero.zero : R) + pi * q.coeff j))
          acc)
      (Array.replicate size (Zero.zero : R))
    tick
    pure (ofCoeffs coeffs)

theorem mulM_id [Add R] [Mul R] (p q : DensePoly R) :
    Id.run (mulM (pure ()) p q) = p * q := by
  change _ = mul p q
  rw [mul_eq_impl]
  unfold mulM mulImpl
  split
  · rfl
  · simp only [Id.run_pure, pure_bind, List.foldlM_pure]

/-- `mulM` with the coefficient products through `mul`: when neither factor is zero it runs
`tick` before each row and once after the last, and `mul` runs each coefficient product
of a row, so a caller whose coefficients are polynomials can also poll within each
product. A zero factor returns `0` without ticking. -/
@[expose] def mulWithM [Add R] (tick : m Unit) (mul : R → R → m R) (p q : DensePoly R) :
    m (DensePoly R) := do
  if p.isZero || q.isZero then pure 0 else
    let size := p.size + q.size - 1
    let coeffs ← (List.range p.size).foldlM
      (fun acc i => do
        tick
        let pi := p.coeff i
        (List.range q.size).foldlM
          (fun acc j => do
            let k := i + j
            let c ← mul pi (q.coeff j)
            pure (acc.set! k (acc.getD k (Zero.zero : R) + c)))
          acc)
      (Array.replicate size (Zero.zero : R))
    tick
    pure (ofCoeffs coeffs)

/-- With the trivial tick and `mul a b = pure (a * b)` in `Id`, `mulWithM` is `p * q`. -/
theorem mulWithM_pure [Add R] [Mul R] (p q : DensePoly R) :
    Id.run (mulWithM (pure ()) (fun a b => pure (a * b)) p q) = p * q := by
  rw [← mulM_id]
  unfold mulWithM mulM
  split
  · rfl
  · simp only [pure_bind, List.foldlM_pure]

/-- `compose p q` by Horner's rule, running `tick` before each step and once
after the last. Each step multiplies by `q`, so the work between ticks is one
product with `q`: linear in the degree for a Taylor shift. -/
@[expose] def composeM [Add R] [Mul R] (tick : m Unit) (p q : DensePoly R) :
    m (DensePoly R) := do
  let r ← p.toArray.foldrM (fun coeff acc => do tick; pure (acc * q + C coeff)) 0
  tick
  pure r

theorem composeM_id [Add R] [Mul R] (p q : DensePoly R) :
    Id.run (composeM (pure ()) p q) = compose p q := by
  rw [compose_eq_composeImpl]
  rfl

/-- The ceiling-tracking long-division loop, running `tick` before each
elimination step. -/
def divModLoopM [Sub R] [Mul R] (tick : m Unit) (q : Array R) (qDegree : Nat)
    (scaleLead : R → R) : Nat → Nat → Array R → Array R → m (Array R × Array R)
  | 0, _, quot, rem => pure (quot, rem)
  | fuel + 1, ceil, quot, rem => do
      tick
      match arrayDegreeAux rem ceil with
      | none => pure (quot, rem)
      | some rd =>
          if rd < qDegree then
            pure (quot, rem)
          else
            let shift := rd - qDegree
            let coeff := scaleLead (rem.getD rd (Zero.zero : R))
            let quot := quot.set! shift coeff
            let rem := subtractScaledShiftImpl q shift coeff 0 q.size rem
            divModLoopM tick q qDegree scaleLead fuel
              (Nat.max (rd + 1) (shift + q.size)) quot rem

private theorem divModLoopM_id [Sub R] [Mul R] (q : Array R) (qDegree : Nat)
    (scaleLead : R → R) (fuel ceil : Nat) (quot rem : Array R) :
    Id.run (divModLoopM (pure ()) q qDegree scaleLead fuel ceil quot rem) =
      divModArrayAuxImplGo q qDegree scaleLead fuel ceil quot rem := by
  induction fuel generalizing ceil quot rem with
  | zero => rfl
  | succ fuel ih =>
      simp only [divModLoopM, divModArrayAuxImplGo]
      cases arrayDegreeAux rem ceil with
      | none => rfl
      | some rd =>
          by_cases hrd : rd < qDegree
          · simp [hrd]
          · simp only [hrd, ↓reduceIte]
            exact ih _ _ _

/-- `divMod p q`, running `tick` before each elimination step. -/
@[expose] def divModM [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit)
    (p q : DensePoly R) : m (DensePoly R × DensePoly R) :=
  if p.natDegree < q.natDegree then
    pure (0, p)
  else if q.isZero then
    pure (0, p)
  else do
    let qLead := q.leadingCoeff
    let qDegree := q.size - 1
    let quot := Array.replicate (p.size - qDegree) (Zero.zero : R)
    let qr ← divModLoopM tick q.toArray qDegree (fun coeff => coeff / qLead) p.size
      p.size quot p.toArray
    pure (ofCoeffs qr.1, ofCoeffs qr.2)

theorem divModM_id [One R] [Add R] [Sub R] [Mul R] [Div R] (p q : DensePoly R) :
    Id.run (divModM (pure ()) p q) = divMod p q := by
  unfold divModM divMod divModArray
  by_cases hlt : p.natDegree < q.natDegree
  · simp [hlt]
  · by_cases hq : q.isZero
    · simp [hlt, hq]
    · simp only [hlt, hq, ↓reduceIte, Bool.false_eq_true]
      rw [divModArrayAux_eq_impl]
      show (fun qr : Array R × Array R => (ofCoeffs qr.1, ofCoeffs qr.2))
          (Id.run (divModLoopM (pure ()) q.toArray (q.size - 1)
            (fun coeff => coeff / q.leadingCoeff) p.size p.size
            (Array.replicate (p.size - (q.size - 1)) (Zero.zero : R)) p.toArray)) = _
      rw [divModLoopM_id]
      rfl

/-- The remainder-only long-division loop, running `tick` before each
elimination step. -/
def modLoopM [Sub R] [Mul R] (tick : m Unit) (q : Array R) (qDegree : Nat)
    (scaleLead : R → R) : Nat → Nat → Array R → m (Array R)
  | 0, _, rem => pure rem
  | fuel + 1, ceil, rem => do
      tick
      match arrayDegreeAux rem ceil with
      | none => pure rem
      | some rd =>
          if rd < qDegree then
            pure rem
          else
            let shift := rd - qDegree
            let coeff := scaleLead (rem.getD rd (Zero.zero : R))
            let rem := subtractScaledShiftImpl q shift coeff 0 q.size rem
            modLoopM tick q qDegree scaleLead fuel (Nat.max (rd + 1) (shift + q.size)) rem

private theorem modLoopM_id [Sub R] [Mul R] (q : Array R) (qDegree : Nat)
    (scaleLead : R → R) (fuel ceil : Nat) (rem : Array R) :
    Id.run (modLoopM (pure ()) q qDegree scaleLead fuel ceil rem) =
      modArrayAuxImplGo q qDegree scaleLead fuel ceil rem := by
  induction fuel generalizing ceil rem with
  | zero => rfl
  | succ fuel ih =>
      simp only [modLoopM, modArrayAuxImplGo]
      cases arrayDegreeAux rem ceil with
      | none => rfl
      | some rd =>
          by_cases hrd : rd < qDegree
          · simp [hrd]
          · simp only [hrd, ↓reduceIte]
            exact ih _ _

/-- `p % q` without the quotient, running `tick` before each elimination
step. -/
@[expose] def modM [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit)
    (p q : DensePoly R) : m (DensePoly R) :=
  if p.natDegree < q.natDegree then
    pure p
  else if q.isZero then
    pure p
  else do
    let qLead := q.leadingCoeff
    let rem ← modLoopM tick q.toArray (q.size - 1) (fun coeff => coeff / qLead) p.size
      p.size p.toArray
    pure (ofCoeffs rem)

theorem modM_id [One R] [Add R] [Sub R] [Mul R] [Div R] (p q : DensePoly R) :
    Id.run (modM (pure ()) p q) = mod p q := by
  rw [← modImpl_eq_mod]
  unfold modM modImpl modArray modArrayAuxImpl
  by_cases hlt : p.natDegree < q.natDegree
  · simp [hlt]
  · by_cases hq : q.isZero
    · simp [hlt, hq]
    · simp only [hlt, hq, ↓reduceIte, Bool.false_eq_true]
      show ofCoeffs (Id.run (modLoopM (pure ()) q.toArray (q.size - 1)
            (fun coeff => coeff / q.leadingCoeff) p.size p.size p.toArray)) = _
      rw [modLoopM_id]
      rfl

/-- The Euclidean gcd loop, running `tick` before each step, including the
step that finds a zero remainder, and in each division. -/
@[expose] def gcdAuxM [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit) :
    DensePoly R → DensePoly R → Nat → m (DensePoly R)
  | r₀, _, 0 => pure r₀
  | r₀, r₁, fuel + 1 => do
      tick
      if r₁.isZero then
        pure r₀
      else
        let r ← modM tick r₀ r₁
        gcdAuxM tick r₁ r fuel

private theorem gcdAuxM_id [One R] [Add R] [Sub R] [Mul R] [Div R]
    (r₀ r₁ : DensePoly R) (fuel : Nat) :
    Id.run (gcdAuxM (pure ()) r₀ r₁ fuel) = gcdAux r₀ r₁ fuel := by
  rw [gcdAux_eq_impl]
  induction fuel generalizing r₀ r₁ with
  | zero => rfl
  | succ fuel ih =>
      by_cases hzero : r₁.isZero
      · simp [gcdAuxM, gcdAuxImpl, hzero]
      · simp only [gcdAuxM, gcdAuxImpl, hzero, Bool.false_eq_true, ↓reduceIte]
        rw [modImpl_eq_mod, ← modM_id r₀ r₁, ← ih]
        rfl

/-- `gcd p q`, running `tick` before each Euclidean step and each elimination
step. -/
@[expose] def gcdM [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit)
    (p q : DensePoly R) : m (DensePoly R) :=
  gcdAuxM tick p q (p.size + q.size + 1)

theorem gcdM_id [One R] [Add R] [Sub R] [Mul R] [Div R] (p q : DensePoly R) :
    Id.run (gcdM (pure ()) p q) = gcd p q :=
  gcdAuxM_id p q _

/-- The extended Euclidean loop, running `tick` before each step and in each
division. The tick at the step that finds a zero remainder, or at exhausted
fuel, follows the last pair of Bézout products. -/
@[expose] def xgcdAuxM [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit) :
    DensePoly R → DensePoly R → DensePoly R → DensePoly R → DensePoly R → DensePoly R →
      Nat → m (XGCDResult R)
  | r₀, s₀, t₀, _, _, _, 0 => do
      tick
      pure { gcd := r₀, left := s₀, right := t₀ }
  | r₀, s₀, t₀, r₁, s₁, t₁, fuel + 1 => do
      tick
      if r₁.isZero then
        pure { gcd := r₀, left := s₀, right := t₀ }
      else
        let qr ← divModM tick r₀ r₁
        let qs ← mulM tick qr.1 s₁
        let qt ← mulM tick qr.1 t₁
        xgcdAuxM tick r₁ s₁ t₁ qr.2 (s₀ - qs) (t₀ - qt) fuel

private theorem xgcdAuxM_id [One R] [Add R] [Sub R] [Mul R] [Div R]
    (r₀ s₀ t₀ r₁ s₁ t₁ : DensePoly R) (fuel : Nat) :
    Id.run (xgcdAuxM (pure ()) r₀ s₀ t₀ r₁ s₁ t₁ fuel) =
      xgcdAux r₀ s₀ t₀ r₁ s₁ t₁ fuel := by
  induction fuel generalizing r₀ s₀ t₀ r₁ s₁ t₁ with
  | zero => rfl
  | succ fuel ih =>
      by_cases hzero : r₁.isZero
      · simp [xgcdAuxM, xgcdAux, hzero]
      · simp only [xgcdAuxM, xgcdAux, hzero, Bool.false_eq_true, ↓reduceIte]
        rw [← divModM_id r₀ r₁, ← ih, ← mulM_id, ← mulM_id]
        rfl

/-- `xgcd p q`, running `tick` before each Euclidean step and each elimination
step. -/
@[expose] def xgcdM [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit)
    (p q : DensePoly R) : m (XGCDResult R) :=
  xgcdAuxM tick p 1 0 q 0 1 (p.size + q.size + 1)

theorem xgcdM_id [One R] [Add R] [Sub R] [Mul R] [Div R] (p q : DensePoly R) :
    Id.run (xgcdM (pure ()) p q) = xgcd p q :=
  xgcdAuxM_id p 1 0 q 0 1 _

end DensePoly

end Hex
