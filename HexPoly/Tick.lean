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

/-- The first `n` entries of `coeffs`. -/
@[expose] def takeCoeffs (coeffs : Array R) (n : Nat) : Array R := coeffs.extract 0 n

/-- Runtime implementation of {name}`takeCoeffs`: the array itself when no entry goes, popped
in place when at most half of them go, and copied otherwise. For an array the caller owns,
the work beyond releasing it is at most the smaller of the kept and the dropped parts; a
shared array is copied by its first pop. -/
def takeCoeffsImpl (coeffs : Array R) (n : Nat) : Array R :=
  if coeffs.size ≤ n then coeffs
  else if coeffs.size - n ≤ n then coeffs.shrink n
  else coeffs.extract 0 n

/-- {name}`takeCoeffsImpl` computes {name}`takeCoeffs`. -/
@[csimp]
theorem takeCoeffs_eq_impl : @takeCoeffs = @takeCoeffsImpl := by
  funext α coeffs n
  unfold takeCoeffs takeCoeffsImpl
  split
  · exact Array.extract_eq_self_of_le (by omega)
  · split <;> simp

/-- Keeping only the first `n` coefficients does not change the polynomial when every
coefficient at or above `n` is zero. -/
theorem ofCoeffs_takeCoeffs {coeffs : Array R} {n : Nat}
    (h : ∀ i, n ≤ i → coeffs.getD i (Zero.zero : R) = (Zero.zero : R)) :
    ofCoeffs (takeCoeffs coeffs n) = ofCoeffs coeffs := by
  unfold takeCoeffs
  ext i
  rw [coeff_ofCoeffs, coeff_ofCoeffs]
  by_cases hi : i < min n coeffs.size
  · have hs : i < coeffs.size := by omega
    simp [Array.getD, hi, hs]
  · by_cases hs : i < coeffs.size
    · have hz : coeffs[i] = (Zero.zero : R) := by
        have := h i (by omega)
        rwa [Array.getD, dite_eq_left hs] at this
      simp [Array.getD, hi, hs, hz]
    · simp [Array.getD, hi, hs]

/-- The ceiling-tracking long-division loop, running `tick` before each
elimination step. It also returns a final ceiling: when the remainder is zero at and above
the seed ceiling, it is zero at and above the final one (`divModLoopM_zero_ge`), so the
remainder is its prefix below it. -/
def divModLoopM [Sub R] [Mul R] (tick : m Unit) (q : Array R) (qDegree : Nat)
    (scaleLead : R → R) : Nat → Nat → Array R → Array R → m (Array R × Array R × Nat)
  | 0, ceil, quot, rem => pure (quot, rem, ceil)
  | fuel + 1, ceil, quot, rem => do
      tick
      match arrayDegreeAux rem ceil with
      | none => pure (quot, rem, 0)
      | some rd =>
          if rd < qDegree then
            pure (quot, rem, rd + 1)
          else
            let shift := rd - qDegree
            let coeff := scaleLead (rem.getD rd (Zero.zero : R))
            let quot := quot.set! shift coeff
            let rem := subtractScaledShiftImpl q shift coeff 0 q.size rem
            divModLoopM tick q qDegree scaleLead fuel
              (Nat.max (rd + 1) (shift + q.size)) quot rem

private theorem divModLoopM_id [Sub R] [Mul R] (q : Array R) (qDegree : Nat)
    (scaleLead : R → R) (fuel ceil : Nat) (quot rem : Array R) :
    ((Id.run (divModLoopM (pure ()) q qDegree scaleLead fuel ceil quot rem)).1,
        (Id.run (divModLoopM (pure ()) q qDegree scaleLead fuel ceil quot rem)).2.1) =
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

/-- Every remainder coefficient at or above the final ceiling of {name}`divModLoopM` is zero,
provided every coefficient at or above the seed ceiling is. -/
private theorem divModLoopM_zero_ge [Sub R] [Mul R] (q : Array R) (qDegree : Nat)
    (scaleLead : R → R) (fuel : Nat) :
    ∀ (ceil : Nat) (quot rem : Array R),
      (∀ i, ceil ≤ i → rem.getD i (Zero.zero : R) = (Zero.zero : R)) →
      ∀ i, (Id.run (divModLoopM (pure ()) q qDegree scaleLead fuel ceil quot rem)).2.2 ≤ i →
        (Id.run (divModLoopM (pure ()) q qDegree scaleLead fuel ceil quot rem)).2.1.getD i
          (Zero.zero : R) = (Zero.zero : R) := by
  induction fuel with
  | zero => intro ceil quot rem hzero; exact hzero
  | succ fuel ih =>
      intro ceil quot rem hzero
      have hdeg : arrayDegreeAux rem ceil = arrayDegree? rem :=
        arrayDegreeAux_eq_arrayDegree? hzero
      simp only [divModLoopM]
      rw [hdeg]
      cases hd : arrayDegree? rem with
      | none => intro i _; exact arrayDegree?_none_getD_eq_zero hd
      | some rd =>
          dsimp only
          by_cases hlt : rd < qDegree
          · rw [ite_eq_left hlt]
            intro i hi
            exact arrayDegree?_some_above_eq_zero hd (by simp at hi; omega)
          · rw [ite_eq_right hlt]
            apply ih
            intro i hi
            have hb1 : rd + 1 ≤ Nat.max (rd + 1) (rd - qDegree + q.size) :=
              Nat.le_max_left _ _
            have hb2 : rd - qDegree + q.size ≤ Nat.max (rd + 1) (rd - qDegree + q.size) :=
              Nat.le_max_right _ _
            rw [subtractScaledShiftImpl_eq rem q (rd - qDegree)
              (scaleLead (rem.getD rd (Zero.zero : R))),
              subtractScaledShift_getD_of_forall_ne rem q (rd - qDegree)
              (scaleLead (rem.getD rd (Zero.zero : R))) i (by intro j hj; omega)]
            exact arrayDegree?_some_above_eq_zero hd (by omega)

omit [DecidableEq R] in
/-- Every coefficient of an array at or above its size is zero. -/
private theorem getD_size_le (a : Array R) :
    ∀ i, a.size ≤ i → a.getD i (Zero.zero : R) = (Zero.zero : R) := by
  intro i hi
  unfold Array.getD
  exact dite_eq_right (by omega)

/-- `divMod p q`, running `tick` before each elimination step. The remainder is the prefix
of the working array below the loop's final ceiling, so the zeros above it are not scanned
again. -/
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
    pure (ofCoeffs qr.1, ofCoeffs (takeCoeffs qr.2.1 qr.2.2))

theorem divModM_id [One R] [Add R] [Sub R] [Mul R] [Div R] (p q : DensePoly R) :
    Id.run (divModM (pure ()) p q) = divMod p q := by
  unfold divModM divMod divModArray
  by_cases hlt : p.natDegree < q.natDegree
  · simp [hlt]
  · by_cases hq : q.isZero
    · simp [hlt, hq]
    · simp only [hlt, hq, ↓reduceIte, Bool.false_eq_true]
      rw [divModArrayAux_eq_impl]
      have h := divModLoopM_id q.toArray (q.size - 1) (fun coeff => coeff / q.leadingCoeff)
        p.size p.size (Array.replicate (p.size - (q.size - 1)) (Zero.zero : R)) p.toArray
      have hz := divModLoopM_zero_ge q.toArray (q.size - 1)
        (fun coeff => coeff / q.leadingCoeff) p.size p.size
        (Array.replicate (p.size - (q.size - 1)) (Zero.zero : R)) p.toArray
        (getD_size_le p.toArray)
      show (fun qr : Array R × Array R × Nat =>
          (ofCoeffs qr.1, ofCoeffs (takeCoeffs qr.2.1 qr.2.2)))
          (Id.run (divModLoopM (pure ()) q.toArray (q.size - 1)
            (fun coeff => coeff / q.leadingCoeff) p.size p.size
            (Array.replicate (p.size - (q.size - 1)) (Zero.zero : R)) p.toArray)) = _
      generalize Id.run (divModLoopM (pure ()) q.toArray (q.size - 1)
        (fun coeff => coeff / q.leadingCoeff) p.size p.size
        (Array.replicate (p.size - (q.size - 1)) (Zero.zero : R)) p.toArray) = r at h hz ⊢
      dsimp only
      rw [ofCoeffs_takeCoeffs hz]
      unfold divModArrayAuxImpl
      exact congrArg (fun x : Array R × Array R => (ofCoeffs x.1, ofCoeffs x.2)) h

/-- The remainder-only long-division loop, running `tick` before each
elimination step, returning the remainder with its final ceiling as `divModLoopM` does. -/
def modLoopM [Sub R] [Mul R] (tick : m Unit) (q : Array R) (qDegree : Nat)
    (scaleLead : R → R) : Nat → Nat → Array R → m (Array R × Nat)
  | 0, ceil, rem => pure (rem, ceil)
  | fuel + 1, ceil, rem => do
      tick
      match arrayDegreeAux rem ceil with
      | none => pure (rem, 0)
      | some rd =>
          if rd < qDegree then
            pure (rem, rd + 1)
          else
            let shift := rd - qDegree
            let coeff := scaleLead (rem.getD rd (Zero.zero : R))
            let rem := subtractScaledShiftImpl q shift coeff 0 q.size rem
            modLoopM tick q qDegree scaleLead fuel (Nat.max (rd + 1) (shift + q.size)) rem

/-- At `Id`, {name}`modLoopM` is the remainder and ceiling of {name}`divModLoopM`, whatever
the quotient seed. -/
private theorem modLoopM_eq [Sub R] [Mul R] (q : Array R) (qDegree : Nat)
    (scaleLead : R → R) (fuel ceil : Nat) (quot rem : Array R) :
    Id.run (modLoopM (pure ()) q qDegree scaleLead fuel ceil rem) =
      (Id.run (divModLoopM (pure ()) q qDegree scaleLead fuel ceil quot rem)).2 := by
  induction fuel generalizing ceil quot rem with
  | zero => rfl
  | succ fuel ih =>
      simp only [modLoopM, divModLoopM]
      cases arrayDegreeAux rem ceil with
      | none => rfl
      | some rd =>
          by_cases hrd : rd < qDegree
          · simp [hrd]
          · simp only [hrd, ↓reduceIte]
            exact ih _ _ _

/-- The prefix of {name}`modLoopM`'s remainder below its final ceiling, seeded at the
dividend's size, is the remainder of the pure remainder-only loop. -/
private theorem ofCoeffs_modLoopM [Sub R] [Mul R] (q : Array R) (qDegree : Nat)
    (scaleLead : R → R) (fuel : Nat) (rem : Array R) :
    ofCoeffs (takeCoeffs (Id.run (modLoopM (pure ()) q qDegree scaleLead fuel rem.size rem)).1
        (Id.run (modLoopM (pure ()) q qDegree scaleLead fuel rem.size rem)).2) =
      ofCoeffs (modArrayAuxImplGo q qDegree scaleLead fuel rem.size rem) := by
  rw [modLoopM_eq q qDegree scaleLead fuel rem.size #[] rem,
    ofCoeffs_takeCoeffs (divModLoopM_zero_ge q qDegree scaleLead fuel rem.size #[] rem
      (getD_size_le rem)),
    modArrayAuxImplGo_eq_divModArrayAuxImplGo_snd q qDegree scaleLead fuel rem.size #[] rem,
    ← divModLoopM_id]

/-- `p % q` without the quotient, running `tick` before each elimination
step; the remainder is the prefix below the loop's final ceiling, as in `divModM`. -/
@[expose] def modM [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit)
    (p q : DensePoly R) : m (DensePoly R) :=
  if p.natDegree < q.natDegree then
    pure p
  else if q.isZero then
    pure p
  else do
    let qLead := q.leadingCoeff
    let r ← modLoopM tick q.toArray (q.size - 1) (fun coeff => coeff / qLead) p.size
      p.size p.toArray
    pure (ofCoeffs (takeCoeffs r.1 r.2))

theorem modM_id [One R] [Add R] [Sub R] [Mul R] [Div R] (p q : DensePoly R) :
    Id.run (modM (pure ()) p q) = mod p q := by
  rw [← modImpl_eq_mod]
  unfold modM modImpl modArray modArrayAuxImpl
  by_cases hlt : p.natDegree < q.natDegree
  · simp [hlt]
  · by_cases hq : q.isZero
    · simp [hlt, hq]
    · simp only [hlt, hq, ↓reduceIte, Bool.false_eq_true]
      exact ofCoeffs_modLoopM q.toArray (q.size - 1) (fun coeff => coeff / q.leadingCoeff)
        p.size p.toArray

/-- `modByMonic p q hq` without the quotient, running `tick` before each
elimination step; the remainder is the prefix below the loop's final ceiling. -/
@[expose] def modByMonicM [One R] [Add R] [Sub R] [Mul R] (tick : m Unit)
    (p q : DensePoly R) (_hq : Monic q) : m (DensePoly R) :=
  if q.isZero then
    pure p
  else do
    let r ← modLoopM tick q.toArray (q.size - 1) id p.size p.size p.toArray
    pure (ofCoeffs (takeCoeffs r.1 r.2))

/-- With the trivial tick in `Id`, `modByMonicM` is `modByMonic`. -/
theorem modByMonicM_id [One R] [Add R] [Sub R] [Mul R] (p q : DensePoly R)
    (hq : Monic q) : Id.run (modByMonicM (pure ()) p q hq) = modByMonic p q hq := by
  unfold modByMonic divModMonic
  rw [← modArray_eq_divModArray_snd]
  unfold modByMonicM modArray modArrayAuxImpl
  by_cases hz : q.isZero
  · simp [hz]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact ofCoeffs_modLoopM q.toArray (q.size - 1) id p.size p.toArray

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

/-! # Ticked computations carrying their values

A `fooTicked` runs `tick` like `fooM` but returns its result together with a proof that
it is the pure `foo`, in any monad. A caller that builds a structure with proof fields
from the result, such as a polynomial known to be square-free, can then use it. -/

/-- `a`, returned after `tick`. A step that computes from the returned value depends on the
bind after the tick, so the compiler cannot evaluate it before the tick. -/
@[expose] def tickThen {α : Type} (tick : m Unit) (a : α) : m {x // x = a} := do
  tick
  pure ⟨a, rfl⟩

/-- The Euclidean gcd loop `gcdAux`, running `tick` before each Euclidean step. Each step
is one remainder-only division (`modImpl`). -/
@[expose] def gcdAuxTicked [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit) :
    (r₀ r₁ : DensePoly R) → (fuel : Nat) → m {g // g = gcdAux r₀ r₁ fuel}
  | r₀, _, 0 => pure ⟨r₀, rfl⟩
  | r₀, r₁, fuel + 1 => do
      let ⟨s, hs⟩ ← tickThen tick r₁
      if hr : s.isZero then
        pure ⟨r₀, by subst hs; simp [gcdAux, hr]⟩
      else
        have e : gcdAux s (modImpl r₀ s) fuel = gcdAux r₀ r₁ (fuel + 1) := by
          subst hs; rw [gcdAux]; simp [hr, modImpl_eq_mod, mod]
        e ▸ gcdAuxTicked tick s (modImpl r₀ s) fuel

/-- `gcd p q`, running `tick` before each Euclidean step. -/
@[expose] def gcdTicked [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit)
    (p q : DensePoly R) : m {g // g = gcd p q} :=
  gcdAuxTicked tick p q (p.size + q.size + 1)

end DensePoly

end Hex
