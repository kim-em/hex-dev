/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealRoots.Isolate
public import HexPoly.Tick
import all HexRealRoots.Chain
import all HexRealRoots.Mobius
import all HexRealRoots.IsolateSturm
import all HexRealRoots.IsolateDescartes
import all HexRealRoots.Isolate

open scoped Hex

public section

/-!
Interruptible forms of the real-root isolation drivers. Each `fooM` runs in a
caller's monad and calls the caller's `tick` once per pseudo-division step,
per Sturm-chain step, per Horner step of a Möbius transform, per elimination
step of the square-freeness gcd and per visited interval. For the isolation
drivers and `mobiusTransformM`, `fooM_id` states that at `Id` with the trivial
tick it is the pure `foo`; `ZPoly.spemM` and `ZPoly.sturmChainM` return their
value together with its equation to the pure one, as the isolation witnesses
need. Polling is cooperative. Between two ticks there remain linear passes
(clearing, dilation, reversal, a sign scan, one evaluation of `p`, a primitive
part) and, at each interval, the Sturm-chain sign evaluations, whose cost is
the total size of the chain: quadratic in the degree for a full chain. The
ordering check of `assemble?`, quadratic in the number of roots, runs after the
last tick. The pure drivers and their proofs are unchanged.
-/
namespace Hex

variable {m : Type → Type} [Monad m]

namespace ZPoly

/-- `spemAux`, running `tick` before each reduction step. -/
@[expose] def spemAuxM (tick : m Unit) (g : ZPoly) :
    (fuel : Nat) → (r : ZPoly) → m {x // x = spemAux g fuel r}
  | 0, r => pure ⟨r, rfl⟩
  | fuel + 1, r =>
      if h₁ : r.isZero then pure ⟨r, by simp [spemAux, h₁]⟩
      else if h₂ : r.natDegree < g.natDegree then pure ⟨r, by simp [spemAux, h₁, h₂]⟩
      else do
        tick
        let x ← spemAuxM tick g fuel (spemStep g r)
        pure ⟨x.1, by rw [x.2]; simp [spemAux, h₁, h₂]⟩

/-- `spem`, running `tick` before each reduction step. -/
@[expose] def spemM (tick : m Unit) (f g : ZPoly) : m {x // x = spem f g} :=
  match h : DensePoly.degree? g with
  | none => pure ⟨f, by simp [spem, h]⟩
  | some 0 => pure ⟨0, by simp [spem, h]⟩
  | some (_ + 1) => do
      let x ← spemAuxM tick g f.size f
      pure ⟨x.1, by rw [x.2]; simp [spem, h]⟩

/-- `sturmChainAux`, running `tick` before each chain step. -/
@[expose] def sturmChainAuxM (tick : m Unit) :
    (fuel : Nat) → (prev cur : ZPoly) → (acc : Array ZPoly) →
      m {c // c = sturmChainAux fuel prev cur acc}
  | 0, _, _, acc => pure ⟨acc, rfl⟩
  | fuel + 1, prev, cur, acc => do
      tick
      let r ← spemM tick prev cur
      if h : r.1.isZero then
        pure ⟨acc, by rw [sturmChainAux, ← r.2]; simp [h]⟩
      else
        let next := -(primitivePart r.1)
        let c ← sturmChainAuxM tick fuel cur next (acc.push next)
        pure ⟨c.1, by rw [c.2, sturmChainAux, ← r.2]; simp [h, next]⟩

/-- `ZPoly.sturmChain`, running `tick` before each chain step and each
pseudo-division step. -/
@[expose] def sturmChainM (tick : m Unit) (p : ZPoly) : m {c // c = ZPoly.sturmChain p} :=
  match h : DensePoly.degree? p with
  | none => pure ⟨#[], by simp [ZPoly.sturmChain, h]⟩
  | some 0 => pure ⟨#[], by simp [ZPoly.sturmChain, h]⟩
  | some (_ + 1) => do
      let s₀ := primitivePart p
      let s₁ := primitivePart (DensePoly.derivative p)
      let c ← sturmChainAuxM tick p.size s₀ s₁ #[s₀, s₁]
      pure ⟨c.1, by rw [c.2]; simp [ZPoly.sturmChain, h, s₀, s₁]⟩

end ZPoly

/-- `mobiusTransform`, running `tick` before each Horner step of its two
Taylor shifts. -/
def mobiusTransformM (tick : m Unit) (p : ZPoly) (I : DyadicInterval) : m ZPoly :=
  if p.size ≤ 1 then pure p else do
  let n := p.size - 1
  let (α, β, s) := mobiusEndpoints I
  let cleared := DensePoly.ofList
    ((List.range p.size).map (fun i => p.coeff i * (2 : Int) ^ (s * (n - i))))
  let shifted ← DensePoly.composeM tick cleared (DensePoly.ofCoeffs #[β, (1 : Int)])
  let scaled := ZPoly.dilate (α - β) shifted
  let reversed := DensePoly.ofList
    ((List.range (n + 1)).map (fun i => scaled.coeff (n - i)))
  DensePoly.composeM tick reversed (DensePoly.ofCoeffs #[(1 : Int), 1])

theorem mobiusTransformM_id (p : ZPoly) (I : DyadicInterval) :
    Id.run (mobiusTransformM (pure ()) p I) = mobiusTransform p I := by
  unfold mobiusTransformM mobiusTransform
  split
  · rfl
  · simp only [Id.run]
    rw [← DensePoly.composeM_id, ← DensePoly.composeM_id]
    rfl

private theorem mobiusTransformM_pure (p : ZPoly) (I : DyadicInterval) :
    mobiusTransformM (m := Id) (pure ()) p I = pure (mobiusTransform p I) :=
  mobiusTransformM_id p I

/-- One interval of the Descartes visitor, running `tick` first; `bisect ()`
runs on the two halves. -/
def descartesStepM (tick : m Unit) (p : ZPoly)
    (c : {c : Array ZPoly // c = ZPoly.sturmChain p}) (lo hi : Dyadic)
    (bisect : Unit → m (Option (Array (RealRootIsolation p)))) :
    m (Option (Array (RealRootIsolation p))) := do
  tick
  if hlt : lo < hi then
    let V := descartesVar (← mobiusTransformM tick p ⟨lo, hi, hlt⟩)
    let bZero : Bool := dyadicSign (p.evalDyadic hi) == 0
    if (V == 0 && bZero) || (V == 1 && !bZero) then
      if h : (sturmVarAt c.1 lo : Int) - sturmVarAt c.1 hi = 1 then
        pure (some #[⟨⟨lo, hi, hlt⟩, by rcases c with ⟨c, rfl⟩; exact h⟩])
      else
        pure none
    else if V = 0 then
      pure (some #[])
    else
      bisect ()
  else
    pure (some #[])

/-- The Descartes visitor, running `tick` before each interval. -/
def descartesVisitM (tick : m Unit) (p : ZPoly)
    (c : {c : Array ZPoly // c = ZPoly.sturmChain p}) :
    Nat → Dyadic → Dyadic → m (Option (Array (RealRootIsolation p)))
  | 0, lo, hi => descartesStepM tick p c lo hi fun _ => pure none
  | d + 1, lo, hi => descartesStepM tick p c lo hi fun _ => do
      let mid := (lo + hi) >>> (1 : Int)
      match ← descartesVisitM tick p c d lo mid with
      | none => pure none
      | some left =>
        match ← descartesVisitM tick p c d mid hi with
        | none => pure none
        | some right => pure (some (left ++ right))

private theorem descartesVisitM_pure (p : ZPoly) (chain : Array ZPoly)
    (hchain : chain = ZPoly.sturmChain p) (depth : Nat) (lo hi : Dyadic) :
    descartesVisitM (m := Id) (pure ()) p ⟨chain, hchain⟩ depth lo hi =
      pure (descartesVisit p chain hchain depth lo hi) := by
  induction depth generalizing lo hi with
  | zero =>
      simp only [descartesVisitM, descartesStepM, mobiusTransformM_pure, pure_bind]
      rfl
  | succ d ih =>
      simp only [descartesVisitM, descartesStepM, mobiusTransformM_pure, pure_bind, ih]
      rfl

/-- `ZPoly.isolateDescartes?`, running `tick` in its square-freeness gcd, its
Sturm chain, its Möbius transforms and before each interval. -/
def ZPoly.isolateDescartesM (tick : m Unit) (p : ZPoly) : m (Option (RealRootIsolations p)) :=
  match p.degree? with
  | none => pure none
  | some 0 => pure (assemble? p (ZPoly.sturmChain p) rfl #[])
  | some (_ + 1) => do
    let g ← DensePoly.gcdM tick (ZPoly.toRatPoly p)
      (DensePoly.derivative (ZPoly.toRatPoly p))
    if g.size ≤ 1 then
      let c ← ZPoly.sturmChainM tick p
      let R := rootBound p
      match ← descartesVisitM tick p c (isolationDepth p) (-R) R with
      | none => pure none
      | some arr => pure (assemble? p c.1 c.2 arr)
    else
      pure none

theorem ZPoly.isolateDescartesM_id (p : ZPoly) :
    Id.run (ZPoly.isolateDescartesM (pure ()) p) = ZPoly.isolateDescartes? p := by
  have hg : DensePoly.gcdM (m := Id) (pure ()) (ZPoly.toRatPoly p)
      (DensePoly.derivative (ZPoly.toRatPoly p)) =
      pure (DensePoly.gcd (ZPoly.toRatPoly p) (DensePoly.derivative (ZPoly.toRatPoly p))) :=
    DensePoly.gcdM_id _ _
  unfold ZPoly.isolateDescartesM ZPoly.isolateDescartes?
  cases hd : DensePoly.degree? p with
  | none => rfl
  | some n =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [hg, pure_bind]
      by_cases hsq : ZPoly.SquareFreeRat p
      · simp only [ZPoly.SquareFreeRat] at hsq ⊢
        simp only [hsq, ↓reduceIte]
        obtain ⟨⟨chain, hchain⟩, hc⟩ :
            ∃ c, ZPoly.sturmChainM (m := Id) (pure ()) p = pure c := ⟨_, rfl⟩
        rw [hc]
        subst hchain
        simp only [pure_bind, descartesVisitM_pure]
        rfl
      · simp only [ZPoly.SquareFreeRat] at hsq ⊢
        simp only [hsq, ↓reduceIte]
        rfl

/-- One interval of the Sturm visitor, running `tick` first; `bisect ()`
runs on the two halves. -/
def sturmStepM (tick : m Unit) (p : ZPoly)
    (c : {c : Array ZPoly // c = ZPoly.sturmChain p}) (lo hi : Dyadic) (vlo vhi : Nat)
    (bisect : Unit → m (Option (Array (RealRootIsolation p)))) :
    m (Option (Array (RealRootIsolation p))) := do
  tick
  if vlo = vhi then
    pure (some #[])
  else if vlo = vhi + 1 then
    if hlt : lo < hi then
      if h : (sturmVarAt c.1 lo : Int) - sturmVarAt c.1 hi = 1 then
        pure (some #[⟨⟨lo, hi, hlt⟩, by rcases c with ⟨c, rfl⟩; exact h⟩])
      else
        pure none
    else
      pure none
  else
    bisect ()

/-- The Sturm visitor, running `tick` before each interval. -/
def sturmVisitM (tick : m Unit) (p : ZPoly)
    (c : {c : Array ZPoly // c = ZPoly.sturmChain p}) :
    Nat → Dyadic → Dyadic → Nat → Nat → m (Option (Array (RealRootIsolation p)))
  | 0, lo, hi, vlo, vhi => sturmStepM tick p c lo hi vlo vhi fun _ => pure none
  | d + 1, lo, hi, vlo, vhi => sturmStepM tick p c lo hi vlo vhi fun _ => do
      let mid := (lo + hi) >>> (1 : Int)
      let vmid := sturmVarAt c.1 mid
      match ← sturmVisitM tick p c d lo mid vlo vmid with
      | none => pure none
      | some left =>
        match ← sturmVisitM tick p c d mid hi vmid vhi with
        | none => pure none
        | some right => pure (some (left ++ right))

private theorem sturmVisitM_pure (p : ZPoly) (chain : Array ZPoly)
    (hchain : chain = ZPoly.sturmChain p) (depth : Nat) (lo hi : Dyadic) (vlo vhi : Nat) :
    sturmVisitM (m := Id) (pure ()) p ⟨chain, hchain⟩ depth lo hi vlo vhi =
      pure (sturmVisit p chain hchain depth lo hi vlo vhi) := by
  induction depth generalizing lo hi vlo vhi with
  | zero =>
      simp only [sturmVisitM, sturmStepM, pure_bind]
      rfl
  | succ d ih =>
      simp only [sturmVisitM, sturmStepM, pure_bind, ih]
      rfl

/-- `ZPoly.isolateSturm?`, running `tick` in its square-freeness gcd, its
Sturm chain and before each interval. -/
def ZPoly.isolateSturmM (tick : m Unit) (p : ZPoly) : m (Option (RealRootIsolations p)) :=
  match p.degree? with
  | none => pure none
  | some 0 => pure (assemble? p (ZPoly.sturmChain p) rfl #[])
  | some (_ + 1) => do
    let g ← DensePoly.gcdM tick (ZPoly.toRatPoly p)
      (DensePoly.derivative (ZPoly.toRatPoly p))
    if g.size ≤ 1 then
      let c ← ZPoly.sturmChainM tick p
      let R := rootBound p
      let lo := -R
      let hi := R
      let vlo := sturmVarAt c.1 lo
      let vhi := sturmVarAt c.1 hi
      match ← sturmVisitM tick p c (isolationDepth p) lo hi vlo vhi with
      | none => pure none
      | some arr => pure (assemble? p c.1 c.2 arr)
    else
      pure none

theorem ZPoly.isolateSturmM_id (p : ZPoly) :
    Id.run (ZPoly.isolateSturmM (pure ()) p) = ZPoly.isolateSturm? p := by
  have hg : DensePoly.gcdM (m := Id) (pure ()) (ZPoly.toRatPoly p)
      (DensePoly.derivative (ZPoly.toRatPoly p)) =
      pure (DensePoly.gcd (ZPoly.toRatPoly p) (DensePoly.derivative (ZPoly.toRatPoly p))) :=
    DensePoly.gcdM_id _ _
  unfold ZPoly.isolateSturmM ZPoly.isolateSturm?
  cases hd : DensePoly.degree? p with
  | none => rfl
  | some n =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [hg, pure_bind]
      by_cases hsq : ZPoly.SquareFreeRat p
      · simp only [ZPoly.SquareFreeRat] at hsq ⊢
        simp only [hsq, ↓reduceIte]
        obtain ⟨⟨chain, hchain⟩, hc⟩ :
            ∃ c, ZPoly.sturmChainM (m := Id) (pure ()) p = pure c := ⟨_, rfl⟩
        rw [hc]
        subst hchain
        simp only [pure_bind, sturmVisitM_pure]
        rfl
      · simp only [ZPoly.SquareFreeRat] at hsq ⊢
        simp only [hsq, ↓reduceIte]
        rfl

/-- `ZPoly.isolateRealRoots?`: the ticked Descartes engine, falling back to
the ticked Sturm engine on its `none`. -/
def ZPoly.isolateRealRootsM (tick : m Unit) (p : ZPoly) :
    m (Option (RealRootIsolations p)) := do
  match ← ZPoly.isolateDescartesM tick p with
  | some r => pure (some r)
  | none => ZPoly.isolateSturmM tick p

theorem ZPoly.isolateRealRootsM_id (p : ZPoly) :
    Id.run (ZPoly.isolateRealRootsM (pure ()) p) = ZPoly.isolateRealRoots? p := by
  unfold ZPoly.isolateRealRootsM ZPoly.isolateRealRoots?
  rw [← ZPoly.isolateDescartesM_id, ← ZPoly.isolateSturmM_id]
  obtain ⟨r, hr⟩ : ∃ r, ZPoly.isolateDescartesM (m := Id) (pure ()) p = pure r := ⟨_, rfl⟩
  simp only [Id.run, hr, pure_bind]
  cases r <;> rfl

end Hex
