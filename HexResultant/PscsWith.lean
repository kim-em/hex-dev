/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexResultant.Pscs
public import HexPoly.Tick

public section

/-!
Brown's recurrence with the coefficient arithmetic in a monad.

`pscsWithM`, `pscAtWithM` and `resultantWithM` run the recurrences of `pscsM`, `pscAtM` and
`resultant`, taking every coefficient product and exact quotient through the caller's monadic
`mul` and `div` and the pseudo-division through `pseudoDivModWith`. A caller whose coefficients
are polynomials passes ticked polynomial arithmetic, so the run polls inside each step and not
only between steps; the sign factors `±1` of reversed inputs go through `mul` as well.
Between two polls of such a caller there remain one coefficient operation, an addition or
subtraction of coefficients in the pseudo-division, and linear passes over a coefficient
array (trimming, the quotient array). `SubresultantMinor.detWith` is the first-row Laplace
expansion `det` with its products through `mul`. With `mul a b = pure (a * b)` and
`div a b = pure (a / b)` in `Id` each is its pure counterpart (the `_pure` lemmas). `resultantM` is `resultantWithM` over polynomial coefficients with
`DensePoly.mulM` and the quotient of `DensePoly.divModM`.
-/

namespace Hex

universe u v

namespace DensePoly

section With

variable {R : Type u} [Zero R] [DecidableEq R] {m : Type u → Type v} [Monad m]

/-- `powNat` with the products through `mul`. -/
@[expose]
def powNatWith [One R] (mul : R → R → m R) (x : R) (n : Nat) : m R :=
  if n = 0 then
    pure 1
  else if n = 1 then
    pure x
  else do
    let y ← powNatWith mul (← mul x x) (n / 2)
    if n % 2 = 0 then pure y else mul y x
termination_by n
decreasing_by omega

omit [Zero R] [DecidableEq R] in
/-- With `mul a b = pure (a * b)` in `Id`, `powNatWith` is `powNat`. -/
theorem powNatWith_pure [One R] [Mul R] (x : R) (n : Nat) :
    Id.run (powNatWith (fun a b => pure (a * b)) x n) = powNat x n := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    rw [powNatWith, powNat]
    split
    · rfl
    · split
      · rfl
      · simp only [Id.run_bind, Id.run_pure]
        rw [ih (n / 2) (by omega)]
        split <;> rfl

/-- `divExp` with the products and the quotient through `mul` and `div`. -/
@[expose]
def divExpWith [One R] (mul div : R → R → m R) (x y : R) (n : Nat) : m R := do
  let a ← powNatWith mul x n
  let b ← powNatWith mul y (n - 1)
  if b = 0 then pure 0 else div a b

/-- With `mul a b = pure (a * b)` and `div a b = pure (a / b)` in `Id`, `divExpWith` is
`divExp`. -/
theorem divExpWith_pure [One R] [Mul R] [Div R] (x y : R) (n : Nat) :
    Id.run (divExpWith (fun a b => pure (a * b)) (fun a b => pure (a / b)) x y n) =
      divExp x y n := by
  simp only [divExpWith, divExp, exactDiv, Id.run_bind, powNatWith_pure]
  split <;> rfl

/-- `divScalarImpl` with the quotients through `div`. -/
@[expose]
def divScalarWith (div : R → R → m R) (p : DensePoly R) (b : R) : m (DensePoly R) :=
  if b = 0 then pure 0 else do
    return ofCoeffs (← p.toArray.mapM fun a => div a b)

/-- With `div a b = pure (a / b)` in `Id`, `divScalarWith` is `divScalarImpl`. -/
theorem divScalarWith_pure [Div R] (p : DensePoly R) (b : R) :
    Id.run (divScalarWith (fun a b => pure (a / b)) p b) = divScalarImpl p b := by
  unfold divScalarWith divScalarImpl
  split
  · rfl
  · simp [Array.mapM_pure]

/-- `scaleImpl` with the products through `mul`. -/
@[expose]
def scaleWith (mul : R → R → m R) (c : R) (p : DensePoly R) : m (DensePoly R) := do
  return ofCoeffs (← p.toArray.mapM (mul c))

/-- With `mul a b = pure (a * b)` in `Id`, `scaleWith` is `scaleImpl`. -/
theorem scaleWith_pure [Mul R] (c : R) (p : DensePoly R) :
    Id.run (scaleWith (fun a b => pure (a * b)) c p) = scaleImpl c p := by
  simp [scaleWith, scaleImpl, Array.mapM_pure]

omit [Zero R] [DecidableEq R] in
private theorem powNatWith_eq [One R] [Mul R] (x : R) (n : Nat) :
    powNatWith (m := Id) (fun a b => pure (a * b)) x n = pure (powNat x n) :=
  powNatWith_pure x n

private theorem divExpWith_eq [One R] [Mul R] [Div R] (x y : R) (n : Nat) :
    divExpWith (m := Id) (fun a b => pure (a * b)) (fun a b => pure (a / b)) x y n =
      pure (divExp x y n) :=
  divExpWith_pure x y n

private theorem divScalarWith_eq [Div R] (p : DensePoly R) (b : R) :
    divScalarWith (m := Id) (fun a b => pure (a / b)) p b = pure (divScalarImpl p b) :=
  divScalarWith_pure p b

private theorem scaleWith_eq [Mul R] (c : R) (p : DensePoly R) :
    scaleWith (m := Id) (fun a b => pure (a * b)) c p = pure (scaleImpl c p) :=
  scaleWith_pure c p

private theorem pseudoDivModWith_eq [One R] [Add R] [Sub R] [Mul R] (f g : DensePoly R) :
    pseudoDivModWith (m := Id) (pure PUnit.unit) (fun a b => pure (a * b)) f g =
      pure (pseudoDivMod f g) :=
  pseudoDivModWith_pure f g

variable [One R] [Add R] [Sub R] [Mul R]

/-- `pscsAuxM` with the coefficient arithmetic through `mul` and `div`, running `tick` before
every step and in the pseudo-division. -/
@[expose]
def pscsAuxWithM (tick : m PUnit) (mul div : R → R → m R) (prev curr : DensePoly R)
    (hPrev : R) : Nat → m (List (Nat × R))
  | 0 => pure []
  | fuel + 1 => do
      tick
      let delta := prev.size - curr.size
      let hCurr ← divExpWith mul div curr.leadingCoeff hPrev delta
      if curr.size ≤ 1 then
        pure [(curr.size - 1, hCurr)]
      else
        let p := (← pseudoDivModWith tick mul prev curr).2
        if p.isZero then
          pure [(curr.size - 1, hCurr)]
        else
          let signed ← mul (negOnePow (delta + 1)) prev.leadingCoeff
          let divisor ← mul signed (← powNatWith mul hPrev delta)
          let next ← divScalarWith div p divisor
          let here := (curr.size - 1, hCurr)
          if next.isZero then
            pure [here]
          else
            let rest ← pscsAuxWithM tick mul div curr next hCurr fuel
            pure (here :: rest)

/-- With the trivial tick, `mul a b = pure (a * b)` and `div a b = pure (a / b)` in `Id`,
`pscsAuxWithM` is `pscsAuxM`. -/
theorem pscsAuxWithM_pure [Div R] (prev curr : DensePoly R) (hPrev : R) (fuel : Nat) :
    Id.run (pscsAuxWithM (pure PUnit.unit) (fun a b => pure (a * b)) (fun a b => pure (a / b))
      prev curr hPrev fuel) = Id.run (pscsAuxM (pure PUnit.unit) prev curr hPrev fuel) := by
  induction fuel generalizing prev curr hPrev with
  | zero => rfl
  | succ fuel ih =>
    simp only [Id.run] at ih ⊢
    simp only [pscsAuxWithM, pscsAuxM, divExpWith_eq, pseudoDivModWith_eq, powNatWith_eq,
      divScalarWith_eq, pure_bind]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · simp only [ih]

/-- `pscsOrderedM` with the coefficient arithmetic through `mul` and `div`. -/
@[expose]
def pscsOrderedWithM (tick : m PUnit) (mul div : R → R → m R) (f g : DensePoly R) :
    m (List R) := do
  tick
  let n := g.size - 1
  let delta := f.size - g.size
  let h₂ ← powNatWith mul g.leadingCoeff delta
  if g.size ≤ 1 then
    pure [h₂]
  else
    let p := (← pseudoDivModWith tick mul f g).2
    if p.isZero then
      pure (pscsOfPairs n [(n, h₂)])
    else
      let g₃ ← scaleWith mul (negOnePow (delta + 1)) p
      if g₃.isZero then
        pure (pscsOfPairs n [(n, h₂)])
      else
        let rest ← pscsAuxWithM tick mul div g g₃ h₂ (g.size + 1)
        pure (pscsOfPairs n ((n, h₂) :: rest))

/-- With the trivial tick, `mul a b = pure (a * b)` and `div a b = pure (a / b)` in `Id`,
`pscsOrderedWithM` is `pscsOrderedM`. -/
theorem pscsOrderedWithM_pure [Div R] (f g : DensePoly R) :
    Id.run (pscsOrderedWithM (pure PUnit.unit) (fun a b => pure (a * b))
      (fun a b => pure (a / b)) f g) = Id.run (pscsOrderedM (pure PUnit.unit) f g) := by
  have h := pscsAuxWithM_pure (R := R)
  simp only [Id.run] at h ⊢
  simp only [pscsOrderedWithM, pscsOrderedM, pseudoDivModWith_eq, powNatWith_eq, scaleWith_eq,
    pure_bind]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · simp only [h]

/-- `pscsM` with the coefficient arithmetic of the Brown run through `mul` and `div`. -/
@[expose]
def pscsWithM (tick : m PUnit) (mul div : R → R → m R) (f g : DensePoly R) : m (List R) :=
  if f.isZero || g.isZero then
    pure [if f.size ≤ 1 && g.size ≤ 1 then 1 else 0]
  else if f.size < g.size then do
    let ordered ← pscsOrderedWithM tick mul div g f
    ordered.zipIdx.mapM fun (c, j) =>
      mul (SubresultantMinor.sign ((f.size - 1 - j) * (g.size - 1 - j))) c
  else
    pscsOrderedWithM tick mul div f g

/-- With the trivial tick, `mul a b = pure (a * b)` and `div a b = pure (a / b)` in `Id`,
`pscsWithM` is `pscs`. -/
theorem pscsWithM_pure [Div R] (f g : DensePoly R) :
    Id.run (pscsWithM (pure PUnit.unit) (fun a b => pure (a * b)) (fun a b => pure (a / b))
      f g) = pscs f g := by
  simp only [pscsWithM, pscs, pscsM]
  split
  · rfl
  · split
    · simp only [Id.run_bind, Id.run_pure, pscsOrderedWithM_pure, List.idRun_mapM,
        List.mapIdx_eq_zipIdx_map]
    · exact pscsOrderedWithM_pure f g

/-- `pscAtAuxM` with the coefficient arithmetic through `mul` and `div`. -/
@[expose]
def pscAtAuxWithM (tick : m PUnit) (mul div : R → R → m R) (J : Nat)
    (prev curr : DensePoly R) (hPrev : R) : Nat → m R
  | 0 => pure 0
  | fuel + 1 => do
      tick
      let delta := prev.size - curr.size
      if curr.size ≤ J + 1 then
        if J + 1 = curr.size then divExpWith mul div curr.leadingCoeff hPrev delta else pure 0
      else
        let hCurr ← divExpWith mul div curr.leadingCoeff hPrev delta
        let p := (← pseudoDivModWith tick mul prev curr).2
        if p.isZero then
          pure 0
        else
          let signed ← mul (negOnePow (delta + 1)) prev.leadingCoeff
          let divisor ← mul signed (← powNatWith mul hPrev delta)
          let next ← divScalarWith div p divisor
          if next.isZero then
            pure 0
          else
            pscAtAuxWithM tick mul div J curr next hCurr fuel

/-- With the trivial tick, `mul a b = pure (a * b)` and `div a b = pure (a / b)` in `Id`,
`pscAtAuxWithM` is `pscAtAuxM`. -/
theorem pscAtAuxWithM_pure [Div R] (J : Nat) (prev curr : DensePoly R) (hPrev : R)
    (fuel : Nat) :
    Id.run (pscAtAuxWithM (pure PUnit.unit) (fun a b => pure (a * b))
      (fun a b => pure (a / b)) J prev curr hPrev fuel) =
      Id.run (pscAtAuxM (pure PUnit.unit) J prev curr hPrev fuel) := by
  induction fuel generalizing prev curr hPrev with
  | zero => rfl
  | succ fuel ih =>
    simp only [Id.run] at ih ⊢
    simp only [pscAtAuxWithM, pscAtAuxM, divExpWith_eq, pseudoDivModWith_eq, powNatWith_eq,
      divScalarWith_eq, pure_bind]
    split
    · split <;> rfl
    · split
      · rfl
      · split
        · rfl
        · exact ih _ _ _

/-- `pscAtOrderedM` with the coefficient arithmetic through `mul` and `div`. -/
@[expose]
def pscAtOrderedWithM (tick : m PUnit) (mul div : R → R → m R) (f g : DensePoly R)
    (J : Nat) : m R := do
  tick
  let delta := f.size - g.size
  if g.size ≤ J + 1 then
    if J + 1 = g.size then powNatWith mul g.leadingCoeff delta else pure 0
  else
    let p := (← pseudoDivModWith tick mul f g).2
    if p.isZero then
      pure 0
    else
      let g₃ ← scaleWith mul (negOnePow (delta + 1)) p
      if g₃.isZero then
        pure 0
      else
        pscAtAuxWithM tick mul div J g g₃ (← powNatWith mul g.leadingCoeff delta) (g.size + 1)

/-- With the trivial tick, `mul a b = pure (a * b)` and `div a b = pure (a / b)` in `Id`,
`pscAtOrderedWithM` is `pscAtOrderedM`. -/
theorem pscAtOrderedWithM_pure [Div R] (f g : DensePoly R) (J : Nat) :
    Id.run (pscAtOrderedWithM (pure PUnit.unit) (fun a b => pure (a * b))
      (fun a b => pure (a / b)) f g J) = Id.run (pscAtOrderedM (pure PUnit.unit) f g J) := by
  have h := pscAtAuxWithM_pure (R := R)
  simp only [Id.run] at h ⊢
  simp only [pscAtOrderedWithM, pscAtOrderedM, pseudoDivModWith_eq, powNatWith_eq, scaleWith_eq,
    pure_bind]
  split
  · split <;> rfl
  · split
    · rfl
    · split
      · rfl
      · simp only [h]

/-- `pscAtM` with the coefficient arithmetic of the Brown run through `mul` and `div`. -/
@[expose]
def pscAtWithM (tick : m PUnit) (mul div : R → R → m R) (f g : DensePoly R) (J : Nat) : m R :=
  if f.isZero || g.isZero then
    pure (if J = 0 then (if f.size ≤ 1 && g.size ≤ 1 then 1 else 0) else 0)
  else if f.size < g.size then do
    let c ← pscAtOrderedWithM tick mul div g f J
    mul (SubresultantMinor.sign ((f.size - 1 - J) * (g.size - 1 - J))) c
  else
    pscAtOrderedWithM tick mul div f g J

/-- With the trivial tick, `mul a b = pure (a * b)` and `div a b = pure (a / b)` in `Id`,
`pscAtWithM` is `pscAt`. -/
theorem pscAtWithM_pure [Div R] (f g : DensePoly R) (J : Nat) :
    Id.run (pscAtWithM (pure PUnit.unit) (fun a b => pure (a * b)) (fun a b => pure (a / b))
      f g J) = pscAt f g J := by
  simp only [pscAtWithM, pscAt, pscAtM]
  split
  · rfl
  · split
    · simp only [Id.run_bind, Id.run_pure, pscAtOrderedWithM_pure]
    · exact pscAtOrderedWithM_pure f g J

/-- `subresultantAux` with the coefficient arithmetic through `mul` and `div`, running `tick`
before every step and in the pseudo-division. -/
@[expose]
def subresultantAuxWithM (tick : m PUnit) (mul div : R → R → m R) (prev curr : DensePoly R)
    (hPrev : R) (chain : Array (DensePoly R)) : Nat → m (PRSResult R)
  | 0 => pure ⟨chain, hPrev⟩
  | fuel + 1 => do
      tick
      let delta := prev.size - curr.size
      let hCurr ← divExpWith mul div curr.leadingCoeff hPrev delta
      if curr.size == 1 then
        pure ⟨chain, hCurr⟩
      else
        let p := (← pseudoDivModWith tick mul prev curr).2
        if p.isZero then
          pure ⟨chain, hCurr⟩
        else
          let signed ← mul (negOnePow (delta + 1)) prev.leadingCoeff
          let divisor ← mul signed (← powNatWith mul hPrev delta)
          let next ← divScalarWith div p divisor
          if next.isZero then
            pure ⟨chain, hCurr⟩
          else
            subresultantAuxWithM tick mul div curr next hCurr (chain.push next) fuel

/-- With the trivial tick, `mul a b = pure (a * b)` and `div a b = pure (a / b)` in `Id`,
`subresultantAuxWithM` is `subresultantAux`. -/
theorem subresultantAuxWithM_pure [Div R] (prev curr : DensePoly R) (hPrev : R)
    (chain : Array (DensePoly R)) (fuel : Nat) :
    Id.run (subresultantAuxWithM (pure PUnit.unit) (fun a b => pure (a * b))
      (fun a b => pure (a / b)) prev curr hPrev chain fuel) =
      subresultantAux prev curr hPrev chain fuel := by
  induction fuel generalizing prev curr hPrev chain with
  | zero => rfl
  | succ fuel ih =>
    simp only [Id.run] at ih ⊢
    simp only [subresultantAuxWithM, subresultantAux, divExpWith_eq, pseudoDivModWith_eq,
      powNatWith_eq, divScalarWith_eq, pure_bind]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact ih _ _ _ _

/-- `subresultantOrdered` with the coefficient arithmetic through `mul` and `div`, running
`tick` before the first pseudo-division. -/
@[expose]
def subresultantOrderedWithM (tick : m PUnit) (mul div : R → R → m R) (f g : DensePoly R) :
    m (PRSResult R) := do
  tick
  let delta := f.size - g.size
  let h₂ ← powNatWith mul g.leadingCoeff delta
  let p := (← pseudoDivModWith tick mul f g).2
  if p.isZero then
    pure ⟨#[f, g], h₂⟩
  else
    let g₃ ← scaleWith mul (negOnePow (delta + 1)) p
    if g₃.isZero then
      pure ⟨#[f, g], h₂⟩
    else
      subresultantAuxWithM tick mul div g g₃ h₂ #[f, g, g₃] (g.size + 1)

/-- With the trivial tick, `mul a b = pure (a * b)` and `div a b = pure (a / b)` in `Id`,
`subresultantOrderedWithM` is `subresultantOrdered`. -/
theorem subresultantOrderedWithM_pure [Div R] (f g : DensePoly R) :
    Id.run (subresultantOrderedWithM (pure PUnit.unit) (fun a b => pure (a * b))
      (fun a b => pure (a / b)) f g) = subresultantOrdered f g := by
  have h := subresultantAuxWithM_pure (R := R)
  simp only [Id.run] at h ⊢
  simp only [subresultantOrderedWithM, subresultantOrdered, subresultantOrderedFuel,
    pseudoDivModWith_eq, powNatWith_eq, scaleWith_eq, pure_bind]
  split
  · rfl
  · split
    · rfl
    · exact h _ _ _ _ _

/-- `resultantOrdered` with the coefficient arithmetic through `mul` and `div`. -/
@[expose]
def resultantOrderedWithM (tick : m PUnit) (mul div : R → R → m R) (f g : DensePoly R) :
    m R := do
  let run ← subresultantOrderedWithM tick mul div f g
  let last := run.chain.getD (run.chain.size - 1) 0
  pure (if last.size = 1 then run.scale else 0)

/-- With the trivial tick, `mul a b = pure (a * b)` and `div a b = pure (a / b)` in `Id`,
`resultantOrderedWithM` is `resultantOrdered`. -/
theorem resultantOrderedWithM_pure [Div R] (f g : DensePoly R) :
    Id.run (resultantOrderedWithM (pure PUnit.unit) (fun a b => pure (a * b))
      (fun a b => pure (a / b)) f g) = resultantOrdered f g := by
  simp only [resultantOrderedWithM, resultantOrdered, Id.run_bind,
    subresultantOrderedWithM_pure, Id.run_pure]

/-- `resultant` with the coefficient arithmetic of the Brown run through `mul` and `div`. -/
@[expose]
def resultantWithM (tick : m PUnit) (mul div : R → R → m R) (f g : DensePoly R) : m R :=
  if f.isZero then
    pure (if g.size ≤ 1 then 1 else 0)
  else if g.isZero then
    pure (if f.size ≤ 1 then 1 else 0)
  else if f.size < g.size then do
    let r ← resultantOrderedWithM tick mul div g f
    mul (negOnePow ((f.size - 1) * (g.size - 1))) r
  else
    resultantOrderedWithM tick mul div f g

/-- With the trivial tick, `mul a b = pure (a * b)` and `div a b = pure (a / b)` in `Id`,
`resultantWithM` is `resultant`. -/
theorem resultantWithM_pure [Div R] (f g : DensePoly R) :
    Id.run (resultantWithM (pure PUnit.unit) (fun a b => pure (a * b))
      (fun a b => pure (a / b)) f g) = resultant f g := by
  unfold resultantWithM resultant
  split
  · split <;> rfl
  · split
    · split <;> rfl
    · split
      · simp only [Id.run_bind, Id.run_pure, resultantOrderedWithM_pure]
      · exact resultantOrderedWithM_pure f g

end With

end DensePoly

namespace SubresultantMinor

variable {R : Type u} {m : Type u → Type v} [Monad m]

/-- `det` with the products of its first-row Laplace expansion through `mul`. -/
@[expose]
def detWith [Zero R] [One R] [Add R] [Sub R] (mul : R → R → m R) :
    {n : Nat} → Square R n → m R
  | 0, _ => pure 1
  | n + 1, M =>
      (List.finRange (n + 1)).foldlM
        (fun acc j => do
          let entry ← mul (sign j.val) (M ⟨0, by omega⟩ j)
          let minor ← detWith mul (deleteFirst M j)
          let term ← mul entry minor
          pure (acc + term)) 0

/-- With `mul a b = pure (a * b)` in `Id`, `detWith` is `det`. -/
theorem detWith_pure [Zero R] [One R] [Add R] [Sub R] [Mul R] {n : Nat} (M : Square R n) :
    Id.run (detWith (fun a b => pure (a * b)) M) = det M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∀ M' : Square R n, detWith (m := Id) (fun a b => pure (a * b)) M' = pure (det M') :=
      fun M' => ih M'
    simp only [detWith, det, h, pure_bind, List.foldlM_pure]
    rfl

end SubresultantMinor

namespace DensePoly

section Polynomial

variable {R : Type} [Zero R] [DecidableEq R] [One R] [Add R] [Sub R] [Mul R] [Div R]
  {m : Type → Type} [Monad m]

/-- `resultant` of two polynomials with polynomial coefficients, running `tick` before every
Brown step, in every pseudo-division, in every row of a coefficient product (`mulM`) and in
every elimination step of a coefficient quotient (`divModM`). -/
@[expose]
def resultantM (tick : m Unit) (f g : DensePoly (DensePoly R)) : m (DensePoly R) :=
  resultantWithM tick (mulM tick) (fun a b => do return (← divModM tick a b).1) f g

/-- With the trivial tick in `Id`, `resultantM` is `resultant`. -/
theorem resultantM_id (f g : DensePoly (DensePoly R)) :
    Id.run (resultantM (pure ()) f g) = resultant f g := by
  have hmul : (mulM (m := Id) (pure ()) : DensePoly R → DensePoly R → Id (DensePoly R)) =
      fun a b => pure (a * b) := by
    funext a b; exact mulM_id a b
  have hdiv : (fun a b => do return (← divModM (m := Id) (pure ()) a b).1 :
      DensePoly R → DensePoly R → Id (DensePoly R)) = fun a b => pure (a / b) := by
    funext a b
    show (Id.run (divModM (pure ()) a b)).1 = (divMod a b).1
    rw [divModM_id]
  rw [resultantM, hmul, hdiv, resultantWithM_pure]

end Polynomial

end DensePoly

end Hex
