/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexNumberField.CommonField

public section

/-!
Interruptible forms of canonical arithmetic and common-field conversion.

Each `fooTicked` runs in a caller's monad, calls the caller's `tick` between its steps, and
returns its result together with a proof that it is the pure `foo`, so it holds in any monad.
The public `fooM` forgets the proof, and `fooM_id` states that at `Id` with the trivial tick
it is `foo`. A tactic passes `Core.checkSystem` as `tick`.

The long step of canonical multiplication and addition is the square-free core of the
eliminant, whose rational gcd ticks at every Euclidean step (`ZPoly.squareFreeCoreTicked`).
The eliminant itself, root isolation, factorization and the fixed-field conversion
`PolyQuot.toAlgebraicNumber?` each run as one pure step between ticks.
-/

namespace Hex

variable {m : Type → Type} [Monad m]

/-- `l.foldlM f init` in `Option`, running `tick` before each step and each step `f b a` as
`step b a`. -/
@[expose] def foldlTicked {α β : Type} (tick : m Unit) (f : β → α → Option β)
    (step : (b : β) → (a : α) → m {r // r = f b a}) :
    (l : List α) → (init : β) → m {r // r = l.foldlM f init}
  | [], b => pure ⟨some b, rfl⟩
  | a :: l, b => do
      tick
      let r ← step b a
      match r with
      | ⟨none, h⟩ => pure ⟨none, by simp [← h]⟩
      | ⟨some b', h⟩ =>
        let rest ← foldlTicked tick f step l b'
        pure ⟨rest.1, by rw [rest.2]; simp [← h]⟩

/-- `x >>= k` in `Option`, from a ticked `x` and a ticked `k`. -/
@[expose] def bindTicked {α β : Type} {x : Option α} {k : α → Option β}
    (t : m {r // r = x}) (kt : (a : α) → m {r // r = k a}) : m {r // r = x >>= k} := do
  match ← t with
  | ⟨none, h⟩ => pure ⟨none, by simp [← h]⟩
  | ⟨some a, h⟩ =>
    let r ← kt a
    pure ⟨r.1, by rw [r.2]; simp [← h]⟩

/-- `x` as one step after `tick`. -/
@[expose] def stepTicked {α : Type} (tick : m Unit) (x : α) : m {r // r = x} := do
  tick
  pure ⟨x, rfl⟩

/-- `l.mapM f` in `Option`, running `tick` before each step and each step `f a` as `step a`. -/
@[expose] def listMapTicked {α β : Type} (tick : m Unit) (f : α → Option β)
    (step : (a : α) → m {r // r = f a}) :
    (l : List α) → m {r // r = l.mapM f}
  | [] => pure ⟨some [], rfl⟩
  | a :: l => do
      tick
      match ← step a with
      | ⟨none, h⟩ => pure ⟨none, by simp [← h]⟩
      | ⟨some b, h⟩ =>
        let rest ← listMapTicked tick f step l
        pure ⟨rest.1.map (b :: ·), by rw [rest.2]; simp [← h]; cases l.mapM f <;> rfl⟩

/-- `as.mapM f` in `Option`, running `tick` before each step and each step `f a` as
`step a`. -/
@[expose] def arrayMapTicked {α β : Type} (tick : m Unit) (f : α → Option β)
    (step : (a : α) → m {r // r = f a}) (as : Array α) : m {r // r = as.mapM f} := do
  let r ← listMapTicked tick f step as.toList
  pure ⟨r.1.map List.toArray, by rw [Array.mapM_eq_mapM_toList, r.2]; rfl⟩

namespace AlgebraicRoot

/-- `withEliminant?` given the square-free core `p` of the eliminant, so that a caller
can compute the core separately. -/
@[expose]
def withCore? {α : Type} (raw p : ZPoly) (hp : p = ZPoly.squareFreeCore raw)
    (ballAt : Int → Option DyadicComplexBall)
    (finish : (a : AlgebraicRoot) →
      (isolations : Array (DyadicRootIsolation a.p)) →
      (refined : Array (RefinedIsolation a.p)) →
      ZPoly.isolateComplexRoots? a.p a.squarefree (separationDepth a.p : Int) =
        some isolations →
      isolations.mapM DyadicRootIsolation.toRefined? = some refined → Option α)
    (localFinish : AlgebraicRoot → Option α) :
    Option α := do
  if hprim : ZPoly.content p = 1 then
    if hpos : 0 < p.leadingCoeff then
      if hdegree : 0 < p.natDegree then
        have hsimple : HasOnlySimpleRoots p := by
          subst hp; exact ZPoly.squareFreeCore_simple raw hdegree
        do
          let ball ← ballAt (separationDepth p : Int)
          match isolateAt? p ball (separationDepth p : Int) with
          | some matching =>
              localFinish
                { p, prim := hprim, pos_lc := hpos, pos_degree := hdegree,
                  squarefree := hsimple, x := SimpleRoot.mk matching,
                  rep := matching, rep_mk := rfl }
          | none =>
              match hisolate : ZPoly.isolateComplexRoots? p hsimple (separationDepth p : Int) with
              | none => none
              | some isolations =>
                match hrefine : isolations.mapM DyadicRootIsolation.toRefined? with
                | none => none
                | some refined =>
                  match refined.toList.filter fun r => r.1.square.meetsBall ball with
                  | [matching] =>
                      let a : AlgebraicRoot :=
                        { p, prim := hprim, pos_lc := hpos, pos_degree := hdegree,
                          squarefree := hsimple, x := SimpleRoot.mk matching,
                          rep := matching, rep_mk := rfl }
                      finish a isolations refined hisolate hrefine
                  | _ => none
      else none
    else none
  else none

theorem withEliminant?_eq_withCore? {α : Type} (raw : ZPoly)
    (ballAt : Int → Option DyadicComplexBall)
    (finish : (a : AlgebraicRoot) →
      (isolations : Array (DyadicRootIsolation a.p)) →
      (refined : Array (RefinedIsolation a.p)) →
      ZPoly.isolateComplexRoots? a.p a.squarefree (separationDepth a.p : Int) =
        some isolations →
      isolations.mapM DyadicRootIsolation.toRefined? = some refined → Option α)
    (localFinish : AlgebraicRoot → Option α) :
    withEliminant? raw ballAt finish localFinish =
      withCore? raw (ZPoly.squareFreeCore raw) rfl ballAt finish localFinish :=
  rfl

/-- `withEliminant?`, computing the square-free core by `ZPoly.squareFreeCoreTicked` and
running `tick` once more before isolation. -/
@[expose]
def withEliminantTicked {α : Type} (tick : m Unit) (raw : ZPoly)
    (ballAt : Int → Option DyadicComplexBall)
    (finish : (a : AlgebraicRoot) →
      (isolations : Array (DyadicRootIsolation a.p)) →
      (refined : Array (RefinedIsolation a.p)) →
      ZPoly.isolateComplexRoots? a.p a.squarefree (separationDepth a.p : Int) =
        some isolations →
      isolations.mapM DyadicRootIsolation.toRefined? = some refined → Option α)
    (localFinish : AlgebraicRoot → Option α) :
    m {r // r = withEliminant? raw ballAt finish localFinish} := do
  let core ← ZPoly.squareFreeCoreTicked tick raw
  tick
  match core with
  | ⟨p, hp⟩ =>
    pure ⟨withCore? raw p hp ballAt finish localFinish, by
      rw [withEliminant?_eq_withCore?]; subst hp; rfl⟩

/-- `exactEliminant?` by `withEliminantTicked`. -/
@[expose]
def exactEliminantTicked (tick : m Unit) (raw : ZPoly)
    (ballAt : Int → Option DyadicComplexBall) :
    m {r // r = exactEliminant? raw ballAt} :=
  withEliminantTicked tick raw ballAt _ _

/-- `exactMul?` by `exactEliminantTicked`. -/
@[expose]
def exactMulTicked (tick : m Unit) (a b : AlgebraicRoot) :
    m {r // r = a.exactMul? b} :=
  if h : (a.isZero || b.isZero) = true then
    pure ⟨a.exactMul? b, rfl⟩
  else do
    let r ← exactEliminantTicked tick (ZPoly.mulEliminant a.p b.p).removeX (mulBall? a b)
    pure ⟨r.1, by rw [r.2]; simp [exactMul?, h]⟩

/-- `exactAdd?` by `exactEliminantTicked`. -/
@[expose]
def exactAddTicked (tick : m Unit) (a b : AlgebraicRoot) :
    m {r // r = a.exactAdd? b} :=
  exactEliminantTicked tick (ZPoly.addEliminant a.p b.p) (addBall? a b)

end AlgebraicRoot

namespace AlgebraicPoly.Common

/-- `mul? a b`, ticking through the square-free core of its eliminant. -/
@[expose]
def mulTicked (tick : m Unit) (a b : AlgebraicNumber) : m {r // r = mul? a b} :=
  AlgebraicRoot.exactMulTicked tick a.toRoot b.toRoot

/-- `add? a b`, ticking through the square-free core of its eliminant. -/
@[expose]
def addTicked (tick : m Unit) (a b : AlgebraicNumber) : m {r // r = add? a b} :=
  AlgebraicRoot.exactAddTicked tick a.toRoot b.toRoot

/-- `powers? gamma last`, running `tick` before each conversion. -/
@[expose]
def powersTicked (tick : m Unit) (gamma : AlgebraicNumber) (last : Nat) :
    m {r // r = powers? gamma last} :=
  match h : rational? 1 with
  | none => pure ⟨none, by simp [powers?, h]⟩
  | some one => do
    let step (powers : Array AlgebraicNumber) (_ : Nat) : Option (Array AlgebraicNumber) := do
      let next ← @PolyQuot.toAlgebraicNumber? gamma.p gamma.x gamma.checked
        (gamma.toQAdjoin ^ powers.size) gamma.rep gamma.rep_mk
      some (powers.push next)
    let r ← foldlTicked tick step (fun b a => pure ⟨step b a, rfl⟩) (List.range last) #[one]
    pure ⟨r.1, by rw [r.2]; simp [powers?, h]; rfl⟩

/-- `coordinates?` with the products of the trace pairing supplied by `product`. -/
@[expose]
def coordinatesWith? (gamma a : AlgebraicNumber) (powers : Array AlgebraicNumber)
    (product : Nat → Option AlgebraicNumber) :
    Option (PolyQuot gamma.p gamma.x) :=
  if a.isZero then
    some 0
  else do
    let d := degree gamma
    let powerTraces ← powers.mapM (trace? d)
    let gram : Matrix Rat d d := Matrix.ofFn fun i j =>
      powerTraces[i.val + j.val]!
    let indices : Vector Nat d :=
      ⟨(List.range d).toArray, by simp⟩
    let products ← indices.mapM product
    let rhs ← products.mapM (trace? d)
    let coeffs ← Matrix.spanCoeffs gram rhs
    let coordinate := PolyQuot.reduce gamma.p gamma.x
      (DensePoly.ofCoeffs coeffs.toArray)
    let recovered ← @PolyQuot.toAlgebraicNumber? gamma.p gamma.x gamma.checked
      coordinate gamma.rep gamma.rep_mk
    if recovered == a then some coordinate else none

theorem coordinates?_eq_coordinatesWith? (gamma a : AlgebraicNumber)
    (powers : Array AlgebraicNumber) :
    coordinates? gamma a powers =
      coordinatesWith? gamma a powers (fun k => mul? a powers[k]!) :=
  rfl

/-- The products `mul? a powers[i]!` for `i < k`, ticking through each. -/
@[expose]
def productsTicked (tick : m Unit) (a : AlgebraicNumber) (powers : Array AlgebraicNumber) :
    (k : Nat) → m {c : Array (Option AlgebraicNumber) //
      c.size = k ∧ ∀ (i : Nat) (h : i < c.size), c[i] = mul? a powers[i]!}
  | 0 => pure ⟨#[], by simp⟩
  | k + 1 => do
    let c ← productsTicked tick a powers k
    let r ← mulTicked tick a powers[k]!
    pure ⟨c.1.push r.1, by
      refine ⟨by simp [c.2.1], fun i h => ?_⟩
      rw [Array.getElem_push]
      split
      · exact c.2.2 i _
      · have : i = k := by simp at h; omega
        subst this; exact r.2⟩

/-- `coordinates? gamma a powers`, ticking through each product of the trace pairing. -/
@[expose]
def coordinatesTicked (tick : m Unit) (gamma a : AlgebraicNumber)
    (powers : Array AlgebraicNumber) :
    m {r // r = coordinates? gamma a powers} := do
  let c ← productsTicked tick a powers (degree gamma)
  tick
  let product (k : Nat) : Option AlgebraicNumber :=
    if h : k < c.1.size then c.1[k] else mul? a powers[k]!
  have hproduct : product = fun k => mul? a powers[k]! := by
    funext k
    simp only [product]
    split
    · exact c.2.2 k _
    · rfl
  pure ⟨coordinatesWith? gamma a powers product, by
    rw [coordinates?_eq_coordinatesWith?, hproduct]⟩

/-- `scale? c a`, ticking through the product. -/
@[expose]
def scaleTicked (tick : m Unit) (c : Int) (a : AlgebraicNumber) : m {r // r = scale? c a} :=
  bindTicked (pure ⟨rational? c, rfl⟩) fun scalar => mulTicked tick scalar a

/-- `shift? theta alpha c`, ticking through the product and the sum. -/
@[expose]
def shiftTicked (tick : m Unit) (theta alpha : AlgebraicNumber) (c : Int) :
    m {r // r = shift? theta alpha c} :=
  if hc : c = 0 then
    pure ⟨some theta, by simp [shift?, hc]⟩
  else do
    let r ← bindTicked (scaleTicked tick c alpha) fun scaled => addTicked tick theta scaled
    pure ⟨r.1, by rw [r.2]; simp [shift?, hc]⟩

/-- `extendShiftStep theta alpha best k`, ticking through its candidate. -/
@[expose]
def extendShiftStepTicked (tick : m Unit) (theta alpha : AlgebraicNumber)
    (best : Option ShiftCandidate) (k : Nat) :
    m {r // r = extendShiftStep theta alpha best k} := do
  let r ← bindTicked (shiftTicked tick theta alpha (signedShift k)) fun candidate =>
    pure ⟨some <| match best with
      | none => some (ShiftCandidate.mk (signedShift k) candidate)
      | some current =>
          if degree current.value < degree candidate then
            some (ShiftCandidate.mk (signedShift k) candidate)
          else some current, rfl⟩
  pure ⟨r.1, by rw [r.2]; rfl⟩

/-- `extendShift? theta alpha`, running `tick` before each candidate. -/
@[expose]
def extendShiftTicked (tick : m Unit) (theta alpha : AlgebraicNumber) :
    m {r // r = extendShift? theta alpha} := do
  let count := Nat.choose (degree theta * degree alpha) 2 + 1
  let r ← foldlTicked tick (extendShiftStep theta alpha)
    (extendShiftStepTicked tick theta alpha) (List.range count) none
  pure ⟨r.1.bind id, by rw [r.2]; rfl⟩

/-- `extend? theta alpha`, running `tick` before each candidate. -/
@[expose]
def extendTicked (tick : m Unit) (theta alpha : AlgebraicNumber) :
    m {r // r = extend? theta alpha} := do
  let r ← extendShiftTicked tick theta alpha
  pure ⟨r.1.map ShiftCandidate.value, by rw [r.2]; rfl⟩

/-- `primitive? coefficients`, running `tick` before each extension. -/
@[expose]
def primitiveTicked (tick : m Unit) (coefficients : Array AlgebraicNumber) :
    m {r // r = primitive? coefficients} := do
  let nonzero := coefficients.filter fun a => !a.isZero
  let r ← bindTicked (pure ⟨nonzero[0]?, rfl⟩) fun first =>
    foldlTicked tick extend? (extendTicked tick) (nonzero.toList.drop 1) first
  pure ⟨r.1, by rw [r.2]; rfl⟩

/-- `presentationAt? generator coefficients`, ticking through the power table and each
coordinate recovery. -/
@[expose]
def presentationAtTicked (tick : m Unit) (generator : AlgebraicNumber)
    (coefficients : Array AlgebraicNumber) :
    m {r // r = presentationAt? generator coefficients} := do
  let r ← bindTicked (powersTicked tick generator (2 * degree generator - 2)) fun powers =>
    bindTicked
      (arrayMapTicked tick (fun a => coordinates? generator a powers)
        (fun a => coordinatesTicked tick generator a powers) coefficients)
      fun embedded => pure ⟨some ⟨generator, embedded⟩, rfl⟩
  pure ⟨r.1, by rw [r.2]; rfl⟩

/-- `presentation? coefficients`, ticking through the proposed field and, when it fails,
the primitive-element search. -/
@[expose]
def presentationTicked (tick : m Unit) (coefficients : Array AlgebraicNumber) :
    m {r // r = presentation? coefficients} := do
  let proposed ← bindTicked (pure ⟨(coefficients.filter fun a => !a.isZero)[0]?, rfl⟩)
    (k := fun first =>
      if coefficients.all (fun a => degree first % degree a == 0) then
        presentationAt? first coefficients
      else none)
    fun first =>
      if h : coefficients.all (fun a => degree first % degree a == 0) then
        do
          let r ← presentationAtTicked tick first coefficients
          pure ⟨r.1, by rw [r.2, ite_eq_left h]⟩
      else pure ⟨none, by rw [ite_eq_right h]⟩
  match proposed with
  | ⟨some presentation, h⟩ =>
    pure ⟨some presentation, by unfold presentation?; rw [← h]⟩
  | ⟨none, h⟩ => do
    let r ← bindTicked (primitiveTicked tick coefficients) fun generator =>
      presentationAtTicked tick generator coefficients
    pure ⟨r.1, by rw [r.2]; unfold presentation?; rw [← h]⟩

end AlgebraicPoly.Common

namespace QAdjoin

/-- `powerTable a`, running `tick` before each conversion. -/
@[expose]
def powerTableTicked (tick : m Unit) (a : AlgebraicNumber) :
    m {r // r = powerTable a} := do
  let r ← AlgebraicPoly.Common.powersTicked tick a (2 * a.p.natDegree - 2)
  pure ⟨r.1.getD (Hex.panicWith #[] "QAdjoin: power table certification failed"), by
    rw [r.2]; rfl⟩

/-- `powerTable a` in a monad, running `tick` before each conversion. -/
@[expose]
def powerTableM (tick : m Unit) (a : AlgebraicNumber) : m (Array AlgebraicNumber) :=
  return (← powerTableTicked tick a).1

theorem powerTableM_id (a : AlgebraicNumber) :
    Id.run (powerTableM (pure ()) a) = powerTable a :=
  (Id.run (powerTableTicked (pure ()) a)).2

/-- `ofAlgebraic? a b`, ticking through the power table and each product of the trace
pairing. -/
@[expose]
def ofAlgebraicTicked (tick : m Unit) (a b : AlgebraicNumber) :
    m {r // r = ofAlgebraic? a b} :=
  if h : (a.isReal && !b.isReal) = true then
    pure ⟨none, by simp [ofAlgebraic?, h]⟩
  else do
    let powers ← powerTableTicked tick a
    let r ← AlgebraicPoly.Common.coordinatesTicked tick a b powers.1
    pure ⟨r.1, by rw [r.2, powers.2]; simp [ofAlgebraic?, h]⟩

/-- `ofAlgebraic? a b` in a monad, ticking through the power table and each product of
the trace pairing. -/
@[expose]
def ofAlgebraicM (tick : m Unit) (a b : AlgebraicNumber) : m (Option (QAdjoin a)) :=
  return (← ofAlgebraicTicked tick a b).1

theorem ofAlgebraicM_id (a b : AlgebraicNumber) :
    Id.run (ofAlgebraicM (pure ()) a b) = ofAlgebraic? a b :=
  (Id.run (ofAlgebraicTicked (pure ()) a b)).2

/-- The conversions of `bs[i]` for `i < k` against a shared power table. -/
@[expose]
def entriesTicked (tick : m Unit) (a : AlgebraicNumber) (powers : Array AlgebraicNumber)
    (bs : Array AlgebraicNumber) :
    (k : Nat) → m {c : Array (Option (QAdjoin a)) //
      c.size = k ∧ ∀ (i : Nat) (h : i < c.size),
        c[i] = (if a.isReal && !bs[i]!.isReal then none
          else AlgebraicPoly.Common.coordinates? a bs[i]! powers)}
  | 0 => pure ⟨#[], by simp⟩
  | k + 1 => do
    let c ← entriesTicked tick a powers bs k
    let r : {r // r = (if a.isReal && !bs[k]!.isReal then none
        else AlgebraicPoly.Common.coordinates? a bs[k]! powers)} ←
      if h : (a.isReal && !bs[k]!.isReal) = true then
        pure ⟨none, by simp [h]⟩
      else do
        let r ← AlgebraicPoly.Common.coordinatesTicked tick a bs[k]! powers
        pure ⟨r.1, by rw [r.2]; simp [h]⟩
    pure ⟨c.1.push r.1, by
      refine ⟨by simp [c.2.1], fun i h => ?_⟩
      rw [Array.getElem_push]
      split
      · exact c.2.2 i _
      · have : i = k := by simp at h; omega
        subst this; exact r.2⟩

/-- `ofAlgebraics? a bs`, ticking through the shared power table and each conversion. -/
@[expose]
def ofAlgebraicsTicked (tick : m Unit) (a : AlgebraicNumber) (bs : Array AlgebraicNumber) :
    m {r // r = ofAlgebraics? a bs} := do
  let ⟨powers, hpowers⟩ ← powerTableTicked tick a
  let c ← entriesTicked tick a powers bs bs.size
  pure ⟨c.1, by
    subst hpowers
    unfold ofAlgebraics?
    apply Array.ext
    · simp [c.2.1]
    · intro i h₁ h₂
      rw [c.2.2 i h₁]
      simp [Array.getElem_map, getElem!_pos bs i (by simpa [c.2.1] using h₁)]⟩

/-- `ofAlgebraics? a bs` in a monad, ticking through the shared power table and each
conversion. -/
@[expose]
def ofAlgebraicsM (tick : m Unit) (a : AlgebraicNumber) (bs : Array AlgebraicNumber) :
    m (Array (Option (QAdjoin a))) :=
  return (← ofAlgebraicsTicked tick a bs).1

theorem ofAlgebraicsM_id (a : AlgebraicNumber) (bs : Array AlgebraicNumber) :
    Id.run (ofAlgebraicsM (pure ()) a bs) = ofAlgebraics? a bs :=
  (Id.run (ofAlgebraicsTicked (pure ()) a bs)).2

/-- `checkPair? theta alpha gamma coordinates`, running `tick` before each conversion. -/
@[expose]
def checkPairTicked (tick : m Unit) (theta alpha gamma : AlgebraicNumber)
    (coordinates : QAdjoin gamma × QAdjoin gamma) :
    m {r // r = checkPair? theta alpha gamma coordinates} := do
  let r ← bindTicked
    (stepTicked tick (@PolyQuot.toAlgebraicNumber? gamma.p gamma.x gamma.checked
      coordinates.1 gamma.rep gamma.rep_mk)) fun thetaRecovered =>
    bindTicked
      (stepTicked tick (@PolyQuot.toAlgebraicNumber? gamma.p gamma.x gamma.checked
        coordinates.2 gamma.rep gamma.rep_mk)) fun alphaRecovered =>
      pure ⟨if thetaRecovered == theta && alphaRecovered == alpha then some coordinates
        else none, rfl⟩
  pure ⟨r.1, by rw [r.2]; rfl⟩

/-- The checked coordinates of `recoverShift? theta alpha gamma shift` once the gcd `common`
of its two relations is known. -/
@[expose]
def recoverFrom? (theta alpha gamma : AlgebraicNumber) (shift : Int)
    (common : DensePoly (QAdjoin gamma)) : Option (QAdjoin gamma × QAdjoin gamma) :=
  letI : ZPoly.CheckedIrreducible gamma.p := gamma.checked
  if common.natDegree = 1 && common.leadingCoeff != 0 then
    let alphaCoordinate := -(common.coeff 0) / common.leadingCoeff
    let thetaCoordinate := gamma.toQAdjoin - (shift : Rat) • alphaCoordinate
    checkPair? theta alpha gamma (thetaCoordinate, alphaCoordinate)
  else none

theorem recoverShift?_of_ne {theta alpha gamma : AlgebraicNumber} {shift : Int}
    (hs : shift ≠ 0) :
    recoverShift? theta alpha gamma shift =
      letI : ZPoly.CheckedIrreducible gamma.p := gamma.checked
      recoverFrom? theta alpha gamma shift
        (DensePoly.gcd
          (DensePoly.composeImpl
            (DensePoly.ofCoeffs <| theta.p.toArray.map fun (c : Int) =>
              (c : Rat) • (1 : QAdjoin gamma))
            (DensePoly.ofList [gamma.toQAdjoin, (-(shift : Rat)) • (1 : QAdjoin gamma)]))
          (DensePoly.ofCoeffs <| alpha.p.toArray.map fun (c : Int) =>
            (c : Rat) • (1 : QAdjoin gamma))) := by
  simp [recoverShift?, recoverFrom?, hs]

/-- `recoverFrom? theta alpha gamma shift common`, ticking through the check. -/
@[expose]
def recoverFromTicked (tick : m Unit) (theta alpha gamma : AlgebraicNumber) (shift : Int)
    (common : DensePoly (QAdjoin gamma)) :
    m {r // r = recoverFrom? theta alpha gamma shift common} :=
  letI : ZPoly.CheckedIrreducible gamma.p := gamma.checked
  if hc : common.natDegree = 1 && common.leadingCoeff != 0 then do
    let alphaCoordinate := -(common.coeff 0) / common.leadingCoeff
    let thetaCoordinate := gamma.toQAdjoin - (shift : Rat) • alphaCoordinate
    let r ← checkPairTicked tick theta alpha gamma (thetaCoordinate, alphaCoordinate)
    pure ⟨r.1, by rw [r.2]; unfold recoverFrom?; rw [ite_eq_left hc]⟩
  else
    pure ⟨none, by unfold recoverFrom?; rw [ite_eq_right hc]⟩

/-- `recoverShift? theta alpha gamma shift`, ticking through the polynomial gcd and the
check. -/
@[expose]
def recoverShiftTicked (tick : m Unit) (theta alpha gamma : AlgebraicNumber) (shift : Int) :
    m {r // r = recoverShift? theta alpha gamma shift} :=
  if hs : shift = 0 then
    pure ⟨none, by simp [recoverShift?, hs]⟩
  else
    letI : ZPoly.CheckedIrreducible gamma.p := gamma.checked
    let thetaRelation := DensePoly.composeImpl
      (DensePoly.ofCoeffs <| theta.p.toArray.map fun (c : Int) =>
        (c : Rat) • (1 : QAdjoin gamma))
      (DensePoly.ofList [gamma.toQAdjoin, (-(shift : Rat)) • (1 : QAdjoin gamma)])
    let alphaRelation : DensePoly (QAdjoin gamma) :=
      DensePoly.ofCoeffs <| alpha.p.toArray.map fun (c : Int) =>
        (c : Rat) • (1 : QAdjoin gamma)
    do
      tick
      let common ← DensePoly.gcdTicked tick thetaRelation alphaRelation
      let r ← recoverFromTicked tick theta alpha gamma shift common.1
      pure ⟨r.1, by rw [r.2, recoverShift?_of_ne hs, common.2]⟩

/-- `presentShift? theta alpha gamma shift`, ticking through the recovery. -/
@[expose]
def presentShiftTicked (tick : m Unit) (theta alpha gamma : AlgebraicNumber) (shift : Int) :
    m {r // r = presentShift? theta alpha gamma shift} := do
  let r ← bindTicked (recoverShiftTicked tick theta alpha gamma shift) fun coordinates =>
    pure ⟨some ⟨gamma, #[coordinates.1, coordinates.2]⟩, rfl⟩
  pure ⟨r.1, by rw [r.2]; rfl⟩

/-- `fastPair? theta alpha`, ticking through the shift and the recovery. -/
@[expose]
def fastPairTicked (tick : m Unit) (theta alpha : AlgebraicNumber) :
    m {r // r = fastPair? theta alpha} := do
  let r ← bindTicked (AlgebraicPoly.Common.shiftTicked tick theta alpha 1)
    (k := fun gamma =>
      if gamma.p.natDegree = theta.p.natDegree * alpha.p.natDegree then
        presentShift? theta alpha gamma 1
      else none)
    fun gamma =>
    if h : gamma.p.natDegree = theta.p.natDegree * alpha.p.natDegree then
      do
        let r ← presentShiftTicked tick theta alpha gamma 1
        pure ⟨r.1, by rw [r.2, ite_eq_left h]⟩
    else pure ⟨none, by rw [ite_eq_right h]⟩
  pure ⟨r.1, by rw [r.2]; rfl⟩

/-- `foldStep seen p b`, ticking through `fastPair?` when `b` is new. -/
@[expose]
def foldStepTicked (tick : m Unit) (seen : List AlgebraicNumber) (p : Presentation)
    (b : AlgebraicNumber) : m {r // r = foldStep seen p b} :=
  match hi : seen.idxOf? b with
  | some _ => pure ⟨foldStep seen p b, rfl⟩
  | none =>
    if hg : b == p.generator then pure ⟨foldStep seen p b, rfl⟩
    else if hd : b.p.natDegree = 1 then pure ⟨foldStep seen p b, rfl⟩
    else do
      let r ← bindTicked (fastPairTicked tick p.generator b) fun q =>
        pure ⟨some ⟨q.generator,
          (p.entries.map (embed (q.entries[0]?.getD 0))).push (q.entries[1]?.getD 0)⟩, rfl⟩
      pure ⟨r.1, by rw [r.2]; simp [foldStep, hi, hg, hd]⟩

/-- `foldPairs? bs`, running `tick` before each `foldStep`. -/
@[expose]
def foldPairsTicked (tick : m Unit) (bs : Array AlgebraicNumber) :
    m {r // r = foldPairs? bs} := do
  let f := fun (acc : List AlgebraicNumber × Presentation) b => do
    let p ← foldStep acc.1 acc.2 b
    some (acc.1 ++ [b], p)
  let r ← bindTicked (pure ⟨bs.find? fun b => 1 < b.p.natDegree, rfl⟩) fun g =>
    bindTicked
      (foldlTicked tick f
        (fun acc b => do
          let p ← foldStepTicked tick acc.1 acc.2 b
          pure ⟨p.1.map fun p => (acc.1 ++ [b], p), by
            rw [p.2]; simp only [f]; cases foldStep acc.1 acc.2 b <;> rfl⟩)
        bs.toList ([], (⟨g, #[]⟩ : Presentation)))
      fun acc => pure ⟨if presents bs acc.2 then some acc.2 else none, rfl⟩
  pure ⟨r.1, by rw [r.2]; rfl⟩

/-- `commonFallback bs`, ticking through `presentation?`. -/
@[expose]
def commonFallbackTicked (tick : m Unit) (bs : Array AlgebraicNumber) :
    m {r // r = commonFallback bs} := do
  let r ← AlgebraicPoly.Common.presentationTicked tick bs
  pure ⟨match r.1 with
    | some p => ⟨p.generator, p.coefficients⟩
    | none => Hex.panicWith ⟨0, #[]⟩ "QAdjoin.common: certification failed", by
    rw [r.2]; rfl⟩

/-- `common bs`, ticking through each eliminant, gcd and conversion it computes. -/
@[expose]
def commonTicked (tick : m Unit) (bs : Array AlgebraicNumber) : m {r // r = common bs} :=
  if h0 : bs.all (fun b => b.isZero) then
    pure ⟨common bs, rfl⟩
  else if h2 : bs.size = 2 then do
    match ← fastPairTicked tick bs[0]! bs[1]! with
    | ⟨some p, h⟩ => pure ⟨p, by unfold common; rw [ite_eq_right h0, ite_eq_left h2, ← h]⟩
    | ⟨none, h⟩ =>
      let r ← commonFallbackTicked tick bs
      pure ⟨r.1, by rw [r.2]; unfold common; rw [ite_eq_right h0, ite_eq_left h2, ← h]⟩
  else do
    match ← foldPairsTicked tick bs with
    | ⟨some p, h⟩ => pure ⟨p, by unfold common; rw [ite_eq_right h0, ite_eq_right h2, ← h]⟩
    | ⟨none, h⟩ =>
      let r ← commonFallbackTicked tick bs
      pure ⟨r.1, by rw [r.2]; unfold common; rw [ite_eq_right h0, ite_eq_right h2, ← h]⟩

/-- `common bs` in a monad, ticking through each eliminant, gcd and conversion it
computes. -/
@[expose]
def commonM (tick : m Unit) (bs : Array AlgebraicNumber) : m Presentation :=
  return (← commonTicked tick bs).1

theorem commonM_id (bs : Array AlgebraicNumber) :
    Id.run (commonM (pure ()) bs) = common bs :=
  (Id.run (commonTicked (pure ()) bs)).2

end QAdjoin

end Hex
