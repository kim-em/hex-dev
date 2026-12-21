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

Canonical multiplication and addition tick at every Euclidean step of the rational gcd in the
square-free core of the eliminant (`ZPoly.squareFreeCoreTicked`). Each of the following runs
as one step between ticks: the eliminant, the exact quotient that finishes the square-free
core, root isolation with factorization, one fixed-field conversion
`PolyQuot.toAlgebraicNumber?`, one trace-pairing solve, one composition or division in a
fixed field, and one Horner embedding of a coordinate.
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
      let ⟨c, hc⟩ ← DensePoly.tickThen tick b
      match ← step c a with
      | ⟨none, h⟩ => pure ⟨none, by subst hc; simp [← h]⟩
      | ⟨some b', h⟩ =>
        have e : l.foldlM f b' = (a :: l).foldlM f b := by subst hc; simp [← h]
        e ▸ foldlTicked tick f step l b'

/-- `x >>= k` in `Option`, from a ticked `x` and a ticked `k`. -/
@[expose] def bindTicked {α β : Type} {x : Option α} {k : α → Option β}
    (t : m {r // r = x}) (kt : (a : α) → m {r // r = k a}) : m {r // r = x >>= k} := do
  match ← t with
  | ⟨none, h⟩ => pure ⟨none, by simp [← h]⟩
  | ⟨some a, h⟩ =>
    let r ← kt a
    pure ⟨r.1, by rw [r.2]; simp [← h]⟩

/-- `f a` as one step after `tick`, computed from the value `tickThen` returns. -/
@[expose] def stepTicked {α β : Type} (tick : m Unit) (f : α → β) (a : α) :
    m {r // r = f a} := do
  let ⟨b, hb⟩ ← DensePoly.tickThen tick a
  pure ⟨f b, by rw [hb]⟩

/-- `(List.range' s n).foldlM f init` in `Option`, running `tick` before each step and each
step `f b k` as `step b k`. -/
@[expose] def rangeFoldTicked {β : Type} (tick : m Unit) (f : β → Nat → Option β)
    (step : (b : β) → (k : Nat) → m {r // r = f b k}) :
    (s n : Nat) → (init : β) → m {r // r = (List.range' s n).foldlM f init}
  | _, 0, b => pure ⟨some b, rfl⟩
  | s, n + 1, b => do
      let ⟨c, hc⟩ ← DensePoly.tickThen tick b
      match ← step c s with
      | ⟨none, h⟩ => pure ⟨none, by subst hc; simp [List.range'_succ, ← h]⟩
      | ⟨some b', h⟩ =>
        have e : (List.range' (s + 1) n).foldlM f b' = (List.range' s (n + 1)).foldlM f b := by
          subst hc; simp [List.range'_succ, ← h]
        e ▸ rangeFoldTicked tick f step (s + 1) n b'

/-- `l.all f`, running `tick` before each test and stopping at the first failure. -/
@[expose] def allTicked {α : Type} (tick : m Unit) (f : α → Bool) :
    (l : List α) → m {r // r = l.all f}
  | [] => pure ⟨true, rfl⟩
  | a :: l => do
      let ⟨c, hc⟩ ← DensePoly.tickThen tick a
      if h : f c then
        have e : l.all f = (a :: l).all f := by subst hc; simp [h]
        e ▸ allTicked tick f l
      else pure ⟨false, by subst hc; simp [h]⟩

/-- `acc ++ (l.map f).toArray`, running `tick` before each application of `f`. -/
@[expose] def mapOntoTicked {α β : Type} (tick : m Unit) (f : α → β) :
    (acc : Array β) → (l : List α) → m {r // r = acc ++ (l.map f).toArray}
  | acc, [] => pure ⟨acc, by simp⟩
  | acc, a :: l => do
      let ⟨c, hc⟩ ← DensePoly.tickThen tick a
      have e : acc.push (f c) ++ (l.map f).toArray = acc ++ ((a :: l).map f).toArray := by
        subst hc; simp
      e ▸ mapOntoTicked tick f (acc.push (f c)) l

/-- `as.map f`, running `tick` before each application of `f`. -/
@[expose] def arrayMapPureTicked {α β : Type} (tick : m Unit) (f : α → β) (as : Array α) :
    m {r // r = as.map f} := do
  let r ← mapOntoTicked tick f #[] as.toList
  pure ⟨r.1, by rw [r.2, Array.empty_append, ← Array.toList_map]⟩

/-- `l.mapM f` in `Option`, running `tick` before each step and each step `f a` as `step a`. -/
@[expose] def listMapTicked {α β : Type} (tick : m Unit) (f : α → Option β)
    (step : (a : α) → m {r // r = f a}) :
    (l : List α) → m {r // r = l.mapM f}
  | [] => pure ⟨some [], rfl⟩
  | a :: l => do
      let ⟨c, hc⟩ ← DensePoly.tickThen tick a
      match ← step c with
      | ⟨none, h⟩ => pure ⟨none, by subst hc; simp [← h]⟩
      | ⟨some b, h⟩ =>
        let rest ← listMapTicked tick f step l
        pure ⟨rest.1.map (b :: ·), by subst hc; rw [rest.2]; simp [← h]; cases l.mapM f <;> rfl⟩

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
  match ← DensePoly.tickThen tick core with
  | ⟨⟨p, hp⟩, _⟩ =>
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

/-- The coordinate recovery of `coordinates?` once the power traces and the products
`a * gamma^k` for `k < degree gamma` are known. -/
@[expose]
def coordinatesFrom? (gamma a : AlgebraicNumber) (powerTraces : Array Rat)
    (products : Vector AlgebraicNumber (degree gamma)) :
    Option (PolyQuot gamma.p gamma.x) := do
  let d := degree gamma
  let gram : Matrix Rat d d := Matrix.ofFn fun i j =>
    powerTraces[i.val + j.val]!
  let rhs ← products.mapM (trace? d)
  let coeffs ← Matrix.spanCoeffs gram rhs
  let coordinate := PolyQuot.reduce gamma.p gamma.x
    (DensePoly.ofCoeffs coeffs.toArray)
  let recovered ← @PolyQuot.toAlgebraicNumber? gamma.p gamma.x gamma.checked
    coordinate gamma.rep gamma.rep_mk
  if recovered == a then some coordinate else none

theorem coordinates?_eq (gamma a : AlgebraicNumber) (powers : Array AlgebraicNumber) :
    coordinates? gamma a powers =
      if a.isZero then (some 0 : Option (PolyQuot gamma.p gamma.x))
      else if a == gamma then
        some (PolyQuot.reduce gamma.p gamma.x (DensePoly.ofList ([0, 1] : List Rat)))
      else (do
        let powerTraces ← powers.mapM (trace? (degree gamma))
        let products ← (⟨(List.range (degree gamma)).toArray, by simp⟩ :
          Vector Nat (degree gamma)).mapM fun k => mul? a powers[k]!
        coordinatesFrom? gamma a powerTraces products) :=
  rfl

/-- `coordinatesFrom? gamma a powerTraces products`, running `tick` before the linear solve
and before the conversion of the solution. -/
@[expose]
def coordinatesFromTicked (tick : m Unit) (gamma a : AlgebraicNumber) (powerTraces : Array Rat)
    (products : Vector AlgebraicNumber (degree gamma)) :
    m {r // r = coordinatesFrom? gamma a powerTraces products} := do
  let d := degree gamma
  let gram : Matrix Rat d d := Matrix.ofFn fun i j => powerTraces[i.val + j.val]!
  let r ← bindTicked (pure ⟨products.mapM (trace? d), rfl⟩) fun rhs =>
    bindTicked (stepTicked tick (Matrix.spanCoeffs gram) rhs) fun coeffs =>
      let coordinate := PolyQuot.reduce gamma.p gamma.x (DensePoly.ofCoeffs coeffs.toArray)
      bindTicked
        (stepTicked tick (fun c => @PolyQuot.toAlgebraicNumber? gamma.p gamma.x gamma.checked
          c gamma.rep gamma.rep_mk) coordinate)
        fun recovered => pure ⟨if recovered == a then some coordinate else none, rfl⟩
  pure ⟨r.1, by rw [r.2]; rfl⟩

/-- `xs.mapM f` in `Option`, running `tick` before each step and each step `f a` as
`step a`. -/
@[expose] def vectorMapTicked {α β : Type} {n : Nat} (tick : m Unit) (f : α → Option β)
    (step : (a : α) → m {r // r = f a}) (xs : Vector α n) : m {r // r = xs.mapM f} := do
  let ⟨r, hr⟩ ← arrayMapTicked tick f step xs.toArray
  have key : Vector.toArray <$> xs.mapM f = r := by rw [Vector.toArray_mapM, hr]
  match r, key with
  | none, key => pure ⟨none, by
      cases hX : xs.mapM f with
      | none => rfl
      | some v => rw [hX] at key; cases key⟩
  | some arr, key =>
    have hex : ∃ v, xs.mapM f = some v ∧ v.toArray = arr := by
      cases hX : xs.mapM f with
      | none => rw [hX] at key; cases key
      | some v => rw [hX] at key; exact ⟨v, rfl, Option.some.inj key⟩
    pure ⟨some ⟨arr, by obtain ⟨v, -, rfl⟩ := hex; exact v.size_toArray⟩, by
      obtain ⟨v, hv, rfl⟩ := hex; exact hv.symm⟩

/-- `coordinates? gamma a powers`, ticking through each product of the trace pairing, the
linear solve and the conversion of its solution, with the early exits of `coordinates?`. -/
@[expose]
def coordinatesTicked (tick : m Unit) (gamma a : AlgebraicNumber)
    (powers : Array AlgebraicNumber) :
    m {r // r = coordinates? gamma a powers} :=
  if ha : a.isZero then
    pure ⟨some 0, by rw [coordinates?_eq, ite_eq_left ha]⟩
  else if hg : (a == gamma) = true then
    pure ⟨some (PolyQuot.reduce gamma.p gamma.x (DensePoly.ofList ([0, 1] : List Rat))), by
      rw [coordinates?_eq, ite_eq_right ha, ite_eq_left hg]⟩
  else do
    let r ← bindTicked (pure ⟨powers.mapM (trace? (degree gamma)), rfl⟩) fun powerTraces =>
      bindTicked
        (vectorMapTicked tick (fun k => mul? a powers[k]!) (fun k => mulTicked tick a powers[k]!)
          ⟨(List.range (degree gamma)).toArray, by simp⟩)
        fun products => coordinatesFromTicked tick gamma a powerTraces products
    pure ⟨r.1, by rw [r.2, coordinates?_eq, ite_eq_right ha, ite_eq_right hg]⟩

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
  let r ← rangeFoldTicked tick (extendShiftStep theta alpha)
    (extendShiftStepTicked tick theta alpha) 0 count none
  pure ⟨r.1.bind id, by rw [r.2, ← List.range_eq_range']; rfl⟩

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
    (stepTicked tick (fun c => @PolyQuot.toAlgebraicNumber? gamma.p gamma.x gamma.checked
      c gamma.rep gamma.rep_mk) coordinates.1) fun thetaRecovered =>
    bindTicked
      (stepTicked tick (fun c => @PolyQuot.toAlgebraicNumber? gamma.p gamma.x gamma.checked
        c gamma.rep gamma.rep_mk) coordinates.2) fun alphaRecovered =>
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
    let ⟨g, hg⟩ ← DensePoly.tickThen tick common
    let alphaCoordinate := -(g.coeff 0) / g.leadingCoeff
    let thetaCoordinate := gamma.toQAdjoin - (shift : Rat) • alphaCoordinate
    let r ← checkPairTicked tick theta alpha gamma (thetaCoordinate, alphaCoordinate)
    pure ⟨r.1, by rw [r.2]; subst hg; unfold recoverFrom?; rw [ite_eq_left hc]⟩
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
    do
      let ⟨thetaP, hθ⟩ ← DensePoly.tickThen tick theta.p
      let thetaRelation := DensePoly.composeImpl
        (DensePoly.ofCoeffs <| thetaP.toArray.map fun (c : Int) =>
          (c : Rat) • (1 : QAdjoin gamma))
        (DensePoly.ofList [gamma.toQAdjoin, (-(shift : Rat)) • (1 : QAdjoin gamma)])
      let alphaRelation : DensePoly (QAdjoin gamma) :=
        DensePoly.ofCoeffs <| alpha.p.toArray.map fun (c : Int) =>
          (c : Rat) • (1 : QAdjoin gamma)
      let common ← DensePoly.gcdTicked tick thetaRelation alphaRelation
      let r ← recoverFromTicked tick theta alpha gamma shift common.1
      pure ⟨r.1, by subst hθ; rw [r.2, recoverShift?_of_ne hs, common.2]⟩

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

/-- `foldStep seen p b`, ticking through `fastPair?` and through the embedding of each
earlier coordinate when `b` is new. -/
@[expose]
def foldStepTicked (tick : m Unit) (seen : List AlgebraicNumber) (p : Presentation)
    (b : AlgebraicNumber) : m {r // r = foldStep seen p b} :=
  match hi : seen.idxOf? b with
  | some i => pure ⟨some ⟨p.generator, p.entries.push (p.entries[i]?.getD 0)⟩, by
      unfold foldStep; rw [hi]⟩
  | none =>
    if hg : b == p.generator then
      pure ⟨some ⟨p.generator, p.entries.push p.generator.toQAdjoin⟩, by
        unfold foldStep; rw [hi]; simp only [hg, ↓reduceIte]⟩
    else if hd : b.p.natDegree = 1 then
      pure ⟨some ⟨p.generator, p.entries.push
          ((-(b.p.coeff 0 : Rat) / (b.p.coeff 1 : Rat)) • (1 : QAdjoin p.generator))⟩, by
        unfold foldStep; rw [hi]; simp only [hg, hd, Bool.false_eq_true, ↓reduceIte]⟩
    else do
      let r ← bindTicked (fastPairTicked tick p.generator b)
        (k := fun q => some ⟨q.generator,
          (p.entries.map (embed (q.entries[0]?.getD 0))).push (q.entries[1]?.getD 0)⟩)
        fun q => do
        let c := q.entries[0]?.getD 0
        let embedded ← arrayMapPureTicked tick (embed c) p.entries
        pure ⟨some ⟨q.generator, embedded.1.push (q.entries[1]?.getD 0)⟩, by rw [embedded.2]⟩
      pure ⟨r.1, by rw [r.2]; simp [foldStep, hi, hg, hd]⟩

/-- `presents bs p`, running `tick` before each conversion and stopping at the first
mismatch. -/
@[expose]
def presentsTicked (tick : m Unit) (bs : Array AlgebraicNumber) (p : Presentation) :
    m {r // r = presents bs p} :=
  if h : (p.entries.size == bs.size) = true then do
    let r ← allTicked tick
      (fun i => (p.entries[i]?.getD 0).toAlgebraicNumber == bs[i]!) (List.range bs.size)
    pure ⟨r.1 && (p.generator.isReal || !bs.all (·.isReal)), by
      rw [r.2]; unfold presents; rw [h]; rfl⟩
  else pure ⟨false, by unfold presents; simp only [h]; rfl⟩

/-- `foldPairs? bs`, running `tick` before each `foldStep`. -/
@[expose]
def foldPairsTicked (tick : m Unit) (bs : Array AlgebraicNumber) :
    m {r // r = foldPairs? bs} := do
  let f := fun (acc : List AlgebraicNumber × Presentation) b => do
    let p ← foldStep acc.1 acc.2 b
    some (acc.1 ++ [b], p)
  let check (acc : List AlgebraicNumber × Presentation) : Option Presentation :=
    if presents bs acc.2 then some acc.2 else none
  let r ← bindTicked (pure ⟨bs.find? fun b => 1 < b.p.natDegree, rfl⟩)
    (k := fun g => (bs.toList.foldlM f ([], (⟨g, #[]⟩ : Presentation))) >>= check) fun g =>
    bindTicked
      (foldlTicked tick f
        (fun acc b => do
          let p ← foldStepTicked tick acc.1 acc.2 b
          pure ⟨p.1.map fun p => (acc.1 ++ [b], p), by
            rw [p.2]; simp only [f]; cases foldStep acc.1 acc.2 b <;> rfl⟩)
        bs.toList ([], (⟨g, #[]⟩ : Presentation)))
      (k := check)
      fun acc => do
        let ok ← presentsTicked tick bs acc.2
        pure ⟨if ok.1 then some acc.2 else none, by rw [ok.2]⟩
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

/-- `common bs`, ticking through the pair recovery of `fastPair?`, the fold of `foldPairs?` and
the trace-pairing fallback. -/
@[expose]
def commonTicked (tick : m Unit) (bs : Array AlgebraicNumber) : m {r // r = common bs} :=
  if h0 : bs.all (fun b => b.isZero) then
    pure ⟨⟨0, bs.map fun _ => 0⟩, by unfold common; rw [ite_eq_left h0]⟩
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

/-- `common bs` in a monad, ticking as `commonTicked`. -/
@[expose]
def commonM (tick : m Unit) (bs : Array AlgebraicNumber) : m Presentation :=
  return (← commonTicked tick bs).1

theorem commonM_id (bs : Array AlgebraicNumber) :
    Id.run (commonM (pure ()) bs) = common bs :=
  (Id.run (commonTicked (pure ()) bs)).2

end QAdjoin

end Hex
