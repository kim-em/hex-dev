/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Sample
public import HexCoverings.Search
public import HexNumberField.TickedField
public import HexPoly.PseudoDiv

@[expose] public section

/-!
Exact algebraic models: export from search samples and the Boolean checker.

`exportSample` turns a canonical search sample into a literal sample: a
rational tuple uses `m = t` on `(-1, 1)` with constant coordinates; otherwise
the field of a coordinate of largest degree when it contains the others, or else
`QAdjoin.common`, supplies a primitive real generator, its minimal polynomial
and rational power-basis coordinates, and the isolating interval is refined
until the Tarski count is one. Export is bounded by the `Budget` export guards
(`degree`, `fuel`) and returns an `Except` error, which names the guard when one declines;
nothing downstream depends on its correctness because `checkModel` checks the literal data.

`checkModel n φ cert` evaluates every atom of the kernel formula at the
literal sample from its sign witness, in left-to-right atom order, and
requires the formula to be true. It needs no projection. Its soundness theorem
for `φ : QF n`, `HexCoveringsTheory.checkModel_sound_qf` in the theory companion, is

`checkModel n φ.kernelBody cert = true → ∃ ρ : Fin n → ℝ, φ.toProp ρ`.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

/-- Literal model certificate: a sample and one sign witness per atom. -/
structure ModelCert where
  /-- The literal sample at which the formula is claimed true. -/
  sample : LiteralSample
  /-- The sign witnesses of the atoms' polynomials at `sample`, one per atom in left-to-right
  order (`Kernel.atomPolys`). -/
  signs : List SignWitness

namespace Kernel

/-- Atom polynomials of a kernel formula, left to right with repeats, in one pass
that prepends to an accumulator. -/
def atomPolys (φ : Kernel.Body) : List KPoly := go φ []
where
  /-- `go φ acc = atomPolys φ ++ acc`. -/
  go : Kernel.Body → List KPoly → List KPoly
    | .atom p _, acc => p :: acc
    | .tt, acc | .ff, acc => acc
    | .not p, acc => go p acc
    | .and p q, acc | .or p q, acc | .iff p q, acc => go p (go q acc)

/-- `atomPolys.go φ acc` is `atomPolys φ ++ acc`. -/
theorem atomPolys.go_eq (φ : Kernel.Body) (acc : List KPoly) :
    atomPolys.go φ acc = atomPolys φ ++ acc := by
  unfold atomPolys
  induction φ generalizing acc with
  | atom p c => rfl
  | tt | ff => rfl
  | not p ih => exact ih acc
  | and p q ihp ihq | or p q ihp ihq | iff p q ihp ihq =>
    simp only [go]
    rw [ihp (go q acc), ihp (go q []), ihq acc, List.append_assoc]

/-- An atom contributes its polynomial. -/
@[simp] theorem atomPolys_atom (p : KPoly) (c : RealFormula.Cmp) :
    atomPolys (.atom p c) = [p] := rfl

/-- `tt` has no atoms. -/
@[simp] theorem atomPolys_tt : atomPolys .tt = [] := rfl

/-- `ff` has no atoms. -/
@[simp] theorem atomPolys_ff : atomPolys .ff = [] := rfl

/-- A negation has the atoms of its argument. -/
@[simp] theorem atomPolys_not (p : Kernel.Body) : atomPolys (.not p) = atomPolys p := rfl

/-- A conjunction has the atoms of its left argument, then those of its right. -/
@[simp] theorem atomPolys_and (p q : Kernel.Body) :
    atomPolys (.and p q) = atomPolys p ++ atomPolys q := by
  show atomPolys.go p (atomPolys.go q []) = _
  rw [atomPolys.go_eq]; rfl

/-- A disjunction has the atoms of its left argument, then those of its right. -/
@[simp] theorem atomPolys_or (p q : Kernel.Body) :
    atomPolys (.or p q) = atomPolys p ++ atomPolys q := by
  show atomPolys.go p (atomPolys.go q []) = _
  rw [atomPolys.go_eq]; rfl

/-- A biconditional has the atoms of its left argument, then those of its right. -/
@[simp] theorem atomPolys_iff (p q : Kernel.Body) :
    atomPolys (.iff p q) = atomPolys p ++ atomPolys q := by
  show atomPolys.go p (atomPolys.go q []) = _
  rw [atomPolys.go_eq]; rfl

/-- Evaluate a kernel formula from atom signs supplied in left-to-right
order, returning the unused suffix. -/
def evalSigns : Kernel.Body → List Int → Bool × List Int
  | .atom _ c, s :: rest => (c.holds s, rest)
  | .atom _ _, [] => (false, [])
  | .tt, rest => (true, rest)
  | .ff, rest => (false, rest)
  | .not p, rest => let (b, r) := evalSigns p rest; (!b, r)
  | .and p q, rest =>
    let (a, r) := evalSigns p rest
    let (b, r) := evalSigns q r
    (a && b, r)
  | .or p q, rest =>
    let (a, r) := evalSigns p rest
    let (b, r) := evalSigns q r
    (a || b, r)
  | .iff p q, rest =>
    let (a, r) := evalSigns p rest
    let (b, r) := evalSigns q r
    ((!a || b) && (!b || a), r)

end Kernel

/-- Check a model certificate against a kernel formula of arity `n`. -/
def checkModel (n : Nat) (φ : Kernel.Body) (cert : ModelCert) : Bool :=
  let s := cert.sample
  let atoms := Kernel.atomPolys φ
  decide (φ.Valid n) && s.coords.length == n && s.check &&
  atoms.length == cert.signs.length &&
  (atoms.zip cert.signs).all (fun (f, w) => s.checkSign f w) &&
  (Kernel.evalSigns φ (cert.signs.map (·.sign))).1

/-! # Export -/

/-- Integer coordinates of a rational power-basis element: `a(t) / d`. -/
def clearRat (c : DensePoly Rat) : ZPoly × Nat :=
  let d := c.toArray.foldl (fun acc q => Nat.lcm acc q.den) 1
  (DensePoly.ofCoeffs (c.toArray.map fun q => (q * (d : Rat)).num), d)

/-- An open dyadic interval around a real algebraic number at a precision. -/
def isolatingBox (a : RAN) (prec : Int) : Dyadic × Dyadic :=
  let b := a.approxBall prec
  let pad := b.radius + b.radius + Dyadic.ofIntWithPrec 1 prec
  (b.re - pad, b.re + pad)

/-- Refine until the Tarski count of `m` on the box is one. -/
def isolate (m : ZPoly) (a : RAN) : Nat → Int → Option (Dyadic × Dyadic × IntTarskiCertificate)
  | 0, _ => none
  | fuel + 1, prec =>
    let (lo, hi) := isolatingBox a prec
    if h : lo < hi then
      let I : DyadicInterval := ⟨lo, hi, h⟩
      match IntTarskiCertificate.certify m (LiteralSample.constZ 1) I with
      | some c => if c.value == 1 then some (lo, hi, c) else isolate m a fuel (2 * prec)
      | none => isolate m a fuel (2 * prec)
    else isolate m a fuel (2 * prec)

/-- The first coordinate of largest degree (`0` for no coordinates). -/
def largest (bs : Array AlgebraicNumber) : AlgebraicNumber :=
  bs.foldl (fun acc b => if acc.p.natDegree < b.p.natDegree then b else acc) (bs.getD 0 0)

/-- The coordinates of `bs` in `ℚ(g)` when each is `g` itself or rational: `g` is the
generator `x`, and a rational `q` (minimal polynomial `c₁ x + c₀`) the constant
`q = -c₀ / c₁`. These are the coordinates `QAdjoin.ofAlgebraics? g bs` recovers, read off
without its power table. -/
def trivialEntries? (g : AlgebraicNumber) (bs : Array AlgebraicNumber) :
    Option (Array (QAdjoin g)) :=
  bs.mapM fun b =>
    if b == g then some g.toQAdjoin
    else if b.p.natDegree = 1 then
      some ((-(b.p.coeff 0 : Rat) / (b.p.coeff 1 : Rat)) • (1 : QAdjoin g))
    else none

/-- Whether the degree of every coordinate divides that of `g`. It does when every coordinate
lies in `ℚ(g)`, since `ℚ(b) ⊆ ℚ(g)` makes `deg b` divide `deg g`; otherwise the recovery in
`ℚ(g)` cannot succeed and is not tried (`Hex.QAdjoin.ofAlgebraics?_mapM_eq_none` in
HexNumberFieldTheory proves that it would return `none`). -/
def degreesDivide (g : AlgebraicNumber) (bs : Array AlgebraicNumber) : Bool :=
  bs.all fun b => g.p.natDegree % b.p.natDegree == 0

/-- A common field for the coordinates: the field of a coordinate of
largest degree when it contains all others (a tower sample), otherwise
`QAdjoin.common`'s primitive-element search. When every coordinate is that
coordinate itself or rational, the entries are read off (`trivialEntries?`). -/
def presentation (bs : Array AlgebraicNumber) : QAdjoin.Presentation :=
  let best := largest bs
  match trivialEntries? best bs with
  | some entries => ⟨best, entries⟩
  | none =>
    match (QAdjoin.ofAlgebraics? best bs).mapM id with
    | some entries => ⟨best, entries⟩
    | none => QAdjoin.common bs

/-- The `exportDegree` decline at `degree`, saying which degree exceeded it. -/
def degreeDecline (degree : Nat) (exceeded : String) : String :=
  s!"{exportDegreeName} exportDegree = {degree} exceeded: {exceeded}"

/-- The largest degree of a coordinate in whose field export looks for the others when the
product of their degrees exceeds `exportDegree`. The recovery builds a power table of that
coordinate (`QAdjoin.powerTable`), whose cost grows steeply with its degree: on one CPU, for
the real root of `x ^ d - 2`, 0.14 s at `d = 12`, 0.9 s at 16, 2.6 s at 20, 6.5 s at 24 and
74 s at 32. -/
def towerDegree : Nat := 16

/-- The decline of a sample whose coordinate degrees have product `field`, above `exportDegree`,
when no field of one coordinate was found to contain the others. -/
def productDecline (best : AlgebraicNumber) (bs : Array AlgebraicNumber) (field : Nat) :
    String :=
  if degreesDivide best bs && best.p.natDegree > towerDegree then
    s!"a sample's coordinate degrees have product {field}, and the largest, \
      {best.p.natDegree}, is above towerDegree = {towerDegree}, up to which export looks \
      for the others in its field"
  else
    s!"no sample coordinate's field contains the others, and their degrees have product {field}"

/-- Whether export tries to recover the coordinates `bs` in the field of `best`, given the
product `field` of their degrees: only when the degrees divide (`degreesDivide`), and, when
`field` exceeds `exportDegree = degree`, only up to `towerDegree`. -/
def recovers (degree field : Nat) (best : AlgebraicNumber) (bs : Array AlgebraicNumber) : Bool :=
  degreesDivide best bs && (field ≤ degree || best.p.natDegree ≤ towerDegree)

/-- `presentation`, declining under `exportDegree = degree`. The coordinate of largest degree
generates the field of a read-off or recovered presentation, and the export after it works in
that field, so its degree is bounded first. The recovery of the others in that field builds the
generator's power table and multiplies each coordinate by its powers; when the product of the
coordinate degrees exceeds `degree`, it is tried only up to `towerDegree`. The primitive-element
search runs only when the recovery is not tried or fails; its field degree is at most the
product of the coordinate degrees, which is bounded before it. -/
def presentationWithin (degree : Nat) (bs : Array AlgebraicNumber) :
    Except String QAdjoin.Presentation := do
  let best := largest bs
  if best.p.natDegree > degree then
    throw (degreeDecline degree s!"a sample coordinate has degree {best.p.natDegree}")
  match trivialEntries? best bs with
  | some entries => return ⟨best, entries⟩
  | none =>
    let field := bs.foldl (fun acc a => acc * a.p.natDegree) 1
    match (if recovers degree field best bs then (QAdjoin.ofAlgebraics? best bs).mapM id
        else none) with
    | some entries => return ⟨best, entries⟩
    | none =>
      if field > degree then
        throw (degreeDecline degree (productDecline best bs field))
      return QAdjoin.common bs

/-- Export a canonical sample to a literal sample tuple. `degree` bounds the degree of the
field the export evaluates in (`presentationWithin`) and `fuel` the isolation refinements.
Both are uninterruptible-evaluation guards (`exportDegreeName`, `exportFuelName`); the error
names the guard that declined. -/
def exportSample (s : Array RAN) (degree : Nat := 64) (fuel : Nat := 12) :
    Except String LiteralSample := do
  match s.mapM RealAlgebraicNumber.toRat? with
  | some qs =>
    let m : ZPoly := DensePoly.ofList [0, 1]
    let I : DyadicInterval := ⟨Dyadic.ofIntWithPrec (-1) 0, Dyadic.ofIntWithPrec 1 0, by decide⟩
    let some c := IntTarskiCertificate.certify m (LiteralSample.constZ 1) I
      | throw "internal error: no root count for a rational sample"
    return { m, lo := I.lower, hi := I.upper, count := c,
             coords := qs.toList.map fun q => (LiteralSample.constZ q.num, q.den) }
  | none =>
    let pres ← presentationWithin degree (s.map RealAlgebraicNumber.toAlgebraic)
    let some γ := RealAlgebraicNumber.ofAlgebraic? pres.generator
      | throw "internal error: a sample's primitive element has no real root"
    let m := pres.generator.p
    let some (lo, hi, c) := isolate m γ fuel 8
      | throw s!"{exportFuelName} exportFuel = {fuel} exhausted: isolating a sample's \
          primitive element"
    let coords := pres.entries.toList.map fun e =>
      clearRat (show PolyQuot pres.generator.p pres.generator.x from e).coeffs
    return { m, lo, hi, coords, count := c }

/-- Sign witness for `F(θ)`, `F ∈ ℤ[t]`. -/
def Cert.valueWitness (s : LiteralSample) (F : ZPoly) : Option SignWitness := do
  let I ← s.interval?
  let (q, r) := DensePoly.pseudoDivMod F s.m
  let scale : Int := if F.size < s.m.size then 1
    else s.m.leadingCoeff ^ (F.size - s.m.size + 1)
  let (scale, q, r) := if scale < 0 then (-scale, -q, -r) else (scale, q, r)
  if r.isZero then
    return { scale, quotient := q, remainder := r, sign := 0, cert := s.count }
  if r.size == 1 then
    return { scale, quotient := q, remainder := r, sign := (r.coeff 0).sign, cert := s.count }
  let e := Enclose.sign s.m r I
  if e != 0 then
    return { scale, quotient := q, remainder := r, sign := e, cert := s.count }
  let c ← IntTarskiCertificate.certify s.m r I
  return { scale, quotient := q, remainder := r, sign := c.value, cert := c }

/-- Produce the sign witness of `f` at a literal sample. -/
def signWitness (s : LiteralSample) (f : KPoly) : Option SignWitness :=
  Cert.valueWitness s (LiteralSample.clearedSubst s.coords f)

/-- Produce a model certificate for a kernel formula at a search model. -/
def modelCert (φ : Kernel.Body) (model : Array RAN) (budget : Budget := {}) :
    Except String ModelCert := do
  let sample ← exportSample model budget.exportDegree budget.exportFuel
  let some signs := (Kernel.atomPolys φ).mapM (signWitness sample)
    | throw "internal error: no sign witness for an atom"
  return { sample, signs }

/-! # Ticked twins -/

/-- `presentation`, ticking through the coordinate recovery in the field of the largest
coordinate (`QAdjoin.ofAlgebraicsM`) and the primitive-element search (`QAdjoin.commonM`).
Neither runs, and nothing ticks, when the coordinates are read off (`trivialEntries?`). -/
def presentationM {m : Type → Type} [Monad m] (tick : m Unit) (bs : Array AlgebraicNumber) :
    m QAdjoin.Presentation := do
  let best := largest bs
  match trivialEntries? best bs with
  | some entries => return ⟨best, entries⟩
  | none =>
    match (← QAdjoin.ofAlgebraicsM tick best bs).mapM id with
    | some entries => return ⟨best, entries⟩
    | none => QAdjoin.commonM tick bs

/-- At `tick = pure ()` in `Id`, `presentationM` is `presentation`. -/
theorem presentationM_id (bs : Array AlgebraicNumber) :
    presentationM (m := Id) (pure ()) bs = pure (presentation bs) := by
  change Id.run (presentationM (pure ()) bs) = presentation bs
  unfold presentationM presentation
  dsimp only
  split
  · rfl
  · rw [Id.run_bind, QAdjoin.ofAlgebraicsM_id]
    split
    · rfl
    · exact QAdjoin.commonM_id bs

/-- `presentationWithin`, ticking through the coordinate recovery in the field of the
largest coordinate (`QAdjoin.ofAlgebraicsM`) and the primitive-element search
(`QAdjoin.commonM`). Neither runs, and nothing ticks, when the coordinates are read off
(`trivialEntries?`) or the largest degree exceeds the guard; a recovery that fails can tick
before the product declines. -/
def presentationWithinM {m : Type → Type} [Monad m] (tick : m Unit) (degree : Nat)
    (bs : Array AlgebraicNumber) : ExceptT String m QAdjoin.Presentation := do
  let best := largest bs
  if best.p.natDegree > degree then
    throw (degreeDecline degree s!"a sample coordinate has degree {best.p.natDegree}")
  match trivialEntries? best bs with
  | some entries => return ⟨best, entries⟩
  | none =>
    let field := bs.foldl (fun acc a => acc * a.p.natDegree) 1
    let entries? ← (if recovers degree field best bs then
        (·.mapM id) <$> QAdjoin.ofAlgebraicsM tick best bs else pure none : m _)
    match entries? with
    | some entries => return ⟨best, entries⟩
    | none =>
      if field > degree then
        throw (degreeDecline degree (productDecline best bs field))
      (QAdjoin.commonM tick bs : m _)

/-- At `tick = pure ()` in `Id`, `presentationWithinM` is `presentationWithin`, errors included. -/
theorem presentationWithinM_id (degree : Nat) (bs : Array AlgebraicNumber) :
    (presentationWithinM (m := Id) (pure ()) degree bs).run = presentationWithin degree bs := by
  unfold presentationWithinM presentationWithin
  dsimp only
  split
  · rfl
  · split
    · rfl
    · generalize hq : QAdjoin.ofAlgebraicsM (m := Id) (pure ()) (largest bs) bs = q
      generalize hc : QAdjoin.commonM (m := Id) (pure ()) bs = c
      have hq' : q.run = QAdjoin.ofAlgebraics? (largest bs) bs :=
        hq ▸ QAdjoin.ofAlgebraicsM_id (largest bs) bs
      have hc' : c.run = QAdjoin.common bs := hc ▸ QAdjoin.commonM_id bs
      rw [← hq', ← hc']
      rfl

/-- `isolate`, running `tick` before each refinement. -/
def isolateM {m : Type → Type} [Monad m] (tick : m Unit) (p : ZPoly) (a : RAN) :
    Nat → Int → m (Option (Dyadic × Dyadic × IntTarskiCertificate))
  | 0, _ => return none
  | fuel + 1, prec => do
    tick
    let (lo, hi) := isolatingBox a prec
    if h : lo < hi then
      let I : DyadicInterval := ⟨lo, hi, h⟩
      match IntTarskiCertificate.certify p (LiteralSample.constZ 1) I with
      | some c => if c.value == 1 then return some (lo, hi, c) else isolateM tick p a fuel (2 * prec)
      | none => isolateM tick p a fuel (2 * prec)
    else isolateM tick p a fuel (2 * prec)

/-- At `tick = pure ()` in `Id`, `isolateM` is `isolate`. -/
theorem isolateM_id (p : ZPoly) (a : RAN) (fuel : Nat) (prec : Int) :
    isolateM (m := Id) (pure ()) p a fuel prec = pure (isolate p a fuel prec) := by
  induction fuel generalizing prec with
  | zero => rfl
  | succ fuel ih =>
    simp only [isolateM, isolate, pure_bind]
    split
    · split
      · split <;> simp [ih]
      · exact ih _
    · exact ih _

/-- `exportSample`, running `tick` for an irrational sample through the presentation
(`presentationWithinM`), before each isolation refinement (`isolateM`) and before each
coordinate. A rational sample is exported by `exportSample`, with no tick. -/
def exportSampleM {m : Type → Type} [Monad m] (tick : m Unit) (s : Array RAN)
    (degree : Nat := 64) (fuel : Nat := 12) : ExceptT String m LiteralSample := do
  match s.mapM RealAlgebraicNumber.toRat? with
  | some _ => liftExcept (exportSample s degree fuel)
  | none =>
    let pres ← presentationWithinM tick degree (s.map RealAlgebraicNumber.toAlgebraic)
    let some γ := RealAlgebraicNumber.ofAlgebraic? pres.generator
      | throw "internal error: a sample's primitive element has no real root"
    let p := pres.generator.p
    let some (lo, hi, c) ← (isolateM tick p γ fuel 8 : m _)
      | throw s!"{exportFuelName} exportFuel = {fuel} exhausted: isolating a sample's \
          primitive element"
    let coords ← (pres.entries.toList.mapM fun e => do
      tick
      return clearRat (show PolyQuot pres.generator.p pres.generator.x from e).coeffs : m _)
    return { m := p, lo, hi, coords, count := c }

/-- At `tick = pure ()` in `Id`, `exportSampleM` is `exportSample`, errors included. -/
theorem exportSampleM_id (s : Array RAN) (degree fuel : Nat) :
    (exportSampleM (m := Id) (pure ()) s degree fuel).run = exportSample s degree fuel := by
  unfold exportSampleM
  split
  · generalize exportSample s degree fuel = e
    cases e <;> rfl
  · rename_i h
    simp only [exportSample, h]
    rw [ExceptT.run_bind, presentationWithinM_id]
    cases presentationWithin degree (s.map RealAlgebraicNumber.toAlgebraic) with
    | error => rfl
    | ok pres =>
      simp [isolateM_id, List.mapM_pure, liftM]
      rfl

/-- `checkModel`, running `tick` before the sample check and before each atom's sign
check. -/
def checkModelM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (φ : Kernel.Body)
    (cert : ModelCert) : m Bool := do
  let s := cert.sample
  let atoms := Kernel.atomPolys φ
  unless decide (φ.Valid n) && s.coords.length == n && atoms.length == cert.signs.length do
    return false
  tick
  unless s.check do return false
  for (f, w) in atoms.zip cert.signs do
    tick
    unless s.checkSign f w do return false
  return (Kernel.evalSigns φ (cert.signs.map (·.sign))).1

/-- `modelCert`, running `tick` through the sample export (`exportSampleM`) and before each
atom's sign witness. -/
def modelCertM {m : Type → Type} [Monad m] (tick : m Unit) (φ : Kernel.Body)
    (model : Array RAN) (budget : Budget := {}) : m (Except String ModelCert) := do
  match ← (exportSampleM tick model budget.exportDegree budget.exportFuel).run with
  | .error e => return .error e
  | .ok sample =>
    let mut signs := #[]
    for f in Kernel.atomPolys φ do
      tick
      match signWitness sample f with
      | some w => signs := signs.push w
      | none => return .error "internal error: no sign witness for an atom"
    return .ok { sample, signs := signs.toList }

end Hex.Coverings
