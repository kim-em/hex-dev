/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Sample
public import HexCoverings.Search
public import HexNumberField.CommonField
public import HexPoly.PseudoDiv

@[expose] public section

/-!
Exact algebraic models: export from search samples and the Boolean checker.

`exportSample` turns a canonical search sample into a literal sample: a
rational tuple uses `m = t` on `(-1, 1)` with constant coordinates; otherwise
`QAdjoin.common` supplies a primitive real generator, its minimal polynomial
and rational power-basis coordinates, and the isolating interval is refined
until the Tarski count is one. Export is fuelled and returns `none` on
exhaustion; nothing downstream depends on its correctness because
`checkModel` checks the literal data.

`checkModel n φ cert` evaluates every atom of the kernel formula at the
literal sample from its sign witness, in left-to-right atom order, and
requires the formula to be true. It needs no projection. The intended
soundness theorem, proved in the theory companion, is

`checkModel n φ.kernelBody cert = true → ∃ ρ : Fin n → ℝ, φ.toProp ρ`.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

/-- Literal model certificate: a sample and one sign witness per atom. -/
structure ModelCert where
  sample : LiteralSample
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

@[simp] theorem atomPolys_atom (p : KPoly) (c : RealFormula.Cmp) :
    atomPolys (.atom p c) = [p] := rfl

@[simp] theorem atomPolys_tt : atomPolys .tt = [] := rfl

@[simp] theorem atomPolys_ff : atomPolys .ff = [] := rfl

@[simp] theorem atomPolys_not (p : Kernel.Body) : atomPolys (.not p) = atomPolys p := rfl

@[simp] theorem atomPolys_and (p q : Kernel.Body) :
    atomPolys (.and p q) = atomPolys p ++ atomPolys q := by
  show atomPolys.go p (atomPolys.go q []) = _
  rw [atomPolys.go_eq]; rfl

@[simp] theorem atomPolys_or (p q : Kernel.Body) :
    atomPolys (.or p q) = atomPolys p ++ atomPolys q := by
  show atomPolys.go p (atomPolys.go q []) = _
  rw [atomPolys.go_eq]; rfl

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

/-- A common field for the coordinates: the field of a coordinate of
largest degree when it contains all others (a tower sample), otherwise
`QAdjoin.common`'s primitive-element search. -/
def presentation (bs : Array AlgebraicNumber) : QAdjoin.Presentation :=
  let best := bs.foldl (fun acc b =>
    if acc.p.natDegree < b.p.natDegree then b else acc) (bs.getD 0 0)
  match (QAdjoin.ofAlgebraics? best bs).mapM id with
  | some entries => ⟨best, entries⟩
  | none => QAdjoin.common bs

/-- Export a canonical sample to a literal sample tuple. `degree` bounds the
product of the coordinate degrees (the worst-case field degree) and
`fuel` the isolation refinements. Both are uninterruptible-evaluation guards
(`exportDegreeName`, `exportFuelName`); the error names the guard that declined. -/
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
    let field := s.foldl (fun acc a => acc * a.toAlgebraic.p.natDegree) 1
    if field > degree then
      throw s!"{exportDegreeName} exportDegree = {degree} exceeded: a sample's coordinate \
        degrees have product {field}"
    let pres := presentation (s.map RealAlgebraicNumber.toAlgebraic)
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

/-- `modelCert`, running `tick` before each atom's sign witness. -/
def modelCertM {m : Type → Type} [Monad m] (tick : m Unit) (φ : Kernel.Body)
    (model : Array RAN) (budget : Budget := {}) : m (Except String ModelCert) := do
  match exportSample model budget.exportDegree budget.exportFuel with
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
