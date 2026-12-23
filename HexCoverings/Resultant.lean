/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Kron

@[expose] public section

/-!
Resultants with optional subresultant-chain certificates.

`resultant k w f g` is `Res(f, g)` as a kernel list, for two polynomials in the main variable
given by their coefficient lists `f` and `g` (constant first, kernel lists in `k` variables). A
witness `w` carries a certificate (`Hex.Coverings.Chain.Cert`) for the inputs and the
representation the kernel checks it in: at an integer point (`Hex.Coverings.Chain.Kron.check`)
or in packed monomials (`Hex.Coverings.Chain.check`). When the witness is missing or rejected
the value is the Laplace determinant of the dense polynomials the lists denote (`Fp`), so the
value is the same in every case (`resultant_eq`) and the witness only chooses how it is
computed. The inputs are lists so that the checker reads them off kernel lists directly; a dense
polynomial is built only for the Laplace determinant.

**A linear input.** When one input has degree one in the main variable, `g = a·x + b`, the
resultant is the substitution `Res(f, g) = Σᵢ fᵢ · bⁱ · (-a)^(n-i)` (`n = deg f`), which
`linearRes` computes directly, with no certificate: `resultant` uses it whatever witness is
supplied, and `certify` produces none. With `b = 0` (`g = a·x`) it is `(-a)^n · f₀`, read off
the constant coefficient.

`certify` chooses the representation (`preferPoint`) by comparing the size of the integers the
point gives (`Kron.Point.bits`, `W` times the product of the radices) with `squares`, a measure
of the monomial products the packed check performs: integers are faster for dense polynomials in
few variables, packed monomials for sparse ones in many.
-/

namespace Hex.Coverings.Chain

open Hex Hex.RealFormula

variable {k : Nat}

/-- `Res(f, g)` as a kernel list, by the Laplace determinant of the Sylvester matrix: a kernel
specification, compiled through `laplaceImpl` (`laplace_eq_impl`). -/
noncomputable def laplace (f g : DensePoly (Poly k)) : KPoly :=
  MvPoly.Kernel.toList (Poly.psc f g f.natDegree g.natDegree 0)

/-- The compiled `laplace`: `Poly.pscAt` at index `0`. A matrix of at most `2 × 2` is expanded
directly; otherwise the value is a power of a leading coefficient when an input is constant,
the closed form for a zero input, or Brown's subresultant sequence. -/
def laplaceImpl (f g : DensePoly (Poly k)) : KPoly :=
  MvPoly.Kernel.toList (Poly.pscAt f g 0)

/-- Compiled code runs `laplaceImpl` in place of `laplace`. -/
@[csimp] theorem laplace_eq_impl : @laplace = @laplaceImpl := by
  funext k f g
  rw [laplace, laplaceImpl, Poly.pscAt_eq]

/-- `laplace` in a monad (`Poly.pscM`): the same value, expanded directly with no checkpoint
when the Sylvester matrix is at most `2 × 2`; otherwise, with no checkpoint, a power of a
leading coefficient when an input is a nonzero constant (`Poly.topPsc`) and the closed form for
a zero input; otherwise computed by Brown's subresultant sequence after one `tick`, ticking
inside it before each step, coefficient product and exact division other than sign changes
(`Poly.resultantM`). -/
def laplaceM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (f g : DensePoly (Poly k)) : m KPoly :=
  return MvPoly.Kernel.toList (← Poly.pscM tick f g 0)

/-- Equality of lists of kernel lists. -/
def eqLists : List KPoly → List KPoly → Bool
  | [], [] => true
  | a :: as, b :: bs => MvPoly.Kernel.beq a b && eqLists as bs
  | _, _ => false

/-- A chain certificate for `Res(f, g)` with the coefficient lists of `f` and `g`, checked at
`point` when it is given and in packed monomials otherwise. The kernel compares the lists with
the inputs' once and checks the certificate on the literal lists: it evaluates lazily, so a
certificate read against the computed coefficients would recompute them at every use. -/
structure Witness where
  /-- The coefficient list of the first input, constant first. -/
  f : List KPoly
  /-- The coefficient list of the second input, constant first. -/
  g : List KPoly
  /-- The chain certificate, for the inputs in order of decreasing degree (`checkFor`). -/
  cert : Cert
  /-- The integer point to check the certificate at (`Kron.check`), or `none` to check it in
  packed monomials (`check`). -/
  point : Option Kron.Point := none
  deriving Repr, Inhabited

/-- Check the certificate of `w` for `Res(a, b)` in its representation. -/
def Witness.run (k : Nat) (w : Witness) (a b : List KPoly) : Option KPoly :=
  match w.point with
  | some pt => Kron.check k pt a b w.cert
  | none => check k a b w.cert

/-- The point of `w`, if any, is `Kron.pointFor`'s for its certificate, with the inputs in the
order `checkFor` reads them. `Kron.check` accepts other points, which only make its integers
wider; the tactics decline a certificate with any other point before building the proof term
(`Hex.CAD.Cert.ResCerts.canonical`), so that the kernel never checks one. -/
def Witness.canonical (k : Nat) (w : Witness) : Bool :=
  match w.point with
  | none => true
  | some pt =>
    let (a, b) := if w.g.length ≤ w.f.length then (w.f, w.g) else (w.g, w.f)
    decide (pt = Kron.pointFor k a b w.cert)

/-- `Res(f, g)` from the witness `w`, its certificate read for the inputs in order of decreasing
degree, or `none` when the lists are not the inputs or the certificate is rejected.
Reading it for `(g, f)` contributes the sign `(-1)^(deg f · deg g)`. -/
def checkFor (k : Nat) (w : Witness) (f g : List KPoly) : Option KPoly :=
  if !(eqLists f w.f && eqLists g w.g) then none
  else if w.g.length ≤ w.f.length then w.run k w.f w.g
  else (w.run k w.g w.f).map fun r =>
    if (w.f.length - 1) * (w.g.length - 1) % 2 == 0 then r else MvPoly.Kernel.neg r

/-- `Witness.run`, by the ticked checks (`Kron.checkM`, `checkM`). -/
def Witness.runM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (w : Witness)
    (a b : List KPoly) : m (Option KPoly) :=
  match w.point with
  | some pt => Kron.checkM tick k pt a b w.cert
  | none => checkM tick k a b w.cert

/-- `checkFor`, by `Witness.runM`, running `tick` first. -/
def checkForM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (w : Witness)
    (f g : List KPoly) : m (Option KPoly) := do
  tick
  if !(eqLists f w.f && eqLists g w.g) then return none
  if w.g.length ≤ w.f.length then w.runM tick k w.f w.g
  else return (← w.runM tick k w.g w.f).map fun r =>
    if (w.f.length - 1) * (w.g.length - 1) % 2 == 0 then r else MvPoly.Kernel.neg r

/-- At `tick = pure ()` in `Id`, `Witness.runM` is `Witness.run`. -/
theorem Witness.runM_id (k : Nat) (w : Witness) (a b : List KPoly) :
    Id.run (w.runM (pure ()) k a b) = w.run k a b := by
  unfold Witness.runM Witness.run
  split
  · exact Kron.checkM_id ..
  · exact checkM_id ..

/-- At `tick = pure ()` in `Id`, `checkForM` is `checkFor`. -/
theorem checkForM_id (k : Nat) (w : Witness) (f g : List KPoly) :
    Id.run (checkForM (pure ()) k w f g) = checkFor k w f g := by
  unfold checkForM checkFor
  simp only [Id.run_bind, Id.run_pure]
  split
  · rfl
  · split <;> simp only [Id.run_bind, Id.run_pure, Witness.runM_id]

/-- `p · x`, without evaluating `p` when `x` is zero. -/
def mulTo (p x : KPoly) : KPoly :=
  match x with
  | [] => []
  | _ :: _ => MvPoly.Kernel.mul p x

/-- Substitution into `a·x + b`: for the coefficient list `l` of `f`, constant first, the pair
`(Σᵢ fᵢ · bⁱ · (-a)^(n-i), (-a)^(n+1))` with `n + 1 = |l|`, by
`S(x :: xs) = (-a)^|xs| · x + b · S(xs)`. The kernel evaluates lazily: with `b = 0` it skips
`S(xs)` (`b · S(xs)` is empty) and reads only the constant coefficient, and a zero coefficient
skips its power. -/
def substImpl (k : Nat) (a b : KPoly) : List KPoly → KPoly × KPoly
  | [] => ([], MvPoly.Kernel.one k)
  | x :: xs =>
    let (s, p) := substImpl k a b xs
    (MvPoly.Kernel.add (mulTo p x) (MvPoly.Kernel.mul b s),
      MvPoly.Kernel.mul p (MvPoly.Kernel.neg a))

/-- Kernel form of `substImpl`. -/
noncomputable def subst (k : Nat) (a b : KPoly) (l : List KPoly) : KPoly × KPoly :=
  let na := MvPoly.Kernel.neg a
  List.rec (motive := fun _ => KPoly × KPoly) ([], MvPoly.Kernel.one k)
    (fun x _ next => (MvPoly.Kernel.add (mulTo next.2 x) (MvPoly.Kernel.mul b next.1),
      MvPoly.Kernel.mul next.2 na)) l

/-- Compiled code runs `substImpl` in place of `subst`. -/
@[csimp] theorem subst_eq_impl : @subst = @substImpl := by
  funext k a b l
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [subst, substImpl] at ih ⊢; rw [← ih]

/-- `Res(f, g)` when one input has degree one and the other positive degree, by substitution
(`subst`): for `g = a·x + b`, `Σᵢ fᵢ · bⁱ · (-a)^(n-i)`, and for linear `f`, the substitution
into `f` with the sign `(-1)^(deg g)`. `none` otherwise. -/
def linearRes (k : Nat) (f g : List KPoly) : Option KPoly :=
  match g, f with
  | [b, a], cf@(_ :: _ :: _) => some (subst k a b cf).1
  | cg@(_ :: _ :: _), [b, a] =>
    let r := (subst k a b cg).1
    some (if (cg.length - 1) % 2 == 0 then r else MvPoly.Kernel.neg r)
  | _, _ => none

/-- `Res(f, g)` as a kernel list, for the coefficient lists `f` and `g`: by substitution when an
input is linear (`linearRes`), from a witness when one is given and its certificate is accepted
(`checkFor`), and otherwise by the Laplace determinant (`laplace`) of the polynomials they
denote (`Fp`). For the coefficient lists of dense polynomials (`coeffLists`: canonical entries,
nonempty last entry) the value is their Laplace resultant in every case (`resultant_eq`), so the
witness only chooses how it is computed. The degrees are read off the list lengths, so other
lists, such as ones with trailing empty entries, can give another value. -/
def resultant (k : Nat) (w : Option Witness) (f g : List KPoly) : KPoly :=
  match linearRes k f g with
  | some r => r
  | none =>
    match w with
    | none => laplace (Fp (k := k) f) (Fp g)
    | some w =>
      match checkFor k w f g with
      | some r => r
      | none => laplace (Fp (k := k) f) (Fp g)

/-- `resultant` in a monad, running `tick` before the resultant, through the witness's check
(`checkForM`) and as `laplaceM` in its fallback (Brown's sequence, ticked inside, when it runs).
With `tick = pure ()` in `Id` it is `resultant` (`resultantM_id`). -/
def resultantM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (w : Option Witness)
    (f g : List KPoly) : m KPoly := do
  tick
  match linearRes k f g with
  | some r => pure r
  | none =>
    let r ← match w with
      | none => pure none
      | some w => checkForM tick k w f g
    match r with
    | some r => pure r
    | none => laplaceM tick (Fp (k := k) f) (Fp g)

/-- At `tick = pure ()` in `Id`, `laplaceM` is `laplace`. -/
theorem laplaceM_id (f g : DensePoly (Poly k)) :
    Id.run (laplaceM (pure ()) f g) = laplace f g := by
  simp only [laplaceM, laplace, Id.run_bind, Id.run_pure, Poly.pscM_id]

/-- At `tick = pure ()` in `Id`, `resultantM` is `resultant`. -/
theorem resultantM_id (k : Nat) (w : Option Witness) (f g : List KPoly) :
    Id.run (resultantM (pure ()) k w f g) = resultant k w f g := by
  unfold resultantM resultant
  simp only [pure_bind]
  split
  · rfl
  · cases w with
    | none => exact laplaceM_id ..
    | some w =>
      simp only [Id.run_bind, ← checkForM_id k w f g]
      split <;> simp_all [laplaceM_id]

/-- `Σ t²` over the coefficients of the polynomials of a certificate's chain, `t` their numbers
of terms: a measure of the monomial products the packed check performs. -/
def squares (f g : List KPoly) (c : Cert) : Nat :=
  (([f, g, c.g₃] ++ c.steps.map (·.next)).flatten.map fun x => x.length * x.length).foldl
    (· + ·) 0

/-- Whether `certify` checks at the point `pt` rather than in packed monomials: when the
integers have at most `Kron.maxBits` bits and at most `2048` bits per unit of `squares`. Paired
kernel timings of both representations on resultants of a kissing-number instance's projection
put the crossover between `1204` and `3730` bits per unit (SPEC `hex-coverings`). -/
def preferPoint (pt : Kron.Point) (squares : Nat) : Bool :=
  Nat.ble pt.bits Kron.maxBits && Nat.ble pt.bits (2048 * squares)

/-- A witness for `Res(f, g)` that `checkFor` accepts, with the resultant it gives; `none` with
the substitution when an input is linear (`linearRes`), and `none` with the Laplace resultant
when `produce`'s certificate is rejected (a constant input, or exponents beyond the packing
bounds). The certificate is checked at its point when `preferPoint` says so, and in packed
monomials otherwise or if the point rejects it. Runs `tick` first, through Brown's sequence of
the certificate (`produceM`), before and through each check (`checkForM`), and as `laplaceM` in
the fallback, through its own Brown's sequence. -/
def certifyM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (f g : DensePoly (Poly k)) :
    m (Option Witness × KPoly) := do
  tick
  let cf := coeffLists f
  let cg := coeffLists g
  match linearRes k cf cg with
  | some r => return (none, r)
  | none =>
    let ordered := g.size ≤ f.size
    let cert ← if ordered then produceM tick f g else produceM tick g f
    let packed : Witness := ⟨cf, cg, cert, none⟩
    let (a, b) := if ordered then (cf, cg) else (cg, cf)
    let pt := Kron.pointFor k a b cert
    let viaPacked := fun (_ : Unit) => do
      tick
      match ← checkForM tick k packed cf cg with
      | some r => return (some packed, r)
      | none => return (none, ← laplaceM tick f g)
    if preferPoint pt (squares a b cert) then
      tick
      let w : Witness := { packed with point := some pt }
      match ← checkForM tick k w cf cg with
      | some r => return (some w, r)
      | none => viaPacked ()
    else viaPacked ()

/-- `certifyM` without a tick. -/
def certify (f g : DensePoly (Poly k)) : Option Witness × KPoly :=
  Id.run (certifyM (pure ()) f g)

end Hex.Coverings.Chain
