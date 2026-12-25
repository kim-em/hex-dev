/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.CellCheck
public import HexRealCoefficients.PolynomialRadical
public import HexRealCoefficients.PolynomialSigns
public import HexRealCoefficients.FieldIsolate
public section
/-! `Certificate` stores a radical certificate, root isolations, atom rows, and
an indexed sign table for fixed coefficient bounds. `check` verifies this
evidence without gcd or root search. `run` folds the cell results for the
requested quantifier and returns `none` on an unresolved row. `buildResult`
reports typed construction failures and returns a certificate after it
passes `check`. `build` exposes the optional interface. -/

namespace Hex.RCF.RealCoefficients.PolynomialBuild
open Hex Hex.OrderedFn.Oracle PolynomialBounds
open Hex.RealFormula (QF Quantifier)

/-- The shared source coordinates remain in their original order. -/
@[expose] def values (i : Fin n) : Poly n := MvPoly.X i

/-- An atom polynomial in `n + 1` variables as a univariate polynomial in the last variable,
with coefficients polynomials in the first `n` variables. -/
@[expose] def query (atom : RealFormula.Poly (n + 1)) : DensePoly (Poly n) :=
  RepresentationSpecialize.polynomial values atom

/-- The dyadic `d` as a constant polynomial in `n` variables. -/
@[expose] def point (d : Dyadic) : Poly n := MvPoly.C d.toRat

/-- A finite proposal assembled from existing radical, isolation, atom-row and
sign records. Expected formula, bounds and source bindings are supplied by the
consumer; none is trusted merely because it was copied into a proposal. -/
structure Certificate (n : Nat) where
  /-- Certificate that the proposed core has the same roots as the product of the nonzero
  atom polynomials. -/
  radical : RadicalCert (Poly n) Unit
  /-- Proposed isolating intervals and root-count certificates for `radical.core`. -/
  isolation : IsolationReplay (Poly n) Unit
  /-- The sign rows of the atoms at the isolated roots. -/
  rows : FieldRootSigns.Table (Poly n) Unit (n + 1) isolation.isolations.intervals.size
  /-- The sign table for the coefficient polynomials used by the replay. -/
  entries : Array (LiteralSign.Entry (Poly n))
  /-- The search index into `entries`. -/
  index : LiteralSign.Index

/-- Construction failures remain distinct from either quantified verdict. -/
inductive Error where
  | radical
  | query
  /-- No isolation was proposed within the search limits. The proposal oracle
  reads an unresolved bound sign as zero, so coarse bounds also end here. -/
  | isolation
  | signs
  | replay
  deriving DecidableEq, Repr

/-- Check all coefficient evidence and the complete cell envelope, independently
of the quantified verdict. Replay performs no gcd, root or approximation search. -/
@[expose] def check (bounds : Fin n → Bounds) (formula : QF (n + 1))
    (cert : Certificate n) : Bool :=
  PolynomialSigns.check bounds cert.entries &&
    QueryCells.check (PolynomialSigns.lookup cert.entries cert.index) point () query formula
      cert.radical cert.isolation cert.rows

/-- Strictly evaluate every cell after evidence preflight. Accepted false is a
diagnostic value; it does not prove the corresponding source goal. -/
@[expose] def run (formula : QF (n + 1)) (quantifier : Quantifier)
    (cert : Certificate n) : Option Bool :=
  let row := fun cell => formula.evalSigns
    (Decision.cellSign (QueryReplay.cached (PolynomialSigns.lookup cert.entries cert.index))
      point query cert.isolation (cert.rows.value cert.isolation.total) cell)
  match quantifier with
  | .forallReal => OptionFold.allArray (Cell.all cert.isolation.isolations.intervals.size) row
  | .existsReal => OptionFold.anyArray (Cell.all cert.isolation.isolations.intervals.size) row

/-- Bounded fraction-free proposal construction from fixed coefficient bounds.
Missing signs can influence an untrusted proposal but cannot survive the exact
sign inventory and full replay preflight. Every atom occurrence is retained.
`refine` may replace the proposed root intervals before any evidence is built
for them; it receives the sign reader, the radical core and its total query. -/
def buildResult (bounds : Fin n → Bounds) (formula : QF (n + 1)) (depth : Nat)
    (refine : (Poly n → Int) → DensePoly (Poly n) → TarskiCertificate (Poly n) (Poly n) Unit →
      IsolationCert → Option IsolationCert := fun _ _ _ => some) :
    Except Error (Certificate n) := do
  let sign := fun q : Poly n => (PolynomialBounds.sign? bounds q).getD 0
  let product := RepresentationCarrier.product (formula.polys.map query)
  let some radical := PolynomialRadical.build () product | throw .radical
  let some total := TarskiCertificate.certify sign (EndpointSigns.ofSign sign)
    SignedRemainderChain.normalizeId () radical.core 1 .negInf .posInf | throw .query
  let some intervals := FieldIsolate.fromQuery? sign point radical.core total depth |
    throw .isolation
  let some intervals := refine sign radical.core total intervals | throw .isolation
  let isolation : IsolationReplay (Poly n) Unit := {
    isolations := intervals
    total
    counts := Vector.ofFn fun i =>
      let interval := intervals.intervals[i]
      TarskiCertificate.fromChains sign (EndpointSigns.ofSign sign) () radical.core 1
        (.finite (point interval.lower)) (.finite (point interval.upper))
        total.squarefree total.remainders }
  let some rows := FieldRootSigns.Table.buildWith sign point SignedRemainderChain.normalizeId
    () radical.core isolation query formula | throw .query
  let keys := QueryCells.keys point query formula radical.core isolation rows
  let some (entries, index) := PolynomialSigns.build? bounds keys | throw .signs
  let cert : Certificate n := ⟨radical, isolation, rows, entries, index⟩
  if check bounds formula cert then return cert else throw .replay

/-! # Guarded construction

`buildResultM` is `buildResult` in a monad: it runs `guard prev cur` before every
pseudo-division of every signed remainder chain it builds, the squarefree chain of the
radical core and each atom's query chain, and computes everything else as `buildResult`
does, and runs `tick` before every coefficient product within a division and within
each row of that product (`DensePoly.positivePseudoDivWith` with `MvPoly.mulM`, whose
per-row ticks are those of its dense branch), in the initial product of each chain
(`DensePoly.mulWithM`) and in the leading-coefficient sign query of each pseudo-division
(`PolynomialBounds.sign?M`); endpoint sign checks and the final replay are pure. A pseudo-division's cost grows with its operands, and
without content removal (`SignedRemainderChain.normalizeId`) those grow exponentially
along the chain; the tactic's guard refuses a division whose estimated work is too large
(`Finite.chainGuard`), and its tick polls heartbeats and cancellation within one
(`Finite.chainTick`). With a trivial guard and tick it is `buildResult`
(`buildResultM_pure`). -/

/-- The largest number of terms of a coefficient of `p`. -/
def maxTerms (p : DensePoly (Poly n)) : Nat :=
  p.coeffs.foldl (init := 0) fun m c => max m c.termsList.length

/-- The largest degree in variable `i` of a coefficient of `p`. -/
def degreeOf (p : DensePoly (Poly n)) (i : Fin n) : Nat :=
  p.coeffs.foldl (init := 0) fun m c =>
    c.termsList.foldl (init := m) fun m (mono, _) => max m (mono.degreeOf i)

/-- A bound on the number of terms of every coefficient formed while pseudo-dividing
`prev` by `cur` with `d` quotient terms. Each of the `d` steps multiplies the running
coefficients by the leading coefficient of `cur` and subtracts a multiple of a
coefficient of `cur`, so with `s` and `t` the largest term counts of a coefficient of
`prev` and of `cur`, a coefficient has at most `(2 t) ^ d s` terms; its degree in each
variable is also at most that of `prev` plus `d` times that of `cur`. -/
def stepTerms (prev cur : DensePoly (Poly n)) (d : Nat) : Nat :=
  let box := (List.finRange n).foldl (init := 1) fun acc i =>
    acc * (degreeOf prev i + d * degreeOf cur i + 1)
  min ((2 * maxTerms cur) ^ d * maxTerms prev) box

/-- The estimated work of the pseudo-division of `prev` by `cur`, zero when `cur` is
zero or `prev` is already shorter. With `d` the number of quotient terms and `T` the
bound `stepTerms`, each of the `d` steps multiplies the at most `prev.size` running
coefficients, of at most `T` terms, by the leading coefficient of `cur`, and one of
them by every coefficient of `cur`. The estimate counts the term products of that
schoolbook division, `d * T * (prev.size * t + c)` with `t` the largest term count of
a coefficient of `cur` and `c` its total term count, times `(d + 1)` times the largest
numerator-plus-denominator bit size of a coefficient term of either. It is an
estimate, not a bound: `DensePoly.pseudoDivMod` also multiplies stored powers of the
leading coefficient with each other, and rational sizes can grow faster than `d + 1`
times. -/
def chainWork (prev cur : DensePoly (Poly n)) : Nat :=
  let bits := fun (p : DensePoly (Poly n)) =>
    p.coeffs.foldl (init := 0) fun acc c => c.termsList.foldl (init := acc) fun acc (_, q) =>
      max acc (q.num.natAbs.log2 + q.den.log2 + 2)
  if cur.isZero || prev.size < cur.size then 0 else
    let d := prev.size - cur.size + 1
    let total := cur.coeffs.foldl (init := 0) fun acc c => acc + c.termsList.length
    d * stepTerms prev cur d * (prev.size * maxTerms cur + total) *
      ((d + 1) * max (bits prev) (bits cur))

/-- `SignedRemainderChain.buildAux` with `normalizeId`, running `guard prev cur` before
each pseudo-division and `tick` before every coefficient product within it and within
each row of that product (`DensePoly.positivePseudoDivWith` with `MvPoly.mulM`). The
sign of a leading coefficient is read by `sign`. -/
def chainAuxM {m : Type → Type} [Monad m] [MonadCharge m]
    (guard : DensePoly (Poly n) → DensePoly (Poly n) → m Unit) (tick : m Unit)
    (sign : Poly n → m Int) :
    Nat → DensePoly (Poly n) → DensePoly (Poly n) → Array (DensePoly (Poly n)) →
      Array (RemainderStep (Poly n)) →
      m (Array (DensePoly (Poly n)) × Array (RemainderStep (Poly n)) ×
        Option (Poly n × DensePoly (Poly n)))
  | 0, _, _, chain, steps => pure (chain, steps, none)
  | fuel + 1, prev, cur, chain, steps => do
    guard prev cur
    let r ← DensePoly.positivePseudoDivWith tick (MvPoly.mulM tick)
      (fun q => ULift.up <$> sign q) prev cur
    if r.remainder.isZero then
      pure (chain, steps, some (r.multiplier, r.quotient))
    else
      let (factor, reduced) := SignedRemainderChain.normalizeId r.remainder
      let next := -reduced
      chainAuxM guard tick sign fuel cur next (chain.push next)
        (steps.push ⟨r.multiplier, r.quotient, factor⟩)

/-- `MvPoly.mulM` with the trivial tick in `Id`, as a function. -/
private theorem mulM_pure :
    (MvPoly.mulM (m := Id) (pure PUnit.unit) : Poly n → Poly n → Id (Poly n)) =
      fun a b => pure (a * b) :=
  funext fun a => funext fun b => MvPoly.mulM_id a b

/-- One pseudo-division of the chain with the trivial tick in `Id`. -/
private theorem divide_pure (sign : Poly n → Int) (p q : DensePoly (Poly n)) :
    Id.run (DensePoly.positivePseudoDivWith (pure ()) (MvPoly.mulM (pure ()))
      (fun a => ULift.up <$> (pure (sign a) : Id Int)) p q) =
      DensePoly.positivePseudoDiv sign p q := by
  rw [mulM_pure]
  exact DensePoly.positivePseudoDivWith_pure sign p q

/-- With a trivial guard and tick in `Id`, `chainAuxM` is `SignedRemainderChain.buildAux` with
`normalizeId`. -/
theorem chainAuxM_pure (sign : Poly n → Int) (fuel : Nat) (prev cur : DensePoly (Poly n))
    (chain : Array (DensePoly (Poly n))) (steps : Array (RemainderStep (Poly n))) :
    Id.run (chainAuxM (fun _ _ => pure ()) (pure ()) (fun q => pure (sign q)) fuel prev cur
      chain steps) =
      SignedRemainderChain.buildAux sign SignedRemainderChain.normalizeId fuel prev cur
        chain steps := by
  induction fuel generalizing prev cur chain steps with
  | zero => rfl
  | succ fuel ih =>
    simp only [chainAuxM, SignedRemainderChain.buildAux, pure_bind]
    have hr := divide_pure sign prev cur
    simp only [Id.run] at hr
    simp only [bind, hr]
    split
    · rfl
    · exact ih ..

/-- `SignedRemainderChain.build` with `normalizeId`, running `guard` before each
pseudo-division, the initial one included, and `tick` before every coefficient
product within one and within each row of that product (`chainAuxM`). The initial
dividend `f * p.derivative` is formed by `DensePoly.mulWithM` with `MvPoly.mulM`, so it
ticks the same way before the first guard; `p.derivative` itself, one scalar multiple per
coefficient and linear in `p`, is computed before the first tick. The product's limb
products are charged before it is formed. -/
def chainM {m : Type → Type} [Monad m] [MonadCharge m]
    (guard : DensePoly (Poly n) → DensePoly (Poly n) → m Unit) (tick : m Unit)
    (sign : Poly n → m Int)
    (p f : DensePoly (Poly n)) : m (SignedRemainderChain (Poly n)) := do
  MonadCharge.charge (Weigh.weigh f * Weigh.weigh p.derivative)
  let dividend ← DensePoly.mulWithM tick (MvPoly.mulM tick) f p.derivative
  guard dividend p
  let r ← DensePoly.positivePseudoDivWith tick (MvPoly.mulM tick)
    (fun q => ULift.up <$> sign q) dividend p
  if r.remainder.isZero then
    pure { chain := #[p], degrees := #[p.natDegree]
           initial := ⟨r.multiplier, r.quotient, 1⟩, steps := #[], terminal := none }
  else
    let (factor, second) := SignedRemainderChain.normalizeId r.remainder
    let result ← chainAuxM guard tick sign p.natDegree p second #[p, second] #[]
    pure { chain := result.1, degrees := Hex.Array.map' DensePoly.natDegree result.1
           initial := ⟨r.multiplier, r.quotient, factor⟩
           steps := result.2.1, terminal := result.2.2 }

/-- With a trivial guard and tick in `Id`, `chainM` is `SignedRemainderChain.build` with
`normalizeId`. -/
theorem chainM_pure (sign : Poly n → Int) (p f : DensePoly (Poly n)) :
    Id.run (chainM (fun _ _ => pure ()) (pure ()) (fun q => pure (sign q)) p f) =
      SignedRemainderChain.build sign SignedRemainderChain.normalizeId p f := by
  have hd : DensePoly.mulWithM (m := Id) (pure ()) (MvPoly.mulM (pure ())) f p.derivative =
      pure (f * p.derivative) := by
    rw [mulM_pure]; exact DensePoly.mulWithM_pure f p.derivative
  simp only [chainM, SignedRemainderChain.build, charge_id, hd, pure_bind]
  have hr := divide_pure sign (f * p.derivative) p
  simp only [Id.run] at hr
  simp only [bind, hr]
  split
  · rfl
  · simp only [Id.run, ← chainAuxM_pure]
    rfl

/-- `buildResult`, running `guard prev cur` before each pseudo-division of every signed
remainder chain it builds and `tick` before every coefficient product within one. -/
def buildResultM {m : Type → Type} [Monad m] [MonadCharge m]
    (guard : DensePoly (Poly n) → DensePoly (Poly n) → m Unit)
    (bounds : Fin n → Bounds) (formula : QF (n + 1)) (depth : Nat)
    (refine : (Poly n → Int) → DensePoly (Poly n) → TarskiCertificate (Poly n) (Poly n) Unit →
      IsolationCert → Option IsolationCert := fun _ _ _ => some)
    (tick : m Unit := pure ()) :
    m (Except Error (Certificate n)) := do
  let sign := fun q : Poly n => (PolynomialBounds.sign? bounds q).getD 0
  let product := RepresentationCarrier.product (formula.polys.map query)
  let some radical := PolynomialRadical.build () product | return .error .radical
  if !TarskiCertificate.checkEndpoints (EndpointSigns.ofSign sign) radical.core .negInf .posInf then
    return .error .query
  let signM := fun q : Poly n => return ((← PolynomialBounds.sign?M tick bounds q).getD 0)
  let squarefree ← chainM guard tick signM radical.core 1
  if !SignedRemainderChain.lastIsConstant squarefree then return .error .query
  let total := TarskiCertificate.fromChains sign (EndpointSigns.ofSign sign) () radical.core 1
    .negInf .posInf squarefree squarefree
  let some intervals := FieldIsolate.fromQuery? sign point radical.core total depth |
    return .error .isolation
  let some intervals := refine sign radical.core total intervals | return .error .isolation
  let isolation : IsolationReplay (Poly n) Unit := {
    isolations := intervals
    total
    counts := Vector.ofFn fun i =>
      let interval := intervals.intervals[i]
      TarskiCertificate.fromChains sign (EndpointSigns.ofSign sign) () radical.core 1
        (.finite (point interval.lower)) (.finite (point interval.upper))
        total.squarefree total.remainders }
  let remainders ← formula.polys.mapM fun atom => chainM guard tick signM radical.core (query atom)
  let some rows := FieldRootSigns.Table.buildFrom sign point () radical.core isolation query
    formula remainders | return .error .query
  let keys := QueryCells.keys point query formula radical.core isolation rows
  let some (entries, index) := PolynomialSigns.build? bounds keys | return .error .signs
  let cert : Certificate n := ⟨radical, isolation, rows, entries, index⟩
  return if check bounds formula cert then .ok cert else .error .replay

/-- With a trivial guard and the default tick in `Id`, `buildResultM` is `buildResult`. -/
theorem buildResultM_pure (bounds : Fin n → Bounds) (formula : QF (n + 1)) (depth : Nat)
    (refine : (Poly n → Int) → DensePoly (Poly n) → TarskiCertificate (Poly n) (Poly n) Unit →
      IsolationCert → Option IsolationCert) :
    Id.run (buildResultM (fun _ _ => pure ()) bounds formula depth refine) =
      buildResult bounds formula depth refine := by
  have chains : ∀ {α β : Type} (f : α → Id β) (l : List α), List.mapM f l = l.map f := by
    intro α β f l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.mapM_cons, List.map_cons, ih]; rfl
  have idBind : ∀ {α β : Type} (x : Id α) (f : α → Id β), x >>= f = f x := fun _ _ => rfl
  have chain := chainM_pure (n := n)
  simp only [Id.run] at chain
  have signs : ∀ q, (PolynomialBounds.sign?M (m := Id) (pure ()) bounds q) = sign? bounds q :=
    PolynomialBounds.sign?M_id bounds
  simp only [buildResultM, buildResult, TarskiCertificate.certify, FieldRootSigns.Table.buildWith,
    Id.run, signs, chain, chains, idBind]
  rcases PolynomialRadical.build () (RepresentationCarrier.product (formula.polys.map query))
    with _ | radical
  · rfl
  · by_cases h₁ : TarskiCertificate.checkEndpoints (EndpointSigns.ofSign fun q => (sign? bounds q).getD 0)
        radical.core .negInf .posInf
    · by_cases h₂ : (SignedRemainderChain.build (fun q => (sign? bounds q).getD 0)
          SignedRemainderChain.normalizeId radical.core 1).lastIsConstant
      · simp only [h₁, h₂, Bool.not_true, Bool.false_eq_true, ite_false]
        rfl
      · simp only [h₁, h₂, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
        rfl
    · simp only [h₁, Bool.not_false, ite_true]
      rfl

/-- Optional proposal interface for existing numerical callers. `buildResult`
retains the typed failure stage needed by the tactic and diagnostics. -/
def build (bounds : Fin n → Bounds) (formula : QF (n + 1)) (depth : Nat) :
    Option (Certificate n) := (buildResult bounds formula depth).toOption

end Hex.RCF.RealCoefficients.PolynomialBuild
