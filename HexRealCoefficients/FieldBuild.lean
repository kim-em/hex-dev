/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.FieldDecision
public import HexRealCoefficients.FieldSignProgress
public import HexRealCoefficients.FieldIsolate
public import HexRealCoefficients.IsolationBuild
public import HexRealCoefficients.RadicalBuild
public import HexRealCoefficients.FieldRootSigns
public import HexRealCoefficients.FieldReplay
public import HexRealCoefficients.SignInputs

public section

/-! Propose fixed-field root isolations, then check them over literal coordinates. -/

namespace Hex.RCF.RealCoefficients.FieldBuild

open Hex

variable {p : ZPoly} {root : SimpleRoot p} [ZPoly.CheckedIrreducible p]

/-- Convert one fixed-field coordinate to its canonical real value for search.
The resulting isolations are checked later over the original coordinates. -/
@[expose] def canonical? (rep : RefinedIsolation p)
    (hrep : SimpleRoot.mk rep = root) (a : PolyQuot p root) :
    Option RealAlgebraicNumber := do
  let algebraic ← a.toAlgebraicNumber? rep hrep
  RealAlgebraicNumber.ofAlgebraic? algebraic

/-- Retain the selected field presentation while extracting its sorted real roots.
An absent owner result or universal root set remains an absent finite proposal. -/
@[expose] def roots? (rep : RefinedIsolation p) (hrep : SimpleRoot.mk rep = root)
    (head : DensePoly (PolyQuot p root)) : Option (Array RealRootCount) :=
  (PolyQuot.roots? head rep hrep).bind fun roots =>
    (RealAlgebraicPoly.realRoots roots).finite?

/-- Enclose the complete real root list without reconstructing a common field. -/
@[expose] def proposeRoots (rep : RefinedIsolation p) (hrep : SimpleRoot.mk rep = root)
    (head : DensePoly (PolyQuot p root)) (precision : Nat) : Option IsolationCert := do
  let roots ← roots? rep hrep head
  let intervals ← roots.mapM fun r => rootInterval r.root precision
  return ⟨intervals⟩

/-- Alternative canonical root proposal API for existing callers. Production
uses `proposeRoots`, retaining the selected field presentation. -/
@[expose] def proposeCanonical [RealAlgebraicNumber.Laws]
    (rep : RefinedIsolation p) (hrep : SimpleRoot.mk rep = root)
    (head : DensePoly (PolyQuot p root)) (precision : Nat) :
    Option IsolationCert := do
  let coefficients ← head.toArray.mapM (canonical? rep hrep)
  solverIntervals (RealAlgebraicPoly.ofArray coefficients) precision

/-- A search-only sign oracle. An unsuccessful canonical conversion makes the
proposal fail its subsequent exact replay checks. -/
@[expose] def proposalSign (rep : RefinedIsolation p)
    (hrep : SimpleRoot.mk rep = root) (a : PolyQuot p root) : Int :=
  (canonical? rep hrep a).map RealAlgebraicNumber.sign |>.getD 0

/-- Check an optional search proposal over its original field coordinates.
A missing or rejected proposal remains a failed attempt. -/
@[expose] def buildProposed {Ctx : Type u} [DecidableEq Ctx]
    (sign : PolyQuot p root → Int) (context : Ctx)
    (head : DensePoly (PolyQuot p root)) (proposal : Option IsolationCert) :
    Option (IsolationReplay (PolyQuot p root) Ctx) :=
  match proposal with
  | none => none
  | some intervals =>
      IsolationReplay.build sign FieldDecision.point context head intervals

private theorem buildProposed_checked {Ctx : Type u} [DecidableEq Ctx]
    (sign : PolyQuot p root → Int) (context : Ctx)
    (head : DensePoly (PolyQuot p root)) (proposal : Option IsolationCert)
    (cert : IsolationReplay (PolyQuot p root) Ctx)
    (h : buildProposed sign context head proposal = some cert) :
    cert.check sign FieldDecision.point context head = true := by
  unfold buildProposed at h
  split at h
  · contradiction
  · exact (IsolationReplay.build_checked _ _ _ _ _ _ h).2

/-- Search and replay with a supplied coordinate sign computation. Root proposals
retain the existing selected field; both attempts are checked with this sign. -/
@[expose] def isolateAtWith {Ctx : Type u} [DecidableEq Ctx]
    (rep : RefinedIsolation p) (hrep : SimpleRoot.mk rep = root)
    (sign : PolyQuot p root → Int) (context : Ctx)
    (head : DensePoly (PolyQuot p root)) (precision : Nat) :
    Option (IsolationReplay (PolyQuot p root) Ctx) :=
  match buildProposed sign context head
      (FieldIsolate.propose? sign FieldDecision.point head) with
  | some direct => some direct
  | none => buildProposed sign context head (proposeRoots rep hrep head precision)

/-- Preserve the canonical search sign interface for existing callers. -/
@[expose] def isolateAt [RealAlgebraicNumber.Laws] {Ctx : Type u} [DecidableEq Ctx]
    (rep : RefinedIsolation p) (hrep : SimpleRoot.mk rep = root)
    (context : Ctx) (head : DensePoly (PolyQuot p root))
    (precision : Nat) : Option (IsolationReplay (PolyQuot p root) Ctx) :=
  isolateAtWith rep hrep (proposalSign rep hrep) context head precision

/-- Every successful supplied-sign proposal passes the isolation checker with
exactly the same field coordinates, context and sign operation. -/
theorem isolateAtWith_checked {Ctx : Type u} [DecidableEq Ctx]
    (rep : RefinedIsolation p) (hrep : SimpleRoot.mk rep = root)
    (sign : PolyQuot p root → Int) (context : Ctx)
    (head : DensePoly (PolyQuot p root)) (precision : Nat)
    (cert : IsolationReplay (PolyQuot p root) Ctx)
    (h : isolateAtWith rep hrep sign context head precision = some cert) :
    cert.check sign FieldDecision.point context head = true := by
  unfold isolateAtWith at h
  cases hdirect : buildProposed sign context head
      (FieldIsolate.propose? sign FieldDecision.point head) with
  | none =>
      exact buildProposed_checked sign context head
        (proposeRoots rep hrep head precision) cert (by simpa [hdirect] using h)
  | some direct =>
      have heq : direct = cert := by simpa [hdirect] using h
      subst cert
      exact buildProposed_checked _ _ _ _ _ hdirect

/-- The canonical-sign wrapper preserves the same checker binding. -/
theorem isolateAt_checked [RealAlgebraicNumber.Laws] {Ctx : Type u} [DecidableEq Ctx]
    (rep : RefinedIsolation p) (hrep : SimpleRoot.mk rep = root)
    (context : Ctx) (head : DensePoly (PolyQuot p root))
    (precision : Nat) (cert : IsolationReplay (PolyQuot p root) Ctx)
    (h : isolateAt rep hrep context head precision = some cert) :
    cert.check (proposalSign rep hrep) FieldDecision.point context head = true :=
  isolateAtWith_checked rep hrep _ context head precision cert h

private theorem buildProposed_build {Ctx : Type u} [DecidableEq Ctx]
    (sign : PolyQuot p root → Int) (context : Ctx) (head : DensePoly (PolyQuot p root))
    (proposal : Option IsolationCert) (cert : IsolationReplay (PolyQuot p root) Ctx)
    (produced : buildProposed sign context head proposal = some cert) :
    ∃ isolations, IsolationReplay.build sign FieldDecision.point context head isolations = some cert := by
  unfold buildProposed at produced
  split at produced
  · contradiction
  · exact ⟨_, produced⟩

/-- Every supplied-sign attempt retains its exact builder binding, including
its squarefree chain for query production. -/
theorem isolateAtWith_build {Ctx : Type u} [DecidableEq Ctx]
    (rep : RefinedIsolation p) (hrep : SimpleRoot.mk rep = root)
    (sign : PolyQuot p root → Int) (context : Ctx)
    (head : DensePoly (PolyQuot p root)) (precision : Nat)
    (cert : IsolationReplay (PolyQuot p root) Ctx)
    (produced : isolateAtWith rep hrep sign context head precision = some cert) :
    ∃ isolations, IsolationReplay.build sign FieldDecision.point
      context head isolations = some cert := by
  unfold isolateAtWith at produced
  cases direct : buildProposed sign context head
      (FieldIsolate.propose? sign FieldDecision.point head) with
  | none =>
    apply buildProposed_build sign context head
      (proposeRoots rep hrep head precision) cert
    simpa only [direct] using produced
  | some result =>
    have same : result = cert := by simpa only [direct, Option.some.injEq] using produced
    subst result
    exact buildProposed_build _ _ _ _ _ direct

/-- The canonical-sign wrapper preserves the same builder binding. -/
theorem isolateAt_build [RealAlgebraicNumber.Laws] {Ctx : Type u} [DecidableEq Ctx]
    (rep : RefinedIsolation p) (hrep : SimpleRoot.mk rep = root)
    (context : Ctx) (head : DensePoly (PolyQuot p root)) (precision : Nat)
    (cert : IsolationReplay (PolyQuot p root) Ctx)
    (produced : isolateAt rep hrep context head precision = some cert) :
    ∃ isolations, IsolationReplay.build (proposalSign rep hrep) FieldDecision.point
      context head isolations = some cert :=
  isolateAtWith_build rep hrep _ context head precision cert produced

/-- Prepare the rational defining polynomial once and certify the finite sign
arguments that replay will read, deduplicating exact coordinate keys. The
selected square fixes the root and both
open rational endpoints. -/
@[expose] def buildTable (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (keys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp))) :
    Option (LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp))) := do
  let table ← LiteralSign.Table.build (ZPoly.toRatPoly p)
    (s.re - s.radiusHi).toRat (s.re + s.radiusHi).toRat keys.dedup PolyQuot.coeffs
  if Field.checkSignTable p s hw hp table then some table else none

/-- A produced table passes the full literal-context binding check. -/
theorem buildTable_checked (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (keys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (table : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (h : buildTable p s hw hp keys = some table) :
    Field.checkSignTable p s hw hp table = true := by
  unfold buildTable at h
  simp only [bind, Option.bind] at h
  split at h
  · simp at h
  · next table htable =>
      dsimp only at h
      split at h
      · next hc =>
          cases Option.some.inj h
          exact hc
      · simp at h

/-- Every sign read by isolation, root queries and open-cell evaluation,
plus the caller's original divisor keys. Exact duplicates may be retained. -/
@[expose] def signKeys {Ctx : Type u}
    (values : Fin n → PolyQuot p root) (formula : RealFormula.QF (n + 1))
    (head : DensePoly (PolyQuot p root)) (isolation : IsolationReplay (PolyQuot p root) Ctx)
    (rootSigns : FieldRootSigns.Table (PolyQuot p root) Ctx (n + 1)
      isolation.isolations.intervals.size) (extra : List (PolyQuot p root) := []) :
    List (PolyQuot p root) :=
  SignInputs.isolation FieldDecision.point head isolation ++
    SignInputs.rootQueries FieldDecision.point head isolation
      (rootSigns.entries.map fun row i => row.evidence[i]) ++
    SignInputs.openSamples FieldDecision.point isolation
      (formula.polys.map (FieldSpecialize.literalPolynomial values)) ++ extra

/-- Retain the literal rational builder binding beneath the field-context check. -/
theorem buildTable_build (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (keys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (table : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (produced : buildTable p s hw hp keys = some table) :
    LiteralSign.Table.build (ZPoly.toRatPoly p)
      (s.re - s.radiusHi).toRat (s.re + s.radiusHi).toRat keys.dedup PolyQuot.coeffs = some table := by
  unfold buildTable at produced
  simp only [bind, Option.bind] at produced
  split at produced
  · contradiction
  · rename_i candidate built
    dsimp only at produced
    split at produced
    · cases Option.some.inj produced
      exact built
    · contradiction

/-- No requested sign is supplied by the semantic fallback in a produced table. -/
theorem buildTable_lookup (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (keys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (table : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (produced : buildTable p s hw hp keys = some table)
    (key : PolyQuot p (SimpleRoot.ofSquare p s hw hp)) (requested : key ∈ keys) :
    (table.lookup? key).isSome = true := by
  obtain ⟨value, found⟩ := LiteralSign.Table.build_lookup _ _ _ _ _ table
    (buildTable_build p s hw hp keys table produced) key
    (by simpa only [List.mem_dedup] using requested)
  rw [found]; rfl

/-- Literal evidence produced over one fixed coordinate field. The final
Boolean checks are replayed using the finite rational sign table, rather than
assuming the search oracle's signs. -/
structure Result (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (Ctx : Type u) (n : Nat) where
  /-- Certificate that the proposed core has the same roots as the product of the nonzero
  specialized atom polynomials. -/
  radical : RadicalCert (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) Ctx
  /-- Proposed isolating intervals and root-count certificates for `radical.core`, replayed
  with the field sign oracle. -/
  isolation : IsolationReplay (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) Ctx
  /-- Signs of the formula's polynomials at the isolated roots. -/
  rootSigns : FieldRootSigns.Table
    (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) Ctx n isolation.isolations.intervals.size
  /-- Finite table of signs of the field elements read by the checks. -/
  signs : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp))

/-- Build all literal field evidence. Finite sign keys come from the exact
arguments read by the checked isolation and root-query certificates. -/
@[expose] def build [RealAlgebraicNumber.Laws] (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    [ZPoly.CheckedIrreducible p] {Ctx : Type u} [DecidableEq Ctx]
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx) (precision : Nat)
    (extraSignKeys : List (PolyQuot p (SimpleRoot.ofSquare p s hw hp)) := []) :
    Option (Result p s hw hp Ctx (n + 1)) :=
  if real : s.meetsRealAxis = true then
    let prepared := Field.prepareSign p s hw hp real
    let sign := fun a : PolyQuot p (SimpleRoot.ofSquare p s hw hp) =>
      Sturm.queryPrepared prepared.val a.coeffs
    let rep := Field.literalRep p s hw hp
    let hrep := Field.literalRep_mk p s hw hp
    let product := FieldCarrier.product values formula
    match RadicalCert.build context product with
    | none => none
    | some radical =>
      match isolateAtWith rep hrep sign context radical.core precision with
      | none => none
      | some isolation =>
        match FieldRootSigns.Table.build sign FieldDecision.point
            context radical.core isolation
            (FieldSpecialize.literalPolynomial values) formula with
        | none => none
        | some rootSigns =>
          let keys := signKeys values formula radical.core isolation rootSigns extraSignKeys
          match buildTable p s hw hp keys with
          | none => none
          | some signs => some ⟨radical, isolation, rootSigns, signs⟩
  else none

namespace Result

variable {p : ZPoly} {s : DyadicSquare}
variable {hw : atomWitness p s} {hp : (mahlerPrec p : Int) ≤ s.prec}
variable [ZPoly.CheckedIrreducible p] {Ctx : Type u} [DecidableEq Ctx]

/-- Literal finite signs, with the semantic fallback used only outside the
finite key set. -/
@[expose] noncomputable def sign (data : Result p s hw hp Ctx n)
    (a : PolyQuot p (SimpleRoot.ofSquare p s hw hp)) : Int :=
  data.signs.sign (Field.value (Field.literalRep p s hw hp)) a

/-- Check the fixed-field environment and all literal evidence before the
quantifier verdict. A valid envelope can still describe a false sentence. -/
@[expose] noncomputable def checkEvidence (data : Result p s hw hp Ctx (n + 1))
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx) : Bool :=
  Field.checkSignTable p s hw hp data.signs &&
    data.radical.check context (FieldCarrier.product values formula) &&
    data.isolation.check data.sign FieldDecision.point context data.radical.core &&
    data.rootSigns.check data.sign FieldDecision.point context data.radical.core
      (FieldReplay.intervals data.isolation)
      (FieldSpecialize.literalPolynomial values) formula

/-- Check the common evidence and that the formula holds on every isolation cell. -/
@[expose] noncomputable def checkForall (data : Result p s hw hp Ctx (n + 1))
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx) : Bool :=
  Field.checkSignTable p s hw hp data.signs &&
    data.radical.check context (FieldCarrier.product values formula) &&
    data.isolation.check data.sign FieldDecision.point context data.radical.core &&
    data.rootSigns.check data.sign FieldDecision.point context data.radical.core
      (FieldReplay.intervals data.isolation)
      (FieldSpecialize.literalPolynomial values) formula &&
    OptionFold.allArray (Cell.all data.isolation.isolations.intervals.size)
      (fun cell => formula.evalSigns
        (FieldDecision.cellSign data.sign values data.isolation
          (data.rootSigns.value data.isolation.total) cell)) == some true

omit [ZPoly.CheckedIrreducible p] in
/-- Universal replay uses exactly the common evidence envelope before its fold. -/
theorem checkForall_eq (data : Result p s hw hp Ctx (n + 1))
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx) :
    data.checkForall values formula context =
      (data.checkEvidence values formula context &&
        OptionFold.allArray (Cell.all data.isolation.isolations.intervals.size)
          (fun cell => formula.evalSigns (FieldDecision.cellSign data.sign values data.isolation
            (data.rootSigns.value data.isolation.total) cell)) == some true) := rfl

omit [ZPoly.CheckedIrreducible p] in
/-- The universal verdict already checked the sign table used by presentation
replay. -/
theorem checkForall_signTable (data : Result p s hw hp Ctx (n + 1))
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx)
    (h : data.checkForall values formula context = true) :
    Field.checkSignTable p s hw hp data.signs = true := by
  simp only [checkForall, Bool.and_eq_true] at h
  exact h.1.1.1.1

/-- A true checked universal verdict proves the original fixed-field formula
at every real argument. The producer's canonical search is absent from the
proof term. -/
theorem checkForall_sound (data : Result p s hw hp Ctx (n + 1))
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx)
    (h : data.checkForall values formula context = true) :
    ∀ x, formula.toProp
      (RealFormula.append (fun j => Field.value (Field.literalRep p s hw hp) (values j)) x) := by
  simp only [checkForall, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨htable, hradical⟩, hisolation⟩, hroots⟩, hcells⟩ := h
  have hreal : s.meetsRealAxis = true := by
    simp only [Field.checkSignTable, Bool.and_eq_true] at htable
    exact htable.1.2
  exact (FieldReplay.forall_formula
    (Field.literalRep p s hw hp) (Field.literalRep_mk p s hw hp)
    (Field.literalRep_real p s hw hp hreal)
    data.sign (Field.checkSignTable_spec p s hw hp data.signs htable)
    values formula context data.radical hradical data.isolation hisolation
    data.rootSigns hroots).mp hcells

/-- Check the common evidence and that the formula holds on some isolation cell. -/
@[expose] noncomputable def checkExists (data : Result p s hw hp Ctx (n + 1))
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx) : Bool :=
  Field.checkSignTable p s hw hp data.signs &&
    data.radical.check context (FieldCarrier.product values formula) &&
    data.isolation.check data.sign FieldDecision.point context data.radical.core &&
    data.rootSigns.check data.sign FieldDecision.point context data.radical.core
      (FieldReplay.intervals data.isolation)
      (FieldSpecialize.literalPolynomial values) formula &&
    OptionFold.anyArray (Cell.all data.isolation.isolations.intervals.size)
      (fun cell => formula.evalSigns
        (FieldDecision.cellSign data.sign values data.isolation
          (data.rootSigns.value data.isolation.total) cell)) == some true

omit [ZPoly.CheckedIrreducible p] in
/-- Existential replay uses the same common evidence envelope. -/
theorem checkExists_eq (data : Result p s hw hp Ctx (n + 1))
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx) :
    data.checkExists values formula context =
      (data.checkEvidence values formula context &&
        OptionFold.anyArray (Cell.all data.isolation.isolations.intervals.size)
          (fun cell => formula.evalSigns (FieldDecision.cellSign data.sign values data.isolation
            (data.rootSigns.value data.isolation.total) cell)) == some true) := rfl

omit [ZPoly.CheckedIrreducible p] in
/-- The existential verdict uses the same checked sign table. -/
theorem checkExists_signTable (data : Result p s hw hp Ctx (n + 1))
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx)
    (h : data.checkExists values formula context = true) :
    Field.checkSignTable p s hw hp data.signs = true := by
  simp only [checkExists, Bool.and_eq_true] at h
  exact h.1.1.1.1

/-- A true checked existential verdict proves the original fixed-field
formula has a real witness. -/
theorem checkExists_sound (data : Result p s hw hp Ctx (n + 1))
    (values : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (formula : RealFormula.QF (n + 1)) (context : Ctx)
    (h : data.checkExists values formula context = true) :
    ∃ x, formula.toProp
      (RealFormula.append (fun j => Field.value (Field.literalRep p s hw hp) (values j)) x) := by
  simp only [checkExists, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨htable, hradical⟩, hisolation⟩, hroots⟩, hcells⟩ := h
  have hreal : s.meetsRealAxis = true := by
    simp only [Field.checkSignTable, Bool.and_eq_true] at htable
    exact htable.1.2
  exact (FieldReplay.exists_formula
    (Field.literalRep p s hw hp) (Field.literalRep_mk p s hw hp)
    (Field.literalRep_real p s hw hp hreal)
    data.sign (Field.checkSignTable_spec p s hw hp data.signs htable)
    values formula context data.radical hradical data.isolation hisolation
    data.rootSigns hroots).mp hcells

end Result

end Hex.RCF.RealCoefficients.FieldBuild
