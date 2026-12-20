/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRCF.DecisionCheck
public import HexRealRoots.Tick
import all HexPolyZ.IntegerPolynomial
import all HexRCF.SturmBuilder
import all HexRCF.Builder
import all HexRCF.DecisionCheck
import all HexRCF.SeparationCheck

public section

/-!
# Interruptible certificate builder

`build?M` is `build?` in a caller's monad. It calls the caller's `tick` once
per pseudo-division step of each Sturm replay, per step of every rational gcd,
extended gcd and long division, per Horner step and visited interval of root
isolation, per refinement step of the separation scan, and between the phases.
`build?M_id` states that at `Id` with the trivial tick it is `build?`.

Polling is cooperative. Between two ticks there remain the checkers that
accept each package (`SturmReplay.check`, `CarrierCert.check`,
`CommonRootCert.check`, `IsolationCert.check` and `checkStrict`, the sign-matrix
and endpoint checks), the endpoint classifications and the final
`Certificate.replay?`. Each is a pass of multiplications and Sturm-chain
evaluations; on `x^D + 3x^2 - 5x + 7` with `D = 2048` the final replay and check
take under a second, against minutes for the builder.
-/

namespace Hex.RCF

variable {m : Type → Type} [Monad m] [MonadCharge m]

private theorem gcdM_pure (p q : DensePoly Rat) :
    DensePoly.gcdM (m := Id) (pure ()) p q = pure (DensePoly.gcd p q) := DensePoly.gcdM_id p q

private theorem divModM_pure (p q : DensePoly Rat) :
    DensePoly.divModM (m := Id) (pure ()) p q = pure (DensePoly.divMod p q) :=
  DensePoly.divModM_id p q

private theorem xgcdSparseM_pure (p q : DensePoly Rat) :
    DensePoly.xgcdSparseM (m := Id) (pure ()) p q = pure (DensePoly.xgcd p q) :=
  DensePoly.xgcdSparseM_id p q

private theorem isolateRealRootsM_pure (p : ZPoly) :
    ZPoly.isolateRealRootsM (m := Id) (pure ()) p = pure (ZPoly.isolateRealRoots? p) :=
  ZPoly.isolateRealRootsM_id p

private theorem div_eq (p q : DensePoly Rat) : p / q = (DensePoly.divMod p q).1 := rfl

/-- Split the first `if` or `match` and simplify with the case hypothesis. -/
local macro "tsplit" : tactic =>
  `(tactic| (split <;> (try simp only [*, pure_bind, ↓reduceIte, Option.bind_eq_bind,
    Option.bind_some, Option.bind_none])))

/-- Close an `Id` equation between a ticked builder, its ticked parts already
rewritten to `pure`, and the pure builder. -/
local macro "tclose" : tactic =>
  `(tactic| repeat' (first | contradiction | tsplit | rfl))

/-- `ZPoly.primitiveSquareFreeDecomposition`, with the rational gcd and the
division ticked. -/
def squareFreeDecompositionM (tick : m Unit) (f : ZPoly) :
    m ZPoly.PrimitiveSquareFreeDecomposition := do
  let primitive := ZPoly.primitivePart f
  if primitive.isZero then
    pure { primitive, squareFreeCore := 0, repeatedPart := 0 }
  else
    let ratPrimitive := ZPoly.toRatPoly primitive
    let derivative := DensePoly.derivative ratPrimitive
    if derivative.isZero then
      pure { primitive, squareFreeCore := ZPoly.normalizePrimitiveSign primitive,
             repeatedPart := 1 }
    else
      let repeatedRat ← DensePoly.gcdM tick ratPrimitive derivative
      let qr ← DensePoly.divModM tick ratPrimitive repeatedRat
      pure { primitive
             squareFreeCore := ZPoly.ratPolyPrimitivePart qr.1
             repeatedPart := ZPoly.ratPolyPrimitivePart repeatedRat }

private theorem squareFreeDecompositionM_pure (f : ZPoly) :
    squareFreeDecompositionM (m := Id) (pure ()) f =
      pure (ZPoly.primitiveSquareFreeDecomposition f) := by
  unfold squareFreeDecompositionM ZPoly.primitiveSquareFreeDecomposition
  simp only [gcdM_pure, divModM_pure, div_eq, pure_bind]
  tclose

/-- `squareFreeDecompositionM` at `Id` is `ZPoly.primitiveSquareFreeDecomposition`. -/
theorem squareFreeDecompositionM_id (f : ZPoly) :
    Id.run (squareFreeDecompositionM (pure ()) f) =
      ZPoly.primitiveSquareFreeDecomposition f := by
  rw [squareFreeDecompositionM_pure]; rfl

/-- `buildSpemAux`, running `tick` before each reduction step and charging the
step's limb products: the scaled remainder, `g` and quotient, and the left scale. -/
private def buildSpemAuxM (tick : m Unit) (g : ZPoly) :
    Nat → SpemWitness → m (Option SpemWitness)
  | 0, state => pure (buildSpemAux g 0 state)
  | fuel + 1, state =>
      if state.remainder.isZero then pure (some state)
      else if (state.remainder).natDegree < (g).natDegree then pure (some state)
      else do
        let cg := DensePoly.leadingCoeff g
        let lr := DensePoly.leadingCoeff state.remainder
        MonadCharge.charge (Int.weigh cg * (Weigh.weigh state.remainder +
          Weigh.weigh state.quotient + Int.weigh state.leftScale) +
          Int.weigh lr * Weigh.weigh g)
        tick
        let a := if cg < 0 then -cg else cg
        let b := if cg < 0 then -lr else lr
        let k := (state.remainder).natDegree - (g).natDegree
        buildSpemAuxM tick g fuel {
          leftScale := a * state.leftScale
          quotient := DensePoly.scale a state.quotient + DensePoly.monomial k b
          remainder := ZPoly.spemStep g state.remainder }

private theorem buildSpemAuxM_id (g : ZPoly) (fuel : Nat) (state : SpemWitness) :
    buildSpemAuxM (m := Id) (pure ()) g fuel state = pure (buildSpemAux g fuel state) := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
      simp only [buildSpemAuxM, buildSpemAux]
      split
      · rfl
      · split
        · rfl
        · simp only [ih, charge_id, pure_bind]

/-- `buildReplayAux`, running `tick` before each chain step. -/
private def buildReplayAuxM (tick : m Unit) (derivScale : Int) :
    Nat → ZPoly → ZPoly → Array ZPoly → Array SturmStep → m (Option SturmReplay)
  | 0, _, _, _, _ => pure none
  | fuel + 1, prev, cur, chain, steps => do
      tick
      if cur.size = 1 then
        pure (some { chain, derivScale, steps })
      else if cur.isZero then pure none
      else
        match ← buildSpemAuxM tick cur prev.size
            { leftScale := 1, quotient := 0, remainder := prev } with
        | none => pure none
        | some witness =>
            if witness.remainder.isZero then pure none
            else
              let rightScale := ZPoly.content witness.remainder
              if rightScale ≤ 0 then pure none
              else
                let next := -(ZPoly.primitivePart witness.remainder)
                let step : SturmStep := {
                  leftScale := witness.leftScale
                  quotient := witness.quotient
                  rightScale }
                buildReplayAuxM tick derivScale fuel cur next
                  (chain.push next) (steps.push step)

private theorem buildReplayAuxM_id (derivScale : Int) (fuel : Nat) (prev cur : ZPoly)
    (chain : Array ZPoly) (steps : Array SturmStep) :
    buildReplayAuxM (m := Id) (pure ()) derivScale fuel prev cur chain steps =
      pure (buildReplayAux derivScale fuel prev cur chain steps) := by
  induction fuel generalizing prev cur chain steps with
  | zero => rfl
  | succ fuel ih =>
      simp only [buildReplayAuxM, buildReplayAux, buildSpem, buildSpemAuxM_id, pure_bind]
      split
      · rfl
      · split
        · rfl
        · cases buildSpemAux cur prev.size { leftScale := 1, quotient := 0, remainder := prev } with
          | none => rfl
          | some witness =>
              dsimp only
              split
              · rfl
              · split
                · rfl
                · exact ih ..

/-- `buildSturmReplay?` with the replay construction ticked. -/
def buildSturmReplayM (tick : m Unit) (f : ZPoly) : m (Option SturmReplay) := do
  let raw ← match f.degree? with
    | some (_ + 1) =>
        let deriv := DensePoly.derivative f
        if deriv.isZero then pure none
        else
          let derivScale := ZPoly.content deriv
          let s₁ := ZPoly.primitivePart deriv
          buildReplayAuxM tick derivScale f.size f s₁ #[f, s₁] #[]
    | _ => pure none
  match raw with
  | none => pure none
  | some replay =>
      tick
      pure (if replay.check f then some replay else none)

private theorem buildSturmReplayM_pure (f : ZPoly) :
    buildSturmReplayM (m := Id) (pure ()) f = pure (buildSturmReplay? f) := by
  unfold buildSturmReplayM buildSturmReplay? buildSturmReplayRaw?
  simp only [buildReplayAuxM_id, pure_bind]
  tclose

/-- `buildSturmReplayM` at `Id` is `buildSturmReplay?`. -/
theorem buildSturmReplayM_id (f : ZPoly) :
    Id.run (buildSturmReplayM (pure ()) f) = buildSturmReplay? f := by
  rw [buildSturmReplayM_pure]; rfl

/-- `List.prod`, with every product ticked through `DensePoly.mulM`. -/
def prodM (tick : m Unit) : List ZPoly → m ZPoly
  | [] => pure 1
  | p :: ps => do DensePoly.mulM tick p (← prodM tick ps)

private theorem prodM_pure (ps : List ZPoly) :
    prodM (m := Id) (pure ()) ps = pure ps.prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [prodM, ih, pure_bind, List.prod_cons]
      exact DensePoly.mulM_id p ps.prod

/-- `factorScale? q core repeated` given the product `core * repeated`, which
it compares against twice. -/
private def factorScaleOf? (q product : ZPoly) : Option Int :=
  let content := ZPoly.content q
  if DensePoly.beqCoeffs q (DensePoly.scale content product) then some content
  else if DensePoly.beqCoeffs q (DensePoly.scale (-content) product) then some (-content)
  else none

private theorem factorScaleOf?_eq (q core repeated : ZPoly) :
    factorScaleOf? q (core * repeated) = factorScale? q core repeated := rfl

private theorem product_eq (s : Sentence) : (dedupPolys s.polys).prod = s.product := rfl

private theorem mulM_pure (p q : ZPoly) :
    DensePoly.mulM (m := Id) (pure ()) p q = pure (p * q) := DensePoly.mulM_id p q

/-- `buildCarrier?` with the atom product, the square-free decomposition, the
factor-scale product, the derivative quotient and the Sturm replay ticked. -/
def buildCarrierM (tick : m Unit) (s : Sentence) : m (Option CarrierCert) := do
  let q ← prodM tick (dedupPolys s.polys)
  let decomposition ← squareFreeDecompositionM tick q
  let core := decomposition.squareFreeCore
  let repeated := decomposition.repeatedPart
  match factorScaleOf? q (← DensePoly.mulM tick core repeated) with
  | none => pure none
  | some factorScale =>
      let qr ← DensePoly.divModM tick
        (ZPoly.toRatPoly (DensePoly.derivative q)) (ZPoly.toRatPoly repeated)
      let (derivScale, derivPart) := clearRatPoly qr.1
      match ← buildSturmReplayM tick core with
      | none => pure none
      | some replay =>
          let cert : CarrierCert := {
            carrier := core
            repeated
            derivPart
            factorScale
            derivScale
            replay }
          tick
          pure (if cert.check s then some cert else none)

set_option maxHeartbeats 2000000 in
private theorem buildCarrierM_pure (s : Sentence) :
    buildCarrierM (m := Id) (pure ()) s = pure (buildCarrier? s) := by
  unfold buildCarrierM buildCarrier?
  simp only [prodM_pure, squareFreeDecompositionM_pure, mulM_pure, factorScaleOf?_eq,
    divModM_pure, buildSturmReplayM_pure, div_eq, pure_bind, product_eq]
  tclose

/-- `buildCarrierM` at `Id` is `buildCarrier?`. -/
theorem buildCarrierM_id (s : Sentence) :
    Id.run (buildCarrierM (pure ()) s) = buildCarrier? s := by
  rw [buildCarrierM_pure]; rfl

/-- `buildCommonRoot?` with the extended gcd, both exact divisions and the gcd
replay ticked. -/
def buildCommonRootM (tick : m Unit) (atom carrier : ZPoly) :
    m (Option CommonRootCert) := do
  let atomRat := ZPoly.toRatPoly atom
  let carrierRat := ZPoly.toRatPoly carrier
  let result ← DensePoly.xgcdSparseM tick atomRat carrierRat
  let gcd := ZPoly.ratPolyPrimitivePart result.gcd
  if gcd.isZero then pure none
  else
    let gcdRat := ZPoly.toRatPoly gcd
    let atomQ ← DensePoly.divModM tick atomRat gcdRat
    let carrierQ ← DensePoly.divModM tick carrierRat gcdRat
    match ratPolyToZ? atomQ.1, ratPolyToZ? carrierQ.1 with
    | some atomFactor, some carrierFactor =>
        let unit := DensePoly.leadingCoeff result.gcd /
          ((DensePoly.leadingCoeff gcd : Int) : Rat)
        let den := commonDen3 result.left result.right unit
        let scaleRat := (den : Rat) * unit
        if scaleRat.den != 1 then pure none
        else
          let replay? ← if gcd.size = 1 then pure (some none)
            else do
              let r ← buildSturmReplayM tick gcd
              pure (r.map some)
          match replay? with
          | none => pure none
          | some replay =>
              let cert : CommonRootCert := {
                gcd
                atomFactor
                carrierFactor
                atomCoeff := clearRatPolyAt den result.left
                carrierCoeff := clearRatPolyAt den result.right
                scale := scaleRat.num
                replay }
              tick
              pure (if cert.check atom carrier then some cert else none)
    | _, _ => pure none

set_option maxHeartbeats 2000000 in
private theorem buildCommonRootM_pure (atom carrier : ZPoly) :
    buildCommonRootM (m := Id) (pure ()) atom carrier = pure (buildCommonRoot? atom carrier) := by
  unfold buildCommonRootM buildCommonRoot? buildGcdReplay?
  simp only [xgcdSparseM_pure, divModM_pure, buildSturmReplayM_pure, div_eq, pure_bind]
  tclose

/-- `buildCommonRootM` at `Id` is `buildCommonRoot?`. -/
theorem buildCommonRootM_id (atom carrier : ZPoly) :
    Id.run (buildCommonRootM (pure ()) atom carrier) = buildCommonRoot? atom carrier := by
  rw [buildCommonRootM_pure]; rfl

/-- `buildCommonRootsFrom?`, ticked through `buildCommonRootM`. -/
private def buildCommonRootsFromM (tick : m Unit) (carrier : ZPoly) :
    List ZPoly → m (Option (List CommonRootCert))
  | [] => pure (some [])
  | atom :: atoms => do
      match ← buildCommonRootM tick atom carrier with
      | none => pure none
      | some common =>
          match ← buildCommonRootsFromM tick carrier atoms with
          | none => pure none
          | some commons => pure (some (common :: commons))

private theorem buildCommonRootsFromM_pure (carrier : ZPoly) (atoms : List ZPoly) :
    buildCommonRootsFromM (m := Id) (pure ()) carrier atoms =
      pure (buildCommonRootsFrom? carrier atoms) := by
  induction atoms with
  | nil => rfl
  | cons atom atoms ih =>
      simp only [buildCommonRootsFromM, buildCommonRootsFrom?, buildCommonRootM_pure, ih,
        pure_bind]
      tclose

/-- `buildSignMatrix?` with every common-root package ticked. -/
def buildSignMatrixM (tick : m Unit) (s : Sentence) (carrier : CarrierCert) :
    m (Option SignMatrixCert) := do
  match ← buildCommonRootsFromM tick carrier.carrier (dedupPolys s.polys) with
  | none => pure none
  | some commons =>
      let cert : SignMatrixCert := { commonRoots := commons }
      tick
      pure (if cert.check s carrier then some cert else none)

private theorem buildSignMatrixM_pure (s : Sentence) (carrier : CarrierCert) :
    buildSignMatrixM (m := Id) (pure ()) s carrier = pure (buildSignMatrix? s carrier) := by
  unfold buildSignMatrixM buildSignMatrix? buildCommonRoots?
  simp only [buildCommonRootsFromM_pure, pure_bind]
  tclose

/-- `buildSignMatrixM` at `Id` is `buildSignMatrix?`. -/
theorem buildSignMatrixM_id (s : Sentence) (carrier : CarrierCert) :
    Id.run (buildSignMatrixM (pure ()) s carrier) = buildSignMatrix? s carrier := by
  rw [buildSignMatrixM_pure]; rfl

namespace Separation

/-- `refinePairWith?`, running `tick` before each bisection of the pair. -/
def refinePairWithM (tick : m Unit) (replay : SturmReplay) :
    Nat → DyadicInterval → DyadicInterval →
      m (Option (DyadicInterval × DyadicInterval))
  | fuel, left, right =>
      if left.upper < right.lower then pure (some (left, right))
      else if left.upper ≤ right.lower then
        match fuel with
        | 0 => pure none
        | fuel + 1 => do
            tick
            match refine1? replay left with
            | none => pure none
            | some left' =>
                match refine1? replay right with
                | none => pure none
                | some right' => refinePairWithM tick replay fuel left' right'
      else pure none

private theorem refinePairWithM_pure (replay : SturmReplay) (fuel : Nat)
    (left right : DyadicInterval) :
    refinePairWithM (m := Id) (pure ()) replay fuel left right =
      pure (refinePairWith? replay fuel left right) := by
  induction fuel generalizing left right with
  | zero =>
      rw [refinePairWithM, refinePairWith?]
      tclose
  | succ fuel ih =>
      rw [refinePairWithM, refinePairWith?]
      simp only [pure_bind, ih]
      tclose

/-- `separateFrom?` with each pair refinement ticked. -/
def separateFromM (tick : m Unit) (p : ZPoly) (replay : SturmReplay)
    (previous : DyadicInterval) :
    List DyadicInterval → m (Option (List DyadicInterval))
  | [] => pure (some [previous])
  | next :: rest => do
      tick
      if previous.upper < next.lower then
        match ← separateFromM tick p replay next rest with
        | none => pure none
        | some tail => pure (some (previous :: tail))
      else
        let fuel := max
          ((Hex.ceilLog2Dyadic previous.width + Hex.sepPrec p).toNat + 1)
          ((Hex.ceilLog2Dyadic next.width + Hex.sepPrec p).toNat + 1)
        match ← refinePairWithM tick replay fuel previous next with
        | none => pure none
        | some pair =>
            match ← separateFromM tick p replay pair.2 rest with
            | none => pure none
            | some tail => pure (some (pair.1 :: tail))

private theorem separateFromM_pure (p : ZPoly) (replay : SturmReplay)
    (previous : DyadicInterval) (rest : List DyadicInterval) :
    separateFromM (m := Id) (pure ()) p replay previous rest =
      pure (separateFrom? p replay previous rest) := by
  induction rest generalizing previous with
  | nil => rfl
  | cons next rest ih =>
      simp only [separateFromM, separateFrom?, refinePair?, refinePairWithM_pure, ih, pure_bind]
      tclose

/-- `separate?` with the separation scan ticked. -/
def separateM (tick : m Unit) (p : ZPoly) (replay : SturmReplay)
    (cert : IsolationCert) : m (Option IsolationCert) := do
  let list? ← match cert.intervals.toList with
    | [] => pure (some [])
    | first :: rest => separateFromM tick p replay first rest
  match list? with
  | none => pure none
  | some intervals =>
      let out : IsolationCert := ⟨intervals.toArray⟩
      tick
      pure (if out.checkStrict replay then some out else none)

private theorem separateM_pure (p : ZPoly) (replay : SturmReplay) (cert : IsolationCert) :
    separateM (m := Id) (pure ()) p replay cert = pure (separate? p replay cert) := by
  unfold separateM separate? separateList?
  simp only [separateFromM_pure, pure_bind]
  tclose

/-- `separateM` at `Id` is `separate?`. -/
theorem separateM_id (p : ZPoly) (replay : SturmReplay) (cert : IsolationCert) :
    Id.run (separateM (pure ()) p replay cert) = separate? p replay cert := by
  rw [separateM_pure]; rfl

end Separation

/-- `buildIsolations?` with root isolation and separation ticked. -/
def buildIsolationsM (tick : m Unit) (carrier : CarrierCert) :
    m (Option IsolationCert) := do
  match ← ZPoly.isolateRealRootsM tick carrier.carrier with
  | none => pure none
  | some roots =>
      let raw := rawIsolations roots
      tick
      if raw.check carrier.replay then
        Separation.separateM tick carrier.carrier carrier.replay raw
      else pure none

private theorem buildIsolationsM_pure (carrier : CarrierCert) :
    buildIsolationsM (m := Id) (pure ()) carrier = pure (buildIsolations? carrier) := by
  unfold buildIsolationsM buildIsolations?
  simp only [isolateRealRootsM_pure, Separation.separateM_pure, pure_bind]
  tclose

/-- `buildIsolationsM` at `Id` is `buildIsolations?`. -/
theorem buildIsolationsM_id (carrier : CarrierCert) :
    Id.run (buildIsolationsM (pure ()) carrier) = buildIsolations? carrier := by
  rw [buildIsolationsM_pure]; rfl

/-- `buildDecomposition?` with every phase ticked. The endpoint comparisons
run unticked after one tick. -/
private def buildDecompositionM (tick : m Unit) (s : Sentence) :
    m (Option Certificate) :=
  if s.polys.isEmpty then pure (some .constants)
  else do
    match ← buildCarrierM tick s with
    | none => pure none
    | some carrier =>
        match ← buildIsolationsM tick carrier with
        | none => pure none
        | some isolations =>
            if isolations.intervals.isEmpty then
              pure (some (.noRoots { carrier, isolations }))
            else
              match ← buildSignMatrixM tick s carrier with
              | none => pure none
              | some signs =>
                  match s with
                  | .forallReal _ | .existsReal _ =>
                      pure (some (.cells { carrier, isolations, signs, iocCmps := none }))
                  | .forallIoc a b _ | .existsIoc a b _ => do
                      tick
                      pure (do
                        let cmps ← buildIocCmps? carrier isolations a b
                        some (.cells { carrier, isolations, signs, iocCmps := some cmps }))

private theorem buildDecompositionM_pure (s : Sentence) :
    buildDecompositionM (m := Id) (pure ()) s = pure (buildDecomposition? s) := by
  unfold buildDecompositionM buildDecomposition?
  simp only [buildCarrierM_pure, buildIsolationsM_pure, buildSignMatrixM_pure, pure_bind]
  tclose

/-- `build?` with the builder ticked, and one tick before the final replay. -/
def build?M (tick : m Unit) (s : Sentence) : m (Option BuildResult) := do
  let candidate ← match s with
    | .forallIoc a b _ | .existsIoc a b _ =>
        if a < b then buildDecompositionM tick s else pure (some .emptyIoc)
    | .forallReal _ | .existsReal _ => buildDecompositionM tick s
  match candidate with
  | none => pure none
  | some certificate =>
      tick
      pure (match certificate.replay? s with
        | none => none
        | some verdict => some { certificate, verdict })

/-- `build?M` at `Id` is `build?`. -/
theorem build?M_id (s : Sentence) : Id.run (build?M (pure ()) s) = build? s := by
  unfold build?M build? buildCandidate?
  simp only [buildDecompositionM_pure, pure_bind]
  tclose

/-- `build?M` in `EIO ε`, compiled in this library: a tactic calls it with a
`Core.checkSystem` tick, and the builder runs natively rather than specialized
into the tactic's module and interpreted. -/
@[noinline] def build?EIO {ε : Type} (tick : EIO ε Unit) (s : Sentence) :
    EIO ε (Option BuildResult) :=
  build?M tick s

/-- `DensePoly.mulM` over `Rat` in `EIO ε`, compiled in this library, for the
`rcf` parser's products. -/
@[noinline] def mulEIO {ε : Type} (tick : EIO ε Unit) (p q : DensePoly Rat) :
    EIO ε (DensePoly Rat) :=
  DensePoly.mulM tick p q

end Hex.RCF
