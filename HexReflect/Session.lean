/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexReflect.State
public import HexReflect.Proof
public import Lean.Meta.Sym.Arith
public import Lean.Data.RArray
public meta import HexReflect.State
public meta import HexReflect.Proof
public meta import HexMvPoly
public meta import HexBasic
public meta import Lean

public meta section

/-!
The reflection session: atom allocation, batch reification, sealing, provider
selection, direct conversion, and proof reconstruction.

Every operation is polymorphic over the capabilities it uses (`SymM`
lifting, session state, and errors), so the same operation can run over the
standalone `ReflectM` or over a richer monad that already sits above `SymM`.
A standalone invocation calls `SymM.run` exactly once, in `run`.

Each entry point instantiates metavariables, declines while any relevant
metavariable remains, canonicalizes the source and its carrier, classifies
the canonical carrier, and only then consults caches and the reifier with the
exact instances recorded by the classification.
-/

namespace Hex.Reflect

open Lean Meta Sym Arith

attribute [hex_reflect_provider] intCoefficients

/-- The standalone canonicalization capabilities of `SymM`. -/
instance instMonadCanonSymM : MonadCanon SymM where
  canonExpr := Sym.canon
  synthInstance? := Sym.synthInstance?

/-- The standalone session monad. -/
abbrev ReflectM := StateRefT State SymM

/-- Session configuration. -/
structure Config where
  /-- The limits of the session. -/
  budget : Budget := Budget.default
  /-- The `Lean.Meta.Sym.Arith` numeral-evaluation threshold. It governs
  classification and reification only, not polynomial expansion. A value above
  `2 ^ 24` is used as `2 ^ 24`: that evaluation is native `Nat.pow`, which aborts
  the process from the exponent `2 ^ 32` at a base above `1`, and the kernel
  evaluates `Nat.pow` of a one-word base above `1` only up to the exponent
  `2 ^ 24`. -/
  expThreshold : Nat := 8
  /-- Kernel-check every generated proof with `kernelCheck` and report a
  rejected proof as a failure. -/
  checkProofs : Bool := false

/-- `polyTerms?`, polling `Core.checkSystem` at every term. Each term becomes a
dense exponent vector of length `n`, so the translation costs about `n` times
the term's variable count between polls. -/
def polyTermsM (n : Nat) (poly : Lean.Grind.CommRing.Poly) : MetaM (Option (List (Mono n × Int))) := do
  let mut out : Array (Mono n × Int) := #[]
  let mut p := poly
  repeat
    match p with
    | .num k =>
      if k ≠ 0 then
        Core.checkSystem "hex-reflect conversion"
        out := out.push (Mono.zero, k)
      break
    | .add k mon rest =>
      Core.checkSystem "hex-reflect conversion"
      let some mo := monoOfMon? n mon | return none
      out := out.push (mo, k)
      p := rest
  return some out.toList

/-- The kernel's verdict on `e` in the current local context: `none` when it accepts `e`, and
otherwise the kernel's exception. The kernel checks a temporary declaration directly, under
`maxHeartbeats`, `maxRecDepth` and the cancellation token, as `addDecl` does, and synchronously
whatever `Elab.async` says. `Lean.Meta.checkWithKernel` passes none of these limits, so a costly
reduction in it can run past them. The temporary declaration is discarded. An interrupt
propagates. -/
def kernelVerdict (e : Expr) : MetaM (Option Kernel.Exception) := do
  let e ← mkLambdaFVars (← getLCtx).getFVars (← instantiateMVars e) (usedOnly := true)
  let ty ← instantiateMVars (← inferType e)
  let levelParams := (collectLevelParams (collectLevelParams {} ty) e).params.toList
  let name ← mkAuxDeclName `_hexReflectKernelCheck
  let constant : ConstantVal := ⟨name, levelParams, ty⟩
  let decl := if ← isProp ty then
      Declaration.thmDecl ⟨constant, e, [name]⟩
    else
      Declaration.defnDecl ⟨constant, e, .opaque, .safe, [name]⟩
  let opts ← getOptions
  let depth := maxRecDepth.get opts
  -- On an unlocked copy, as `withoutModifyingEnv` does, so the declaration is not refused for
  -- its name outside an asynchronous declaration's prefix.
  match (← getEnv).unlockAsync.addDeclCore (Core.getMaxHeartbeats opts).toUSize
      (if depth < USize.size then depth.toUSize else 0) decl (← readThe Core.Context).cancelTk? with
  | .ok _ => return none
  | .error .interrupted => throwInterruptException
  | .error ex => return some ex

/-- Whether a kernel exception is one of the kernel's own limits, `maxHeartbeats`, its recursion
depth or its memory, rather than a rejection of the term. -/
def isKernelLimit : Kernel.Exception → Bool
  | .deterministicTimeout | .deepRecursion | .excessiveMemory => true
  | _ => false

/-- Kernel-check `e` in the current local context (`kernelVerdict`). A rejection is reported in
the same shape as `checkWithKernel`; the kernel's limits are reported as the kernel reports them,
and interrupts propagate. -/
def kernelCheck (e : Expr) : MetaM Unit := do
  let some ex ← kernelVerdict e | return
  if isKernelLimit ex then throwKernelException ex
  throwError "kernel type checker failed at{indentExpr (← instantiateMVars e)}\nwith error \
    message\n{ex.toMessageData (← getOptions)}"

/-- `a =?= b` for `a b : type`, where `type : Type u`. `Meta.isDefEq` decides it, except that
when it reaches `maxRecDepth`, which it does along a product or sum spine with frames in proportion
to the spine's length, the kernel checks `Eq.refl b : a = b` instead, from the state before the
attempt. The kernel's limits propagate. -/
def defEqOrKernel (type : Expr) (u : Level) (a b : Expr) : MetaM Bool := do
  let saved ← saveState
  tryCatchRuntimeEx (isDefEq a b) fun ex => do
    unless ex.isMaxRecDepth do throw ex
    saved.restore
    let step ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [.succ u]) type b)
      (mkApp3 (mkConst ``Eq [.succ u]) type a b)
    let some ex ← kernelVerdict step | return true
    if isKernelLimit ex then throwKernelException ex
    return false

section Ops

variable {m : Type → Type} [Monad m] [MonadLiftT SymM m] [MonadLiftT MetaM m]
  [MonadStateOf State m] [MonadError m]

/-! # Declines, failures, and budgets -/

/-- Record a decline and abort the current entry point. -/
def declineWith (d : Decline) : m α := do
  modifyThe State fun s => { s with pendingDecline := some d, declines := s.declines.push d }
  throwError "hex-reflect declined: {d.toMessageData}"

/-- Record a failure and abort the current entry point. -/
def failWith (f : Failure) : m α := do
  modifyThe State fun s => { s with pendingFailure := some f, failures := s.failures.push f }
  throwError "hex-reflect failure: {f.toMessageData}"

/-- Record an operation of `amount` in dimension `d`, declining when it is
above the limit. `step` names the operation and its operand sizes for the
decline. -/
def charge (d : BudgetDimension) (amount : Nat) (step : String := "") : m Unit := do
  let s ← getThe State
  match s.budget.charge d amount with
  | .ok b =>
    set { s with budget := b
                 requestUsage := s.requestUsage.set d (Nat.max (s.requestUsage.get d) amount) }
  | .error e => declineWith (.budgetExhausted { e with step })

/-- The largest amounts charged by the current entry point so far. -/
def consumed : m BudgetUsage :=
  return (← getThe State).requestUsage

/-- Run `x` as its own entry point for usage: `consumed` inside it reports only
what it charges, and afterwards the enclosing entry point's record also holds
those amounts. The session's record `budget.consumed` is never reset. -/
def withRequestUsage (x : m α) : m α := do
  let outer := (← getThe State).requestUsage
  let merge : m Unit := modifyThe State fun s =>
    { s with requestUsage := outer.max s.requestUsage }
  modifyThe State fun s => { s with requestUsage := Budget.zero }
  try
    let v ← x
    merge
    return v
  catch ex =>
    merge
    throw ex

/-- Run an entry point, turning a recorded decline or failure into the
corresponding outcome and reporting the budget it consumed: the largest amounts
the entry point itself charged. Other exceptions propagate. -/
def withOutcome (x : m α) : m (ProviderOutcome α) := do
  modifyThe State fun s => { s with pendingDecline := none, pendingFailure := none }
  withRequestUsage do
  try
    let v ← x
    return .success v (← consumed)
  catch ex =>
    let s ← getThe State
    if let some f := s.pendingFailure then
      set { s with pendingFailure := none }
      return .failure f
    if let some d := s.pendingDecline then
      set { s with pendingDecline := none }
      return .declined d s.requestUsage
    throw ex

/-! # Atoms -/

/-- A heartbeat and cancellation point at one node visited by Lean's ring or
semiring reifier. Those reifiers walk the source as an unshared tree and return
tree-shaped syntax, so a DAG-shaped source (repeated squaring) can make the walk
exponentially longer than the source. Every visited operation reads the
classification record through `getCommRing` or `getCommSemiring`, and every
atom is allocated through `mkVar`; both call this function, so the walk stops
at `maxHeartbeats` or on cancellation. The reified tree is no larger than the
walk, so the pure passes over it afterwards cost no more than the walk did. -/
def visitNode : m Unit :=
  (Core.checkSystem "hex-reflect reifier" : MetaM Unit)

/-- Intern a canonical atom in the growing environment, assigning consecutive
identifiers. Repeated canonical atoms receive the same identifier. -/
def mkAtom (e : Expr) : m Nat := do
  let e ← (Sym.canon e : SymM Expr)
  let s ← getThe State
  match s.vars with
  | .sealed .. => failWith (.internal "atom allocation after sealing")
  | .growing atoms index =>
    if let some i := index[({ expr := e } : ExprPtr)]? then
      return i
    let i := atoms.size
    -- Update the arrays held by the state itself, so they stay unshared and the
    -- push and insert happen in place.
    modifyThe State fun s =>
      { s with vars := match s.vars with
        | .growing atoms index => .growing (atoms.push e) (index.insert { expr := e } i)
        | vars => vars }
    return i

/-- Read an atom by identifier; an invalid identifier is an internal failure. -/
def getAtom (i : Nat) : m Expr := do
  let atoms := (← getThe State).vars.atoms
  if h : i < atoms.size then
    return atoms[i]
  else
    failWith (.variableOutOfRange i atoms.size)

/-- The ordered atoms allocated so far. -/
def atoms : m (Array Expr) :=
  return (← getThe State).vars.atoms

/-- Atom allocation in the session. -/
instance instMonadMkVar : MonadMkVar m where
  mkVar e := do visitNode; mkAtom e

/-- Canonicalization through the lifted `SymM`. -/
instance instMonadCanon : MonadCanon m where
  canonExpr e := (Sym.canon e : SymM Expr)
  synthInstance? e := (Sym.synthInstance? e : SymM (Option Expr))

/-- Atom lookup in the session. -/
instance instMonadGetVar : MonadGetVar m where
  getVar := getAtom

/-- Seal the environment at its current size. Sealing an already sealed
environment returns the same sealed identity. -/
def sealAtoms : m Sealed := do
  let (s, sealed) := (← getThe State).sealVars (← (mkFreshId : MetaM Name))
  set s
  return sealed

/-! # Views over the `Sym.Arith` classification state -/

/-- Error reporting through the classification reader. -/
instance instMonadErrorReaderT : MonadError (ReaderT Nat m) where
  add ref msg := (AddErrorMessageContext.add ref msg : m _)

/-- Commutative-ring capabilities for the classification identity supplied by
the reader. The record is read from, and written back to,
`Lean.Meta.Sym.Arith.State`. -/
instance instMonadCommRingReaderT : MonadCommRing (ReaderT Nat m) where
  getCommRing := do
    (visitNode : m Unit)
    let id ← read
    let s ← (getArithState : SymM Arith.State)
    return s.rings[id]!
  modifyCommRing f := do
    let id ← read
    (modifyArithState fun s => { s with rings := s.rings.modify id f } : SymM Unit)

/-- Commutative-semiring capabilities for the classification identity supplied
by the reader. -/
instance instMonadCommSemiringReaderT : MonadCommSemiring (ReaderT Nat m) where
  getCommSemiring := do
    (visitNode : m Unit)
    let id ← read
    let s ← (getArithState : SymM Arith.State)
    return s.semirings[id]!
  modifyCommSemiring f := do
    let id ← read
    (modifyArithState fun s => { s with semirings := s.semirings.modify id f } : SymM Unit)

/-- Fail unless a reified value was produced by this session. A reified value
records the name of the session that reified it, and a session's name is never
anonymous once it has reified anything, so a value from another session, or
one built by hand with no session, is an internal failure. -/
private def checkSession (session : Name) : m Unit := do
  if session.isAnonymous || session != (← getThe State).session then
    failWith (.internal "the reified value does not belong to this session")

/-- The classification record of a reified ring, read from `SymM`, after
checking that the value was reified by this session. -/
def ringOf (r : ReifiedRing) : m Arith.CommRing := do
  checkSession r.session
  let s ← (getArithState : SymM Arith.State)
  if h : r.ringId < s.rings.size then
    return s.rings[r.ringId]
  else
    failWith (.internal "stale ring classification identity")

/-- The characteristic evidence conversion normalizes modulo: the ring's
`IsCharP` evidence when the characteristic is positive, and none in
characteristic `0`. Reducing modulo `0` changes no coefficient, and
`toPolyC` reduces poorly in the kernel when coefficients are large, so
characteristic `0` uses `toPoly`, which is sound in every commutative ring. -/
def normalizingChar? (ring : Arith.CommRing) : Option (Expr × Nat) :=
  ring.charInst?.filter (·.2 != 0)

/-! # Entry points -/

/-- Instantiate, check for metavariables, and canonicalize a source expression
and its carrier. Every step here caches by pointer, so its cost follows the
size of the source as a DAG; the reifier's own walk polls `Core.checkSystem`
(see `visitNode`). -/
def prepare (input : Expr) : m (Expr × Expr) := do
  let e ← (instantiateMVarsS input : SymM Expr)
  if e.hasMVar then declineWith (.unresolvedMetavariable e)
  let carrier ← (inferType e : MetaM Expr)
  let carrier ← (instantiateMVarsS carrier : SymM Expr)
  if carrier.hasMVar then declineWith (.unresolvedMetavariable carrier)
  let e ← (shareCommon e : SymM Expr)
  let e ← (Sym.canon e : SymM Expr)
  let carrier ← (shareCommon carrier : SymM Expr)
  let carrier ← (Sym.canon carrier : SymM Expr)
  return (e, carrier)

/-- Whether every free variable of `e` is in the current local context. -/
private def inScope (e : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  return !e.hasAnyFVar (!lctx.contains ·)

/-- Whether the carrier is the ring envelope of a commutative semiring that Lean
classifies from its base, `Lean.Grind.Ring.OfSemiring.Q base
(Lean.Grind.CommSemiring.toSemiring base _)`, matched as `classify?` matches it. -/
private def isSemiringEnvelope (carrier : Expr) : Bool :=
  match_expr carrier with
  | Lean.Grind.Ring.OfSemiring.Q _ semiringInst =>
    match_expr semiringInst with
    | Lean.Grind.CommSemiring.toSemiring _ _ => true
    | _ => false
  | _ => false

/-- Whether the recorded characteristic evidence of a commutative ring is still
current. For the ring envelope of a commutative semiring, Lean derives the
evidence from premises on the base, and it is current while it is in scope:
evidence that the base gains later is not seen. Once the session has sealed,
recorded evidence is likewise current while it is in scope, since a new view
could not allocate atoms. Otherwise the evidence is synthesized again
(`getCharInfo`, the query `classify?` makes): it is current when both are
absent with the same symbolic flag, or when both have the same characteristic
and the recorded evidence is in scope. Any such evidence proves the same
`Lean.Grind.IsCharP` statement, so it is not compared further. -/
private def charCurrent (carrier : Expr) (u : Level) (semiringInst : Expr)
    (charInst? : Option (Expr × Nat)) (symbolic : Bool) (sealed : Bool) : SymM Bool := do
  if let some (inst, _) := charInst? then
    unless ← inScope inst do return false
  if sealed || isSemiringEnvelope carrier then return true
  let fresh ← getCharInfo u carrier semiringInst
  return match fresh.inst?, charInst? with
    | none, none => fresh.symbolic == symbolic
    | some (_, n), some (_, k) => n == k
    | _, _ => false

/-- Re-synthesize the requested structure on the canonical carrier and compare
it with the instance recorded by Lean's cached classification, and for a
commutative ring check that the recorded `Lean.Grind.IsCharP` evidence is
still current (`charCurrent`). When the recorded instance has left scope, the
current instance context selects a different exact instance, or the
characteristic evidence is not current, the cached classification is
invalidated and the carrier is classified again, so a scope change within one
session yields a new classification identity rather than a stale one. Lean
records no characteristic evidence for a commutative semiring. -/
def classifyFresh (carrier : Expr) : m ClassifyResult := do
  let result ← (classify? carrier : SymM ClassifyResult)
  let recorded? ← match result with
    | .commRing id => pure ((← (getArithState : SymM Arith.State)).rings[id]?.map
        fun r => (``Lean.Grind.CommRing, r.u, r.commRingInst,
          some (r.semiringInst, r.charInst?, r.symbolicChar)))
    | .commSemiring id => pure ((← (getArithState : SymM Arith.State)).semirings[id]?.map
        fun r => (``Lean.Grind.CommSemiring, r.u, r.commSemiringInst, none))
    | _ => pure none
  let some (cls, u, recorded, char?) := recorded? | return result
  if ← (inScope recorded : MetaM Bool) then
    let some fresh ← (Sym.synthInstance? (mkApp (mkConst cls [u]) carrier) : SymM (Option Expr))
      | return result
    if ← (withReducibleAndInstances (isDefEq fresh recorded) : MetaM Bool) then
      let current ← match char? with
        | some (semiringInst, charInst?, symbolic) =>
          let sealed := match (← getThe State).vars with
            | .sealed .. => true
            | .growing .. => false
          (charCurrent carrier u semiringInst charInst? symbolic sealed : SymM Bool)
        | none => pure true
      if current then return result
  (modifyArithState fun st =>
    { st with typeClassify := st.typeClassify.erase { expr := carrier } } : SymM Unit)
  (classify? carrier : SymM ClassifyResult)

private def describeClassification : ClassifyResult → String
  | .commRing _ => "commutative ring"
  | .nonCommRing _ => "non-commutative ring"
  | .commSemiring _ => "commutative semiring"
  | .nonCommSemiring _ => "non-commutative semiring"
  | .none => "unclassified"

/-- The session's name, drawn fresh from the name generator the first time it
is needed. A reified value records it, so a value from another session is
never resolved against this session's atoms. -/
def sessionName : m Name := do
  let s ← getThe State
  if !s.session.isAnonymous then return s.session
  let n ← (mkFreshId : MetaM Name)
  modifyThe State fun s => { s with session := n }
  return n

/-- Reify one commutative-ring input, allocating atoms in the growing
environment. -/
def reifyCommRing (input : Expr) : m (ProviderOutcome ReifiedRing) := withOutcome do
  let (e, carrier) ← prepare input
  match ← classifyFresh carrier with
  | .commRing id =>
    let ring := (← (getArithState : SymM Arith.State)).rings[id]!
    let key : ViewKey := {
      source := e
      carrier := carrier
      view := .commRing
      structureId := id
      instances := #[ring.commRingInst, ring.ringInst, ring.semiringInst] }
    let views := (← getThe State).views
    if let some r := views.ringIndex.find? views.ring e (·.key.agrees key) then
      return r
    let some re ← (reifyRing? e (skipVar := false) : ReaderT Nat m (Option RingExpr)).run id
      | failWith (.internal "ring reifier returned nothing with atoms enabled")
    let r : ReifiedRing := {
      key := key
      source := e
      carrier := carrier
      ringId := id
      charInst? := ring.charInst?
      expr := re
      session := ← sessionName }
    modifyThe State fun s =>
      let i := s.views.ring.size
      { s with views := { s.views with
        ring := s.views.ring.push r, ringIndex := s.views.ringIndex.record e i } }
    return r
  | .none => declineWith (.unsupportedCarrier carrier)
  | other => declineWith (.unsupportedView .commRing (describeClassification other))

/-- Reify one commutative-semiring input, allocating atoms in the growing
environment. -/
def reifyCommSemiring (input : Expr) : m (ProviderOutcome ReifiedSemiring) := withOutcome do
  let (e, carrier) ← prepare input
  match ← classifyFresh carrier with
  | .commSemiring id =>
    let sr := (← (getArithState : SymM Arith.State)).semirings[id]!
    let key : ViewKey := {
      source := e
      carrier := carrier
      view := .commSemiring
      structureId := id
      instances := #[sr.commSemiringInst, sr.semiringInst] }
    let views := (← getThe State).views
    if let some r := views.semiringIndex.find? views.semiring e (·.key.agrees key) then
      return r
    -- The pinned semiring reifier returns `none` for a top-level power with a
    -- symbolic exponent; that whole application is one atom.
    let re ← match ← (reifySemiring? e : ReaderT Nat m (Option SemiringExpr)).run id with
      | some re => pure re
      | none => pure (.var (← mkAtom e))
    let r : ReifiedSemiring :=
      { key, source := e, carrier, semiringId := id, expr := re, session := ← sessionName }
    modifyThe State fun s =>
      let i := s.views.semiring.size
      { s with views := { s.views with
        semiring := s.views.semiring.push r, semiringIndex := s.views.semiringIndex.record e i } }
    return r
  | .none => declineWith (.unsupportedCarrier carrier)
  | other => declineWith (.unsupportedView .commSemiring (describeClassification other))

/-- Bind a reified semiring input to the sealed environment. -/
def sealSemiring (r : ReifiedSemiring) (s : Sealed) : m (ProviderOutcome SealedSemiring) :=
  withOutcome do
    checkSession r.session
    unless (← getThe State).owns s do
      failWith (.internal "the sealed environment does not belong to this session")
    if RingExpr.varBound r.expr > s.n then
      failWith (.variableOutOfRange (RingExpr.varBound r.expr - 1) s.n)
    return { reflected := r, sealed := s }

/-! # Provider selection -/

/-- Type-check one quoted provider field against its expected type. -/
private def checkField (id : ProviderId) (name : String) (value expected : Expr) : m Unit := do
  let value ← (instantiateMVars value : MetaM Expr)
  if value.hasMVar then
    failWith (.invalidProviderEvidence id s!"{name} contains a metavariable")
  let ok ← (observing? (do
      Meta.check value
      let ty ← inferType value
      isDefEq ty expected) : MetaM (Option Bool))
  unless ok == some true do
    failWith (.invalidProviderEvidence id s!"{name} is not a well-typed value of the expected type")

/-- Check that every quoted field of a coefficient provider is well typed
against the carrier's exact ring instance, including the instances that
`ofIntTerms` needs and the proof of `CoeffLaws`. -/
def validateCoefficients (ring : Arith.CommRing) (p : CoeffProvider) : m Unit := do
  let type0 := mkSort (.succ .zero)
  checkField p.id "coefficient type" p.coeffType type0
  checkField p.id "Zero instance" p.zeroInst (mkApp (mkConst ``Zero [.zero]) p.coeffType)
  checkField p.id "Add instance" p.addInst (mkApp (mkConst ``Add [.zero]) p.coeffType)
  checkField p.id "BEq instance" p.beqInst (mkApp (mkConst ``BEq [.zero]) p.coeffType)
  checkField p.id "LawfulBEq instance" p.lawfulBEqInst
    (mkApp2 (mkConst ``LawfulBEq [.zero]) p.coeffType p.beqInst)
  checkField p.id "coefficient map" p.ofInt
    (mkForall `k .default (mkConst ``Int) p.coeffType)
  checkField p.id "interpretation" p.interp
    (mkForall `c .default p.coeffType ring.type)
  checkField p.id "laws" p.laws (mkAppN (mkConst ``CoeffLaws [ring.u])
    #[p.coeffType, ring.type, p.zeroInst, p.addInst, ring.ringInst, p.ofInt, p.interp])
  for inst in p.auxInstances do
    let some ty ← (observing? (inferType inst) : MetaM (Option Expr))
      | failWith (.invalidProviderEvidence p.id "auxiliary instance is ill-typed")
    unless (← (Meta.isClass? ty : MetaM (Option Name))).isSome do
      failWith (.invalidProviderEvidence p.id "auxiliary evidence is not a typeclass instance")
    checkField p.id "auxiliary instance" inst ty

/-- Validate the evidence returned by a registration for `cap`, returning it
with metavariables instantiated. Commutative-ring normalization needs
coefficient evidence; every other capability is a theorem-level record whose
value is a well-typed instance of the named structure, free of metavariables
and loose bound variables. -/
private def validateEvidence (cap : Capability) (ring : Arith.CommRing) (reg : Registration) :
    Evidence → m Evidence
  | .coefficients p => do
    unless cap == .commRingNormalize do
      failWith (.invalidProviderEvidence reg.id "coefficient evidence for a record capability")
    unless p.id == reg.id do
      failWith (.invalidProviderEvidence reg.id "evidence names a different provider")
    validateCoefficients ring p
    return .coefficients p
  | .record declName value => do
    if cap == .commRingNormalize then
      failWith
        (.invalidProviderEvidence reg.id "record evidence for commutative-ring normalization")
    unless isStructure (← (getEnv : MetaM Environment)) declName do
      failWith (.invalidProviderEvidence reg.id s!"{declName} is not a structure")
    let checked ← (observing? (do
        let value ← instantiateMVars value
        if value.hasMVar || value.hasLooseBVars then return none
        Meta.check value
        let ty ← whnfR (← inferType value)
        return if ty.getAppFn.isConstOf declName then some value else none) :
      MetaM (Option (Option Expr)))
    let some (some value) := checked
      | failWith (.invalidProviderEvidence reg.id
          s!"record evidence is not a well-typed value of {declName} without metavariables")
    return .record declName value

/-- Charge the budget a registration reports for recognizing a carrier. -/
private def chargeUsage (u : BudgetUsage) : m Unit := do
  for d in BudgetDimension.all do
    if u.get d ≠ 0 then charge d (u.get d)

/-- Select a provider for a capability on a classified commutative ring.

Registrations are consulted from the highest priority down, in registration
order within a priority. Within one priority level every recognizing
registration's evidence is validated; a malformed registration is a failure
reported immediately, one valid success wins, and two valid successes are an
ambiguity decline. A level with no success but a decline stops with that
decline; a level with only `notApplicable` outcomes falls through to the
next. Exhausting every registration is a missing-capability decline. A cached
outcome is reused only under the same local instances. -/
def selectProvider (cap : Capability) (ring : Arith.CommRing) :
    m (ProviderOutcome Evidence) := do
  let key : ProviderKey := {
    capability := cap
    carrier := ring.type
    structureId := ring.id
    instances := #[ring.commRingInst]
    localInstances := (← (getLocalInstances : MetaM _)).map fun i => (i.className, i.fvar) }
  if let some (_, o) := (← getThe State).providers.find? (·.1.agrees key) then
    -- A cache hit runs no recognizer, so it reports no usage.
    return match o with
      | .success v _ => .success v Budget.zero
      | .declined d _ => .declined d Budget.zero
      | o => o
  let regs := (← (registrations : MetaM (Array Registration))).filter (·.capability == cap)
  -- A stable sort keeps registration order within a priority; grouping equal
  -- priorities gives each level once, so dispatch visits every registration once.
  let levels := (regs.toList.mergeSort fun a b => decide (a.priority ≥ b.priority)).splitBy
    fun a b => a.priority == b.priority
  let outcome ← withOutcome do
    for level in levels do
      let mut successes : Array (Registration × Evidence) := #[]
      let mut decline? : Option (Decline × BudgetUsage) := none
      for reg in level do
        let result ← try (reg.recognize ring : SymM (ProviderOutcome Evidence))
          catch ex => do
            let msg ← (ex.toMessageData.toString : MetaM String)
            pure (.failure (.invalidProviderEvidence reg.id s!"registration threw: {msg}"))
        match result with
        | .notApplicable => pure ()
        | .declined d u =>
          chargeUsage u
          if decline?.isNone then decline? := some (d, u)
        | .failure f => failWith f
        | .success ev u =>
          chargeUsage u
          successes := successes.push (reg, ← validateEvidence cap ring reg ev)
      if successes.size > 1 then
        declineWith (.ambiguousProvider cap (successes.map (·.1.id)))
      if let some (_, ev) := successes[0]? then
        return ev
      if let some (d, _) := decline? then
        declineWith d
    declineWith (.missingCapability cap ring.type)
  modifyThe State fun s => { s with providers := s.providers.push (key, outcome) }
  return outcome

/-! # Conversion -/

/-- Check a power that normalization is about to evaluate. A power of a numeral
literal is charged to the coefficient-bit guard, and declined by name above
`kernelNumeralBits` whatever the budget, since the kernel replays it and may
refuse a larger numeral. A power of the coefficient of a base with one term is
not charged: normalization squares it and polls between squarings, so
heartbeats and cancellation stop it, and each product is no larger than the
result. It is declined by name, whatever the budget, only when a lower bound on
the bits of its result exceeds `kernelMaxBits`, past which the kernel refuses a
numeral, so no proof of it could be checked. -/
def guardPower (power : LiteralPower) : m Unit := do
  let s ← getThe State
  if power.literal then
    if power.bits > kernelNumeralBits && s.budget.fits .coefficientBits power.bits then
      declineWith (.budgetExhausted {
        dimension := .coefficientBits, limit := kernelNumeralBits,
        consumed := s.budget.consumed.get .coefficientBits, requested := power.bits,
        step := s!"{power.describe}: its size bound exceeds {kernelNumeralBits} bits, \
          past which the kernel may refuse the numeral (its LEAN_NAT_MAX_SIZE limit)" })
    charge .coefficientBits power.bits power.describe
  else if power.minBits > kernelMaxBits then
    declineWith (.budgetExhausted {
      dimension := .coefficientBits, limit := kernelMaxBits,
      consumed := s.budget.consumed.get .coefficientBits,
      requested := power.minBits,
      step := s!"{power.describe}: its result has more than {kernelMaxBits} bits, \
        which the kernel refuses in a numeral (its LEAN_NAT_MAX_SIZE limit)" })

/-- Check the squaring of a base with one term at `exponent` against the
kernel's recursion limit: its replay recurses once per bit of the exponent and
once more per set bit, so above `squaringBits` of the current `maxRecDepth` it
is declined by name under the coefficient-bit guard, whatever the budget. A
`maxRecDepth` of `0` is unlimited, and so is the guard. The limit is the one in
effect at conversion: a proof checked later under a lower `maxRecDepth`, or a
conversion cached under a higher one, is not checked again. -/
def guardSquaring (exponent : Nat) : m Unit := do
  let depth := maxRecDepth.get (← (getOptions : MetaM Options))
  let limit := squaringBits depth
  let bits := Nat.log2 exponent + 1
  if depth != 0 && bits > limit then
    let s ← getThe State
    declineWith (.budgetExhausted {
      dimension := .coefficientBits, limit,
      consumed := s.budget.consumed.get .coefficientBits, requested := bits,
      step := s!"the squaring of a polynomial with one term to an exponent of {bits} bits: \
        the kernel replays it one level of recursion per bit, and above {limit} bits at \
        maxRecDepth = {depth} its replay may exceed that limit (raise maxRecDepth)" })

/-- The guard of normalization: `guardPower` and `guardSquaring`. -/
def guardStep : NativeStep → m Unit
  | .power p => guardPower p
  | .squaring k => guardSquaring k

/-- Convert a reified ring input against a sealed environment under the
requested order. An explicit coefficient provider is validated against the
classified ring and included in the conversion cache key; it does not alter
registered provider selection or its cache. -/
def convert (r : ReifiedRing) (s : Sealed) (order : MonoOrder)
    (provider? : Option CoeffProvider := none) :
    m (ProviderOutcome Conversion) := withOutcome do
  checkSession r.session
  unless (← getThe State).owns s do
    failWith (.internal "the sealed environment does not belong to this session")
  let ring ← ringOf r
  let provider ← match provider? with
    | some p =>
      validateCoefficients ring p
      pure p
    | none =>
      match ← selectProvider .commRingNormalize ring with
      | .success (.coefficients p) _ => pure p
      | .success (.record name _) _ =>
        failWith (.invalidProviderEvidence { name } "expected coefficient evidence")
      | .notApplicable => declineWith (.missingCapability .commRingNormalize ring.type)
      | .declined d _ => declineWith d
      | .failure f => failWith f
  let key : ConversionKey := {
    reflected := r.key
    epoch := s.epoch
    n := s.n
    char? := (normalizingChar? ring).map (·.2)
    charInst? := (normalizingChar? ring).map (·.1)
    provider := provider.id
    coeffType := provider.coeffType
    coeffInstances := #[provider.zeroInst, provider.addInst, provider.beqInst,
      provider.lawfulBEqInst]
    ofInt := provider.ofInt
    interp := provider.interp
    auxInstances := provider.auxInstances
    cmp := order.quoteCmp s.n }
  let cache := (← getThe State).converted
  -- A hit reuses the normalization, not the evidence it was first built with: the
  -- provider's laws are not in the key, and the cached ones may mention a local
  -- that has since left scope.
  if let some c := cache.index.find? cache.entries r.key.source (·.key.agrees key) then
    return { c with provider := provider }
  if RingExpr.varBound r.expr > s.n then
    failWith (.variableOutOfRange (RingExpr.varBound r.expr - 1) s.n)
  -- Normalization polls `Core.checkSystem` at every term of the first factor of
  -- every product and at every step of every power, and checks every power of
  -- a numeral literal or of a base with one term with `guardPower` before it
  -- runs.
  let poly ← normalizeM (liftM (Core.checkSystem "hex-reflect normalization" : MetaM Unit))
    guardStep key.char? r.expr
  let some ts ← (polyTermsM s.n poly : MetaM _)
    | failWith (.internal "conversion failed after the variable bound check")
  let usage := (← consumed)
  let c : Conversion := { key := key, reflected := r, sealed := s, provider := provider, order := order, normal := poly, terms := ts, usage := usage }
  modifyThe State fun st =>
    let i := st.converted.entries.size
    { st with converted := {
      entries := st.converted.entries.push c, index := st.converted.index.record r.key.source i } }
  return c

/-! # Proof reconstruction -/

/-- Quote an exponent vector as a `Vector` literal. -/
def quoteMono (n : Nat) (mo : Mono n) : Expr :=
  mkApp4 (mkConst ``Vector.mk [.zero]) (mkConst ``Nat) (mkNatLit n) (toExpr mo.toArray)
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (mkNatLit n))

/-- The type `Hex.Mono n`. -/
def monoType (n : Nat) : Expr :=
  mkApp (mkConst ``Hex.Mono) (mkNatLit n)

/-- The type `Hex.Mono n × Int`. -/
def termType (n : Nat) : Expr :=
  mkApp2 (mkConst ``Prod [.zero, .zero]) (monoType n) (mkConst ``Int)

/-- Quote an integer-coefficient term list. -/
def quoteTerms (n : Nat) (ts : List (Mono n × Int)) : Expr :=
  let ty := termType n
  ts.foldr
    (fun t acc =>
      mkApp3 (mkConst ``List.cons [.zero]) ty
        (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (monoType n) (mkConst ``Int)
          (quoteMono n t.1) (toExpr t.2))
        acc)
    (mkApp (mkConst ``List.nil [.zero]) ty)

/-- `quoteTerms`, polling `Core.checkSystem` at every term, since each quoted
exponent vector has length `n`. -/
def quoteTermsM (n : Nat) (ts : List (Mono n × Int)) : MetaM Expr := do
  let ty := termType n
  let mut acc := mkApp (mkConst ``List.nil [.zero]) ty
  for t in ts.reverse do
    Core.checkSystem "hex-reflect quotation"
    acc := mkApp3 (mkConst ``List.cons [.zero]) ty
      (mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (monoType n) (mkConst ``Int)
        (quoteMono n t.1) (toExpr t.2))
      acc
  return acc

/-- Quote a Grind monomial as `ToExpr` does, polling `Core.checkSystem` at
every variable and without recursion over the variables. -/
def quoteMonM (m : Lean.Grind.CommRing.Mon) : MetaM Expr := do
  let mut powers : Array Lean.Grind.CommRing.Power := #[]
  let mut q := m
  repeat
    match q with
    | .unit => break
    | .mult pw rest =>
      Core.checkSystem "hex-reflect quotation"
      powers := powers.push pw
      q := rest
  let mut acc := mkConst ``Lean.Grind.CommRing.Mon.unit
  while let some pw := powers.back? do
    Core.checkSystem "hex-reflect quotation"
    powers := powers.pop
    acc := mkApp2 (mkConst ``Lean.Grind.CommRing.Mon.mult) (Lean.Meta.Sym.Arith.ofPower pw) acc
  return acc

/-- Quote a Grind normal form as `ToExpr` does, polling `Core.checkSystem` at
every term and every variable and without recursion over either. -/
def quoteNormalM (p : Lean.Grind.CommRing.Poly) : MetaM Expr := do
  let mut terms : Array (Int × Lean.Grind.CommRing.Mon) := #[]
  let mut q := p
  let mut last : Int := 0
  repeat
    match q with
    | .num k => last := k; break
    | .add k mon rest =>
      Core.checkSystem "hex-reflect quotation"
      terms := terms.push (k, mon)
      q := rest
  Core.checkSystem "hex-reflect quotation"
  let mut acc := mkApp (mkConst ``Lean.Grind.CommRing.Poly.num) (Lean.Meta.Sym.Arith.mkIntLitK last)
  while let some (k, mon) := terms.back? do
    Core.checkSystem "hex-reflect quotation"
    terms := terms.pop
    acc := mkApp3 (mkConst ``Lean.Grind.CommRing.Poly.add) (Lean.Meta.Sym.Arith.mkIntLitK k)
      (← quoteMonM mon) acc
  return acc

/-- The denotation context of a sealed environment as an `RArray` literal. An
empty environment uses the ring's zero, which no variable reads. -/
def contextExpr (ring : Arith.CommRing) (s : Sealed) : m Expr := do
  if h : 0 < s.atoms.size then
    (RArray.toExpr ring.type id (RArray.ofFn (s.atoms[·]) h) : MetaM Expr)
  else
    let zero := mkApp3 (mkConst ``OfNat.ofNat [ring.u]) ring.type (mkRawNatLit 0)
      (mkApp3 (mkConst ``Lean.Grind.Semiring.ofNat [ring.u]) ring.type ring.semiringInst
        (mkRawNatLit 0))
    return mkApp2 (mkConst ``RArray.leaf [ring.u]) ring.type zero

/-- The converted polynomial `ofIntTerms ofInt ts`, for the quoted term list
`tsE`. -/
def Conversion.valueOf (c : Conversion) (tsE : Expr) : Expr :=
  let n := c.sealed.n
  mkAppN (mkConst ``ofIntTerms)
    #[mkNatLit n, c.provider.coeffType, c.provider.zeroInst, c.provider.addInst,
      c.provider.beqInst, c.provider.lawfulBEqInst, c.order.quoteCmp n,
      c.order.quoteTransCmp n, c.order.quoteLawfulEqCmp n, c.provider.ofInt, tsE]

/-- `Conversion.mkProof`, reusing the denotation context in `shared` when it
was built for the same carrier and universe. Also returns the context to share
with the next conversion against the same sealed environment. -/
private def Conversion.mkProofWith (c : Conversion) (input : Expr) (cfg : Config)
    (shared : Option (Expr × Level × Expr)) :
    m (ProviderOutcome (EqualityResult × Option (Expr × Level × Expr))) := withOutcome do
  let ring ← ringOf c.reflected
  unless (← getThe State).owns c.sealed do
    failWith (.internal "the sealed environment does not belong to this session")
  let n := c.sealed.n
  for atom in c.sealed.atoms do
    let ty ← (inferType atom : MetaM Expr)
    unless ← (isDefEq ty ring.type : MetaM Bool) do
      failWith (.illTypedProof "an atom does not belong to the carrier of this conversion")
  -- A nonempty context depends only on the sealed atoms, the carrier and its
  -- universe; an empty one also embeds the carrier's zero, so it is not shared.
  let ctx ← match shared with
    | some (carrier, u, ctx) =>
      if isSameExpr carrier ring.type && u == ring.u then pure ctx else contextExpr ring c.sealed
    | none => contextExpr ring c.sealed
  let shared := if c.sealed.atoms.isEmpty then none else some (ring.type, ring.u, ctx)
  -- The certificate is the sparse normal form: the kernel replays `normalize`
  -- and checks its variables against `n`, and the term list is
  -- `(polyTerms? n p).getD []` rather than a literal of exponent vectors.
  let eE := toExpr c.reflected.expr
  let pE ← (quoteNormalM c.normal : MetaM Expr)
  let listTy := mkApp (mkConst ``List [.zero]) (termType n)
  let tsE := mkApp3 (mkConst ``Option.getD [.zero]) listTy
    (mkApp2 (mkConst ``polyTerms?) (mkNatLit n) pE) (mkApp (mkConst ``List.nil [.zero]) (termType n))
  let hv := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let hE := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Lean.Grind.CommRing.Poly) pE
  let common := #[ring.type, mkNatLit n, c.provider.coeffType, c.provider.zeroInst,
    c.provider.addInst, c.provider.beqInst, c.provider.lawfulBEqInst, c.order.quoteCmp n,
    c.order.quoteTransCmp n, c.order.quoteLawfulEqCmp n, c.provider.ofInt, c.provider.interp,
    ring.commRingInst]
  let proofCanon :=
    match normalizingChar? ring with
    | some (charInst, char) =>
      mkAppN (mkConst ``eval₂_normalizeC_ctx [ring.u])
        (common ++ #[mkNatLit char, charInst, c.provider.laws, ctx, eE, pE, hv, hE])
    | none =>
      mkAppN (mkConst ``eval₂_normalize_ctx [ring.u])
        (common ++ #[c.provider.laws, ctx, eE, pE, hv, hE])
  let ty ← (inferType proofCanon : MetaM Expr)
  let some (_, lhs, rhs) := ty.eq?
    | failWith (.internal "the soundness theorem did not produce an equality")
  -- Both definitional-equality steps are checked here, independently of
  -- `checkProofs`: a type hint asserts nothing by itself, and the pinned
  -- reifier accepts numerals without inspecting their `OfNat` instance, so a
  -- nonstandard instance can make the denoted syntax differ from the source.
  let denoted ← (denoteRingExpr' c.sealed.atoms c.reflected.expr : ReaderT Nat m Expr).run
    c.reflected.ringId
  unless ← (defEqOrKernel ring.type ring.u rhs denoted : MetaM Bool) do
    failWith (.illTypedProof "the denoted reflected syntax is not definitionally the \
      theorem's denotation")
  let source ← (instantiateMVars input : MetaM Expr)
  unless ← (defEqOrKernel ring.type ring.u denoted source : MetaM Bool) do
    failWith (.illTypedProof "the denoted reflected syntax is not definitionally the source")
  let proofDenoted ← (mkExpectedTypeHint proofCanon
    (mkApp3 (mkConst ``Eq [.succ ring.u]) ring.type lhs denoted) : MetaM Expr)
  let target := mkApp3 (mkConst ``Eq [.succ ring.u]) ring.type lhs source
  let proof ← (mkExpectedTypeHint proofDenoted target : MetaM Expr)
  let value := c.valueOf tsE
  if cfg.checkProofs then
    if let some ex ← (kernelVerdict proof : MetaM (Option Kernel.Exception)) then
      if isKernelLimit ex then (throwKernelException ex : MetaM Unit)
      failWith (.illTypedProof "the generated proof does not type-check")
  return ({
    source := source
    value := value
    interpretation := lhs
    proof := proof
    atoms := c.sealed.atoms }, shared)

/-- Assemble the interpretation proof of a conversion. The proof applies the
general soundness theorem to the quoted reflected syntax, sealed context, and
sparse normal form; the equality between `normalize` and the quoted normal form
and the variable bound are left to reduction of concrete reflected data; the
term list is read off the normal form by `polyTerms?`; and the result is related to
the canonical source and to the caller's instantiated source by definitional
equality. -/
def Conversion.mkProof (c : Conversion) (input : Expr) (cfg : Config := {}) :
    m (ProviderOutcome EqualityResult) :=
  return Prod.fst <$> (← c.mkProofWith input cfg none)

/-! # Conditions -/

/-- Record a condition, canonicalizing its proposition and deduplicating by
provenance and canonical proposition identity. -/
def addConditionM (c : Condition) : m Unit := do
  let prop ← (Sym.canon (← (shareCommon c.proposition : SymM Expr)) : SymM Expr)
  modifyThe State fun s =>
    { s with conditions := s.conditions.add { c with proposition := prop } }

/-- The conditions recorded so far, in first-occurrence order. -/
def conditions : m (Array Condition) :=
  return (← getThe State).conditions.items

/-- The declines recorded so far. -/
def declines : m (Array Decline) :=
  return (← getThe State).declines

/-- The failures recorded so far. -/
def failures : m (Array Failure) :=
  return (← getThe State).failures

end Ops

/-- Count distinct nodes across emitted proofs, stopping at the supplied cap.
Nodes are compared structurally, so structurally equal subexpressions, such as
shared certificates and instances, are counted once whether or not they are
pointer-shared. This is a
measurement for traces and audits, not a budget. -/
def proofNodeCount (expressions : Array Expr) (cap : Nat) : Nat :=
  ((expressions.forM visit).run {}).2.size
where
  visit (e : Expr) : StateM ExprSet Unit := do
    if (← get).size ≥ cap || (← get).contains e then return
    modify (·.insert e)
    match e with
    | .app f a => visit f; visit a
    | .lam _ t b _ | .forallE _ t b _ => visit t; visit b
    | .letE _ t v b _ => visit t; visit v; visit b
    | .mdata _ b | .proj _ _ b => visit b
    | _ => pure ()

/-- Cheap normalizers a frontend configures for discharging conditions. Each
returns a proof of the proposition or `none`. -/
structure ConditionPolicy where
  /-- The normalizers, tried in order. -/
  normalizers : Array (Expr → MetaM (Option Expr)) := #[]

/-- Try to discharge conditions by definitional equality with a local
hypothesis, then by the configured normalizers. Unresolved conditions are
returned rather than turned into goals. -/
def dischargeConditions (cs : Array Condition) (policy : ConditionPolicy := {}) :
    MetaM (Array (Condition × Expr) × Array Condition) := do
  let mut resolved := #[]
  let mut unresolved := #[]
  for c in cs do
    let mut proof? : Option Expr := none
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      if ← isDefEq decl.type c.proposition then
        proof? := some decl.toExpr
        break
    if proof?.isNone then
      for normalize in policy.normalizers do
        if let some p ← normalize c.proposition then
          proof? := some p
          break
    match proof? with
    | some p => resolved := resolved.push (c, p)
    | none => unresolved := unresolved.push c
  return (resolved, unresolved)

/-! # Standalone runner -/

/-- Run a standalone session, entering `SymM.run` exactly once. -/
def run (x : ReflectM α) (cfg : Config := {}) : MetaM α :=
  SymM.run do
    withExpThreshold (min cfg.expThreshold (2 ^ 24)) do
      x.run' (State.init cfg.budget)

/-- One converted batch entry together with its proof. -/
structure RingEntry where
  /-- The caller's input expression. -/
  input : Expr
  /-- The reified input. -/
  reflected : ReifiedRing
  /-- The conversion record: the integer terms, provider and order. -/
  conversion : Conversion
  /-- The equality result: the interpretation of the converted polynomial, the
  instantiated input, and the proof that they are equal. -/
  result : EqualityResult

/-- A sealed commutative-ring batch. -/
structure RingBatch where
  /-- The sealed environment shared by every entry. -/
  sealed : Sealed
  /-- The entries, in input order. -/
  entries : Array RingEntry
  /-- The budget the batch consumed. -/
  usage : BudgetUsage

/-- Lift a non-success outcome to another value type. -/
def ProviderOutcome.recast : ProviderOutcome α → Except (ProviderOutcome β) α
  | .success v _ => .ok v
  | .notApplicable => .error .notApplicable
  | .declined d u => .error (.declined d u)
  | .failure f => .error (.failure f)

/-- Reify every input as one batch, seal once, convert every entry against the
same sealed environment, and reconstruct every proof. When the sealed
environment is nonempty, every proof uses one shared denotation context. A decline reports the
budget consumed by the whole batch so far. Every entry of a proof-producing
batch must have the same carrier. -/
def ringBatch (inputs : Array Expr) (order : MonoOrder := MonoOrder.grevlex)
    (cfg : Config := {}) : ReflectM (ProviderOutcome RingBatch) := withRequestUsage do
  let usage : ReflectM BudgetUsage := consumed
  let withUsage : ProviderOutcome RingBatch → ReflectM (ProviderOutcome RingBatch)
    | .declined d _ => return .declined d (← usage)
    | o => return o
  let mut reified := #[]
  for input in inputs do
    match (← reifyCommRing input).recast with
    | .ok r => reified := reified.push (input, r)
    | .error o => return ← withUsage o
  if let some (_, first) := reified[0]? then
    for (_, r) in reified do
      unless isSameExpr r.carrier first.carrier do
        return .declined (.mixedCarriers first.carrier r.carrier) (← usage)
  let s ← sealAtoms
  let mut entries := #[]
  let mut shared := none
  for (input, r) in reified do
    match (← convert r s order).recast with
    | .error o => return ← withUsage o
    | .ok c =>
      match (← c.mkProofWith input cfg shared).recast with
      | .error o => return ← withUsage o
      | .ok (result, ctx) =>
        shared := ctx
        entries := entries.push { input := input, reflected := r, conversion := c, result := result }
  return .success { sealed := s, entries := entries, usage := (← usage) } (← usage)

/-- The standalone batch runner. -/
def reflectRingBatch (inputs : Array Expr) (order : MonoOrder := MonoOrder.grevlex)
    (cfg : Config := {}) : MetaM (ProviderOutcome RingBatch) :=
  run (ringBatch inputs order cfg) cfg

/-- The standalone single-expression runner. A matrix frontend must not call
this once per entry; it passes all entries to `reflectRingBatch`. -/
def reflectRing (input : Expr) (order : MonoOrder := MonoOrder.grevlex) (cfg : Config := {}) :
    MetaM (ProviderOutcome RingEntry) := do
  match ← reflectRingBatch #[input] order cfg with
  | .success b u =>
    match b.entries[0]? with
    | some e => return .success e u
    | none => return .failure (.internal "empty batch result")
  | .notApplicable => return .notApplicable
  | .declined d u => return .declined d u
  | .failure f => return .failure f

end Hex.Reflect

end
