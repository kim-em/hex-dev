/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Trace
public import HexGroebner.LasVegas

public section

/-! Checked trace reuse. An applied trace candidate reaches a completed result
only through `Checked.certifyFrom`; a mismatch, an internal failure of the
application, or a rejected candidate continues with deterministic checked F4
within the remaining allowance. -/

namespace Hex.Groebner.Trace

/-- How the accepted receipt was produced; both pass the same certification. -/
inductive Route where
  | applied
  | deterministic
  deriving BEq, Repr

structure Statistics where
  /-- Validation failure that abandoned the application, if any. -/
  mismatch : Option Mismatch := none
  /-- The applied candidate passed validation but certification rejected it. -/
  rejected : Bool := false
  /-- Application attempts, including exhausted ones. -/
  applications : Nat := 0
  /-- F4 counters of every application attempt, already charged to the parent
  allowance. -/
  f4 : Hex.Groebner.Statistics := {}
  /-- F4 shape counters of a rejected traced certification run, already charged
  to the parent allowance; its work and bytes are in the usage. -/
  certification : Hex.Groebner.Statistics := {}
  deriving Inhabited

private inductive Stage (context : Context) (generators : Array Certificate.Polynomial) where
  | prepare
  | apply
  | convert (candidate : Candidate)
  | certify (candidate : Array Certificate.Polynomial) (state : Checked.State context generators (some candidate))
  | fallback (state : Checked.State context generators none)

/-- Sealed continuation retaining the trace, the stage, the original pair
scheduling, consumed work and the application counters already charged to the
parent caps. Application and conversion are atomic; resuming them charges
repeated work. -/
structure State (context : Context) (generators : Array Certificate.Polynomial) where
  private mk ::
  private stage : Stage context generators
  private raw : Array RawPolynomial
  trace : Trace
  scheduling : Scheduling
  usage : Certificate.Usage
  statistics : Statistics

inductive Result (context : Context) (generators : Array Certificate.Polynomial) where
  | success (basis : Checked.Basis context generators none) (route : Route)
      (usage : Certificate.Usage) (statistics : Statistics)
  | invalid (index : Nat) (usage : Certificate.Usage)
  | computeExhausted (resource : F4Resource) (state : State context generators)
  | certificateExhausted (resource : Certificate.Resource) (state : State context generators)
  | representation (error : MonomialError) (state : State context generators)
  | address (state : State context generators)
  | internal (usage : Certificate.Usage) (statistics : Statistics)

private abbrev Step (context : Context) (generators : Array Certificate.Polynomial) :=
  State context generators ⊕ Result context generators

/-- Charge one application attempt: work and bytes to the usage, every F4
counter to the cumulative application statistics. -/
private def record {context : Context} {generators : Array Certificate.Polynomial}
    (state : State context generators) (statistics : Hex.Groebner.Statistics) : State context generators :=
  { state with
    usage := { state.usage with
      work := state.usage.work+statistics.work
      allocatedBytes := state.usage.allocatedBytes+statistics.allocatedBytes }
    statistics := { state.statistics with
      applications := state.statistics.applications+1
      f4 := LasVegas.addStatistics state.statistics.f4 statistics } }

/-- F4 shape counters consumed by every earlier nested run. -/
private def spent (statistics : Statistics) : Hex.Groebner.Statistics :=
  LasVegas.addStatistics statistics.f4 statistics.certification

/-- The parent allowance less the charged F4 counters, under the original
scheduling. -/
private def child {context : Context} {generators : Array Certificate.Polynomial}
    (budget : Producer.Budget) (state : State context generators) : Producer.Budget :=
  let budget := LasVegas.remaining budget (spent state.statistics)
  { budget with computation := { budget.computation with scheduling := state.scheduling } }

private def fallback {context : Context} {generators : Array Certificate.Polynomial}
    (state : State context generators) : Checked.Result context generators none → Step context generators
  | .success basis usage => .inr (.success basis .deterministic usage state.statistics)
  | .invalid i usage => .inr (.invalid i usage)
  | .rejected usage _ | .internal usage => .inr (.internal usage state.statistics)
  | .computeExhausted r inner => .inr (.computeExhausted r { state with stage := .fallback inner })
  | .certificateExhausted r inner => .inr (.certificateExhausted r { state with stage := .fallback inner })
  | .representation e inner => .inr (.representation e { state with stage := .fallback inner })
  | .address inner => .inr (.address { state with stage := .fallback inner })

private def startFallback (context : Context) (budget : Producer.Budget) (generators : Array Certificate.Polynomial)
    (state : State context generators) : Step context generators :=
  fallback state (Checked.basisFrom context (child budget state) generators state.usage)

private def certified (context : Context) (budget : Producer.Budget) (generators : Array Certificate.Polynomial)
    (state : State context generators) (candidate : Array Certificate.Polynomial) :
    Checked.Result context generators (some candidate) → Step context generators
  | .success basis usage => .inr (.success basis.forget .applied usage state.statistics)
  | .rejected usage traced =>
    startFallback context budget generators { state with
      usage, statistics.rejected := true
      statistics.certification := { traced with work := 0, allocatedBytes := 0 } }
  | .invalid _ usage | .internal usage => .inr (.internal usage state.statistics)
  | .computeExhausted r inner => .inr (.computeExhausted r { state with stage := .certify candidate inner })
  | .certificateExhausted r inner => .inr (.certificateExhausted r { state with stage := .certify candidate inner })
  | .representation e inner => .inr (.representation e { state with stage := .certify candidate inner })
  | .address inner => .inr (.address { state with stage := .certify candidate inner })

/-- Convert the applied candidate to certificate polynomials and certify it. -/
private def convert (context : Context) (budget : Producer.Budget) (generators : Array Certificate.Polynomial)
    (state : State context generators) (value : Candidate) : Step context generators :=
  let budget' := child budget state
  let (result,usage) := (value.polynomials.mapM
    (LasVegas.canonical context (LasVegas.certificateBudget budget'))).run state.usage
  let state := { state with usage }
  match result with
  | .ok candidate => certified context budget generators state candidate
      (Checked.certifyFrom context budget' generators candidate usage)
  | .error (.exhausted resource) => .inr (.certificateExhausted resource { state with stage := .convert value })
  | .error .address => .inr (.address { state with stage := .convert value })
  | .error _ => .inr (.internal usage state.statistics)

private def applied (context : Context) (budget : Producer.Budget) (generators : Array Certificate.Polynomial)
    (state : State context generators) : ApplyResult → Step context generators
  | .candidate value statistics => convert context budget generators (record state statistics) value
  | .mismatch reason statistics =>
    startFallback context budget generators
      { record state statistics with statistics.mismatch := some reason }
  | .internal _ statistics | .invalid _ statistics =>
    startFallback context budget generators (record state statistics)
  | .exhausted resource statistics => .inr (.computeExhausted resource (record state statistics))
  | .representation error statistics => .inr (.representation error (record state statistics))

private def advance (context : Context) (budget : Producer.Budget) (generators : Array Certificate.Polynomial)
    (state : State context generators) : Step context generators :=
  if let some resource := LasVegas.overspent budget (spent state.statistics) then
    .inr (.computeExhausted resource state) else
  match state.stage with
  | .prepare =>
    let cb := LasVegas.certificateBudget budget
    match Certificate.checkUsage cb state.usage with
    | .error (.exhausted resource) => .inr (.certificateExhausted resource state)
    | .error _ => .inr (.internal state.usage state.statistics)
    | .ok _ =>
      let (result,usage) := (Checked.prepare context cb generators).run state.usage
      let state := { state with usage }
      match result with
      | .ok raw => .inl { state with raw, stage := .apply }
      | .error (.invalid i) => .inr (.invalid i usage)
      | .error (.exhausted resource) => .inr (.certificateExhausted resource state)
      | .error .address => .inr (.address state)
      | .error .arithmetic => .inr (.representation .exponent state)
      | .error .rejected => .inr (.internal usage state.statistics)
  | .apply =>
    let limits := LasVegas.nestedLimits budget (spent state.statistics) state.usage
    applied context budget generators state
      (applyWith state.trace context { limits with scheduling := state.scheduling } state.raw)
  | .convert value => convert context budget generators state value
  | .certify candidate inner =>
    certified context budget generators state candidate (Checked.resumeWith (child budget state) inner)
  | .fallback inner =>
    fallback state (Checked.resumeWith (child budget state) inner)

/-- Resume under absolute cumulative allowances shared by conversion,
application, certification and the deterministic route. Every F4 counter of an
exhausted application stays charged, and the original scheduling is kept. -/
def resumeWith {context : Context} {generators : Array Certificate.Polynomial}
    (budget : Producer.Budget) (state : State context generators) : Result context generators := Id.run do
  let mut state := state
  for _ in [:8] do
    match advance context budget generators state with
    | .inl next => state := next
    | .inr result => return result
  return .internal state.usage state.statistics

/-- Checked reduced basis through a learned trace. The applied candidate is
accepted only by independent complete certification, never by the trace's
validation; any mismatch or rejection uses deterministic checked F4 within the
remaining allowance. -/
def basisWith (trace : Trace) (context : Context) (budget : Producer.Budget)
    (generators : Array Certificate.Polynomial) : Result context generators :=
  resumeWith budget ⟨.prepare,#[],trace,budget.computation.scheduling,{},{}⟩

end Hex.Groebner.Trace
