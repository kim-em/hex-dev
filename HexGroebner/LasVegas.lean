/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Basis
public import HexGroebner.Sampled

public section

/-! Las Vegas reduced bases: a seeded sampled F4 candidate is accepted only
through the independent complete-basis certification of `Checked.certifyFrom`.
A rejected candidate is retried from the advanced random state with more zero
tests, and after the configured number of sampled attempts the deterministic
checked route runs within the remaining allowance. Sampled candidates stay
inside this module; only `Checked.Basis` receipts reach `Result.success`. -/

namespace Hex.Groebner.LasVegas

/-- Sampling policy and the bound on sampled attempts. Attempt `k` (from zero)
uses `zeroTests * 2^k` zero tests, capped at 1024. Zero attempts runs only the
deterministic checked route. -/
structure Config where
  sampling : Sampling.Config := {}
  minimumTargets : Nat := 0
  attempts : Nat := 2
  deriving Inhabited

/-- How the accepted receipt was produced. Both routes pass the same
independent certification; the route records cost provenance only. -/
inductive Route where
  | sampled (attempt : Nat)
  | deterministic
  deriving BEq, Repr

/-- Counters across every sampled attempt, including rejected ones.
`abandoned` counts sampled runs ending in an internal matrix failure, which go
directly to the deterministic route. `f4` sums the sampled F4 runs and
`certification` the F4 shape counters of rejected traced certification runs;
both are subtracted from the parent's pair, round and matrix caps. -/
structure Statistics where
  attempts : Nat := 0
  rejections : Nat := 0
  abandoned : Nat := 0
  sampling : Sampled.Statistics := {}
  f4 : Hex.Groebner.Statistics := {}
  certification : Hex.Groebner.Statistics := {}
  deriving Repr, Inhabited

private inductive Stage (context : Context) (generators : Array Certificate.Polynomial) where
  | prepare
  | sample (attempt : Nat) (base : Certificate.Usage) (state : Sampled.State)
  | convert (attempt : Nat) (candidate : Hex.Groebner.Candidate) (drew : Bool)
  | certify (attempt : Nat) (drew : Bool) (candidate : Array Certificate.Polynomial)
      (state : Checked.State context generators (some candidate))
  | fallback (state : Checked.State context generators none)

/-- Sealed continuation. It retains the original identity and scheduling
choice, the next random state, all consumed work and the F4 shape counters
already charged to the parent allowance. `usage` and `statistics` cover
completed stages; an interrupted nested stage retains its own counters. -/
structure State (context : Context) (generators : Array Certificate.Polynomial) where
  private mk ::
  private stage : Stage context generators
  private raw : Array RawPolynomial
  private next : Hex.Rand
  initialRandom : Hex.Rand
  config : Config
  scheduling : Scheduling
  usage : Certificate.Usage
  statistics : Statistics

/-- Success carries an accepted receipt for the exact original generators.
There is no unchecked success constructor; `Sampled.computeWith` remains the
explicitly unchecked candidate API. Exhaustion and representation failures
expose a resumable state; invalid input and invalid configuration do not. -/
inductive Result (context : Context) (generators : Array Certificate.Polynomial) where
  | success (basis : Checked.Basis context generators none) (route : Route)
      (usage : Certificate.Usage) (statistics : Statistics) (random : Hex.Rand)
  | invalidConfig (random : Hex.Rand)
  | invalid (index : Nat) (usage : Certificate.Usage)
  | computeExhausted (resource : F4Resource) (state : State context generators)
  | certificateExhausted (resource : Certificate.Resource) (state : State context generators)
  | representation (error : MonomialError) (state : State context generators)
  | address (state : State context generators)
  | internal (usage : Certificate.Usage) (statistics : Statistics)

/-- The next unused random state, including words drawn by an interrupted
sampled attempt. -/
def State.random {context : Context} {generators : Array Certificate.Polynomial}
    (state : State context generators) : Hex.Rand :=
  match state.stage with
  | .sample _ _ inner => inner.random
  | _ => state.next

/-- Certificate allowance sharing the smaller work, allocation and variable caps. -/
def certificateBudget (budget : Producer.Budget) : Certificate.Budget := { budget.certificate with
  work := min budget.certificate.work budget.computation.work
  allocatedBytes := min budget.certificate.allocatedBytes budget.computation.packedBytes
  variables := min budget.certificate.variables budget.computation.variables }

/-- F4 shape allowances not carried by certificate usage are reduced by the
sampled counters already consumed, so nested routes share the parent caps. -/
def remaining (budget : Producer.Budget) (spent : Hex.Groebner.Statistics) : Producer.Budget :=
  { budget with computation := { budget.computation with
      pairs := budget.computation.pairs-spent.pairs
      rounds := budget.computation.rounds-spent.rounds
      matrixEntries := budget.computation.matrixEntries-spent.matrixEntries
      matrixRows := budget.computation.matrixRows-spent.matrixRows } }

/-- Absolute limits for a sampled attempt that began after `base` was consumed. -/
def nestedLimits (budget : Producer.Budget) (spent : Hex.Groebner.Statistics)
    (base : Certificate.Usage) : Limits :=
  let budget := remaining budget spent
  let certificate := certificateBudget budget
  { budget.computation with
    work := certificate.work-base.work
    packedBytes := certificate.allocatedBytes-base.allocatedBytes
    variables := certificate.variables }

/-- Sum of cumulative F4 counters; peaks and the largest batch take the maximum. -/
def addStatistics (a b : Hex.Groebner.Statistics) : Hex.Groebner.Statistics := { a with
  work := a.work+b.work, allocatedBytes := a.allocatedBytes+b.allocatedBytes, pairs := a.pairs+b.pairs
  rounds := a.rounds+b.rounds, matrixEntries := a.matrixEntries+b.matrixEntries
  matrixRows := a.matrixRows+b.matrixRows, matrixCalls := a.matrixCalls+b.matrixCalls
  matrixTargets := a.matrixTargets+b.matrixTargets, matrixReductions := a.matrixReductions+b.matrixReductions
  matrixZeroRows := a.matrixZeroRows+b.matrixZeroRows
  productPairs := a.productPairs+b.productPairs, chainPairs := a.chainPairs+b.chainPairs
  gmPairs := a.gmPairs+b.gmPairs
  peakMatrixRows := max a.peakMatrixRows b.peakMatrixRows
  peakMatrixEntries := max a.peakMatrixEntries b.peakMatrixEntries
  largestBatch := max a.largestBatch b.largestBatch }

/-- F4 shape counters consumed by every earlier nested run. -/
private def spent (statistics : Statistics) : Hex.Groebner.Statistics :=
  addStatistics statistics.f4 statistics.certification

/-- A consumed shape counter above a (possibly lowered) parent cap. Equality
leaves a zero allowance for later stages rather than an exhaustion. -/
def overspent (budget : Producer.Budget) (spent : Hex.Groebner.Statistics) : Option F4Resource :=
  if spent.pairs > budget.computation.pairs then some .pairs
  else if spent.rounds > budget.computation.rounds then some .rounds
  else if spent.matrixEntries > budget.computation.matrixEntries then some .matrixEntries
  else if spent.matrixRows > budget.computation.matrixRows then some .matrixRows
  else none

private def addSampling (a b : Sampled.Statistics) : Sampled.Statistics :=
  ⟨a.calls+b.calls,a.inputTargets+b.inputTargets,a.randomWords+b.randomWords,
    a.combinations+b.combinations,a.combinationEntries+b.combinationEntries,
    a.completedBlocks+b.completedBlocks⟩

private def samplingFor (config : Config) (attempt : Nat) : Sampling.Config :=
  { config.sampling with zeroTests := min 1024 (config.sampling.zeroTests*2^(min attempt 10)) }

/-- Canonical certificate polynomial of a decoded candidate, charging the
merge to the certificate allowance. Validation is repeated by certification. -/
def canonical (context : Context) (budget : Certificate.Budget) (raw : RawPolynomial) :
    Certificate.Work Certificate.Polynomial := do
  let count := raw.size
  let depth := count.log2+3
  Certificate.spend budget (count*depth*(context.variables+1)*4)
  Certificate.checkAddress (64+count*(depth+2)*16)
  Certificate.reserve budget context.variables (count*(depth+2))
  let rows := raw.toList.filterMap fun term => if term.coefficient == 0 then none else
    some [(term.exponents.toList,term.coefficient.toNat)]
  letI : Add Nat := ⟨Hex.MvPoly.Kernel.residueAdd context.field.modulus.toNat⟩
  return Hex.MvPoly.Kernel.mergeRows count rows

private abbrev Step (context : Context) (generators : Array Certificate.Polynomial) :=
  State context generators ⊕ Result context generators

/-- Continue cooperative suspensions under the same absolute allowances.
Every slice charges work, so the work allowance bounds this loop as well. -/
private def complete (limits : Limits) (result : Sampled.Result) : Sampled.Result := Id.run do
  let mut result := result
  for _ in [:limits.work+1] do
    match result with
    | .suspended inner => result := Sampled.resumeWith limits inner
    | _ => break
  return result

private def fallback (context : Context) (generators : Array Certificate.Polynomial)
    (state : State context generators) : Checked.Result context generators none → Step context generators
  | .success basis usage => .inr (.success basis .deterministic usage state.statistics state.next)
  | .invalid i usage => .inr (.invalid i usage)
  | .rejected usage _ | .internal usage => .inr (.internal usage state.statistics)
  | .computeExhausted r inner => .inr (.computeExhausted r { state with stage := .fallback inner })
  | .certificateExhausted r inner => .inr (.certificateExhausted r { state with stage := .fallback inner })
  | .representation e inner => .inr (.representation e { state with stage := .fallback inner })
  | .address inner => .inr (.address { state with stage := .fallback inner })

private def startFallback (context : Context) (budget : Producer.Budget)
    (generators : Array Certificate.Polynomial) (state : State context generators) : Step context generators :=
  fallback context generators state
    (Checked.basisFrom context (remaining budget (spent state.statistics)) generators state.usage)

private def sampled (context : Context) (budget : Producer.Budget) (generators : Array Certificate.Polynomial)
    (state : State context generators) (attempt : Nat) (base : Certificate.Usage) :
    Sampled.Result → Step context generators
  | .candidate value statistics sampling =>
    let usage : Certificate.Usage := { base with
      work := base.work+statistics.work
      allocatedBytes := base.allocatedBytes+statistics.allocatedBytes+value.monomialBytes }
    -- A candidate drawing no random words came from deterministic elimination;
    -- retrying it would repeat the same candidate.
    let drew := sampling.randomWords != 0
    let next := if drew then ⟨value.randomState⟩ else state.next
    .inl { state with
      stage := .convert attempt value.toCandidate drew
      usage,next
      statistics := { state.statistics with
        f4 := addStatistics state.statistics.f4 statistics
        sampling := addSampling state.statistics.sampling sampling } }
  | .internal _ statistics sampling random =>
    let usage : Certificate.Usage := { base with
      work := base.work+statistics.work
      allocatedBytes := base.allocatedBytes+statistics.allocatedBytes }
    startFallback context budget generators { state with
      usage,next := random
      statistics := { state.statistics with
        abandoned := state.statistics.abandoned+1
        f4 := addStatistics state.statistics.f4 statistics
        sampling := addSampling state.statistics.sampling sampling } }
  | .invalid _ statistics _ _ =>
    .inr (.internal { base with work := base.work+statistics.work } state.statistics)
  | .invalidConfig random => .inr (.invalidConfig random)
  | .exhausted r inner => .inr (.computeExhausted r { state with stage := .sample attempt base inner })
  | .representation e inner => .inr (.representation e { state with stage := .sample attempt base inner })
  | .suspended inner => .inl { state with stage := .sample attempt base inner }

/-- Begin sampled attempt `attempt`, or the deterministic route once the
configured attempts are spent. -/
private def startAttempt (context : Context) (budget : Producer.Budget)
    (generators : Array Certificate.Polynomial) (state : State context generators) (attempt : Nat) :
    Step context generators :=
  if attempt < state.config.attempts then
    let state := { state with statistics.attempts := state.statistics.attempts+1 }
    let limits := nestedLimits budget (spent state.statistics) state.usage
    sampled context budget generators state attempt state.usage
      (complete limits (Sampled.computeWith context limits state.raw state.next
        (samplingFor state.config attempt) (minimumTargets := state.config.minimumTargets)))
  else startFallback context budget generators state

private def certified (context : Context) (budget : Producer.Budget) (generators : Array Certificate.Polynomial)
    (state : State context generators) (attempt : Nat) (candidate : Array Certificate.Polynomial)
    (drew : Bool) : Checked.Result context generators (some candidate) → Step context generators
  | .success basis usage => .inr (.success basis.forget (.sampled attempt) usage state.statistics state.next)
  | .rejected usage traced =>
    let certification := addStatistics state.statistics.certification
      { traced with work := 0, allocatedBytes := 0 }
    let state := { state with
      usage, statistics.rejections := state.statistics.rejections+1, statistics.certification := certification }
    if drew then startAttempt context budget generators state (attempt+1)
    else startFallback context budget generators state
  | .invalid _ usage | .internal usage => .inr (.internal usage state.statistics)
  | .computeExhausted r inner => .inr (.computeExhausted r { state with stage := .certify attempt drew candidate inner })
  | .certificateExhausted r inner =>
    .inr (.certificateExhausted r { state with stage := .certify attempt drew candidate inner })
  | .representation e inner => .inr (.representation e { state with stage := .certify attempt drew candidate inner })
  | .address inner => .inr (.address { state with stage := .certify attempt drew candidate inner })

/-- One stage transition under the current absolute allowances. -/
private def advance (context : Context) (budget : Producer.Budget) (generators : Array Certificate.Polynomial)
    (state : State context generators) : Step context generators :=
  if let some resource := overspent budget (spent state.statistics) then .inr (.computeExhausted resource state) else
  match state.stage with
  | .prepare =>
    let cb := certificateBudget budget
    match Certificate.checkUsage cb state.usage with
    | .error (.exhausted resource) => .inr (.certificateExhausted resource state)
    | .error _ => .inr (.internal state.usage state.statistics)
    | .ok _ =>
      let (result,usage) := (Checked.prepare context cb generators).run state.usage
      let state := { state with usage }
      match result with
      | .ok raw => startAttempt context budget generators { state with raw } 0
      | .error (.invalid i) => .inr (.invalid i usage)
      | .error (.exhausted resource) => .inr (.certificateExhausted resource state)
      | .error .address => .inr (.address state)
      | .error .arithmetic => .inr (.representation .exponent state)
      | .error .rejected => .inr (.internal usage state.statistics)
  | .sample attempt base inner =>
    let limits := nestedLimits budget (spent state.statistics) base
    sampled context budget generators state attempt base (complete limits (Sampled.resumeWith limits inner))
  | .convert attempt value drew =>
    let cb := certificateBudget (remaining budget (spent state.statistics))
    let (result,usage) := (value.polynomials.mapM (canonical context cb)).run state.usage
    let state := { state with usage }
    match result with
    | .ok candidate =>
      certified context budget generators state attempt candidate drew
        (Checked.certifyFrom context (remaining budget (spent state.statistics)) generators candidate usage)
    | .error (.exhausted resource) => .inr (.certificateExhausted resource state)
    | .error .address => .inr (.address state)
    | .error _ => .inr (.internal usage state.statistics)
  | .certify attempt drew candidate inner =>
    certified context budget generators state attempt candidate drew
      (Checked.resumeWith (remaining budget (spent state.statistics)) inner)
  | .fallback inner =>
    fallback context generators state (Checked.resumeWith (remaining budget (spent state.statistics)) inner)

/-- Resume under absolute cumulative allowances shared by conversion, every
sampled attempt, certification and the deterministic route. Field, order,
generators, sampling policy and the initial scheduling choice are fixed by the
sealed state. -/
def resumeWith {context : Context} {generators : Array Certificate.Polynomial}
    (budget : Producer.Budget) (state : State context generators) : Result context generators := Id.run do
  let budget := { budget with computation.scheduling := state.scheduling }
  let mut state := state
  for _ in [:4*state.config.attempts+8] do
    match advance context budget generators state with
    | .inl next => state := next
    | .inr result => return result
  return .internal state.usage state.statistics

/-- Checked Las Vegas reduced basis. Sampled F4 proposes a candidate from the
explicit seed; `Checked.certifyFrom` accepts it only by independent complete
certification. Rejection retries from the advanced random state with doubled
zero tests, and after `config.attempts` sampled candidates (or a candidate that
drew no random words) deterministic checked F4 runs within the remaining
allowance. Correctness of success depends on the certificate alone, never on
the generator or a probability bound. Invalid sampling configuration is
rejected before any work or random draw. -/
def basisWith (context : Context) (budget : Producer.Budget) (generators : Array Certificate.Polynomial)
    (random : Hex.Rand) (config : Config := {}) : Result context generators :=
  if config.sampling.blockRows == 0 || config.sampling.blockRows > 4096 || config.sampling.zeroTests == 0 then
    .invalidConfig random
  else resumeWith budget ⟨.prepare,#[],random,random,config,budget.computation.scheduling,{},{}⟩

end Hex.Groebner.LasVegas
