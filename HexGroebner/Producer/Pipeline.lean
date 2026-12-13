/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Producer.Certificate

public section

namespace Hex.Groebner.Producer

/-- F4 shape limits and certificate allowances share the smaller work,
allocation and variable cap across all phases. Other counters retain their
separate F4 and certificate units. -/
structure Budget where
  computation : Limits := {}
  certificate : Certificate.Budget := {}

private def effective (budget : Budget) : Limits × Certificate.Budget :=
  let work := min budget.computation.work budget.certificate.work
  let bytes := min budget.computation.packedBytes budget.certificate.allocatedBytes
  let variables := min budget.computation.variables budget.certificate.variables
  ({ budget.computation with work,packedBytes := bytes,variables },
    { budget.certificate with work,allocatedBytes := bytes,variables })

inductive Stage where
  | validation (context : Context) (generators : Array RawPolynomial)
      (expected : Array Certificate.Polynomial) (usage : Certificate.Usage)
      (scheduling : Scheduling)
  | computation (state : State) (usage : Certificate.Usage)
  | certification (state : CertState) (history : History)

structure BasisState where
  private mk ::
  stage : Stage
  expected : Option (Array Certificate.Polynomial)
  prepared : Option Prepared := none

inductive BasisResult where
  | success (basis : CheckedBasis) (usage : Certificate.Usage) (history : History)
  | invalid (error : ComputeError) (statistics : Statistics)
  /-- `statistics` holds the F4 counters of the traced run that was rejected
  (empty when the candidate-first checks reject before F4), so nested callers
  can charge them. -/
  | rejected (usage : Certificate.Usage) (statistics : Statistics)
  | computeExhausted (resource : F4Resource) (state : BasisState)
  | certificateExhausted (resource : Certificate.Resource) (state : BasisState)
  | representation (error : MonomialError) (state : BasisState)
  | address (state : BasisState)
  | internal (usage : Certificate.Usage)

private def certified (expected : Option (Array Certificate.Polynomial)) (history : History) : CertResult → BasisResult
  | .success basis usage => .success basis usage history
  | .invalid _ usage => .internal usage
  | .rejected usage => .internal usage
  | .exhausted resource state => .certificateExhausted resource ⟨.certification state history,expected,none⟩
  | .address state => .address ⟨.certification state history,expected,none⟩
  | .internal usage => .internal usage

private def produced (budget : Budget) (expected : Option (Array Certificate.Polynomial))
    (prepared : Option Prepared) (parent : Certificate.Usage) : Outcome → BasisResult
  | .candidate value statistics =>
    let usage := { parent with maxExponentBits := max parent.maxExponentBits value.maxExponentBits, allocatedTerms := parent.allocatedTerms+value.allocatedTerms, work := statistics.work, allocatedBytes := statistics.allocatedBytes+value.monomialBytes }
    if expected.any (· != value.polynomials) then .rejected usage statistics else
      certified expected value.history (certifyFrom (effective budget).2 value usage prepared)
  | .exhausted resource state => .computeExhausted resource ⟨.computation state parent,expected,prepared⟩
  | .certificateExhausted resource state => .certificateExhausted resource ⟨.computation state parent,expected,prepared⟩
  | .traceExhausted state => .certificateExhausted .nodes ⟨.computation state parent,expected,prepared⟩
  | .representation error state => .representation error ⟨.computation state parent,expected,prepared⟩
  | .invalid error statistics => .invalid error statistics
  | .internal _ statistics => .internal { parent with work := statistics.work, allocatedBytes := statistics.allocatedBytes }

private def validate (context : Context) (budget : Certificate.Budget)
    (candidate : Array Certificate.Polynomial) : Certificate.Work Unit := do
  if context.variables > budget.variables then throw (.exhausted .variables)
  -- Reserve the later exact candidate comparison here, before entering F4.
  -- The validated candidate bounds every compared prefix, even on rejection.
  Certificate.spend budget 1
  for polynomial in candidate do
    try Certificate.Arithmetic.validate context budget 0 polynomial
    catch error => match error with
      | .invalid _ => throw .rejected
      | e => throw e
    let count ← Certificate.Arithmetic.size budget polynomial
    Certificate.spend budget (1+count*(context.variables+1)*(budget.exponentBits/64+3))

/-- Canonical certificate form of raw generators, or none when some raw term is
invalid; F4 then reports that input error itself. -/
private def canonicalInputs (context : Context) (budget : Certificate.Budget)
    (generators : Array RawPolynomial) : Certificate.Work (Option (Array Certificate.Polynomial)) := do
  let p := context.field.modulus.toNat
  Certificate.checkAddress (64+generators.size*16)
  Certificate.reserveBytes budget (64+generators.size*16)
  let mut result := Array.emptyWithCapacity generators.size
  for raw in generators do
    let mut terms : Certificate.Polynomial := []
    for term in raw do
      Certificate.spend budget (context.variables+1)
      if term.exponents.size != context.variables || term.coefficient.toNat ≥ p then return none
      if term.coefficient != 0 then
        for x in term.exponents do Certificate.exponent budget x
        Certificate.reserve budget context.variables 1
        terms := (term.exponents.toList,term.coefficient.toNat) :: terms
    result := result.push (← Certificate.Arithmetic.canonicalize context budget terms.reverse)
  return some result

/-- Candidate-first checks, before any F4 run: reduced monic sorted shape,
reverse containment of every input by division by the candidate, and a zero
reduction or criterion for every candidate S-pair. Any failure rejects the
candidate. The witnesses are retained for the final certificate; the
independent replay remains the only acceptance test. -/
private def precheck (context : Context) (budget : Certificate.Budget)
    (generators : Array RawPolynomial) (candidate : Array Certificate.Polynomial) :
    Certificate.Work (Option Prepared) := do
  let mut total := 0
  for f in candidate do total := total+(← Certificate.Arithmetic.size budget f)
  Certificate.spend budget ((candidate.size+1)*(total+1)*(context.variables+1)*(budget.exponentBits/64+3))
  if !Certificate.checkShape context.order candidate then throw .rejected
  let some inputs ← canonicalInputs context budget generators | return none
  let backward ← containment context budget candidate inputs
  let (pairs, divided) ← pairWitnessesWith context budget candidate (confirm := true)
  return some ⟨inputs,candidate,backward,pairs,divided⟩

/-- Derivation nodes of retained candidate-first witnesses. They are charged
once at assembly, so the traced run's node allowance excludes them. -/
private def retained : Option Prepared → Nat
  | some prepared => prepared.backward.nodes.length
  | none => 0

/-- Resume the retained original identity and cumulative counters. Candidate
validation and certificate generation are atomic; retries charge repeated work. -/
def resumeBasisWith (budget : Budget) (state : BasisState) : BasisResult :=
  match state.stage with
  | .validation context generators expected previous scheduling =>
    match Certificate.checkUsage (effective budget).2 previous with
    | .error (.exhausted resource) => .certificateExhausted resource state
    | .error _ => .internal previous
    | .ok _ =>
      let action : Certificate.Work (Option Prepared) := do
        validate context (effective budget).2 expected
        precheck context (effective budget).2 generators expected
      let (result,checked) := action.run previous
      -- Witness structure counts against node/pair caps once, at assembly.
      let usage := { checked with nodes := previous.nodes,pairs := previous.pairs }
      let state : BasisState := ⟨.validation context generators expected usage scheduling,some expected,none⟩
      match result with
      | .ok prepared =>
        let cover := expected.filterMap (Certificate.leading context.order ·) |>.map (·.1)
        let initial := begin context generators { work := usage.work,allocatedBytes := usage.allocatedBytes } scheduling cover
        produced budget (some expected) prepared usage
          (resumeWith (effective budget).1 ((effective budget).2.nodes-usage.nodes-retained prepared) initial
            ((effective budget).2.allocatedTerms-usage.allocatedTerms) (effective budget).2.exponentBits)
      | .error .rejected => .rejected usage {}
      | .error (.exhausted resource) => .certificateExhausted resource state
      | .error .address => .address state
      | .error _ => .internal usage
  | .computation computation parent =>
    match Certificate.checkUsage (effective budget).2 parent with
    | .error (.exhausted resource) => .certificateExhausted resource state
    | .error _ => .internal parent
    | .ok _ => produced budget state.expected state.prepared parent
        (resumeWith (effective budget).1 ((effective budget).2.nodes-parent.nodes-retained state.prepared) computation
          ((effective budget).2.allocatedTerms-parent.allocatedTerms) (effective budget).2.exponentBits)
  | .certification certification history =>
    match checkHistory (effective budget).1 history with
    | .error (.exhausted resource) => .computeExhausted resource state
    | .error _ => .internal certification.usage
    | .ok _ => certified state.expected history (resumeCertifyWith (effective budget).2 certification)

/-- Compute a packed F4 candidate, construct its complete witness, and replay it
independently before exposing an accepted-basis receipt. -/
def basisWith (context : Context) (budget : Budget) (generators : Array RawPolynomial) : BasisResult :=
  resumeBasisWith budget ⟨.computation (begin context generators (scheduling := budget.computation.scheduling)) {},none,none⟩

/-- Certify canonical external candidate data with no producer-seed or strategy
precondition. The candidate is checked first: shape, reverse containment and
every S-pair, with no F4 run. Only the forward derivation (candidate members in
terms of the inputs) needs traced F4, which stops its pair rounds as soon as
its basis covers the candidate's leading monomials. Complete independent replay
proves the final postcondition. -/
def certifyWith (context : Context) (budget : Budget) (generators : Array RawPolynomial)
    (candidate : Array Certificate.Polynomial) : BasisResult :=
  resumeBasisWith budget ⟨.validation context generators candidate {} budget.computation.scheduling,some candidate,none⟩

end Hex.Groebner.Producer

namespace Hex.Groebner.Producer

/-- Continue a nested checked computation without resetting parent counters. -/
def basisFrom (context : Context) (budget : Budget) (generators : Array RawPolynomial)
    (usage : Certificate.Usage) : BasisResult :=
  resumeBasisWith budget ⟨.computation
    (begin context generators { work := usage.work,allocatedBytes := usage.allocatedBytes } budget.computation.scheduling) usage,none,none⟩

def certifyCandidateFrom (context : Context) (budget : Budget) (generators : Array RawPolynomial)
    (candidate : Array Certificate.Polynomial) (usage : Certificate.Usage) : BasisResult :=
  resumeBasisWith budget ⟨.validation context generators candidate usage budget.computation.scheduling,some candidate,none⟩

end Hex.Groebner.Producer
