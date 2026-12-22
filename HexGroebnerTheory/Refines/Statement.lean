/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.F4
public import HexGroebnerTheory.Reference
public import HexGroebnerTheory.Refines.Basic
public import HexGroebnerTheory.Refines.Driver
public import HexGroebnerTheory.Refines.Driver.Route
public import HexGroebnerTheory.Refines.Settle.Assembly
public import HexGroebnerTheory.Refines.Settle.Phase.Input
public import HexGroebnerTheory.Refines.Settle.Phase.Round
public import HexGroebnerTheory.Refines.Settle.Phase.Interreduce
public import HexGroebnerTheory.Refines.Signature.Contract
public import HexGroebnerTheory.Refines.UnitSaturation

@[expose] public section

/-! The statement of `computeWith_refines` (SPEC `hex-groebner.md`, §Reference
F4 and executable refinement, part (a)) and the reduction of its output clause
to the reduced Gröbner basis property of the executable candidate. Raw
polynomials are denoted by `denoteRaw` (`Refines.Basic`). -/

noncomputable section

namespace HexGroebnerTheory.Refines
open Hex.Groebner

/-- `L₀` is dominated by `L` on every `Nat` allowance of `Limits`, including
`batchSize` and `threads`. Scheduling, route, the Boolean flags and the
`batchProbe` threshold are free. -/
structure Dominates (L₀ L : Limits) : Prop where
  work : L₀.work ≤ L.work
  packedBytes : L₀.packedBytes ≤ L.packedBytes
  monomials : L₀.monomials ≤ L.monomials
  pairs : L₀.pairs ≤ L.pairs
  rounds : L₀.rounds ≤ L.rounds
  matrixEntries : L₀.matrixEntries ≤ L.matrixEntries
  matrixRows : L₀.matrixRows ≤ L.matrixRows
  basis : L₀.basis ≤ L.basis
  arity : L₀.variables ≤ L.variables
  batchSize : L₀.batchSize ≤ L.batchSize
  threads : L₀.threads ≤ L.threads

/-- Hard representation caps that no allowance raises: identifiers and
monomial counts below `2^32`, exponents at most `2^32 − 1`, total degree below
`2^64`, and allocations below `USize.size`. `arity` and `storage` are invariant
failures, and `monomials`, `packedBytes` and `work` are allowances. -/
def HardCap : MonomialError → Prop
  | .index | .exponent | .degree | .address => True
  | _ => False

/-- A result allowed once every allowance is large enough: a candidate, or a
`.representation` result with a `HardCap` tag. Never `.exhausted`, `.internal` or
`.invalid`. `HardCap` tests the tag only, so a `.representation .index` that
reports a broken invariant is also accepted. -/
def Settled : ComputeResult → Prop
  | .candidate .. => True
  | .representation error _ => HardCap error
  | _ => False

/-- The mathematical content of part (1): a successful candidate denotes a
reduced Gröbner basis of the input ideal, in strictly decreasing
leading-monomial order. -/
def CandidateSpec (context : Context) (generators : Array RawPolynomial)
    (c : Candidate) : Prop :=
  letI : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
  let m := toMonomialOrder (context.order.cmp context.variables)
  let G := {g | g ∈ c.polynomials.toList.map (denoteRaw context)}
  IsGroebnerBasis m G (Ideal.span {f | f ∈ generators.toList.map (denoteRaw context)}) ∧
    IsReduced m G ∧
    ∀ i j : Fin c.polynomials.size, i < j →
      m.toSyn (m.degree (denoteRaw context c.polynomials[j])) <
        m.toSyn (m.degree (denoteRaw context c.polynomials[i]))

/-- Part (1) of `computeWith_refines` on every route: every successful
executable candidate, under any allowances, scheduling, flags and route,
denotes the reference F4 output in strictly decreasing leading-monomial order.
`output_of_contract` proves it from the labelled contract `Driver.Contract`
(`PLAN-refines-signature.md` §1.1, §2.5). -/
def Output (context : Context) (generators : Array RawPolynomial) (randomState : UInt64) : Prop :=
  letI : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
  let m := toMonomialOrder (context.order.cmp context.variables)
  let F := generators.toList.map (denoteRaw context)
  ∀ (limits : Limits) (c : Candidate) (statistics : Statistics),
    computeWith context limits generators randomState = .candidate c statistics →
      {g | g ∈ c.polynomials.toList.map (denoteRaw context)} = {g | g ∈ f4 m F} ∧
      ∀ i j : Fin c.polynomials.size, i < j →
        m.toSyn (m.degree (denoteRaw context c.polynomials[j])) <
          m.toSyn (m.degree (denoteRaw context c.polynomials[i]))

/-- **Part (1) from the candidate property.** A reduced Gröbner basis of the
input ideal is the reference F4 output (`f4_eq`). -/
theorem output_of_spec {context : Context} {generators : Array RawPolynomial} {c : Candidate}
    (h : CandidateSpec context generators c) :
    letI : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
    let m := toMonomialOrder (context.order.cmp context.variables)
    {g | g ∈ c.polynomials.toList.map (denoteRaw context)} =
      {g | g ∈ f4 m (generators.toList.map (denoteRaw context))} := by
  have : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
  exact (f4_eq _ _ h.1 h.2.1).symm

/-- `computeWith` is `computeCore` on the unit-saturated generators, which span
the same ideal (`UnitSaturation.span_apply`). -/
theorem candidateSpec_apply {context : Context} {generators : Array RawPolynomial}
    {c : Candidate} (h : CandidateSpec context (UnitSaturation.apply context generators) c) :
    CandidateSpec context generators c := by
  unfold CandidateSpec at h ⊢
  have e := UnitSaturation.span_apply context generators
  simp only [UnitSaturation.spanOf] at e
  rw [e] at h
  exact h

/-- **Executable soundness**: every successful executable candidate on the plain
F4 route denotes the reduced Gröbner basis of the input ideal
(`Driver.candidate_spec`). -/
theorem candidate_spec (context : Context) (limits : Limits)
    (generators : Array RawPolynomial) (randomState : UInt64)
    (valid : ∀ r ∈ generators, RawValid context r) (route : limits.route = .f4)
    {c : Candidate} {statistics : Statistics}
    (h : computeWith context limits generators randomState = .candidate c statistics) :
    CandidateSpec context generators c :=
  candidateSpec_apply <| Driver.candidate_spec context limits _ randomState
    (UnitSaturation.apply_valid context valid) route (computeWith_eq_computeCore .. ▸ h)

/-- **Executable termination**: with every allowance large enough, the
executable settles on the plain F4 route. Each phase of `F4.step` is `Stable`
(`Settle.Phase`), and `Settle.eventually_settled_of` assembles them. -/
theorem eventually_settled (context : Context) (generators : Array RawPolynomial)
    (randomState : UInt64) (valid : ∀ r ∈ generators, RawValid context r) :
    ∃ L₀ : Limits, ∀ limits, Dominates L₀ limits →
      limits.route = .f4 → Settled (computeWith context limits generators randomState) := by
  have valid' := UnitSaturation.apply_valid context valid
  obtain ⟨L₀, h⟩ := Settle.eventually_settled_of (context := context)
    (generators := UnitSaturation.apply context generators) valid' (I := fun _ _ => False)
    (fun _ _ h => h.elim) (· = .f4) (by decide)
    (fun f _ => ⟨Settle.Phase.input_stable _ valid',
      Settle.Phase.round_stable _ f,
      Settle.Phase.interreduce_stable _ f,
      fun e he => (Settle.Phase.restart_stable e he).weaken (fun _ h => h) fun _ _ _ => trivial⟩)
    (fun _ hf hne => absurd hf hne) randomState
  refine ⟨L₀, fun limits hd hr => ?_⟩
  have hs := h limits ⟨hd.work, hd.packedBytes, hd.monomials, hd.pairs, hd.rounds,
    hd.matrixEntries, hd.matrixRows, hd.basis, hd.arity, hd.batchSize, hd.threads⟩ hr
  rw [computeWith_eq_computeCore]
  revert hs
  cases computeCore context limits (UnitSaturation.apply context generators) randomState with
  | representation e _ => cases e <;> simp [Settle.Settled, Settle.Cap, Settled, HardCap]
  | _ => simp [Settle.Settled, Settled]

/-- **Part (1) on every route from the labelled contract**
(`Driver.candidate_spec_of`) for the unit-saturated generators that
`computeWith` passes to `computeCore`. -/
theorem output_of_contract {context : Context} {generators : Array RawPolynomial}
    {I : Workspace → Signature.Checkpoint → Prop} (valid : ∀ r ∈ generators, RawValid context r)
    (hI : Driver.Contract context (UnitSaturation.apply context generators) I)
    (randomState : UInt64) :
    Output context generators randomState := by
  intro limits c statistics h
  have spec : CandidateSpec context generators c :=
    candidateSpec_apply <| Driver.candidate_spec_of hI limits randomState
      (UnitSaturation.apply_valid context valid) (computeWith_eq_computeCore .. ▸ h)
  exact ⟨output_of_spec spec, spec.2.2⟩

/-- **`computeWith_refines`.** (1) Every successful executable result, on every
route, denotes the reference F4 output for the same field, order and
generators, in strictly decreasing leading-monomial order. (2) With allowances
dominating some `L₀`, the result is a candidate or a hard representation cap,
on the plain F4 route (`limits.route = .f4`); see `PLAN-refines.md` §Scope:
routes covered. Part (1) on the signature routes is `output_of_contract` with
the labelled invariant (`Signature.contract`). -/
theorem computeWith_refines (context : Context) (generators : Array RawPolynomial)
    (randomState : UInt64) (valid : ∀ r ∈ generators, RawValid context r) :
    letI : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
    let m := toMonomialOrder (context.order.cmp context.variables)
    let F := generators.toList.map (denoteRaw context)
    (∀ (limits : Limits) (c : Candidate) (statistics : Statistics),
      computeWith context limits generators randomState = .candidate c statistics →
        {g | g ∈ c.polynomials.toList.map (denoteRaw context)} = {g | g ∈ f4 m F} ∧
        ∀ i j : Fin c.polynomials.size, i < j →
          m.toSyn (m.degree (denoteRaw context c.polynomials[j])) <
            m.toSyn (m.degree (denoteRaw context c.polynomials[i]))) ∧
    ∃ L₀ : Limits, ∀ limits, Dominates L₀ limits →
      limits.route = .f4 → Settled (computeWith context limits generators randomState) :=
  ⟨output_of_contract valid (Signature.contract (UnitSaturation.apply_valid context valid))
    randomState,
    eventually_settled context generators randomState valid⟩

end HexGroebnerTheory.Refines

/--
info: 'HexGroebnerTheory.Refines.computeWith_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.computeWith_refines
