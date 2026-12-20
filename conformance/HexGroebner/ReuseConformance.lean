/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner
public import HexGroebner.F4Fixtures
public meta import HexGroebner
public meta import HexGroebner.F4Fixtures

public section

open Hex.Groebner

namespace Hex.Groebner.ReuseConformance

private def canonical (p : Nat) (raw : RawPolynomial) : Certificate.Polynomial :=
  raw.foldl (fun f term => if term.coefficient == 0 then f else
    Hex.MvPoly.Kernel.addMod p f [(term.exponents.toList,term.coefficient.toNat)]) []

private def learn (context : Context) (generators : Array RawPolynomial) : Option (Trace × Candidate) :=
  match Trace.learnWith context {} generators with
  | .learned trace value _ => some (trace,value)
  | _ => none

/-- Learning returns the deterministic candidate, and applying a trace to its
own input reproduces it, for every fixture, field and two orders. -/
private def self : Bool := Id.run do
  for field in Fixtures.fields do
    for order in [TermOrder.lex,.grevlex] do
      for c in F4Fixtures.cases field do
        let context : Context := ⟨field,c.variables,order⟩
        let .candidate fresh _ := computeWith context { route := .f4 } c.generators | return false
        let some (trace,learned) := learn context c.generators | return false
        if learned.polynomials != fresh.polynomials then return false
        let .candidate applied _ := Trace.applyWith trace context {} c.generators | return false
        if applied.polynomials != fresh.polynomials then return false
  return true

#guard self

/-- A trace learned modulo `2^31-1` applied to the same integer systems over
other primes: every validated application equals fresh F4, some applications
succeed, and some reductions are unlucky (a changed pivot or support) and are
reported as mismatches. The checked route always returns the deterministic
checked basis, through the applied candidate exactly when it validated. -/
private def crossPrime : Bool := Id.run do
  let some learnField := Fixtures.fields[6]? | return false
  let mut accepted := 0
  let mut unlucky := 0
  for c in F4Fixtures.cases learnField do
    let some (trace,_) := learn ⟨learnField,c.variables,.grevlex⟩ c.generators | return false
    for i in [2:6] do
      let some field := Fixtures.fields[i]? | return false
      let some other := (F4Fixtures.cases field).find? (·.name == c.name) | return false
      let context : Context := ⟨field,c.variables,.grevlex⟩
      let .candidate fresh _ := computeWith context { route := .f4 } other.generators | return false
      let generators := other.generators.map (canonical field.modulus.toNat)
      let .success expected _ := Checked.basisWith context {} generators | return false
      let .success basis route _ statistics := Trace.basisWith trace context {} generators | return false
      if basis.value.polynomials != expected.value.polynomials then return false
      match Trace.applyWith trace context {} other.generators with
      | .candidate value _ =>
        if value.polynomials != fresh.polynomials || route != .applied then return false
        accepted := accepted+1
      | .mismatch reason _ =>
        if route != .deterministic || statistics.mismatch != some reason then return false
        unlucky := unlucky+1
      | _ => return false
  return accepted > 0 && unlucky > 0

#guard crossPrime

private def fixture (field : PrimeField) (name : String) : Option F4Fixtures.Case :=
  (F4Fixtures.cases field).find? (·.name == name)

/-- Stale traces: another system, another order, another generator count, or a
new monomial in the support are all rejected before any trusted use. -/
private def stale : Bool := Id.run do
  let some field := Fixtures.fields[6]? | return false
  let some katsura := fixture field "katsura-2" | return false
  let some cyclic := fixture field "cyclic-3" | return false
  let context : Context := ⟨field,3,.grevlex⟩
  let some (trace,_) := learn context katsura.generators | return false
  let .mismatch _ _ := Trace.applyWith trace context {} cyclic.generators | return false
  let .mismatch .context _ := Trace.applyWith trace { context with order := .lex } {} katsura.generators
    | return false
  let .mismatch .context _ := Trace.applyWith trace context {} (katsura.generators.push #[]) | return false
  let widened := katsura.generators.modify 2 (·.push ⟨#[0,0,3],1⟩)
  let .mismatch _ _ := Trace.applyWith trace context {} widened | return false
  let .success basis .deterministic _ statistics :=
      Trace.basisWith trace context {} (widened.map (canonical field.modulus.toNat)) | return false
  let .success expected _ := Checked.basisWith context {} (widened.map (canonical field.modulus.toNat))
    | return false
  return statistics.mismatch.isSome && basis.value.polynomials == expected.value.polynomials

#guard stale

private def term (x y : Nat) (c : UInt64) : RawTerm := ⟨#[x,y],c⟩

/-- Changed cancellation: the sole pair of `x^2+x, xy+y` reduces to zero, but
with `xy+2y` it reduces to a new element `y`. The recorded zero row is reduced
again, the extra element is rejected, and the checked route falls back. -/
private def cancellation : Bool := Id.run do
  let some field := Fixtures.fields[2]? | return false
  let context : Context := ⟨field,2,.grevlex⟩
  let f := #[term 2 0 1,term 1 0 1]
  let some (trace,_) := learn context #[f,#[term 1 1 1,term 0 1 1]] | return false
  let (_,_,zeros) := trace.shape
  if zeros == 0 then return false
  let changed := #[f,#[term 1 1 1,term 0 1 2]]
  let .mismatch (.basis _) _ := Trace.applyWith trace context {} changed | return false
  let generators := changed.map (canonical field.modulus.toNat)
  let .success basis .deterministic _ statistics := Trace.basisWith trace context {} generators | return false
  let .success expected _ := Checked.basisWith context {} generators | return false
  return statistics.mismatch.isSome && basis.value.polynomials == expected.value.polynomials

#guard cancellation

/-- Validation is per batch: with `u^2+u, ux+ax, v^2+v, vx+bx`, swapping
`(a,b) = (1,2)` to `(2,1)` swaps which pair remainder is zero, but the batch
still yields the same new elements, so the application is accepted and equals
fresh F4. -/
private def perBatch : Bool := Id.run do
  let some field := Fixtures.fields[2]? | return false
  let context : Context := ⟨field,3,.grevlex⟩
  let system (a b : UInt64) : Array RawPolynomial := #[
    #[⟨#[2,0,0],1⟩,⟨#[1,0,0],1⟩],#[⟨#[1,0,1],1⟩,⟨#[0,0,1],a⟩],
    #[⟨#[0,2,0],1⟩,⟨#[0,1,0],1⟩],#[⟨#[0,1,1],1⟩,⟨#[0,0,1],b⟩]]
  let some (trace,_) := learn context (system 1 2) | return false
  let .candidate fresh _ := computeWith context { route := .f4 } (system 2 1) | return false
  let .candidate applied _ := Trace.applyWith trace context {} (system 2 1) | return false
  return applied.polynomials == fresh.polynomials

#guard perBatch

/-- Adding or removing a nonleading generator term fails the support check. -/
private def support : Bool := Id.run do
  let some field := Fixtures.fields[2]? | return false
  let context : Context := ⟨field,2,.grevlex⟩
  let some (short,_) := learn context #[#[term 1 0 1]] | return false
  let some (long,_) := learn context #[#[term 1 0 1,term 0 0 1]] | return false
  let .mismatch .input _ := Trace.applyWith short context {} #[#[term 1 0 1,term 0 0 1]] | return false
  let .mismatch .input _ := Trace.applyWith long context {} #[#[term 1 0 1]] | return false
  let .candidate _ _ := Trace.applyWith long context {} #[#[term 1 0 3,term 0 0 2]] | return false
  return true

#guard support

/-- Application installs no pairs, so a trace for `[x,y]` fits `pairs := 0`. -/
private def noPairs : Bool := Id.run do
  let some field := Fixtures.fields[2]? | return false
  let context : Context := ⟨field,2,.grevlex⟩
  let generators := #[#[term 1 0 1],#[term 0 1 1]]
  let some (trace,_) := learn context generators | return false
  let .candidate _ statistics := Trace.applyWith trace context { pairs := 0 } generators | return false
  return statistics.pairs == 0

#guard noPairs

private def stateOf {context generators} : Trace.Result context generators →
    Option (Trace.State context generators)
  | .computeExhausted _ state | .certificateExhausted _ state => some state
  | _ => none

/-- Exhaustion at every stage of both routes resumes to the same basis and
route; each run fits exactly in its reported cumulative work. -/
private def resumes : Bool := Id.run do
  let some learnField := Fixtures.fields[6]? | return false
  let some field := Fixtures.fields[2]? | return false
  for name in ["katsura-2","generated-11"] do
    let some c := fixture learnField name | return false
    let some other := fixture field name | return false
    let some (trace,_) := learn ⟨learnField,c.variables,.grevlex⟩ c.generators | return false
    let context : Context := ⟨field,c.variables,.grevlex⟩
    let generators := other.generators.map (canonical field.modulus.toNat)
    let .success expected route total _ := Trace.basisWith trace context {} generators | return false
    for i in [:8] do
      let result := Trace.basisWith trace context { certificate.work := total.work*i/8 } generators
      let some state := stateOf result | return false
      let .success actual route' _ _ := Trace.resumeWith {} state | return false
      if actual.value.polynomials != expected.value.polynomials || route' != route then return false
    let .success .. := Trace.basisWith trace context { certificate.work := total.work } generators | return false
    let some _ := stateOf (Trace.basisWith trace context { certificate.work := total.work-1 } generators)
      | return false
  return true

#guard resumes

/-- An application exhausted by the rounds cap keeps its rounds charged:
resuming under the same cap exhausts again at once, and a larger cap completes
through the applied candidate. -/
private def shapeCaps : Bool := Id.run do
  let some learnField := Fixtures.fields[6]? | return false
  let some field := Fixtures.fields[2]? | return false
  let some c := fixture learnField "katsura-2" | return false
  let some other := fixture field "katsura-2" | return false
  let some (trace,_) := learn ⟨learnField,c.variables,.grevlex⟩ c.generators | return false
  let context : Context := ⟨field,c.variables,.grevlex⟩
  let generators := other.generators.map (canonical field.modulus.toNat)
  let .success expected .applied _ total := Trace.basisWith trace context {} generators | return false
  let rounds := total.f4.rounds
  if rounds == 0 then return false
  for cap in [:rounds] do
    let budget : Producer.Budget := { computation.rounds := cap }
    let .computeExhausted .rounds state := Trace.basisWith trace context budget generators | return false
    if state.statistics.f4.rounds != cap then return false
    let .computeExhausted .rounds again := Trace.resumeWith budget state | return false
    if again.statistics.applications != 2 || again.statistics.f4.rounds != cap then return false
    let .success actual .applied _ _ := Trace.resumeWith {} again | return false
    if actual.value.polynomials != expected.value.polynomials then return false
  return true

#guard shapeCaps

end Hex.Groebner.ReuseConformance
