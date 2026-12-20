/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner
public import HexGroebner.F4Fixtures
public meta import HexGroebner.Runtime
public meta import HexGroebner.LasVegas
public meta import HexGroebner
public meta import HexGroebner.F4Fixtures

public section

open Hex.Groebner

namespace Hex.Groebner.LasVegasConformance

private def canonical (p : Nat) (raw : RawPolynomial) : Certificate.Polynomial :=
  raw.foldl (fun f term => if term.coefficient == 0 then f else
    Hex.MvPoly.Kernel.addMod p f [(term.exponents.toList,term.coefficient.toNat)]) []

/-- Aggressive sampling: one-row blocks stopping at the first zero combination. -/
private def aggressive : LasVegas.Config := { sampling := { blockRows := 1,zeroTests := 1 } }

private def system (field : PrimeField) (name : String) (order := TermOrder.grevlex) :
    Option (Context × Array Certificate.Polynomial) := do
  let c ← (F4Fixtures.cases field).find? (·.name == name)
  return (⟨field,c.variables,order⟩,c.generators.map (canonical field.modulus.toNat))

/-- Every route agrees with deterministic checked F4 on the whole corpus, for
default and aggressive sampling, and success always carries a receipt. -/
private def corpus : Bool := Id.run do
  for field in Fixtures.fields do
    for order in [TermOrder.lex,.grlex,.grevlex] do
      for c in F4Fixtures.cases field do
        let context : Context := ⟨field,c.variables,order⟩
        let generators := c.generators.map (canonical field.modulus.toNat)
        let .success expected _ := Checked.basisWith context {} generators | return false
        for seed in [0] do
          for config in [({} : LasVegas.Config),aggressive] do
            let .success basis _ _ statistics _ :=
              LasVegas.basisWith context {} generators (Hex.Rand.ofSeed seed) config | return false
            if basis.value.polynomials != expected.value.polynomials then return false
            if statistics.attempts > config.attempts then return false
  return true

#guard corpus

/-- Small characteristic with aggressive sampling produces genuinely rejected
candidates: some runs are accepted on a retry from the advanced random state,
and some reach deterministic fallback after the configured attempts. -/
private def rejections : Bool := Id.run do
  let some field := Fixtures.fields[1]? | return false
  let mut retried := false
  let mut fellBack := false
  for c in F4Fixtures.cases field do
    let context : Context := ⟨field,c.variables,.grevlex⟩
    let generators := c.generators.map (canonical field.modulus.toNat)
    for seed in [:4] do
      let random := Hex.Rand.ofSeed seed
      let .success basis route _ statistics final := LasVegas.basisWith context {} generators random aggressive
        | return false
      let .success expected _ := Checked.basisWith context {} generators | return false
      if basis.value.polynomials != expected.value.polynomials then return false
      match route with
      | .sampled attempt =>
        if attempt != statistics.rejections || attempt+1 != statistics.attempts then return false
        -- The final state follows every word drawn across all attempts, so no
        -- retry restarted from an earlier state.
        if final != (random.words statistics.sampling.randomWords).2 then return false
        if attempt > 0 then
          retried := true
          if final == random then return false
      | .deterministic =>
        if statistics.rejections > 0 then
          fellBack := true
          if statistics.attempts != aggressive.attempts then return false
  return retried && fellBack

#guard rejections

/-- Zero attempts runs only the deterministic checked route. Sampling every
matrix deterministically draws no random words; that candidate is accepted on
the first attempt and the random state is unchanged. -/
private def routes : Bool := Id.run do
  let some field := Fixtures.fields[2]? | return false
  let some (context,generators) := system field "katsura-2" | return false
  let random := Hex.Rand.ofSeed 5
  let .success _ .deterministic _ statistics final :=
    LasVegas.basisWith context {} generators random { attempts := 0 } | return false
  if statistics.attempts != 0 || final != random then return false
  let .success _ (.sampled 0) _ statistics final :=
    LasVegas.basisWith context {} generators random { minimumTargets := 1000000 } | return false
  return statistics.sampling.randomWords == 0 && final == random

#guard routes

private def seven : Context := ⟨⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩,2,.grevlex⟩

#guard match LasVegas.basisWith seven {} #[] (Hex.Rand.ofSeed 3)
    { sampling := { blockRows := 0 } } with
  | .invalidConfig random => random == Hex.Rand.ofSeed 3
  | _ => false

#guard match LasVegas.basisWith seven {} #[[([0],1)]] (Hex.Rand.ofSeed 0) with
  | .invalid 0 _ => true
  | _ => false

private def stateOf {context generators} : LasVegas.Result context generators →
    Option (LasVegas.State context generators)
  | .computeExhausted _ state | .certificateExhausted _ state => some state
  | _ => none

/-- A run with two rejections and fallback is exhausted at many work caps,
covering sampling, conversion, certification and the deterministic route.
Resumption keeps the random state and route; the whole run fits exactly in its
reported cumulative work, and one unit less is exhausted. -/
private def resumes : Bool := Id.run do
  let some field := Fixtures.fields[1]? | return false
  let some (context,generators) := system field "katsura-2" | return false
  let mut found := false
  for seed in [:8] do
    let random := Hex.Rand.ofSeed seed
    let .success expected route total statistics final :=
      LasVegas.basisWith context {} generators random aggressive | return false
    if statistics.rejections == 0 then continue
    found := true
    for i in [:8] do
      let cap := total.work*i/8
      match LasVegas.basisWith context { certificate.work := cap } generators random aggressive with
      | .success .. => return false
      | result =>
        let some state := stateOf result | return false
        let .success actual route' _ statistics' final' := LasVegas.resumeWith {} state | return false
        if actual.value.polynomials != expected.value.polynomials || route' != route ||
            statistics'.rejections != statistics.rejections || final' != final then return false
    let .success _ _ _ _ _ := LasVegas.basisWith context { certificate.work := total.work } generators random aggressive
      | return false
    let some _ := stateOf (LasVegas.basisWith context { certificate.work := total.work-1 } generators random aggressive)
      | return false
  return found

#guard resumes

/-- F4 shape allowances are shared with sampled attempts: a parent round cap
below the sampled consumption exhausts instead of resetting per attempt. -/
private def shapes : Bool := Id.run do
  let some field := Fixtures.fields[1]? | return false
  let some (context,generators) := system field "katsura-2" | return false
  for seed in [:8] do
    let random := Hex.Rand.ofSeed seed
    let .success _ _ _ statistics _ := LasVegas.basisWith context {} generators random aggressive | return false
    if statistics.rejections == 0 then continue
    match LasVegas.basisWith context { computation.rounds := statistics.f4.rounds } generators random aggressive with
    | .computeExhausted .rounds state =>
      let .success .. := LasVegas.resumeWith {} state | return false
      return true
    | _ => return false
  return false

#guard shapes

/-- The scheduling choice of the first call survives resumption under a budget
carrying a different choice. -/
private def scheduling : Bool := Id.run do
  let some field := Fixtures.fields[1]? | return false
  let some (context,generators) := system field "katsura-2" | return false
  let budget : Producer.Budget := { computation.scheduling := .sugar, certificate.work := 0 }
  let .certificateExhausted .work state := LasVegas.basisWith context budget generators (Hex.Rand.ofSeed 0)
    | return false
  if state.scheduling != .sugar then return false
  let .success basis _ _ _ _ := LasVegas.resumeWith {} state | return false
  return basis.history.scheduling == .sugar

#guard scheduling

/-- Certification of an explicit candidate rejects an incomplete candidate: the
two inputs of the classic example, and the reduced basis with one element
removed. A rejection before any traced run carries no F4 counters. -/
private def incomplete : Bool := Id.run do
  let context := seven
  let generators : Array Certificate.Polynomial := #[[([2,0],1),([0,1],6)],[([1,1],1),([0,0],6)]]
  let .success basis _ := Checked.basisWith context {} generators | return false
  let .success _ _ := Checked.certifyWith context {} generators basis.value.polynomials | return false
  let .rejected _ statistics := Checked.certifyWith context {} generators generators | return false
  if statistics.rounds != 0 || statistics.matrixRows != 0 then return false
  for i in [:basis.value.polynomials.size] do
    let .rejected _ _ := Checked.certifyWith context {} generators (basis.value.polynomials.eraseIdx! i)
      | return false
  return true

#guard incomplete

end Hex.Groebner.LasVegasConformance
