/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Basis
public import HexGroebner.PrimeExample
public import HexGroebner.F4Fixtures
public meta import HexGroebner.Runtime
public meta import HexGroebner.CertificateBasis
public meta import HexGroebner.Producer.Pipeline
public meta import HexGroebner.Basis
public meta import HexGroebner.PrimeExample
public meta import HexGroebner.F4Fixtures

public section

open Hex.Groebner

private def canonical (p : Nat) (raw : RawPolynomial) : Certificate.Polynomial :=
  raw.foldl (fun f term => if term.coefficient == 0 then f else
    Hex.MvPoly.Kernel.addMod p f [(term.exponents.toList,term.coefficient.toNat)]) []

private def corpus : Bool := Id.run do
  for field in Fixtures.fields do
    for order in [TermOrder.lex,.grlex,.grevlex] do
      for c in F4Fixtures.cases field do
        let context : Context := ⟨field,c.variables,order⟩
        let generators := c.generators.map (canonical field.modulus.toNat)
        let .success basis _ := Checked.basisWith context {} generators | return false
        if basis.value.generators != generators then return false
        let .success accepted _ := Checked.certifyWith context {} generators basis.value.polynomials | return false
        if accepted.value.polynomials != basis.value.polynomials then return false
        -- Every S-polynomial of a reduced basis divides to zero, natively as portably.
        let polys := basis.value.polynomials
        let p := field.modulus.toNat
        let entries := (List.range polys.size).flatMap fun i =>
          ((List.range polys.size).filter (i < ·)).map fun j => (i, j, 2^70)
        let caps : Certificate.DivideCaps := ⟨2^70, 2^70, 2^70, 2^70, 1, 1, 1, 1, 1⟩
        let native := Certificate.dividesAttempt p c.variables order polys entries caps
        let portable := Certificate.dividesAttemptPortable p c.variables order polys entries caps
        let same := match native, portable with
          | none, none => true
          | some (.ok a), some (.ok b) => a == b
          | _, _ => false
        if !same then return false
        if order != .lex && c.variables ≤ 32 && c.variables ≥ 1 then
          match native with
          | some (.ok (answers, _)) => if !answers.all id then return false
          | some (.error _) => return false
          | none => if Certificate.divideSupported p c.variables order polys entries then return false
  return true

#guard corpus

private def context : Context := ⟨⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩,2,.grevlex⟩
private def generators : Array Certificate.Polynomial := #[[([2,0],1),([0,1],6)],[([1,1],1),([0,0],6)]]

#guard match Checked.basisWith context {} #[[([0],1)]] with
  | .invalid 0 _ => true
  | _ => false
#guard match Checked.basisWith context {} #[[([0,0],7)]] with
  | .invalid 0 _ => true
  | _ => false
#guard match Checked.certifyWith context {} generators #[[([1,0],1)]] with
  | .rejected _ _ => true
  | _ => false

private def resumes : Bool := Id.run do
  let .success expected total := Checked.basisWith context {} generators | return false
  for work in [0,1,total.work/2,total.work-1,total.work] do
    match Checked.basisWith context { certificate.work := work } generators with
    | .success actual _ => if actual.value.polynomials != expected.value.polynomials then return false
    | .computeExhausted .work state | .certificateExhausted .work state =>
      let .success actual final := Checked.resumeWith {} state | return false
      if actual.value.polynomials != expected.value.polynomials || final.work < work then return false
    | _ => return false
  for budget in [({ certificate.nodes := 0 } : Producer.Budget),{ certificate.allocatedTerms := 0 },
      { certificate.exponentBits := 0 },{ certificate.variables := 0 },{ certificate.allocatedBytes := 0 },
      { certificate.pairs := 0 },{ certificate.steps := 0 },{ computation.matrixEntries := 0 }] do
    let state ← match Checked.basisWith context budget generators with
      | .computeExhausted _ state | .certificateExhausted _ state => pure state
      | _ => return false
    let .success actual _ := Checked.resumeWith {} state | return false
    if actual.value.polynomials != expected.value.polynomials then return false
  return true

#guard resumes

private def historyResume : Bool := Id.run do
  let .success expected total := Checked.basisWith context {} generators | return false
  let .certificateExhausted .work state := Checked.basisWith context
      { certificate.work := total.work-1 } generators | return false
  for (computation,resource) in [(({ pairs := 0 } : Limits),F4Resource.pairs),
      ({ rounds := 0 },.rounds),({ matrixEntries := 0 },.matrixEntries),
      ({ matrixRows := 0 },.matrixRows),({ monomials := 0 },.monomials),({ basis := 0 },.basis)] do
    match Checked.resumeWith { computation } state with
    | .computeExhausted actual retained =>
      if actual != resource then return false
      let .success value _ := Checked.resumeWith {} retained | return false
      if value.value.polynomials != expected.value.polynomials then return false
    | _ => return false
  return true

#guard historyResume

namespace Hex.Groebner.BasisUseTest

private def context : Context := ⟨⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩,2,.grevlex⟩
private def generators : Array Certificate.Polynomial := #[[([2,0],1),([0,1],6)],[([1,1],1),([0,0],6)]]

private def checked : Bool := Id.run do
  let .success basis _ := basisWith context {} generators | return false
  let .success normal _ := normalFormWith basis.value {} [([2,0],1)] | return false
  if normal.value.remainder != [([0,1],1)] then return false
  let target : Certificate.Polynomial := [([1,0],6),([0,2],1)]
  let .member _ positive _ _ := memberWith basis.value {} target | return false
  if !checkMember context generators target positive.witness then return false
  let .nonmember negative _ := memberWith basis.value {} [([1,0],1)] | return false
  return checkNonmember context generators [([1,0],1)] negative.witness

#guard checked

end Hex.Groebner.BasisUseTest

/- Keep the literal downstream kernel example tied to automatic generation. -/
#guard match basisWith PrimeExample.context {} PrimeExample.generators with
  | .success value _ => value.value.polynomials == PrimeExample.polynomials &&
      value.value.certificate == PrimeExample.certificate
  | _ => false

/- Replay uses supplied division answers only for the same basis and pairs. -/
open Certificate in
private def knownChecks : Bool := Id.run do
  let context := PrimeExample.context
  let p := context.field.modulus.toNat
  let basis := PrimeExample.polynomials
  let certificate := PrimeExample.certificate
  let known (pairs : List Pair) : Divisions :=
    ⟨p, context.variables, context.order, basis, pairs,
      divideBatch (.prime p) context.variables context.order basis (divisions pairs),
      divideBatch_eq _ _ _ _ _⟩
  let checked : BasisVerification.Result → Bool
    | .checked _ _ => true
    | _ => false
  let verify (c : Basis) (k : Option Divisions) :=
    BasisVerification.verifyFrom context {} PrimeExample.generators basis c {} (known := k)
  -- Matching answers are used; answers for other pairs are ignored.
  if !checked (verify certificate (some (known certificate.pairs))) then return false
  if !checked (verify certificate (some (known [.divide 0 1 1000000]))) then return false
  -- A short fuel fails whether its answers are supplied or computed.
  let short := { certificate with pairs := [.divide 1 2 0, .divide 0 1 1000000] }
  if checked (verify short (some (known short.pairs))) then return false
  if checked (verify short (some (known certificate.pairs))) then return false
  return !checked (verify short none)

#guard knownChecks
