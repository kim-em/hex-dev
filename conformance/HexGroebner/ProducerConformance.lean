/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner.Producer.Pipeline

open Hex.Groebner

namespace Hex.Groebner.Producer.Test
private def context : Context := ⟨⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩,2,.grevlex⟩
private def generators : Array RawPolynomial := #[#[⟨#[2,0],1⟩,⟨#[0,1],6⟩],#[⟨#[1,1],1⟩,⟨#[0,0],6⟩]]

private def complete : Bool := Id.run do
  let .success value _ _ := basisWith context {} generators | return false
  let .success accepted _ _ := certifyWith context {} generators value.polynomials | return false
  return accepted.polynomials == value.polynomials &&
    Hex.Groebner.checkBasis context value.generators value.polynomials value.certificate

#guard complete
#guard match basisWith context {} #[#[⟨#[0],1⟩]] with
  | .invalid (.arity 0 0) _ => true
  | _ => false
#guard match certifyWith context {} generators #[[([1,0],1)]] with
  | .rejected _ _ => true
  | _ => false
#guard match certifyWith context {} generators #[[([0,0],7)]] with
  | .rejected _ _ => true
  | _ => false

private def resume (operation : Bool) : Bool := Id.run do
  let .success expected total _ := basisWith context {} generators | return false
  let mut production := false
  let mut certification := false
  for work in [0,1,total.work/2,total.work-1,total.work] do
    let budget : Budget := { certificate.work := work }
    let outcome := if operation then certifyWith context budget generators expected.polynomials
      else basisWith context budget generators
    let state ← match outcome with
      | .computeExhausted .work state =>
        production := true
        pure (some state)
      | .certificateExhausted .work state =>
        certification := true
        pure (some state)
      | .success actual _ _ =>
        if actual.polynomials != expected.polynomials then return false
        pure none
      | _ => return false
    if let some state := state then
      let .success actual usage _ := resumeBasisWith {} state | return false
      if actual.polynomials != expected.polynomials || usage.work < work then return false
  return production || certification

#guard resume false
#guard resume true

private def categories : Bool := Id.run do
  for budget in [({ certificate.nodes := 0 } : Budget),{ certificate.allocatedTerms := 0 },
      { certificate.allocatedBytes := 0 },{ certificate.pairs := 0 },{ certificate.steps := 0 },
      { certificate.variables := 0 },{ certificate.exponentBits := 0 },{ computation.monomials := 0 },{ computation.matrixEntries := 0 }] do
    let state ← match basisWith context budget generators with
      | .computeExhausted _ state => pure state
      | .certificateExhausted _ state => pure state
      | _ => return false
    let .success value _ _ := resumeBasisWith {} state | return false
    if !Hex.Groebner.checkBasis context value.generators value.polynomials value.certificate then return false
  let .success expected _ _ := basisWith context {} generators | return false
  match certifyWith context { certificate.allocatedTerms := 0 } generators expected.polynomials with
  | .certificateExhausted .allocatedTerms state =>
    let .success actual _ _ := resumeBasisWith {} state | return false
    return actual.polynomials == expected.polynomials
  | _ => return false

#guard categories
/-- A nested computation cannot spend node slots retained by its caller. -/
private def parentNodes : Bool := Id.run do
  let .certificateExhausted .nodes state := basisFrom context
      { certificate.nodes := 1 } generators { nodes := 1 } | return false
  let .computation _ parent := state.stage | return false
  if parent.nodes != 1 then return false
  let .success basis usage _ := resumeBasisWith {} state | return false
  return usage.nodes > 1 && checkBasis context basis.generators basis.polynomials basis.certificate

#guard parentNodes

/-- A wrong but canonical candidate is rejected by the candidate-first shape,
containment and S-pair checks, before any F4 run. Its rejection cost is below
the cost of the F4 computation alone, and is reproduced exactly under an exact
budget and on resumption after exhaustion. -/
private def comparisonBudget : Bool := Id.run do
  let wrong : Array Certificate.Polynomial := #[
    [([2,0],1),([0,1],6)], [([1,1],1),([0,0],6)], [([1,0],6),([0,2],2)]]
  let .candidate _ statistics := computeWith context {} 1000000 generators | return false
  let .rejected total _ := certifyWith context {} generators wrong | return false
  if total.work ≥ statistics.work then return false
  let .rejected exact _ := certifyWith context { certificate.work := total.work } generators wrong
    | return false
  if exact.work != total.work then return false
  let state ← match certifyWith context { certificate.work := total.work-1 } generators wrong with
    | .computeExhausted .work state | .certificateExhausted .work state => pure state
    | _ => return false
  let .rejected resumed _ := resumeBasisWith {} state | return false
  return resumed.work ≥ total.work

/-- Each candidate-first obligation rejects on its own: a nonreduced candidate,
a Gröbner basis of a larger ideal (reverse containment holds but F4 output
differs), a basis of a smaller ideal (an input does not reduce to zero) and a
non-Gröbner generating set (an S-pair does not reduce to zero). -/
private def earlyRejections : Bool := Id.run do
  let .success expected _ _ := basisWith context {} generators | return false
  let cases : List (Array Certificate.Polynomial) := [
    expected.polynomials.set! 0 [([2,0],1),([1,1],1),([0,1],6),([0,0],6)],
    #[[([0,0],1)]],
    #[[([1,0],6),([0,2],1)]],
    expected.generators]
  cases.all fun wrong => match certifyWith context {} generators wrong with
    | .rejected _ _ => true
    | _ => false

#guard earlyRejections

/-- Shape, reverse-containment and S-pair failures reject before any F4 round:
they are rejected even with no round allowance. A Gröbner basis of a larger
ideal passes those checks and needs the traced run to be told apart. -/
private def beforeF4 : Bool := Id.run do
  let .success expected _ _ := basisWith context {} generators | return false
  let budget : Budget := { computation.rounds := 0 }
  let early : List (Array Certificate.Polynomial) := [
    expected.polynomials.set! 0 [([2,0],1),([1,1],1),([0,1],6),([0,0],6)],
    #[[([1,0],6),([0,2],1)]],
    expected.generators]
  let rejected := early.all fun wrong => match certifyWith context budget generators wrong with
    | .rejected usage _ => usage.nodes == 0
    | _ => false
  let larger := match certifyWith context budget generators #[[([0,0],1)]] with
    | .computeExhausted .rounds _ => true
    | _ => false
  return rejected && larger

#guard beforeF4

/-- The guided traced run stops at the candidate: one pair round certifies the
correct candidate, while unguided F4 needs two. Exhaustion at any work cap,
including inside a coverage test, resumes to the same accepted basis. -/
private def guided : Bool := Id.run do
  let .success expected _ _ := basisWith context {} generators | return false
  let one : Budget := { computation.rounds := 1 }
  let .computeExhausted .rounds _ := basisWith context one generators | return false
  let .success accepted total _ := certifyWith context one generators expected.polynomials
    | return false
  if accepted.polynomials != expected.polynomials then return false
  for work in List.range (total.work+1) do
    let budget : Budget := { one with certificate.work := work }
    match certifyWith context budget generators expected.polynomials with
    | .success value _ _ => if value.polynomials != expected.polynomials then return false
    | .computeExhausted _ state | .certificateExhausted _ state =>
      let .success value _ _ := resumeBasisWith {} state | return false
      if value.polynomials != expected.polynomials then return false
    | _ => return false
  return true

#guard guided

#guard comparisonBudget

#guard match basisWith context { certificate.nodes := 0 } #[] with
  | .success value usage _ => value.polynomials.isEmpty && usage.nodes == 0
  | _ => false

end Hex.Groebner.Producer.Test

namespace Hex.Groebner.Producer.AllocationTest

#guard match (do
    Computation.allocate { packedBytes := USize.size*2 } (USize.size/2)
    Computation.allocate { packedBytes := USize.size*2 } (USize.size/2)).run
    { table := { arity := 0 }, statistics := {} } with
  | (.ok _,workspace) => workspace.statistics.allocatedBytes == USize.size
  | _ => false
#guard match (Computation.allocate { packedBytes := USize.size*2 } USize.size).run
    { table := { arity := 0 }, statistics := {} } with
  | (.error (.representation .address),workspace) => workspace.statistics.allocatedBytes == 0
  | _ => false

end Hex.Groebner.Producer.AllocationTest

namespace Hex.Groebner.Producer.SparseReductionTest

private def lex : Context := ⟨⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩,2,.lex⟩

-- `S(x² - y³, xy) = -y⁴` creates a coordinate wider than the two-bit allowance.
#guard match (pairWitnesses lex { exponentBits := 2 } #[[([2,0],1),([0,3],6)],[([1,1],1)]]).run {} with
  | (.error (.exhausted .exponentBits), _) => true
  | _ => false

-- A zero S-polynomial needs no reduction step, and a one-step reduction fits a
-- one-step allowance exactly.
#guard match (pairWitnesses lex { steps := 0 } #[[([2,0],1)],[([1,1],1)]]).run {} with
  | (.ok [.reduce 0 1 []], _) => true
  | _ => false
#guard match (pairWitnesses lex { steps := 1 } #[[([2,0],1),([0,1],1)],[([1,1],1)],[([0,2],1)]]).run {} with
  | (.ok _, usage) => usage.steps == 1
  | _ => false
#guard match (pairWitnesses lex { steps := 0 } #[[([2,0],1),([0,1],1)],[([1,1],1)],[([0,2],1)]]).run {} with
  | (.error (.exhausted .steps), _) => true
  | _ => false

end Hex.Groebner.Producer.SparseReductionTest
