/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.IsolationCheck
public import HexRealAlgebraic.Roots
public import HexRealAlgebraic.Laws

public section
/-! Proposing root isolations from the algebraic root solver. `rootInterval`
encloses a canonical real algebraic number in a dyadic interval,
`solverIntervals` and `proposeIsolations` propose isolating intervals for all
real roots, and `isolateAt` certifies a proposal at one precision.
`isolateAt_checked` and `isolateAt_build` show that a successful attempt is
accepted by the isolation checker; coverage and separation are checked rather
than assumed. -/

namespace Hex.RCF.RealCoefficients

/-- Enclose a canonical real algebraic value with a strict dyadic margin.
The extra unit also gives exact rational roots nonzero-width intervals. -/
@[expose] def rootInterval (root : RealAlgebraicNumber) (precision : Nat) : Option DyadicInterval :=
  let ball := root.approxBall precision
  let margin := Dyadic.ofInt 1 >>> (precision : Int)
  let lower := ball.re - ball.radius - margin
  let upper := ball.re + ball.radius + margin
  if h : lower < upper then some ⟨lower, upper, h⟩ else none

/-- Search-only interval proposals from the owner's canonical polynomial
root producer. Coverage and separation are authenticated by subsequent replay. -/
@[expose] def solverIntervals (solver : RealAlgebraicPoly) (precision : Nat) :
    Option IsolationCert := do
  let roots ← solver.roots.finite?
  let intervals ← roots.mapM fun r => rootInterval r.root precision
  return ⟨intervals⟩

/-- Use the existing algebraic root solver to propose ordinary real cells.
This is a search result: callers must check coverage, counts and separation. -/
@[expose] def proposeIsolations [RealAlgebraicNumber.Laws]
    (head : DensePoly RealAlgebraicNumber) (precision : Nat) : Option IsolationCert :=
  solverIntervals (RealAlgebraicPoly.ofArray head.toArray) precision

/-- Certify the existing solver's proposals at one requested precision.
A failed attempt does not assert that no roots exist; the caller may refine
precision. Replay checks recorded chains and never invokes this search. -/
@[expose] def isolateAt [RealAlgebraicNumber.Laws] {Ctx : Type u} [DecidableEq Ctx]
    (context : Ctx) (head : DensePoly RealAlgebraicNumber) (precision : Nat) :
    Option (IsolationReplay RealAlgebraicNumber Ctx) :=
  match proposeIsolations head precision with
  | none => none
  | some isolations => IsolationReplay.build RealAlgebraicNumber.sign
      (fun d => RealAlgebraicNumber.ofRat d.toRat) context head isolations

/-- Every successful attempt supplies evidence accepted by the actual generic
isolation checker, independently of the root solver's implementation. -/
theorem isolateAt_checked [RealAlgebraicNumber.Laws] {Ctx : Type u} [DecidableEq Ctx]
    (context : Ctx) (head : DensePoly RealAlgebraicNumber) (precision : Nat)
    (cert : IsolationReplay RealAlgebraicNumber Ctx)
    (h : isolateAt context head precision = some cert) :
    cert.check RealAlgebraicNumber.sign (fun d => RealAlgebraicNumber.ofRat d.toRat)
      context head = true := by
  unfold isolateAt at h
  split at h
  · contradiction
  · exact (IsolationReplay.build_checked _ _ _ _ _ _ h).2

/-- Retain the exact builder binding needed for checked query production. -/
theorem isolateAt_build [RealAlgebraicNumber.Laws] {Ctx : Type u} [DecidableEq Ctx]
    (context : Ctx) (head : DensePoly RealAlgebraicNumber) (precision : Nat)
    (cert : IsolationReplay RealAlgebraicNumber Ctx)
    (produced : isolateAt context head precision = some cert) :
    ∃ isolations, IsolationReplay.build RealAlgebraicNumber.sign
      (fun d => RealAlgebraicNumber.ofRat d.toRat) context head isolations = some cert := by
  unfold isolateAt at produced
  split at produced
  · contradiction
  · exact ⟨_, produced⟩

end Hex.RCF.RealCoefficients
