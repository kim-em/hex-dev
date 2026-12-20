/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Producer.Certificate
public import HexGroebner.F4Fixtures
public meta import HexGroebner.Monomial
public meta import HexGroebner.NativeRaw
public meta import HexGroebner.Producer.Certificate
public meta import HexGroebner.F4Fixtures

public section

open Hex.Groebner

private def certify (context : Context) (generators : Array RawPolynomial) : Bool := Id.run do
  let .candidate candidate statistics := Producer.computeWith context {} 1000000 generators | return false
  let usage : Certificate.Usage := { maxExponentBits := candidate.maxExponentBits,allocatedTerms := candidate.allocatedTerms,work := statistics.work,allocatedBytes := statistics.allocatedBytes+candidate.monomialBytes }
  let .success basis final := Producer.certifyFrom {} candidate usage | return false
  return basis.polynomials == candidate.polynomials && final.work > statistics.work &&
    checkBasis basis.context basis.generators basis.polynomials basis.certificate

#guard certify ⟨⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩,2,.grevlex⟩
  #[#[⟨#[2,0],1⟩,⟨#[0,1],6⟩],#[⟨#[1,1],1⟩,⟨#[0,0],6⟩]]

-- Elimination order on `(t,x,y)`: reductions below an LCM need not lower the degree.
#guard certify ⟨⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩,3,
    .block [(.grevlex,1)] .grevlex⟩
  #[#[⟨#[0,1,0],1⟩,⟨#[2,0,0],6⟩],#[⟨#[0,0,1],1⟩,⟨#[3,0,0],6⟩]]

#guard certify ⟨⟨7,Hex.Nat.isPrimeTrial_isPrime (by decide),by decide⟩,3,
    .block [(.lex,1),(.grlex,1)] .grevlex⟩
  #[#[⟨#[0,1,0],1⟩,⟨#[2,0,0],6⟩],#[⟨#[0,0,1],1⟩,⟨#[3,0,0],6⟩]]
