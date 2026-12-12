/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexMvFactorTheory
public import HexMvFactorTheory

public section

/-!
Regression tests for the multivariate factorization companion: the total
irreducibility decision on zero, units, constants, content and nonconstant
inputs, producer runs whose obligations the companion discharges, and the
soundness boundary that keeps caller-assembled certificates conditional.
-/

namespace HexMvFactorTheory.Tests

open Hex
open Hex.MvPoly
open Hex.MvFactor

private abbrev P2 := MvPoly 2 Int Mono.lex

private def x : P2 := X 0
private def y : P2 := X 1

/-! # The total decision -/

#guard !isIrreducible (0 : P2)
#guard !isIrreducible (1 : P2)
#guard !isIrreducible (C (-1) : P2)
#guard isIrreducible (C 7 : P2)
#guard isIrreducible (C (-7) : P2)
#guard !isIrreducible (C 6 : P2)
#guard !isIrreducible (C 2 * x)
#guard isIrreducible (x * y + 1)
#guard isIrreducible (x ^ 2 + y ^ 2 + 1)
#guard isIrreducible (x ^ 4 + y ^ 3)
#guard !isIrreducible (x ^ 2 - y ^ 2)
#guard !isIrreducible ((x + y + 1) * (x - y))

/-! # Producer runs -/

#guard
  match completeWith Config.default ((x + y) ^ 2 * (x * y + 1)) with
  | .ok (K, _) => K.raw.decomp.factors.length == 2
  | .error _ => false

/-- A successful run is a Mathlib factorization with nothing left to supply. -/
example {cfg : Config} {f : P2} {K : CheckedComplete f} {r : Rand}
    (h : completeWith cfg f = .ok (K, r)) :
    IsFactorization (HexMvPolyTheory.equiv f) K.raw.decomp.content
      (factorList K.raw.decomp) :=
  factorization_spec_of_complete h

/-! # The soundness boundary -/

private def square : P2 := x ^ 2 - 1

/-- A caller-assembled singleton decomposition of the reducible `x² - 1`
with an `image` certificate. -/
private def forged : Complete 2 Mono.lex :=
  ⟨⟨1, [⟨square, 1⟩]⟩,
    [.image 0 Mono.lex (fun _ => 0) (MvPoly.contentInCert 0 Mono.lex square)]⟩

-- Product replay and the certificate check succeed ...
#guard checkComplete square forged
-- ... but the remaining univariate obligation is reducible, which is why
-- `factorization_spec` keeps the obligation hypothesis.
#guard (forged.certs.flatMap (obligations square)).all
  fun F => !ZPoly.isIrreducible F

end HexMvFactorTheory.Tests
