/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public meta import HexMvFactor.Factor
public import HexMvFactor.Factor

public section

namespace Hex.MvFactor

open Hex
open Hex.MvPoly

private abbrev P0 := MvPoly 0 Int Mono.lex
private abbrev P1 := MvPoly 1 Int Mono.lex
private abbrev P2 := MvPoly 2 Int Mono.lex

private def ux : P1 := X 0
private def x : P2 := X 0
private def y : P2 := X 1

def accepted {k : Nat} {order : Mono k → Mono k → Ordering}
    [IsMonomialOrder order] (f : MvPoly k Int order) : Bool :=
  match factor? f with
  | .ok answer => checkDecomp f answer.raw
  | .error stoppedAnswer => checkDecomp f stoppedAnswer.found.raw

/- All structural conventions are public successes, including zero and
   arity zero. -/
#guard
  match factor? (0 : P2) with
  | .ok answer => answer.raw.content == 0 && answer.raw.factors.isEmpty
  | .error _ => false

#guard
  match factor? (C 12 : P0) with
  | .ok answer => answer.raw.content == 12 && answer.raw.factors.isEmpty
  | .error _ => false

#guard
  let subject : P2 := C 6 * x ^ 2 * y
  match factor? subject with
  | .ok answer =>
      answer.raw.content == 6 && answer.raw.factors.length == 2 &&
        checkDecomp subject answer.raw
  | .error _ => false

/- Sign normalization and equality merging happen before final replay. -/
#guard
  let g := x + y + 1
  let D := normalizeDecomp 1 [⟨-g, 1⟩, ⟨g, 3⟩]
  D.content == -1 &&
    match D.factors with
    | [entry] => entry.factor == g && entry.multiplicity == 4
    | _ => false

/- Arity one runs through the empty-point EEZ route and returns the actual
   two factors, not a singleton fallback. -/
private def univariateRoute : Bool :=
  let subject := (ux + 1) * (ux + 2)
  match factor? subject with
  | .ok answer =>
      answer.raw.factors.length == 2 && checkDecomp subject answer.raw
  | .error _ => false

#guard univariateRoute

/- Squarefree multiplicities are transferred to the final entries and the
   merge pass leaves one copy of each normalized factor. -/
private def repeatedRoute : Bool :=
  let subject := (x + y + 1) ^ 3 * (x + 1)
  match factor? subject with
  | .ok answer =>
      answer.raw.factors.length == 2 &&
        answer.raw.factors.any (fun entry => entry.multiplicity == 3) &&
        checkDecomp subject answer.raw
  | .error _ => false

#guard repeatedRoute

/- Absent variables are dropped before the search: the factors found over
   the occurring variables are carried back, renormalized for the caller's
   order, and checked against the input. -/
private abbrev P4 := MvPoly 4 Int Mono.lex
private abbrev G4 := MvPoly 4 Int Mono.grlex

private def compressedRoute : Bool :=
  let a : P4 := X 1
  let b : P4 := X 3
  let subject := (a - b) * (a * b + 1) ^ 2 * (b + 2)
  match factor? subject with
  | .ok answer =>
      answer.raw.factors.length == 3 && checkDecomp subject answer.raw &&
        answer.raw.factors.all fun entry => entry.factor.vars ⊆ [1, 3]
  | .error _ => false

#guard compressedRoute

private def compressedOrder : Bool :=
  let a : G4 := X 0
  let b : G4 := X 2
  let subject := (a - b ^ 2) * (1 - a * b)
  match factor? subject with
  | .ok answer =>
      answer.raw.factors.length == 2 && checkDecomp subject answer.raw
  | .error _ => false

#guard compressedOrder

/- A zero point budget remains a point failure, carries an independently
   checked coarse decomposition, and does no shell work or RNG advancement. -/
private def noPoints : Config :=
  { Config.default with
    rand := Rand.ofSeed 91
    pointFuel := 0
    primePoints := 0 }

#guard
  let subject : P1 := ux ^ 2 + 1
  match factorWith noPoints subject with
  | .ok _ => false
  | .error stoppedAnswer =>
      (match stoppedAnswer.reason with
       | .point 0 none => true
       | _ => false) &&
        checkDecomp subject stoppedAnswer.found.raw &&
        stoppedAnswer.rand == noPoints.rand

private def noPrimeSupply : Config :=
  { Config.default with primeFuel := 0 }

/- Exhausting the per-point prime supply changes point and eventually
   reports `.point`; it is not mislabeled as subset recombination. -/
#guard
  let subject := (ux + 1) * (ux + 2)
  match factorWith noPrimeSupply subject with
  | .ok _ => false
  | .error stoppedAnswer =>
      match stoppedAnswer.reason with
      | .point _ _ => checkDecomp subject stoppedAnswer.found.raw
      | _ => false

private def oneOrigin : Config :=
  { Config.default with
    rand := Rand.ofSeed 73
    pointFuel := 1
    pointShell := 0
    primePoints := 0 }

/- The multiplicity-one component is degree one and needs no point; the later
   multiplicity-two component has the nonsquarefree image `x^2` and stops.
   The checked partial keeps the earlier factor and only leaves the stopped
   component coarse. -/
#guard
  let first := x + 1
  let later := x ^ 2 + y ^ 2
  let subject := first * later ^ 2
  match factorWith oneOrigin subject with
  | .ok _ => false
  | .error stoppedAnswer =>
      (match stoppedAnswer.reason with
       | .point _ (some .notSquarefree) => true
       | _ => false) &&
        stoppedAnswer.found.raw.factors.length == 2 &&
        stoppedAnswer.found.raw.factors.any (fun entry =>
          entry.factor == first && entry.multiplicity == 1) &&
        stoppedAnswer.found.raw.factors.any (fun entry =>
          entry.factor == later && entry.multiplicity == 2) &&
        checkDecomp subject stoppedAnswer.found.raw

/- A stopped search over the occurring variables carries back its reason,
   its generator state and its checked partial answer: the same subject in
   coordinates 1 and 3 of four stops exactly as it does in two. -/
#guard
  let a : P4 := X 1
  let b : P4 := X 3
  let wide := (a + 1) * (a ^ 2 + b ^ 2) ^ 2
  let narrow := (x + 1) * (x ^ 2 + y ^ 2) ^ 2
  match factorWith oneOrigin wide, factorWith oneOrigin narrow with
  | .error w, .error c =>
      (match (w.reason : Failure 4 Mono.lex) with
       | .point _ (some .notSquarefree) => true
       | _ => false) &&
        w.rand == c.rand &&
        w.found.raw.factors.map (·.multiplicity) ==
          c.found.raw.factors.map (·.multiplicity) &&
        w.found.raw.factors.all (fun entry => entry.factor.vars ⊆ [1, 3]) &&
        checkDecomp wide w.found.raw
  | _, _ => false

/- A monomial keeps the structural route at full arity. -/
#guard
  let subject : P4 := X 1 ^ 2 * X 3
  match factor? subject with
  | .ok answer =>
      answer.raw.factors.map (·.factor) == [X 1, X 3] &&
        checkDecomp subject answer.raw
  | .error _ => false

/- Regardless of bounded-search outcome, both arms expose only data tied to
   the original subject by `checkDecomp`. -/
#guard accepted ((C 2 * y * x + 1) * (C 3 * x + y))

/- Recombination: with the shells alone, every scouted image of this product
   of three irreducible quadratics has extra factors, so only grouped
   recombination assembles them; prime coordinates give exactly three
   images. -/
private def recombinationThree : P2 :=
  (x ^ 2 - (y ^ 3 - y) * x - 1) * (x ^ 2 - C 2 * (y ^ 2 - 4) * x - 4) *
    (x ^ 2 - C 3 * (y ^ 2 - 1) * x - 9)

#guard [Config.default, { Config.default with primePoints := 0 }].all fun cfg =>
  match factorWith cfg recombinationThree with
  | .ok (answer, _) =>
      answer.raw.factors.length == 3 && checkDecomp recombinationThree answer.raw
  | .error _ => false

/- An irreducible target none of whose small-point images is irreducible:
   the shell probes split into degrees `[4, 4]` and `[2, 1, 1, 4]` in `x₂`.
   A prime-coordinate image is irreducible, which settles the target
   without a recombination lift. -/
private def twoSplit : MvPoly 4 Int Mono.lex := MvPoly.ofTerms [
    (#v[0, 0, 0, 4], 16),
    (#v[0, 0, 0, 6], -8),
    (#v[0, 0, 0, 8], 1),
    (#v[0, 0, 2, 4], -32),
    (#v[0, 0, 2, 6], 4),
    (#v[0, 0, 4, 2], -40),
    (#v[0, 0, 4, 4], 6),
    (#v[0, 0, 6, 0], -16),
    (#v[0, 0, 6, 2], 4),
    (#v[0, 0, 8, 0], 1),
    (#v[0, 2, 2, 4], 16),
    (#v[0, 2, 4, 2], 32),
    (#v[0, 2, 6, 0], 16),
    (#v[1, 0, 1, 4], 32),
    (#v[1, 0, 1, 6], -8),
    (#v[1, 0, 3, 2], 32),
    (#v[1, 0, 3, 4], -24),
    (#v[1, 0, 5, 2], -24),
    (#v[1, 0, 7, 0], -8),
    (#v[2, 0, 2, 4], 16),
    (#v[2, 0, 4, 2], 32),
    (#v[2, 0, 6, 0], 16)]

#guard
  match factor? twoSplit with
  | .ok answer => answer.raw.factors.length == 1 && checkDecomp twoSplit answer.raw
  | .error _ => false

end Hex.MvFactor
