/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner
import HexGroebner.F4Fixtures

/-!
Oracle: none (core); plain deterministic F4 is the reference. The corpus,
fixture and Singular comparisons run through `scripts/bench/groebner_signature_check.py`.
Mode: always.
Covered operations: signature-based F4 with handover disabled, route dispatch
and rejection, budgets, exhaustion and resumption.
Covered properties: the complete reduced basis equals plain F4's on every F4
fixture in degree reverse lexicographic order over three primes, with and without
a batch cap, and on cyclic-5; signature runs produce new labelled elements and
exercise the syzygy, coprime, singular-pair, 1-singular, rewrite,
duplicate-row, signature-bound and zero-reduction paths; the indexed generators
are in increasing leading-monomial order; a batch cap counts distinct
signatures; every
exhausted checkpoint resumes to the same basis and counters, keeps its route,
batch cap and pending signatures, rejects a different route, and enforces a
smaller basis allowance on its labelled basis.
Covered edge cases: empty and zero inputs, unit ideals, duplicate and nonmonic
generators, inhomogeneous and positive-dimensional systems, characteristic two
and lexicographic order (rejected), the largest supported prime.
-/

namespace Hex.Groebner.SignatureConformance

private def prime7 : PrimeField := ⟨7, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩
private def prime32003 : PrimeField := ⟨32003, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩
private def prime31 : PrimeField := ⟨2147483647, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩
private def prime2 : PrimeField := ⟨2, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩

private def basis (result : ComputeResult) : Option (Array RawPolynomial × Statistics) :=
  match result with
  | .candidate c s => some (c.polynomials, s)
  | _ => none

/-- Signature and plain F4 reduced bases agree on every fixture, with the default
and a unit batch cap. Returns whether some run grew the labelled basis, and the
summed criteria counters. -/
private def survey : Option (Bool × SignatureStatistics) := Id.run do
  let mut total : SignatureStatistics := {}
  let mut grown := false
  for field in [prime7, prime32003, prime31] do
    for c in F4Fixtures.cases field do
      let context : Context := ⟨field, c.variables, .grevlex⟩
      let some (plain, _) := basis (computeWith context {} c.generators) | return none
      for batchSize in [1024, 1] do
        let some (signature, stats) :=
          basis (computeWith context { route := .signature, batchSize } c.generators) | return none
        if signature != plain || stats.route != .signature then return none
        let s := stats.signature
        grown := grown || s.elements > c.generators.size
        total := { total with
          singularPairs := total.singularPairs + s.singularPairs
          coprimePairs := total.coprimePairs + s.coprimePairs
          syzygyPairs := total.syzygyPairs + s.syzygyPairs
          rewritten := total.rewritten + s.rewritten
          singular := total.singular + s.singular
          zeroReductions := total.zeroReductions + s.zeroReductions
          syzygySignatures := total.syzygySignatures + s.syzygySignatures }
  return some (grown, total)

/-- The fixtures exercise new elements and the criteria other than the
1-singular rule, which `cyclicFive` covers. -/
private def fixtures : Bool := match survey with
  | some (grown, total) => grown && total.coprimePairs > 0 && total.syzygyPairs > 0 &&
      total.zeroReductions > 0 && total.singularPairs > 0 && total.rewritten > 0 &&
      total.syzygySignatures > 0
  | none => false

#guard fixtures

/-- Characteristic two and orders other than degree reverse lexicographic reject
the route explicitly, before any work. -/
private def rejects : Bool := Id.run do
  let some c := (F4Fixtures.cases prime7)[4]? | return false
  for context in [(⟨prime2, c.variables, .grevlex⟩ : Context), ⟨prime7, c.variables, .lex⟩,
      ⟨prime7, c.variables, .grlex⟩] do
    match computeWith context { route := .signature } c.generators with
    | .invalid .route s => if s.work != 0 || s.route != .signature then return false
    | _ => return false
  return true

#guard rejects

/-- The indexed generators take increasing leading monomials: of `x² + 1, x`
the generator `x` is `f₀`. -/
private def increasing : Bool :=
  let context : Context := ⟨prime7, 1, .grevlex⟩
  match computeWith context { route := .signature, rounds := 0 }
      #[#[⟨#[2], 1⟩, ⟨#[0], 1⟩], #[⟨#[1], 1⟩]] with
  | .exhausted .rounds state =>
    state.signature.state.basis.map (·.polynomial.size) == #[1, 2]
  | .candidate _ _ => true
  | _ => false

#guard increasing

/-- A batch cap counts distinct signatures: the pending copies of a selected
signature are consumed together, whatever the cap. On `x²y, x²z, xyz + 1` two
pairs request one signature. -/
private def copies : Option (SignatureStatistics × SignatureStatistics) :=
  let context : Context := ⟨prime7, 3, .grevlex⟩
  let generators : Array RawPolynomial :=
    #[#[⟨#[2, 1, 0], 1⟩], #[⟨#[2, 0, 1], 1⟩], #[⟨#[1, 1, 1], 1⟩, ⟨#[0, 0, 0], 1⟩]]
  match basis (computeWith context { route := .signature, batchSize := 1 } generators),
      basis (computeWith context { route := .signature, batchSize := 10 } generators) with
  | some (a, s), some (b, t) => if a == b then some (s.signature, t.signature) else none
  | _, _ => none

#guard match copies with
  | some (s, t) => s.rewritten > 0 && t.rewritten > 0
  | none => false

/-- Cyclic-`n`: the elementary symmetric functions of `n` cyclically adjacent
products, with the product of all variables minus one. -/
private def cyclic (n : Nat) : Array RawPolynomial :=
  (Array.range n).map fun k =>
    let terms := (Array.range n).map fun i =>
      (⟨(Array.range n).map fun v => if (v + n - i) % n ≤ k then 1 else 0, 1⟩ : RawTerm)
    if k + 1 == n then #[terms[0]!, ⟨Array.replicate n 0, 32002⟩] else terms

/-- On cyclic-5 the signature basis equals plain F4's, with and without a batch
cap, and the run exercises the 1-singular rule, duplicate rows and the
signature bound on reducer rows. -/
private def cyclicFive : Bool :=
  let context : Context := ⟨prime32003, 5, .grevlex⟩
  match basis (computeWith context {} (cyclic 5)),
      basis (computeWith context { route := .signature } (cyclic 5)),
      basis (computeWith context { route := .signature, batchSize := 1 } (cyclic 5)) with
  | some (plain, _), some (a, s), some (b, _) =>
    a == plain && b == plain && s.signature.singular > 0 && s.signature.duplicates > 0 &&
      s.signature.droppedReducers > 0
  | _, _, _ => false

#guard cyclicFive

private def katsura : Option F4Fixtures.Case := (F4Fixtures.cases prime32003).find? (·.name == "katsura-2")

/-- Every work and round budget either completes or exhausts at an atomic
checkpoint. Resuming that checkpoint completes with the reference basis and gives
the same counters as a control resumption, whatever batch cap the resuming
limits name. Resuming with the plain route is `ComputeError.route`, and an
allowance below the labelled basis size exhausts. Some exhausted checkpoints
hold pending signatures between rounds. -/
private def resumes : Bool := Id.run do
  let some c := katsura | return false
  let context : Context := ⟨prime32003, c.variables, .grevlex⟩
  let limits : Limits := { route := .signature }
  let some (expected, total) := basis (computeWith context limits c.generators) | return false
  if total.rounds < 2 then return false
  let mut pending := false
  let mut cases : Array Limits := #[]
  for work in [:total.work / 97 + 2] do cases := cases.push { limits with work := work * 97 }
  for rounds in [:total.rounds + 1] do cases := cases.push { limits with rounds }
  for pairs in [:total.pairs + 1] do cases := cases.push { limits with pairs }
  for basisSize in [:total.signature.elements + 1] do cases := cases.push { limits with basis := basisSize }
  for bounded in cases do
    match computeWith context bounded c.generators with
    | .candidate actual _ => if actual.polynomials != expected then return false
    | .exhausted _ state =>
      if state.route != .signature then return false
      pending := pending || (state.signature.phase == .rounds && !state.signature.state.pending.isEmpty)
      let .candidate control previous := resumeWith limits state | return false
      -- The batch cap is sealed with the labelled phase.
      let .candidate actual statistics := resumeWith { limits with batchSize := 1 } state | return false
      if control.polynomials != expected || actual.polynomials != expected ||
          statistics != previous || statistics.route != .signature then return false
      let .invalid .route _ := resumeWith { limits with route := .f4 } state | return false
      let live := state.signature.state.basis.size
      if live > 0 then
        let .exhausted .basis _ := resumeWith { limits with basis := live - 1 } state | return false
    | _ => return false
  return pending

#guard resumes

end Hex.Groebner.SignatureConformance
