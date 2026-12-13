/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module
public meta import HexPrimality
public import HexPrimality

public section

open Lean Hex.PrimalityTactic

/-! Validation and dispatch of the optional proof-producing `primality?`
boundary, with a stand-in registration under the fixed discovery name. -/

-- HexPrimality alone has no registration.
run_cmd Lean.Elab.Command.liftTermElabM do
  unless (← suggestionExtensions).isEmpty do
    throwError "unexpected suggestion registration"

namespace SuggestionFixtures
meta def wrongType : Nat := 0
meta def wrongVersion : SuggestionExtension := ⟨2, `missing, 0⟩
meta def missingProducer : SuggestionExtension := ⟨1, `SuggestionFixtures.missing, 0⟩
def wrongProducer : Nat := 0
meta def wrongProducerType : SuggestionExtension := ⟨1, ``wrongProducer, 0⟩
end SuggestionFixtures

/--
error: primality?: suggestion extension SuggestionFixtures.wrongType has unexpected type
  Nat
-/
#guard_msgs in
run_cmd Lean.Elab.Command.liftTermElabM do
  let _ ← suggestionExtension? `SuggestionFixtures.wrongType

/--
error: primality?: suggestion extension SuggestionFixtures.wrongVersion uses ABI version 2; expected 1
-/
#guard_msgs in
run_cmd Lean.Elab.Command.liftTermElabM do
  let _ ← suggestionExtension? `SuggestionFixtures.wrongVersion

/--
error: primality?: suggestion extension SuggestionFixtures.missingProducer names missing producer SuggestionFixtures.missing
-/
#guard_msgs in
run_cmd Lean.Elab.Command.liftTermElabM do
  let _ ← suggestionExtension? `SuggestionFixtures.missingProducer

/--
error: primality?: producer SuggestionFixtures.wrongProducer from suggestion extension SuggestionFixtures.wrongProducerType has unexpected type
  Nat
-/
#guard_msgs in
run_cmd Lean.Elab.Command.liftTermElabM do
  let _ ← suggestionExtension? `SuggestionFixtures.wrongProducerType

set_option hygiene false in
/-- A stand-in producer whose answer depends on the subject. -/
meta def SuggestionFixtures.producer : SuggestionProducer := fun r => do
  match r.subject with
  -- Construction succeeds at this size, so it must never be consulted.
  | 1000003 => throwError "stand-in producer consulted after a construction success"
  -- A composite above the early threshold must never be offered.
  | 147573952589676412927 => throwError "stand-in producer consulted for a composite"
  | 618970019642690137449562111 =>
      let (result, _) ← construct r.subject Hex.Nat.constructionBudget
      let .ok success := result | throwError "stand-in construction failed"
      let literal ← certificateSyntax success.cert.raw
      return .proposed (← `(tactic|
        (exact Hex.Nat.prime_of_checkPrimeAt (c := $literal) (by decide +kernel))))
  | 162259276829213363391578010288127 => return .proposed (← `(tactic| skip))
  | 170141183460469231731687303715884105727 => return .proposed (← `(tactic| sorry))
  | 89141295806827968289 => return .proposed (← `(tactic|
      exact Hex.Nat.prime_of_checkPrimeAt (c := .small 2) (by decide +kernel)))
  | 2305843009213693951 => return .exhausted "stand-in exhaustion"
  | _ => return .declined s!"early {r.early}, attempts {r.constructionAttempts} of \
      {r.constructionLimit}, unresolved {r.unresolved}, predicate {r.predicate}"

namespace Hex.ECPP.Auto
meta def suggestionExtension : SuggestionExtension := ⟨1, ``SuggestionFixtures.producer, 64⟩
end Hex.ECPP.Auto

-- Successful construction below the early threshold does not consult it.
/--
info: Try this:
  [apply] exact
    Hex.Nat.prime_of_checkPrimeAt (c :=
      Hex.Nat.PrimeCert.pock 1000003 [(2, 0, Hex.Nat.PrimeCert.pock 166667 [(2, 0, Hex.Nat.PrimeCert.small 499)])])
      (by decide +kernel)
-/
#guard_msgs in
example : Hex.Nat.Prime 1000003 := by primality?

-- Above the threshold the registration is consulted first; its exact
-- proposal is elaborated, kernel-checked and suggested.
/--
info: Try this:
  [apply] (exact
      Hex.Nat.prime_of_checkPrimeAt (c :=
        Hex.Nat.PrimeCert.pock3 618970019642690137449562111 573003473 235699256 573003471
          [(3, 0, Hex.Nat.PrimeCert.small 2), (3, 0, Hex.Nat.PrimeCert.small 397), (3, 0, Hex.Nat.PrimeCert.small 683),
            (3, 0, Hex.Nat.PrimeCert.small 2113)])
        (by decide +kernel))
-/
#guard_msgs in
example : Hex.Nat.Prime 618970019642690137449562111 := by primality?

/--
info: Try this:
  [apply] (exact
      Hex.Nat.prime_of_checkPrimeAt (c :=
        Hex.Nat.PrimeCert.pock3 618970019642690137449562111 573003473 235699256 573003471
          [(3, 0, Hex.Nat.PrimeCert.small 2), (3, 0, Hex.Nat.PrimeCert.small 397), (3, 0, Hex.Nat.PrimeCert.small 683),
            (3, 0, Hex.Nat.PrimeCert.small 2113)])
        (by decide +kernel))
-/
#guard_msgs in
example : Hex.Nat.Prime 618970019642690137449562111 := by
  primality? (pMinusOneStage2 := true)

-- A composite verdict never consults it.
/-- error: primality?: 147573952589676412927 is not prime -/
#guard_msgs in
example : Hex.Nat.Prime 147573952589676412927 := by primality?

-- A zero allowance, an explicit provider and a supplied certificate never consult it.
/--
error: primality?: certificate construction for 618970019642690137449562111 exhausted after 0 attempts (seed 618970019642690137449562111; maximum 521 bits, recursive depth 32, total attempts 0, factor fuel 1024, p-minus-one bounds [64, 512, 4096, 32768, 262144, 524288] at bases [2, 3], 2 rho restarts with 32768 steps, ECM bounds [] and 0 curves, witness bases [2, 3, 5, 7, 11, 13, 17] then 32 random candidates, at most 32 factors and 4096 subsets, sieve bound at most 64); unresolved obligation 618970019642690137449562111
-/
#guard_msgs in
example : Hex.Nat.Prime 618970019642690137449562111 := by primality? (maxAttempts := 0)

/--
info: Try this:
  [apply] exact
    Hex.Nat.prime_of_checkPrimeAt (c :=
      Hex.Nat.PrimeCert.pock3 618970019642690137449562111 573003473 235699256 573003471
        [(3, 0, Hex.Nat.PrimeCert.small 2), (3, 0, Hex.Nat.PrimeCert.small 397), (3, 0, Hex.Nat.PrimeCert.small 683),
          (3, 0, Hex.Nat.PrimeCert.small 2113)])
      (by decide +kernel)
-/
#guard_msgs in
example : Hex.Nat.Prime 618970019642690137449562111 := by
  primality? (factor := Hex.Nat.Construction.factorSearch)

-- A decline before construction is reported when construction then exhausts.
/--
error: primality?: certificate construction for 33085329918206668327 exhausted after 1 attempts (seed 33085329918206668327; maximum 521 bits, recursive depth 32, total attempts 1, factor fuel 1024, p-minus-one bounds [64, 512, 4096, 32768, 262144, 524288] at bases [2, 3], 2 rho restarts with 32768 steps, ECM bounds [] and 0 curves, witness bases [2, 3, 5, 7, 11, 13, 17] then 32 random candidates, at most 32 factors and 4096 subsets, sieve bound at most 64); unresolved obligation 33085329918206668327; SuggestionFixtures.producer declined: early true, attempts 0 of 1, unresolved 33085329918206668327, predicate Hex.Nat.Prime
-/
#guard_msgs in
example : Hex.Nat.Prime 33085329918206668327 := by primality? (maxAttempts := 1)

-- Below the threshold it is consulted once, after construction exhausts.
/--
error: primality?: certificate construction for 2305843009213693951 exhausted after 1 attempts (seed 2305843009213693951; maximum 521 bits, recursive depth 32, total attempts 1, factor fuel 1024, p-minus-one bounds [64, 512, 4096, 32768, 262144, 524288] at bases [2, 3], 2 rho restarts with 32768 steps, ECM bounds [] and 0 curves, witness bases [2, 3, 5, 7, 11, 13, 17] then 32 random candidates, at most 32 factors and 4096 subsets, sieve bound at most 64); unresolved obligation 2305843009213693951; SuggestionFixtures.producer exhausted: stand-in exhaustion
-/
#guard_msgs in
example : Hex.Nat.Prime 2305843009213693951 := by primality? (maxAttempts := 1)

/--
error: primality?: certificate construction for 1000000007 exhausted after 1 attempts (seed 1000000007; maximum 521 bits, recursive depth 32, total attempts 1, factor fuel 1024, p-minus-one bounds [64, 512, 4096, 32768, 262144, 524288] at bases [2, 3], 2 rho restarts with 32768 steps, ECM bounds [] and 0 curves, witness bases [2, 3, 5, 7, 11, 13, 17] then 32 random candidates, at most 32 factors and 4096 subsets, sieve bound at most 64); unresolved obligation 500000003; SuggestionFixtures.producer declined: early false, attempts 1 of 1, unresolved 500000003, predicate Hex.Nat.Prime
-/
#guard_msgs in
example : Hex.Nat.Prime 1000000007 := by primality? (maxAttempts := 1)

-- Rejected proposals abort with their phase.
/-- error: primality?: proposed replacement left 1 goals -/
#guard_msgs in
example : Hex.Nat.Prime 162259276829213363391578010288127 := by primality?

/-- error: primality?: proposed replacement contains an unfinished proof -/
#guard_msgs in
example : Hex.Nat.Prime 170141183460469231731687303715884105727 := by primality?

/--
error: primality?: proposed replacement failed to elaborate: Tactic `decide` proved that the proposition
  ((Hex.Nat.PrimeCert.small 2).subject == 89141295806827968289 && Hex.Nat.checkPrime (Hex.Nat.PrimeCert.small 2)) = true
is false
-/
#guard_msgs in
example : Hex.Nat.Prime 89141295806827968289 := by primality?
