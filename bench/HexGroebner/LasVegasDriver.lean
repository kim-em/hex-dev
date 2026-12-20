/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Driver.Input
public import HexGroebner.LasVegas

public section

open Lean Hex.Groebner

/-! Checked-basis timing driver. Each arm returns only accepted receipts:
`checked` is deterministic `Checked.basisWith`; `lasvegas` is the sampled
Las Vegas route, whose certification stops the traced run once the candidate's
leading monomials are reached; `unguided` runs the same sampled candidate and
then a complete traced deterministic checked run, the certification cost of an
explicit candidate without that stop. Timings include canonical conversion,
candidate production, certificate generation and replay. `tracedWork` is the
cumulative work counter at the end of the accepting traced run, so on the
`lasvegas` arm it also includes sampled production and conversion. -/

private def usage := "hexgroebner_lasvegas checked|lasvegas|unguided [--seed N] [--block-rows N] [--zero-tests N] input.json"

private def canonical (p : Nat) (raw : RawPolynomial) : Certificate.Polynomial :=
  raw.foldl (fun f term => if term.coefficient == 0 then f else
    Hex.MvPoly.Kernel.addMod p f [(term.exponents.toList,term.coefficient.toNat)]) []

private partial def parse : List String → Nat → LasVegas.Config → Except String (Nat × LasVegas.Config × String)
  | [file],seed,config => .ok (seed,config,file)
  | "--seed"::v::rest,_,config => do parse rest (← v.toNat?.elim (.error "--seed") .ok) config
  | "--block-rows"::v::rest,seed,config => do
    parse rest seed { config with sampling.blockRows := ← v.toNat?.elim (.error "--block-rows") .ok }
  | "--zero-tests"::v::rest,seed,config => do
    parse rest seed { config with sampling.zeroTests := ← v.toNat?.elim (.error "--zero-tests") .ok }
  | _,_,_ => .error usage

def main (args : List String) : IO UInt32 := do
  let arm :: rest := args | IO.println usage; return 2
  let .ok (seed,config,file) := parse rest 0 {} | IO.println usage; return 2
  let .ok (context,raw) := Json.parse (← IO.FS.readFile file) >>= Driver.parseInput
    | IO.println "invalid input"; return 2
  let computation : Limits := { work := 2^62, packedBytes := 2^40, matrixEntries := 2^40 }
  let computation := { computation with matrixRows := 2^40, monomials := 2^30, pairs := 2^40 }
  let certificate : Certificate.Budget := { work := 2^62, allocatedBytes := 2^40, allocatedTerms := 2^40 }
  let certificate := { certificate with steps := 2^40, nodes := 2^40, pairs := 2^40 }
  let budget : Producer.Budget := { computation, certificate }
  let generators := raw.map (canonical context.field.modulus.toNat)
  let start ← IO.monoNanosNow
  let (kind,size,work,route,attempts,rejections,traced) ← match arm with
    | "checked" => match Checked.basisWith context budget generators with
      | .success basis usage =>
        pure ("success",basis.value.polynomials.size,usage.work,"deterministic",0,0,basis.history.statistics.work)
      | _ => pure ("failure",0,0,"",0,0,0)
    | "lasvegas" => match LasVegas.basisWith context budget generators (Hex.Rand.ofSeed seed) config with
      | .success basis route usage statistics _ =>
        pure ("success",basis.value.polynomials.size,usage.work,
          (match route with | .sampled k => s!"sampled-{k}" | .deterministic => "deterministic"),
          statistics.attempts,statistics.rejections,basis.history.statistics.work)
      | _ => pure ("failure",0,0,"",0,0,0)
    | "unguided" =>
      let limits := budget.computation
      let sampled := Sampled.computeWith context limits raw (Hex.Rand.ofSeed seed) config.sampling
      match sampled, Checked.basisWith context budget generators with
      | .candidate candidate statistics _, .success basis usage =>
        let same := candidate.polynomials.map (canonical context.field.modulus.toNat) == basis.value.polynomials
        pure ("success",basis.value.polynomials.size,usage.work+statistics.work,
          if same then "sampled-0" else "deterministic",1,if same then 0 else 1,basis.history.statistics.work)
      | _, _ => pure ("failure",0,0,"",0,0,0)
    | _ => IO.println usage; return 2
  let stop ← IO.monoNanosNow
  IO.println (Json.mkObj [("arm",toJson arm),("kind",toJson kind),("nanos",toJson (stop-start)),
    ("basis",toJson size),("work",toJson work),("route",toJson route),("attempts",toJson attempts),
    ("rejections",toJson rejections),("tracedWork",toJson traced),("p",toJson context.field.modulus.toNat)]).compress
  return if kind == "success" then 0 else 1
