/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexGroebner.Driver.Input
import HexGroebner.TraceBasis

open Lean Hex.Groebner

/-! Trace-reuse timing driver. A trace is learned on the first input outside
the timed region. `fresh`/`apply` time unchecked candidate production by
deterministic F4 or by applying the trace; `checked`/`reuse` time
`Checked.basisWith` and the checked `Trace.basisWith`. Learning time is
reported separately. An optional route (`f4`, the default, `signature` or
`auto`) selects the route traces are learned on and `fresh` computes on. -/

private def usage := "hexgroebner_reuse fresh|apply|checked|reuse learn.json input.json [f4|signature|auto]"

private def canonical (p : Nat) (raw : RawPolynomial) : Certificate.Polynomial :=
  raw.foldl (fun f term => if term.coefficient == 0 then f else
    Hex.MvPoly.Kernel.addMod p f [(term.exponents.toList,term.coefficient.toNat)]) []

private def read (file : String) : IO (Context × Array RawPolynomial) := do
  match Json.parse (← IO.FS.readFile file) >>= Driver.parseInput with
  | .ok value => pure value
  | .error e => throw (IO.userError e)

def main (args : List String) : IO UInt32 := do
  let (arm,learnFile,file,route) ← match args with
    | [arm,learnFile,file] => pure (arm,learnFile,file,Route.f4)
    | [arm,learnFile,file,"f4"] => pure (arm,learnFile,file,Route.f4)
    | [arm,learnFile,file,"signature"] => pure (arm,learnFile,file,Route.signature)
    | [arm,learnFile,file,"auto"] => pure (arm,learnFile,file,Route.auto)
    | _ => IO.println usage; return 2
  let (learnContext,learnRaw) ← read learnFile
  let (context,raw) ← read file
  let limits : Limits := { work := 2^62, packedBytes := 2^40, matrixEntries := 2^40, route }
  let limits := { limits with matrixRows := 2^40, monomials := 2^30, pairs := 2^40 }
  let certificate : Certificate.Budget := { work := 2^62, allocatedBytes := 2^40, allocatedTerms := 2^40 }
  let certificate := { certificate with steps := 2^40, nodes := 2^40, pairs := 2^40 }
  let budget : Producer.Budget := { computation := limits, certificate }
  let learnStart ← IO.monoNanosNow
  let learned := Trace.learnWith learnContext limits learnRaw
  let .learned trace _ learnStatistics := learned | IO.println "learning failed"; return 1
  let learnStop ← IO.monoNanosNow
  let generators := raw.map (canonical context.field.modulus.toNat)
  let start ← IO.monoNanosNow
  let (kind,size,work,route) ← match arm with
    | "fresh" => match computeWith context limits raw with
      | .candidate value statistics => pure ("unchecked",value.polynomials.size,statistics.work,"fresh")
      | _ => pure ("failure",0,0,"")
    | "apply" => match Trace.applyWith trace context limits raw with
      | .candidate value statistics => pure ("unchecked",value.polynomials.size,statistics.work,"applied")
      | .mismatch reason statistics => pure ("mismatch",0,statistics.work,reprStr reason)
      | _ => pure ("failure",0,0,"")
    | "checked" => match Checked.basisWith context budget generators with
      | .success basis usage => pure ("checked",basis.value.polynomials.size,usage.work,"deterministic")
      | _ => pure ("failure",0,0,"")
    | "reuse" => match Trace.basisWith trace context budget generators with
      | .success basis route usage _ =>
        pure ("checked",basis.value.polynomials.size,usage.work,
          match route with | .applied => "applied" | .deterministic => "deterministic")
      | _ => pure ("failure",0,0,"")
    | _ => IO.println usage; return 2
  let stop ← IO.monoNanosNow
  let (rounds,rows,zeros) := trace.shape
  IO.println (Json.mkObj [("arm",toJson arm),("kind",toJson kind),("nanos",toJson (stop-start)),
    ("basis",toJson size),("work",toJson work),("route",toJson route),
    ("learnNanos",toJson (learnStop-learnStart)),("learnWork",toJson learnStatistics.work),
    ("rounds",toJson rounds),("rows",toJson rows),("zeroRows",toJson zeros),
    ("labelled",toJson trace.signature),("traceBytes",toJson trace.bytes),
    ("arenaBytes",toJson trace.table.bytes),
    ("p",toJson context.field.modulus.toNat)]).compress
  return if kind == "failure" then 1 else 0
