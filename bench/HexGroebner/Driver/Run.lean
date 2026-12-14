/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Driver.Input

public section

open Lean

namespace Hex.Groebner.Driver

private def usage := "hexgroebner_compute [--route f4|signature|auto] [--scheduling degree|sugar] [--dense-pivots true|false] [--binary-pivots true|false] [--delayed-reduction true|false] [--work N] [--packed-bytes N] [--monomials N] [--pairs N] [--rounds N] [--matrix-entries N] [--matrix-rows N] [--batch-size N] [--batch-probe N] [--basis N] [--threads N] [--variables N] [--basis-nanos] input.json"

/-- The input filename, the limits and whether `--basis-nanos` was given. -/
private def parse : List String → Limits → Bool → Except String (String × Limits × Bool)
  | [filename], limits, timed =>
    if filename.startsWith "--" then .error usage else .ok (filename,limits,timed)
  | "--basis-nanos"::rest, limits, _ => parse rest limits true
  | "--scheduling"::value::rest, limits, timed => do
    let scheduling ← match value with
      | "degree" => pure Scheduling.degree
      | "sugar" => pure Scheduling.sugar
      | _ => throw s!"unknown scheduling strategy {value}; {usage}"
    parse rest { limits with scheduling } timed
  | "--route"::value::rest, limits, timed => do
    let route ← match value with
      | "f4" => pure Route.f4
      | "signature" => pure Route.signature
      | "auto" => pure Route.auto
      | _ => throw s!"unknown route {value}; {usage}"
    parse rest { limits with route } timed
  | "--delayed-reduction"::value::rest, limits, timed => do
    let enabled ← match value with
      | "true" => pure true
      | "false" => pure false
      | _ => throw "--delayed-reduction expects true or false"
    parse rest { limits with delayedReduction := enabled } timed
  | "--binary-pivots"::value::rest, limits, timed => do
    let enabled ← match value with
      | "true" => pure true
      | "false" => pure false
      | _ => throw "--binary-pivots expects true or false"
    parse rest { limits with binaryPivots := enabled } timed
  | "--dense-pivots"::value::rest, limits, timed => do
    let enabled ← match value with
      | "true" => pure true
      | "false" => pure false
      | _ => throw "--dense-pivots expects true or false"
    parse rest { limits with densePivots := enabled } timed
  | key::value::rest, limits, timed => do
    if !key.startsWith "--" then throw s!"options must precede the input filename; {usage}"
    let some amount := value.toNat? | throw s!"{key}: expected a natural number"
    let limits ← match key with
      | "--work" => pure {limits with work := amount}
      | "--packed-bytes" => pure {limits with packedBytes := amount}
      | "--monomials" => pure {limits with monomials := amount}
      | "--pairs" => pure {limits with pairs := amount}
      | "--rounds" => pure {limits with rounds := amount}
      | "--matrix-entries" => pure {limits with matrixEntries := amount}
      | "--matrix-rows" => pure {limits with matrixRows := amount}
      | "--batch-size" => pure {limits with batchSize := max 1 amount}
      | "--batch-probe" => pure {limits with batchProbe := amount}
      | "--basis" => pure {limits with basis := amount}
      | "--variables" => pure {limits with variables := amount}
      | "--threads" => pure {limits with threads := amount}
      | _ => throw s!"unknown option {key}; {usage}"
    parse rest limits timed
  | _, _, _ => .error usage

/-- The input filename and limits; `--basis-nanos` belongs to `hexgroebner_compute` alone. -/
private def options (args : List String) (limits : Limits) : Except String (String × Limits) := do
  let (filename,limits,timed) ← parse args limits false
  if timed then throw s!"unknown option --basis-nanos; {usage}"
  return (filename,limits)

private def message (kind text : String) (stats : Statistics := {}) : Json :=
  Json.mkObj [("kind",toJson kind),("message",toJson text),("statistics",Driver.statistics stats)]

/-- Decimal digits of `n`, most significant first. -/
private def pushNat (out : ByteArray) (n : Nat) : ByteArray :=
  if h : n < 10 then out.push (48 + n).toUInt8 else (pushNat out (n / 10)).push (48 + n % 10).toUInt8
termination_by n
decreasing_by omega

/-- Write the numeric interchange basis directly into an owned byte buffer.
Only fixed ASCII JSON punctuation and natural numbers occur here; the metadata
still uses Lean's JSON encoder. This avoids an intermediate tree for every
exponent and the per-character UTF-8 encoding of `String.push`. -/
private def appendBasis (out : String) (polynomials : Array RawPolynomial) : String := Id.run do
  let mut out := out.toUTF8.push '['.toUInt8
  for i in [:polynomials.size] do
    if i != 0 then out := out.push ','.toUInt8
    out := out.push '['.toUInt8
    let polynomial := polynomials[i]!
    for j in [:polynomial.size] do
      if j != 0 then out := out.push ','.toUInt8
      out := (out.push '['.toUInt8).push '['.toUInt8
      let term := polynomial[j]!
      for k in [:term.exponents.size] do
        if k != 0 then out := out.push ','.toUInt8
        out := pushNat out term.exponents[k]!
      out := (out.push ']'.toUInt8).push ','.toUInt8
      out := pushNat out term.coefficient.toNat
      out := out.push ']'.toUInt8
    out := out.push ']'.toUInt8
  return String.fromUTF8! (out.push ']'.toUInt8)

/-- Run `action` between two clock reads; `force` keeps the value observable. -/
@[noinline] private def time (action : Unit → α) (force : α → Nat) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let value := action ()
  let n := force value
  let stop ← IO.monoNanosNow
  if n == 0xFFFFFFFFFFFF then IO.println ""
  return (value, stop - start)

/-- This tool only produces unchecked candidates. It never promotes an output
to a checked basis, elaborates Lean source or invokes the interpreter. -/
def run (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  -- `--basis-nanos` adds the time to the internal reduced basis to the output.
  let .ok (filename,limits,basisTime) := parse args {} false | do
    let .error error := parse args {} false | return 2
    IO.println (message "invalid_input" error).compress
    return 2
  let raw ← try IO.FS.readFile filename catch e =>
    IO.println (message "invalid_input" e.toString).compress
    return 2
  let parsed := Json.parse raw >>= Driver.parseInput
  let .ok (context,generators) := parsed | do
    let .error error := parsed | return 2
    IO.println (message "invalid_input" error).compress
    return 2
  -- `basisNanos` ends at the internal reduced basis, `candidateNanos` after
  -- its conversion to the interchange format.
  let (basis, basisNanos) ← time (fun _ => match initialState context limits generators with
      | some state => resumeBasis limits state
      | none => .error (computeWith context limits generators))
    fun | .ok state => state.checkpoint.basis.size | .error _ => 0
  let (result, decodeNanos) ← time (fun _ => match basis with
      | .ok state => decodeCandidate limits state
      | .error result => result)
    fun | .candidate c _ => c.polynomials.size | _ => 0
  let response ← match result with
    | .candidate candidate stats => do
      let order := context.order.name
      let metadata := (Json.mkObj ([("kind",toJson "unchecked_candidate"),
        ("p",toJson context.field.modulus.toNat),("variables",toJson context.variables),
        ("order",toJson order),
        ("binaryPivots",toJson limits.binaryPivots),
        ("delayedReduction",toJson limits.delayedReduction),
        ("threads",toJson limits.threads),
        ("statistics",Driver.statistics stats),("candidateNanos",toJson (basisNanos + decodeNanos))] ++
        (if basisTime then [("basisNanos",toJson basisNanos)] else []) ++ [
        ("scheduling",toJson (match candidate.scheduling with | .degree => "degree" | .sugar => "sugar")),
        ("batchSize",toJson candidate.batchSize),("randomState",toJson candidate.randomState.toNat)])).compress
      -- This fixed nonempty JSON object ends in `}`; insert the numeric basis there.
      -- JSON object field order is not part of the interchange contract.
      let output := appendBasis (metadata.dropEnd 1 |>.toString |>.append ",\"basis\":") candidate.polynomials
      pure (0,output.push '}')
    | .invalid error stats => pure (2,(message "invalid_input" (reprStr error) stats).compress)
    | .exhausted resource state => pure (3,(message "exhausted" (reprStr resource) state.workspace.statistics).compress)
    | .representation error state => pure (4,(message "representation" (reprStr error) state.workspace.statistics).compress)
    | .internal error stats => pure (5,(message "internal_error" (reprStr error) stats).compress)
  IO.println response.2
  return response.1

end Hex.Groebner.Driver
