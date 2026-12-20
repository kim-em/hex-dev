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

private def usage := "hexgroebner_compute [--route f4|signature|auto] [--scheduling degree|sugar] [--dense-pivots true|false] [--binary-pivots true|false] [--delayed-reduction true|false] [--certified-exit true|false] [--work N] [--packed-bytes N] [--monomials N] [--pairs N] [--rounds N] [--matrix-entries N] [--matrix-rows N] [--batch-size N] [--batch-probe N] [--basis N] [--threads N] [--variables N] [--basis-nanos] input.json"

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
  | "--certified-exit"::value::rest, limits, timed => do
    let enabled ← match value with
      | "true" => pure true
      | "false" => pure false
      | _ => throw "--certified-exit expects true or false"
    parse rest { limits with certifiedExit := enabled } timed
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

/-- A response line: `text` and a newline. -/
private def line (text : String) : ByteArray := (text.push '\n').toUTF8

/-- Run `action` between two clock reads; `force` keeps the value observable. -/
@[noinline] private def time (action : Unit → α) (force : α → Nat) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let value := action ()
  let n := force value
  let stop ← IO.monoNanosNow
  if n == 0xFFFFFFFFFFFF then IO.println ""
  return (value, stop - start)

/-- The candidate response line. `metadata` is a fixed nonempty JSON object ending
in `}`; the numeric interchange basis is inserted there as its `basis` field by
`Native.Raw.encode`, which writes the bytes directly with no intermediate
string or tree. JSON object field order is not part of the interchange contract. -/
private def candidateLine (metadata : String) (polynomials : Array RawPolynomial) : ByteArray :=
  ((Native.Raw.encode ((metadata.dropEnd 1).toString ++ ",\"basis\":").toUTF8 polynomials).push
    '}'.toUInt8).push '\n'.toUInt8

/-- Write the candidate response for a state from `chargeCandidate`. `metadata`
is a fixed nonempty JSON object ending in `}`; the numeric interchange basis is
added as its `basis` field and `candidateNanos` as its last. Each basis member
is encoded straight from its packed form (`ResumeState.encodeMember`) and
written before the next, so neither interchange polynomials nor the whole basis
text are held. `candidateNanos` is `nanos` plus the time spent encoding the
members, excluding output. JSON object field order is not part of the
interchange contract. -/
private def emitCandidate (metadata : String) (nanos : Nat) (state : @& ResumeState) : IO Unit := do
  let out ← IO.getStdout
  out.write ((metadata.dropEnd 1).toString ++ ",\"basis\":[").toUTF8
  let mut nanos := nanos
  for i in [:state.checkpoint.basis.size] do
    let (bytes, elapsed) ← time (fun _ => state.encodeMember i) ByteArray.size
    nanos := nanos + elapsed
    out.write bytes
  out.write s!"],\"candidateNanos\":{nanos}}\n".toUTF8
  out.flush

/-- End the process with status 0 while `state` is still referenced. The
candidate response is already written and flushed; releasing the final basis,
monomial arena and caches object by object would only delay the exit.
`IO.Process.exit` does not return, and `state` is used after it, so no
reference count reaches zero first. -/
@[noinline] private def exitRetaining (state : @& ResumeState) : IO UInt32 := do
  let code : UInt32 ← IO.Process.exit 0
  return code + state.checkpoint.basis.size.toUInt32

/-- Write a response to standard output, without revalidating it as UTF-8. -/
private def emit (bytes : ByteArray) : IO Unit := do
  let out ← IO.getStdout
  out.write bytes
  out.flush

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
  -- `basisNanos` ends at the internal reduced basis; `candidateNanos` adds the
  -- decoding charges and the encoding of each basis member.
  let (basis, basisNanos) ← time (fun _ => match initialState context limits generators with
      | some state => resumeBasis limits state
      | none => .error (computeWith context limits generators))
    fun | .ok state => state.checkpoint.basis.size | .error _ => 0
  let (charged, chargeNanos) ← time (fun _ => match basis with
      | .ok state => chargeCandidate limits state
      | .error result => .error result)
    fun | .ok state => state.checkpoint.basis.size | .error _ => 0
  let metadata := fun (stats : Statistics) (scheduling : Scheduling) (randomState : UInt64) =>
    (Json.mkObj ([("kind",toJson "unchecked_candidate"),
      ("p",toJson context.field.modulus.toNat),("variables",toJson context.variables),
      ("order",toJson context.order.name),
      ("binaryPivots",toJson limits.binaryPivots),
      ("delayedReduction",toJson limits.delayedReduction),
      ("threads",toJson limits.threads),
      ("statistics",Driver.statistics stats)] ++
      (if basisTime then [("basisNanos",toJson basisNanos)] else []) ++ [
      ("scheduling",toJson (match scheduling with | .degree => "degree" | .sugar => "sugar")),
      ("batchSize",toJson limits.batchSize),("randomState",toJson randomState.toNat)])).compress
  let nanos := basisNanos + chargeNanos
  let response : Except (UInt32 × ByteArray) ResumeState := match charged with
    | .ok state => .ok state
    | .error (.candidate candidate stats) =>
      .error (0,candidateLine (((metadata stats candidate.scheduling candidate.randomState).dropEnd 1).toString ++
        s!",\"candidateNanos\":{nanos}}") candidate.polynomials)
    | .error (.invalid error stats) => .error (2,line (message "invalid_input" (reprStr error) stats).compress)
    | .error (.exhausted resource state) => .error (3,line (message "exhausted" (reprStr resource) state.workspace.statistics).compress)
    | .error (.representation error state) => .error (4,line (message "representation" (reprStr error) state.workspace.statistics).compress)
    | .error (.internal error stats) => .error (5,line (message "internal_error" (reprStr error) stats).compress)
  match response with
  | .error (code, bytes) =>
    emit bytes
    return code
  | .ok state =>
    emitCandidate (metadata state.workspace.statistics state.scheduling state.randomState) nanos state
    exitRetaining state

end Hex.Groebner.Driver
