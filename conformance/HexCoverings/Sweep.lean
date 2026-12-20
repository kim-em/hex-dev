/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoveringsTheory

public section

/-!
One instance of the `nra` coverage sweep (`scripts/bench/coverings_sweep.py`).

The argument is a file holding Lean propositions over `ℝ`, one per line (the
cases of one instance). Each proposition is elaborated, independently, as
`theorem sweepGoal : P := by nra`, and its outcome is printed as one JSON line
as soon as it is known:

* `proved`: `nra` closed the goal;
* `counterexample`: `nra` reported the goal false from a search model;
* `declined`: `nra` (or the reifier) gave up, with its message as `reason`.

With `HEX_SWEEP_LAPLACE=1` in the environment each goal is elaborated under
`trace.nra.laplace`, and its informational messages (the estimated kernel Laplace work, and for
a Collins certificate why McCallum's projection did not cover it) are recorded as `laplace`.

`elab_ns` is the wall time of elaborating the theorem, including the search,
certificate export and the kernel check of the declaration. For a proved goal,
`kernel_ns` is the kernel time of checking every theorem the goal added
again, under fresh names. A wall-clock timeout is the driver's responsibility.
-/

open Lean Elab

namespace Hex.Coverings.Sweep

/-- Kernel nanoseconds to check `info` again under a fresh name. -/
def recheck (env : Environment) (info : TheoremVal) (index : Nat) : IO Nat := do
  let decl := Declaration.thmDecl { info with name := Name.mkSimple s!"__sweep{index}" }
  let t0 ← IO.monoNanosNow
  match env.addDeclCore 0 (100000 : Nat).toUSize decl none (doCheck := true) with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"kernel rejected {info.name}: {← (e.toMessageData {}).toString}"
  let t1 ← IO.monoNanosNow
  return t1 - t0

/-- Theorems of `env` not in `base`. -/
def added (base env : Environment) : List TheoremVal :=
  env.constants.map₂.foldl (fun acc n c => match c with
    | .thmInfo v => if base.contains n then acc else v :: acc
    | _ => acc) [] |>.reverse

/-- The outcome named by an `nra` error message. -/
def classify (msg : String) : String :=
  if (msg.splitOn "the goal is false; the search found a counterexample").length > 1 then
    "counterexample"
  else "declined"

unsafe def run (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "usage: hexcoverings_sweep <proposition file>"
  let props := ((← IO.FS.readFile path).splitOn "\n").filter (·.trimAscii.toString ≠ "")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `HexCoveringsTheory }] {} (loadExts := true)
  let out ← IO.getStdout
  let laplace := (← IO.getEnv "HEX_SWEEP_LAPLACE") == some "1"
  for prop in props do
    let src := s!"open Classical in\nset_option maxHeartbeats 0 in\n" ++
      (if laplace then "set_option trace.nra.laplace true in\n" else "") ++
      s!"theorem sweepGoal : {prop.trimAscii} := by nra\n"
    let t0 ← IO.monoNanosNow
    let (env', log) ← Lean.Elab.process src env {} (fileName := path)
    let t1 ← IO.monoNanosNow
    let errors ← (log.toList.filter (·.severity == .error)).mapM (·.data.toString)
    let (outcome, reason) := match errors with
      | [] => ("proved", "")
      | e :: _ => (classify e, e)
    let mut kernel := 0
    let mut index := 0
    if outcome == "proved" then
      for v in added env env' do
        index := index + 1
        kernel := kernel + (← recheck env' v index)
    let infos ← (log.toList.filter (·.severity == .information)).mapM (·.data.toString)
    let json := Json.mkObj ([("outcome", toJson outcome), ("reason", toJson reason),
      ("elab_ns", toJson (t1 - t0)), ("kernel_ns", toJson kernel), ("decls", toJson index)] ++
      (if laplace then [("laplace", toJson infos)] else []))
    out.putStrLn json.compress
    out.flush
  return 0

end Hex.Coverings.Sweep

unsafe def main (args : List String) : IO UInt32 := Hex.Coverings.Sweep.run args
