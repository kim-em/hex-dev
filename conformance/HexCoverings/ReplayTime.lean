/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoveringsTheory
public import HexCoverings.KernelRefutations

public section

/-!
End-to-end kernel time of `nra` replay: the `KernelRefutations` theorems and
the succeeding `nra` goals of `HexCoveringsTheory.TacticTests`.

The goals are elaborated once (running `nra`), then every theorem each goal
adds to the environment is type-checked again by the kernel under a fresh
name and timed; elaboration and its own kernel check are not timed. The 15
goals are the distinct succeeding statements (`circle_bound` repeats an
example), each closed by `nra` alone, so `gt-one` runs without the `intro`
that `TacticTests` applies first. One invocation measures one build of the checker; a driver
alternates two builds `AB`/`BA`.

Usage: `hexcoverings_replay_time <trial> <order> <arm>`; prints
`trial,order,arm,case,decl,ns`.
-/

open Lean Elab

namespace Hex.Coverings.ReplayTime

/-- The `nra` goals of `TacticTests` that succeed, as theorem commands. -/
def goals : List (String × String) := [
  ("exists-sqrt2", "∃ x : ℝ, x * x = 2"),
  ("sq-plus-one", "∀ x : ℝ, x * x + 1 > 0"),
  ("two-squares", "∀ x y : ℝ, x * x + y * y + 1 > 0"),
  ("disc-quadrant", "∃ x y : ℝ, x * x + y * y < 1 ∧ x * y > 0"),
  ("circle-bound", "∀ x y : ℝ, x * x + y * y = 1 → x < 2"),
  ("two-circles-upper", "∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1 ∧ y > 0"),
  ("am-gm", "∀ x y : ℝ, x * x + y * y ≥ 2 * x * y"),
  ("local-sq", "(x : ℝ) : x * x + 1 > 0"),
  ("local-cube", "(x : ℝ) (hx : x > 0) : x * x * x > 0"),
  ("gt-one", "∀ x : ℝ, x > 1 → x * x > 1"),
  ("local-unit", "(x : ℝ) (hx : x * x = 1) : ∀ y : ℝ, y * y = 1 → x * y ≤ 1"),
  ("local-unused", "(x : ℝ) : ∃ y : ℝ, y * y = 2"),
  ("false-hyp", "(h : (1 : ℝ) < 0) : (2 : ℝ) < 0"),
  ("nat-context", "(n : Nat) (hn : n = 0) (x : ℝ) (hx : x * x < 0) : x > 5"),
  ("two-circles", "∃ x y : ℝ, x * x + y * y = 1 ∧ (x - 1) * (x - 1) + y * y = 1")]

/-- The command for a goal: binders, if any, precede the type. -/
def command (i : Nat) (g : String) : String :=
  if g.startsWith "(" then s!"theorem nraGoal{i} {g} := by nra\n"
  else s!"theorem nraGoal{i} : {g} := by nra\n"

/-- Kernel nanoseconds to check `info` again under a fresh name. -/
def recheck (env : Environment) (info : TheoremVal) (index : Nat) : IO Nat := do
  let decl := Declaration.thmDecl { info with name := Name.mkSimple s!"__replayTime{index}" }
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

unsafe def run (args : List String) : IO UInt32 := do
  let [trial, order, armName] := args
    | throw <| IO.userError "usage: hexcoverings_replay_time <trial> <order> <arm>"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `HexCoveringsTheory },
    { module := `HexCoverings.KernelRefutations }] {} (loadExts := true)
  let mut index := 0
  let out ← IO.getStdout
  for j in [0:5] do
    let name := Name.mkStr .anonymous s!"refuted{j}"
    unless env.contains name do throw <| IO.userError s!"missing {name}"
    -- The theorem and the auxiliary lemmas `decide +kernel` adds under it.
    let decls := env.constants.fold (fun acc n c => match c with
      | .thmInfo v => if name.isPrefixOf n then v :: acc else acc
      | _ => acc) []
    for v in decls do
      index := index + 1
      let ns ← recheck env v index
      out.putStrLn s!"{trial},{order},{armName},refutation{j},{v.name},{ns}"
      out.flush
  let mut i := 0
  for (case, g) in goals do
    i := i + 1
    let src := command i g
    let (env', log) ← Lean.Elab.process src env {} (fileName := s!"<goal {case}>")
    if log.hasErrors then
      throw <| IO.userError s!"goal {case} failed: {← log.toList.mapM (·.toString)}"
    for v in added env env' do
      index := index + 1
      let ns ← recheck env' v index
      out.putStrLn s!"{trial},{order},{armName},{case},{v.name},{ns}"
      out.flush
  return 0

end Hex.Coverings.ReplayTime

unsafe def main (args : List String) : IO UInt32 := Hex.Coverings.ReplayTime.run args
