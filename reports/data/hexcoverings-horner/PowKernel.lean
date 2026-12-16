/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import HexCoverings

/-!
Kernel time of power functions on fixed inputs, two arms per case:

* `powZ-k`: the previous linear `LiteralSample.powZ` (A) against the current
  square-and-multiply one (B);
* `chainPow-k`: the previous linear `Chain.pow` (A) against square-and-multiply (B);
* `chainPowLin1-k`: square-and-multiply (A) against the linear recursion that returns the
  base at exponent 1 (B, the current `Chain.pow`), the literal under `id` so that the
  auxiliary lemmas differ from those of `chainPow-k` (`decide +kernel` shares identical
  auxiliary lemmas);
* `powI-k`: the previous linear `Kron.powI` (A) against the current `Nat.pow` one (B).

The comparison definitions are elaborated from source in the same environment. Each case is a
`decide +kernel` theorem comparing the power with its literal value, computed by compiled code.
Every theorem, with the auxiliary lemmas `decide +kernel` adds under it, is type-checked again
by the kernel under a fresh name and timed. Within a trial the two arms of a case are adjacent
and their order alternates `AB`/`BA`.

Usage: `lake env lean --run PowKernel.lean <trials>`; prints `trial,order,arm,case,ns`.
-/

open Lean Elab Hex Hex.Coverings

def oldDefs : String := "
open Hex Hex.Coverings
def powZOld (p : ZPoly) : Nat → ZPoly
  | 0 => LiteralSample.constZ 1
  | 1 => p
  | k + 1 => powZOld p k * p
def powOld (p : Chain.Packed) : Nat → Chain.Packed
  | 0 => Chain.one
  | n + 1 => Chain.mul p (powOld p n)
def powSq (p : Chain.Packed) (n : Nat) : Chain.Packed := go n n
where
  go : Nat → Nat → Chain.Packed
    | 0, _ => Chain.one
    | fuel + 1, n =>
      if Nat.beq n 0 then Chain.one else if Nat.beq n 1 then p else
      let h := go fuel (n / 2)
      if Nat.beq (n % 2) 1 then Chain.mul (Chain.mul h h) p else Chain.mul h h
def powLin1 (p : Chain.Packed) : Nat → Chain.Packed
  | 0 => Chain.one
  | 1 => p
  | n + 1 => Chain.mul p (powLin1 p n)
def powIOld (c : Int) : Nat → Int
  | 0 => 1
  | n + 1 => Int.mul c (powIOld c n)
"

def zp : ZPoly := DensePoly.ofCoeffs #[5, -2, 3]
def zpSrc : String := "(DensePoly.ofCoeffs #[5, -2, 3] : ZPoly)"
def pk : Chain.Packed := [(5, 3), (2, -1), (0, 7)]
def pkSrc : String := "([(5, 3), (2, -1), (0, 7)] : Chain.Packed)"
def ic : Int := -12345

def zLit (q : ZPoly) : String :=
  "(DensePoly.ofCoeffs #[" ++ ", ".intercalate (q.toArray.toList.map fun c => s!"({c})") ++
    "] : ZPoly)"

/-- `(case, arm, theorem command)`. -/
def cases : List (String × String × String) := Id.run do
  let mut out := []
  for k in [2, 3, 5, 8, 16] do
    let lit := zLit (LiteralSample.powZ zp k)
    out := out ++ [(s!"powZ-{k}", "new", s!"theorem zN{k} : DensePoly.beqCoeffs (LiteralSample.powZ {zpSrc} {k}) {lit} = true := by decide +kernel"),
      (s!"powZ-{k}", "old", s!"theorem zO{k} : DensePoly.beqCoeffs (powZOld {zpSrc} {k}) {lit} = true := by decide +kernel")]
  for k in [1, 2, 3, 8, 16] do
    let lit := s!"({repr (Chain.pow pk k)} : Chain.Packed)"
    out := out ++ [(s!"chainPow-{k}", "new", s!"theorem cN{k} : Chain.beq (powSq {pkSrc} {k}) {lit} = true := by decide +kernel"),
      (s!"chainPow-{k}", "old", s!"theorem cO{k} : Chain.beq (powOld {pkSrc} {k}) {lit} = true := by decide +kernel"),
      (s!"chainPowLin1-{k}", "new", s!"theorem cL{k} : Chain.beq (powLin1 {pkSrc} {k}) (id {lit}) = true := by decide +kernel"),
      (s!"chainPowLin1-{k}", "old", s!"theorem cP{k} : Chain.beq (powSq {pkSrc} {k}) (id {lit}) = true := by decide +kernel")]
  for k in [1, 2, 3, 16, 64, 256] do
    let lit := s!"({Chain.Kron.powI ic k} : Int)"
    out := out ++ [(s!"powI-{k}", "new", s!"theorem iN{k} : (Chain.Kron.powI ({ic}) {k} == {lit}) = true := by decide +kernel"),
      (s!"powI-{k}", "old", s!"theorem iO{k} : (powIOld ({ic}) {k} == {lit}) = true := by decide +kernel")]
  return out

def recheck (env : Environment) (info : TheoremVal) (index : Nat) : IO Nat := do
  let decl := Declaration.thmDecl { info with name := Name.mkSimple s!"__powKernel{index}" }
  let t0 ← IO.monoNanosNow
  match env.addDeclCore 0 (100000 : Nat).toUSize decl none (doCheck := true) with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"kernel rejected {info.name}: {← (e.toMessageData {}).toString}"
  let t1 ← IO.monoNanosNow
  return t1 - t0

unsafe def main (args : List String) : IO UInt32 := do
  let trials := (args.headD "6").toNat!
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `HexCoverings }] {} (loadExts := true)
  let src := oldDefs ++ "\n".intercalate (cases.map (·.2.2)) ++ "\n"
  let (env, log) ← Lean.Elab.process src env {} (fileName := "<pow-kernel>")
  if log.hasErrors then
    throw <| IO.userError s!"elaboration failed: {← log.toList.mapM (·.toString)}"
  let name (c : String) : Name := Name.mkSimple ((c.drop 8).takeWhile (· != ' ')).toString
  let out ← IO.getStdout
  out.putStrLn "trial,order,arm,case,ns"
  let mut index := 0
  for t in [0:trials] do
    let order := if t % 2 == 0 then "AB" else "BA"
    let mut i := 0
    while i + 1 < cases.length do
      let pair := [cases[i]!, cases[i + 1]!]
      -- arm A is the old definition, arm B the new one
      let (a, b) := (pair[1]!, pair[0]!)
      let seq := if order == "AB" then [("A", a), ("B", b)] else [("B", b), ("A", a)]
      for (arm, (case, _, cmd)) in seq do
        let n := name cmd
        unless env.contains n do throw <| IO.userError s!"missing {n}"
        -- the theorem and the auxiliary lemmas `decide +kernel` adds under it
        let decls := env.constants.fold (fun acc m c => match c with
          | .thmInfo v => if n.isPrefixOf m then v :: acc else acc
          | _ => acc) []
        let mut ns := 0
        for v in decls do
          index := index + 1
          ns := ns + (← recheck env v index)
        out.putStrLn s!"{t},{order},{arm},{case},{ns}"
      i := i + 2
  return 0
