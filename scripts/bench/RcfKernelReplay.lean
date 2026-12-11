/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import HexRCF.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Kernel replay timing for `rcf` certificates

Prelude for `scripts/bench/rcf_kernel_replay.py`, which appends one
`#rcf_kernel` command per goal and runs the result with `lake env lean`.
Each command reifies the goal, runs the compiled builder, quotes the
certificate, and then checks the proof of `Certificate.check s c = true`
under each requested encoding arm with a fresh `Lean.Kernel.check` call.
Construction and quotation are timed separately from the kernel check.

Arms alternate order across rounds (`AB`, `BA`, ...). Every completed sample
is printed as one JSON line prefixed with `RCFK `.

Arms:

* `decide`: the production proof term, `mkDecideProof` on the Boolean goal.
* `refl`: `Lean.reflBoolTrue` assigned directly.
* `mk`: `refl`, with every certificate polynomial quoted as `DensePoly.mk`
  with a kernel-checked normalization proof instead of `DensePoly.ofCoeffs`.
* `raw`: `refl`, with integer literals quoted as `Int.ofNat n` and
  `Int.negSucc n` on raw natural literals instead of `OfNat.ofNat`.
* `mkraw`: both literal changes.
* `tactic`: the production `Hex.RCF.proveGoal` proof of the original goal,
  whatever this checkout implements, rerun in every round; `meta_ns` is its
  elaboration time. `tactic:N` sets the option `rcf.reify` to `N`, for
  checkouts that register it.
* `dyadic`: `refl`, with certificate dyadics quoted as `Dyadic.ofOdd n k rfl`
  instead of `Dyadic.ofInt a >>> k`.
* `part:carrier`, `part:sturm`, `part:isolation`, `part:signs`: attribution
  arms checking one component of a cells certificate (`CarrierCert.check`,
  its `SturmReplay.check`, `IsolationCert.checkStrict`, `SignMatrixCert.check`)
  by `reflBoolTrue`. The parts overlap: `part:carrier` includes the Sturm
  replay that `part:sturm` times alone.
-/

open Lean Meta Elab Term Hex.RCF

namespace Hex.RCF.KernelReplayBench

/-- Kernel-check `proof : ty` in a fresh checker and return elapsed nanoseconds. -/
def kernelNs (ty proof : Expr) : MetaM Nat := do
  let env ← getEnv
  let e := mkApp (mkLambda `h .default ty (mkBVar 0)) proof
  let t0 ← IO.monoNanosNow
  let result := Lean.Kernel.check env {} e
  match result with
  | .error err => throwError "kernel rejected: {← (err.toMessageData {}).toString}"
  | .ok _ => pure ()
  let t1 ← IO.monoNanosNow
  return t1 - t0

/-- Whether the kernel rejects `proof : ty`. -/
def kernelRejects (ty proof : Expr) : MetaM Bool := do
  let e := mkApp (mkLambda `h .default ty (mkBVar 0)) proof
  return (Lean.Kernel.check (← getEnv) {} e) matches .error _

/-- Replace `OfNat.ofNat Int n _` and its negation by raw constructors. -/
def rawInts (e : Expr) : Expr :=
  e.replace fun sub =>
    match sub.getAppFnArgs with
    | (``OfNat.ofNat, #[ty, .lit (.natVal n), _]) =>
        if ty.isConstOf ``Int then some (mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)) else none
    | (``Neg.neg, #[ty, _, arg]) =>
        if ty.isConstOf ``Int then
          match arg.getAppFnArgs with
          | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) =>
              if n = 0 then none
              else some (mkApp (mkConst ``Int.negSucc) (mkRawNatLit (n - 1)))
          | _ => none
        else none
    | _ => none

/-- Quote every `DensePoly.ofCoeffs (List.toArray l)` literal as
`DensePoly.mk (List.toArray l) h` with a decided normalization proof. The
compiled builder emits normalized coefficient arrays, so `h` holds. -/
def mkPolys (e : Expr) : MetaM Expr := do
  Meta.transform e (post := fun sub => do
    if sub.isAppOfArity ``Hex.DensePoly.ofCoeffs 4 then
      let args := sub.getAppArgs
      let arr := args[3]!
      let normTy ← mkAppOptM ``Hex.DensePolyNormalized #[args[0]!, args[1]!, args[2]!, arr]
      let size ← mkAppM ``Array.size #[arr]
      let back ← mkAppM ``Array.back? #[arr]
      let zero ← mkAppOptM ``Zero.zero #[args[0]!, args[1]!]
      let someZero ← mkAppM ``Option.some #[zero]
      let unfolded ← mkAppM ``Or #[← mkEq size (mkNatLit 0), mkNot (← mkEq back someZero)]
      let proof ← mkDecideProof unfolded
      let proof ← mkExpectedTypeHint proof normTy
      return .done (← mkAppOptM ``Hex.DensePoly.mk #[args[0]!, args[1]!, args[2]!, arr, proof])
    return .continue)

/-- Read an integer literal quoted by `mkIntLit`. -/
def intLit? (e : Expr) : Option Int :=
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => some n
  | (``Neg.neg, #[_, _, arg]) =>
      match arg.getAppFnArgs with
      | (``OfNat.ofNat, #[_, .lit (.natVal n), _]) => some (-(n : Int))
      | _ => none
  | _ => none

/-- Quote a dyadic value as `Dyadic.zero` or `Dyadic.ofOdd n k rfl`. -/
def dyadicLit (d : Dyadic) : Expr :=
  match d with
  | .zero => mkConst ``Dyadic.zero
  | .ofOdd n k _ =>
      mkApp3 (mkConst ``Dyadic.ofOdd) (mkIntLit n) (mkIntLit k)
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Int) (mkIntLit 1))

/-- Replace the quoted dyadic forms `Dyadic.ofInt a` and `Dyadic.ofInt a >>> k`
by their normalized `Dyadic.ofOdd` constructor form. -/
def ofOddDyadics (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun sub => do
    match sub.getAppFnArgs with
    | (``Dyadic.ofInt, #[a]) =>
        if let some n := intLit? a then return .done (dyadicLit (Dyadic.ofInt n))
        return .continue
    | (``HShiftRight.hShiftRight, #[ty, _, _, _, base, k]) =>
        if ty.isConstOf ``Dyadic then
          if let (``Dyadic.ofInt, #[a]) := base.getAppFnArgs then
            if let (some n, some k) := (intLit? a, intLit? k) then
              return .done (dyadicLit (Dyadic.ofInt n >>> k))
        return .continue
    | _ => return .continue)

/-- Per-goal configuration read from the environment. -/
structure Config where
  arms : List String
  rounds : Nat
  negative : Bool

def readConfig : IO Config := do
  let arms := ((← IO.getEnv "RCFK_ARMS").getD "decide,refl").splitOn ","
  let rounds := ((← IO.getEnv "RCFK_ROUNDS").bind String.toNat?).getD 2
  let negative := (← IO.getEnv "RCFK_NEGATIVE").getD "1" == "1"
  return { arms, rounds, negative }

/-- Proof of `Certificate.check s c = true` for one arm, with its claimed type. -/
def armProof (arm : String) (s cert : Expr) : MetaM (Expr × Expr) := do
  let goalFor (c : Expr) : MetaM Expr := do
    mkEq (← mkAppM ``Certificate.check #[s, c]) (mkConst ``Bool.true)
  match arm with
  | "decide" => do
      let ty ← goalFor cert
      return (ty, ← mkDecideProof ty)
  | "refl" => return (← goalFor cert, reflBoolTrue)
  | "mk" => do
      let c ← mkPolys cert
      return (← goalFor c, reflBoolTrue)
  | "raw" => do
      let c := rawInts cert
      return (← goalFor c, reflBoolTrue)
  | "dyadic" => do
      let c ← ofOddDyadics cert
      return (← goalFor c, reflBoolTrue)
  | "mkraw" => do
      let c := rawInts (← mkPolys cert)
      return (← goalFor c, reflBoolTrue)
  | "part:carrier" | "part:sturm" | "part:isolation" | "part:signs" => do
      let .app (.const ``Certificate.cells _) data := cert
        | throwError "component arms need a cells certificate"
      let carrier ← mkAppM ``CellsCert.carrier #[data]
      let check ← match arm with
        | "part:carrier" => mkAppM ``CarrierCert.check #[s, carrier]
        | "part:sturm" =>
            mkAppM ``SturmReplay.check #[← mkAppM ``CarrierCert.carrier #[carrier],
              ← mkAppM ``CarrierCert.replay #[carrier]]
        | "part:isolation" =>
            mkAppM ``IsolationCert.checkStrict #[← mkAppM ``CarrierCert.replay #[carrier],
              ← mkAppM ``CellsCert.isolations #[data]]
        | _ => mkAppM ``SignMatrixCert.check #[s, carrier, ← mkAppM ``CellsCert.signs #[data]]
      return (← mkEq check (mkConst ``Bool.true), reflBoolTrue)
  | _ => throwError "unknown arm {arm}"

def jsonLine (fields : List (String × Json)) : IO Unit :=
  IO.println ("RCFK " ++ (Json.mkObj fields).compress)

/-- Time all arms on one goal. -/
def runGoal (name family : String) (param : Nat) (stx : TSyntax `term) :
    TermElabM Unit := do
  let config ← readConfig
  let target ← elabTerm stx (some (mkSort .zero))
  synthesizeSyntheticMVarsNoPostponing
  let target ← instantiateMVars target
  let .ok reflected ← (Reify.recognizeSentence target).run
    | throwError "rcf_kernel: unsupported goal"
  let t0 ← IO.monoNanosNow
  let some result := build? reflected.sentence
    | throwError "rcf_kernel: certificate construction failed"
  unless result.verdict do throwError "rcf_kernel: false goal"
  let t1 ← IO.monoNanosNow
  let s ← Reify.sentenceExpr reflected.sentence
  let cert ← Reify.certificateExpr result.certificate
  let t2 ← IO.monoNanosNow
  let kind := match result.certificate with
    | .emptyIoc => "emptyIoc" | .constants => "constants"
    | .noRoots _ => "noRoots" | .cells _ => "cells"
  let roots := match result.certificate with
    | .cells data => data.isolations.intervals.size | _ => 0
  let degree := match result.certificate with
    | .cells data => data.carrier.carrier.natDegree
    | .noRoots data => data.carrier.carrier.natDegree | _ => 0
  -- `tactic` arms rerun the production `proveGoal` (reification, compiled
  -- search, quotation and Meta-level agreement checks) in every round and
  -- kernel-check its proof of the original goal; `meta_ns` is the `proveGoal`
  -- time. `tactic:N` sets the option `rcf.reify` to `N`; checkouts without
  -- that option ignore it.
  let tactic (arm : String) : MetaM (Expr × Nat) := do
    let level := ((arm.splitOn ":").getD 1 "").toNat?
    let saved ← saveState
    let m0 ← IO.monoNanosNow
    let proof ← withOptions (fun o => match level with
        | some n => o.set `rcf.reify n
        | none => o) do
      instantiateMVars (← Hex.RCF.proveGoal target)
    let m1 ← IO.monoNanosNow
    saved.restore
    return (proof, m1 - m0)
  let proofs ← config.arms.mapM fun arm => do
    if arm.startsWith "tactic" then return (arm, target, none)
    let (ty, proof) ← armProof arm s cert
    return (arm, ty, some proof)
  if config.negative then
    let (ty, _) ← armProof "refl" s cert
    let bad := ty.replace fun e => if e.isConstOf ``Bool.true then some (mkConst ``Bool.false) else none
    unless ← kernelRejects bad reflBoolTrue do
      throwError "rcf_kernel: kernel accepted the negative control"
  for round in [0:config.rounds] do
    let order := if round % 2 = 0 then proofs else proofs.reverse
    for h : position in [0:order.length] do
      let (arm, ty, proof?) := order[position]
      let (proof, metaNs) ← match proof? with
        | some proof => pure (proof, 0)
        | none => tactic arm
      let ns ← kernelNs ty proof
      jsonLine [("goal", name), ("family", family), ("param", param),
        ("kind", kind), ("roots", roots), ("degree", degree),
        ("arm", arm), ("round", round), ("position", position),
        ("kernel_ns", ns), ("build_ns", t1 - t0), ("quote_ns", t2 - t1),
        ("meta_ns", metaNs)]

/-- `#rcf_kernel name family param : goal` times the kernel replay of `goal`. -/
elab "#rcf_kernel " n:ident f:str p:num " : " t:term : command =>
  Command.liftTermElabM (runGoal n.getId.toString f.getString p.getNat t)

end Hex.RCF.KernelReplayBench
