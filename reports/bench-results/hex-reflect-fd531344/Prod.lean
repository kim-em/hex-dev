/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import Lean
import HexReflect.Convert

/-!
Driver for the `p * q` poll-gap table in `HexReflect/SPEC/hex-reflect.md`. For each product it
prints one JSON object: the size, time and heartbeats of building each factor and the product with
`normalizeM`, the longest gap between two polls, core's single `normalize` call on the product,
and the time until `normalizeM` stops at the default `maxHeartbeats` (200000).
-/

open Lean Meta
open Lean.Grind.CommRing (Poly)
open Hex.Reflect

abbrev RE := Lean.Grind.CommRing.Expr
def v (i : Nat) : RE := .var i
def sumOf (es : List RE) : RE := es.foldl .add (.num 0)

def ms (t0 t1 : Nat) : Float := (t1 - t0).toFloat / 1e6

/-- Time and heartbeats of `normalizeM` on `e`, the longest gap between two polls, and the
number of terms. -/
def ticked (e : RE) : MetaM (Float × Nat × Float × Nat) := do
  let last ← IO.mkRef (← IO.monoNanosNow)
  let gap ← IO.mkRef 0
  let tick : MetaM Unit := do
    Core.checkSystem "bench"
    let now ← IO.monoNanosNow
    gap.modify (Nat.max · (now - (← last.get)))
    last.set now
  let h0 ← IO.getNumHeartbeats
  let t0 ← IO.monoNanosNow
  let p ← normalizeM tick (fun _ => pure ()) none e
  let t1 ← IO.monoNanosNow
  let h1 ← IO.getNumHeartbeats
  return (ms t0 t1, (h1 - h0) / 1000, (← gap.get).toFloat / 1e6, p.length)

def stopAt (e : RE) (hb : Nat) : MetaM (String × Float) := do
  let t0 ← IO.monoNanosNow
  let r ← tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context
      (fun ctx => { ctx with maxHeartbeats := hb * 1000 }) do
      let p ← normalizeM (liftM (Core.checkSystem "bench" : MetaM Unit)) (fun _ => pure ()) none e
      pure s!"finished ({p.length} terms)")
    (fun ex => pure (if ex.isMaxHeartbeat then "stopped at maxHeartbeats" else "other error"))
  let t1 ← IO.monoNanosNow
  return (r, ms t0 t1)

@[noinline] def core (e : RE) : MetaM (Float × Nat) := do
  let t0 ← IO.monoNanosNow
  let n := (normalize none e).length
  if n == 0 then IO.println "empty product"
  let t1 ← IO.monoNanosNow
  return (ms t0 t1, n)

def run (name : String) (p q : RE) : MetaM Unit := do
  let (tp, hp, _, np) ← ticked p
  let (tq, hq, _, nq) ← ticked q
  let (t, h, g, n) ← ticked (.mul p q)
  let (tc, nc) ← core (.mul p q)
  let (outcome, ts) ← stopAt (.mul p q) 200000
  IO.println (Json.mkObj [("kind", "product"), ("input", name),
    ("p_terms", np), ("p_ms", toJson tp), ("p_heartbeats", hp),
    ("q_terms", nq), ("q_ms", toJson tq), ("q_heartbeats", hq),
    ("terms", n), ("normalizeM_ms", toJson t), ("normalizeM_heartbeats", h),
    ("longest_gap_ms", toJson g), ("normalize_ms", toJson tc), ("normalize_terms", nc),
    ("default_limit_outcome", outcome), ("default_limit_ms", toJson ts)]).compress

#eval withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) do
  let x := v 0; let y := v 1; let z := v 2
  for n in [1000, 2000, 4000] do
    run s!"(x+1)^{n} (x+2)^{n}" (.pow (.add x (.num 1)) n) (.pow (.add x (.num 2)) n)
  for a in [20, 30, 40] do
    run s!"(x+y+z+1)^{a} (x+y+z+2)^{a}"
      (.pow (sumOf [x, y, z, .num 1]) a) (.pow (sumOf [x, y, z, .num 2]) a)
