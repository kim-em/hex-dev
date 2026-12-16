/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import Lean
import HexReflect.Convert

/-!
Driver for the `normalize` / `normalizeM` measurements in `HexReflect/SPEC/hex-reflect.md`
("Budgets and declines"). Prints one JSON object per line:

- `compare`: core's native `normalize` (arm `A`) against `normalizeM` as the session runs it
  (arm `B`: interpreted, polling `Core.checkSystem`, recording literal powers), five adjacent
  trials per input in alternating `AB` / `BA` order;
- `stop`: wall time until `normalizeM` stops at `maxHeartbeats`;
- `depth`: inputs whose naive recursion would be as deep as the input is long.
-/

open Lean Meta
open Lean.Grind.CommRing (Poly)
open Hex.Reflect

abbrev RE := Lean.Grind.CommRing.Expr
def v (i : Nat) : RE := .var i
def x : RE := v 0
def y : RE := v 1
def sumOf (es : List RE) : RE := es.foldl .add (.num 0)
partial def tree (lo hi : Nat) : RE :=
  if hi - lo ≤ 1 then v lo else .add (tree lo ((lo + hi) / 2)) (tree ((lo + hi) / 2) hi)

def cases : List (String × RE × Option Nat) := [
  ("(x^2+1)^1000", .pow (.add (.pow x 2) (.num 1)) 1000, none),
  ("(x^2+1)^3000", .pow (.add (.pow x 2) (.num 1)) 3000, none),
  ("(2x+3)^1500", .pow (.add (.mul (.num 2) x) (.num 3)) 1500, none),
  ("(x+y+1)^200", .pow (.add (.add x y) (.num 1)) 200, none),
  ("(x+y+z+w+1)^30", .pow (sumOf [v 0, v 1, v 2, v 3, .num 1]) 30, none),
  ("(x_1+1)...(x_12+1)",
    (List.range 12).foldl (fun a i => .mul a (.add (v i) (.num 1))) (.num 1), none),
  ("x_1+...+x_10000", tree 0 10000, none),
  ("(x+y+1)^200 mod 7", .pow (.add (.add x y) (.num 1)) 200, some 7),
  ("(x^2+1)^1000 mod 2^61-1", .pow (.add (.pow x 2) (.num 1)) 1000, some (2 ^ 61 - 1))
]

@[noinline] def pureArm (c : Option Nat) (e : RE) : MetaM Nat := pure (normalize c e).length

/-- The session's instance: the tick polls `checkSystem`, the guard records the largest power. -/
@[noinline] def tickedArm (c : Option Nat) (e : RE) : MetaM Nat := do
  let (p, _) ← (normalizeM (liftM (Core.checkSystem "bench" : MetaM Unit))
      (fun st => do
        if st.bits > 2 ^ 18 then throwError "guard"
        modify fun m => Nat.max m st.bits) c e : StateRefT Nat MetaM Poly).run 0
  return p.length

def ms (t0 t1 : Nat) : Float := (t1 - t0).toFloat / 1e6

def timeArm (arm : String) (c : Option Nat) (e : RE) : MetaM (Float × Nat) := do
  let t0 ← IO.monoNanosNow
  let n ← if arm == "A" then pureArm c e else tickedArm c e
  let t1 ← IO.monoNanosNow
  return (ms t0 t1, n)

def emit (fields : List (String × Json)) : IO Unit :=
  IO.println (Json.mkObj fields).compress

def compare (trials : Nat) : MetaM Unit :=
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) do
  for (name, e, c) in cases do
    for t in [0:trials] do
      let order := if t % 2 == 0 then ["A", "B"] else ["B", "A"]
      for arm in order do
        let (time, terms) ← timeArm arm c e
        emit [("kind", "compare"), ("input", name), ("trial", toJson (t + 1)),
          ("order", String.join order), ("arm", if arm == "A" then "normalize" else "normalizeM"),
          ("terms", terms), ("ms", toJson time)]

def stop (name : String) (e : RE) (hb : Nat) : MetaM Unit := do
  let t0 ← IO.monoNanosNow
  let r ← tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context
      (fun ctx => { ctx with maxHeartbeats := hb * 1000 }) do
      let n ← tickedArm none e; pure s!"finished ({n} terms)")
    (fun ex => pure (if ex.isMaxHeartbeat then "stopped at maxHeartbeats" else "other error"))
  let t1 ← IO.monoNanosNow
  emit [("kind", "stop"), ("input", name), ("maxHeartbeats", hb), ("outcome", r),
    ("ms", toJson (ms t0 t1))]

def depth (name : String) (e : RE) : MetaM Unit := do
  let t0 ← IO.monoNanosNow
  let n ← withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 0 }) (tickedArm none e)
  let t1 ← IO.monoNanosNow
  emit [("kind", "depth"), ("input", name), ("terms", n), ("ms", toJson (ms t0 t1))]

#eval do
  compare 5
  for hb in [1000, 10000, 100000] do
    stop "(x^2+1)^6000" (.pow (.add (.pow x 2) (.num 1)) 6000) hb
    stop "(x+y+1)^400" (.pow (.add (.add x y) (.num 1)) 400) hb
  depth "(x+0)^(10^7)" (.pow (.add x (.num 0)) (10 ^ 7))
  depth "balanced sum of 10^6 variables" (tree 0 1000000)
