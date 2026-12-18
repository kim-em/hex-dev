/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCoverings.Corpus
open Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Chain

def K : Nat := 1
def a : List KPoly := [[([0], 1)], [], [([4], 1), ([2], -1)], [], [([2], 1)]]
def b : List KPoly := [[], [([4], 2), ([2], -2)], [], [([2], 4)]]
def cert : Cert := ⟨[([2], 4)], [[([4], 16)], [], [([8], 8), ([6], -8)]], [⟨[([8], 8), ([6], -8)], [[], [([16], 8), ([14], -24), ([12], 24), ([10], -40), ([8], 32)]]⟩, ⟨[([16], 8), ([14], -24), ([12], 24), ([10], -40), ([8], 32)], [[([20], 16), ([18], -64), ([16], 96), ([14], -192), ([12], 272), ([10], -128), ([8], 256)]]⟩, ⟨[([20], 16), ([18], -64), ([16], 96), ([14], -192), ([12], 272), ([10], -128), ([8], 256)], []⟩]⟩
def pt : Kron.Point := ⟨23, [(0, 41)]⟩

def mcCorpus : List Covering.Cover :=
  (Corpus.named ++ Corpus.fallback).filterMap fun case =>
    match search case.formula with
    | .unsat cover => (Covering.refutation case.formula cover {} .mcCallum).toOption
    | _ => none

partial def widen : Covering.Cover → Covering.Cover
  | .mk fam req chain children assign certs =>
    let w (x : Option Chain.Witness) := x.map fun w => { w with point := w.point.map fun pt =>
      { pt with W := 2 ^ 30 / (pt.vars.map Prod.snd).foldl (· * ·) 1 } }
    .mk fam req chain (children.map fun
        | .split c m p sub => .split c m p (widen sub)
        | n => n) assign
      (certs.map fun rc => { args := rc.args.map w, prim := rc.prim.map (·.map (·.map w)) })

@[noinline] def tm (act : Unit → α) : IO (α × Float) := do
  let t0 ← IO.monoNanosNow
  let r := act ()
  let t1 ← IO.monoNanosNow
  return (r, (t1 - t0).toFloat / 1e6)

#eval do
  let cs := mcCorpus
  let ws := cs.map widen
  for _ in [0:3] do
    let (a, ta) ← tm fun _ => cs.all (Covering.Cover.canonical 0)
    let (b, tb) ← tm fun _ => ws.map (Covering.Cover.canonical 0)
    IO.println s!"canonical corpus={a} ms={ta}; widened declined={b.all (!·)} ms={tb} (certs={cs.length})"
  IO.println s!"w18 pt.bits={pt.bits}"
  for _ in [0:5] do
    let (r, t) ← tm fun _ => Kron.check K pt a b cert
    IO.println s!"w18 compiled Kron.check some={r.isSome} ms={t}"
