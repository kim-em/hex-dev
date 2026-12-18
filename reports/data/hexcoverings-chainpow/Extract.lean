/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCoverings.Corpus

/-!
Collect the resultant witnesses of the refutation certificates of `Corpus.all ++
Corpus.fallback` (as exported by `Covering.refutationAuto`, the same certificates the kernel
modules replay), and write, per witness, a literal file `w<i>.lit` with `k`, the inputs in the
order `Witness.run` reads them, the certificate and the point. One summary line per witness on
stdout.
-/

open Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Chain

partial def coverWitnesses : Covering.Cover → List Witness
  | .mk _ _ _ children _ certs =>
    (certs.flatMap fun rc => rc.args.filterMap id ++ (rc.prim.flatten.flatten.filterMap id)) ++
      children.flatMap fun
        | .conflict .. => []
        | .split _ _ _ c => coverWitnesses c

def arity (w : Witness) : Nat :=
  match (w.f ++ w.g).flatten.head? with
  | some t => t.1.length
  | none => 0

def lp (p : KPoly) : String := toString p
def ll (l : List KPoly) : String := "[" ++ ", ".intercalate (l.map lp) ++ "]"
def st (s : Chain.Step) : String := "⟨" ++ lp s.h ++ ", " ++ ll s.next ++ "⟩"

def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let mut i := 0
  for case in Corpus.all ++ Corpus.fallback do
    let φ := case.formula
    let .unsat c := search φ | continue
    let .ok (_, cert) := Covering.refutationAuto φ c | continue
    for w in coverWitnesses cert do
      let k := arity w
      let (a, b) := if w.g.length ≤ w.f.length then (w.f, w.g) else (w.g, w.f)
      let chain := [a, b, w.cert.g₃] ++ w.cert.steps.map (·.next)
      let δs := (chain.zip (chain.drop 1)).map fun (p, q) => p.length - q.length
      let pt := w.point
      let canon := pt.map fun pt => decide (pt = Kron.pointFor k a b w.cert)
      let ptS := match pt with
        | some pt => s!"some ⟨{pt.W}, {pt.vars}⟩"
        | none => "none"
      IO.println s!"{i} {case.name} k={k} lens={a.length},{b.length} deltas={δs} point={ptS} canonical={canon} bits={pt.map (·.bits)}"
      IO.FS.writeFile s!"{dir}/w{i}.lit" (
        s!"def K : Nat := {k}\n" ++
        "def a : List KPoly := " ++ ll a ++ "\n" ++
        "def b : List KPoly := " ++ ll b ++ "\n" ++
        "def cert : Cert := ⟨" ++ lp w.cert.h₂ ++ ", " ++ ll w.cert.g₃ ++ ", [" ++
          ", ".intercalate (w.cert.steps.map st) ++ "]⟩\n" ++
        s!"def pt? : Option Kron.Point := {ptS}\n")
      i := i + 1

#eval main ["wit"]
