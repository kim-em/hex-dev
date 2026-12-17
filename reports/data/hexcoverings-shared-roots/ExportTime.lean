/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCAD
import HexCoverings.Corpus
import HexCAD.Corpus
import HexCoverings.Literal

/-!
Paired timing harness for shared root isolation in export. Each case searches once (untimed),
then times the export alone: `Covering.refutation` under Collins' and McCallum's operators and
`Cert.refutation`. The cases are `atoms k` (one level with `Θ(k)` cells), `shift k` (the same
cells in `y - x`, over the sector `x > 0`), `surd k` (`shift k` with `x > 0` replaced by
`x² = 2`) and the HexCoverings corpus. HexCAD cases time `certify` end to end. Usage:
`hexcoverings_export_time <trial> <order> <arm>`; one CSV line `trial,order,arm,case,ns,result`
per case. The result is a hash of the exported certificate's Lean literal (for HexCAD, the
operator and cell counts), with no commas.
-/

open Hex Hex.RealFormula Hex.Coverings

def atomsK (k : Nat) : QF 1 :=
  let x : RealFormula.Poly 1 := MvPoly.X 0
  let c (i : Int) : RealFormula.Poly 1 := MvPoly.C i
  let at' (p : RealFormula.Poly 1) (r : Cmp) : QF 1 := .atom ⟨p, r⟩
  let atoms := [at' x .ge, at' (x - c k) .le] ++
    (List.range k).map fun (i : Nat) => at' ((x - c i) * (x - c ((i : Int) + 1))) .gt
  atoms.foldr (fun a acc => .and a acc) .tt

def shiftK (k : Nat) : QF 2 :=
  let x : RealFormula.Poly 2 := MvPoly.X 0
  let y : RealFormula.Poly 2 := MvPoly.X 1
  let c (i : Int) : RealFormula.Poly 2 := MvPoly.C i
  let at' (p : RealFormula.Poly 2) (r : Cmp) : QF 2 := .atom ⟨p, r⟩
  let atoms := [at' x .gt, at' (y - x) .ge, at' (y - x - c k) .le] ++
    (List.range k).map fun (i : Nat) => at' ((y - x - c i) * (y - x - c ((i : Int) + 1))) .gt
  atoms.foldr (fun a acc => .and a acc) .tt

/-- `shift k` with `x > 0` replaced by `x² = 2`: the `y` facts bracket an irrational prefix, and
`x² - 2` bounds the path cells (the sections `x = ±√2`), so every point below them carries its
fact. -/
def surdK (k : Nat) : QF 2 :=
  let x : RealFormula.Poly 2 := MvPoly.X 0
  let y : RealFormula.Poly 2 := MvPoly.X 1
  let c (i : Int) : RealFormula.Poly 2 := MvPoly.C i
  let at' (p : RealFormula.Poly 2) (r : Cmp) : QF 2 := .atom ⟨p, r⟩
  let atoms := [at' (x * x - c 2) .eq, at' (y - x) .ge, at' (y - x - c k) .le] ++
    (List.range k).map fun (i : Nat) => at' ((y - x - c i) * (y - x - c ((i : Int) + 1))) .gt
  atoms.foldr (fun a acc => .and a acc) .tt

def tagE : Except String Covering.RefutationCert → String
  | .ok c => s!"ok:{hash (Literal.Covering.cover c)}"
  | .error e => s!"error:{e.length}"

def tagO : Option Cert.RefutationCert → String
  | some c => s!"ok:{hash (Literal.cover c)}"
  | none => "none"

def main (args : List String) : IO UInt32 := do
  let [trial, order, arm] := args | IO.eprintln "usage: <trial> <order> <arm>"; return 2
  let line (case : String) (f : Unit → IO String) : IO Unit := do
    let t0 ← IO.monoNanosNow
    let r ← f ()
    let t1 ← IO.monoNanosNow
    IO.println s!"{trial},{order},{arm},{case},{t1 - t0},{r}"
    (← IO.getStdout).flush
  let exports {n : Nat} (name : String) (φ : QF n) : IO Unit := do
    match search φ with
    | .unsat cover =>
      line s!"cov-collins-{name}" fun _ => pure (tagE (Covering.refutation φ cover))
      line s!"cov-mccallum-{name}" fun _ => pure (tagE (Covering.refutation φ cover {} .mcCallum))
      line s!"cert-{name}" fun _ => pure (tagO (Cert.refutation φ cover))
    | _ => pure ()
  for k in [16, 32, 64, 128] do
    exports s!"atoms-{k}" (atomsK k)
  for k in [8, 16, 32] do
    exports s!"shift-{k}" (shiftK k)
  for k in [8, 16, 32] do
    exports s!"surd-{k}" (surdK k)
  for c in Hex.Coverings.Corpus.all do
    exports c.name c.formula
  for op in [Hex.CAD.Operator.collins, .mcCallum, .lazard] do
    for c in Hex.CAD.Corpus.all do
      line s!"certify-{reprStr op}-{c.name}" fun _ => pure <|
        match Hex.CAD.Cert.certify c.formula { operator := op } with
        | .ok (r, _, _) => s!"ok:{reprStr r.operator}:{(toString r.stats.cells.toList).replace ", " ";"}"
        | .error e => s!"error:{e.length}"
  return 0
