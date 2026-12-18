/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCAD
import HexCAD.Corpus

/-!
Paired timing harness for the compiled `Cert.coeffsAfter`, run identically against two builds.
Each case times `certify` under Lazard's operator (the `cad` tactic's default). The result
records the operator, the number of nullified fibres in the certificate and the total of their
Lazard exponents. Usage: `hexcad_lzd_time <trial> <order> <arm> [case ...]`, where a case is
`corpus`, `null:e:d` or `nullz:d`; one CSV line `trial,order,arm,case,ns,result` per case.
-/

open Hex Hex.RealFormula Hex.CAD Hex.CAD.Corpus

namespace LzdTime

/-- `(1 + a + b + c)^d` in coordinates `0, 1, 2` of `ℝ³`. -/
def dense (s : Int) (d : Nat) : RealFormula.Poly 3 :=
  (List.range d).foldl (fun acc _ => acc * (K 1 + X 0 + K s * X 1 + X 2)) 1

/-- `x^e (1 + x + y + z)^d + y (1 + x - y + z)^d`: its coefficients in `z` all vanish at
`x = y = 0`, so the member is nullified over that point and Lazard's operator replaces it by a
divided derivative whose coefficients `coeffsAfter` lists. -/
def nullified (e d : Nat) : RealFormula.Poly 3 :=
  X 0 ^ e * dense 1 d + X 1 * dense (-1) d

/-- `x (1 + z)^d + y (1 - z)^d`: nullified over `x = y = 0`, dense in `z` only. -/
def nullifiedZ (d : Nat) : RealFormula.Poly 3 :=
  X 0 * (List.range d).foldl (fun acc _ => acc * (K 1 + X 2)) 1 +
    X 1 * (List.range d).foldl (fun acc _ => acc * (K 1 - X 2)) 1

/-- `∃ z. f = 0 ∧ z > 0`, with free `x, y`. -/
def nullCase (name : String) (f : RealFormula.Poly 3) : Case :=
  ⟨name, 2, pre 2 [E] (.and (at' f .eq) (at' (X 2) .gt))⟩

/-- A case from `null:e:d` or `nullz:d`. -/
def parse (s : String) : Option Case :=
  match s.splitOn ":" with
  | ["null", e, d] => do pure (nullCase s!"null-{e}-{d}" (nullified (← e.toNat?) (← d.toNat?)))
  | ["nullz", d] => do pure (nullCase s!"nullz-{d}" (nullifiedZ (← d.toNat?)))
  | _ => none

/-- Nullified fibres of a certificate and the total of their Lazard exponents. -/
partial def fibreStats : Cert.Cover → Nat × Nat
  | .mk _ _ _ _ children _ _ fibres _ =>
    let own := fibres.foldl (fun (n, s) f =>
      if f.exps.isEmpty then (n, s) else (n + 1, s + f.exps.foldl (· + ·) 0)) (0, 0)
    children.foldl (fun (n, s) c => match c with
      | .split _ _ _ cov _ => let (a, b) := fibreStats cov; (n + a, s + b)
      | .leaf .. => (n, s)) own

end LzdTime

open LzdTime

def main (args : List String) : IO UInt32 := do
  let (trial, order, arm, specs) ← match args with
    | t :: o :: a :: specs => pure (t, o, a, specs)
    | _ => IO.eprintln "usage: <trial> <order> <arm> [case ...]"; return 2
  let run (c : Case) : IO Unit := do
    let t0 ← IO.monoNanosNow
    let r := Cert.certify c.formula { operator := .lazard }
    let tag := match r with
      | .ok (res, _, cert) =>
        let (n, s) := fibreStats cert
        s!"{reprStr res.operator}:nullified {n}:exps {s}"
      | .error e => s!"error:{e.length}"
    let t1 ← IO.monoNanosNow
    IO.println s!"{trial},{order},{arm},{c.name},{t1 - t0},{tag}"
    (← IO.getStdout).flush
  for spec in specs do
    if spec == "corpus" then
      for c in Corpus.all do run c
    else match parse spec with
      | some c => run c
      | none => IO.eprintln s!"unknown case {spec}"; return 2
  return 0
