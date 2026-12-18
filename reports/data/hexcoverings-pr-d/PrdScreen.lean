/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCAD

/-!
Paired screen of the candidate replacements, in one binary: arm `A` runs the current function,
arm `B` the candidate, written here. Usage: `hexcoverings_prd_screen <trial> <order> <arm>`; one
CSV line `trial,order,arm,case,ns,result` per case. The result must agree between arms.
-/

open Hex Hex.RealFormula Hex.Coverings

namespace PrdScreen

/-! # Chain powers -/

open Chain in
/-- `p ^ n` by squaring, through `mul`. -/
def powSq (p : Packed) (n : Nat) : Packed :=
  if n = 0 then one else if n = 1 then p else
    let h := powSq p (n / 2)
    let s := mul h h
    if n % 2 = 1 then mul p s else s
termination_by n
decreasing_by omega

/-- Dense `x^d + … + x + 1`, packed. -/
def uni (d : Nat) : Chain.Packed := (List.range (d + 1)).reverse.map fun e => (e, 1)

/-- `1 + x_0 + … + x_{k-1}` under the substitution `x_i ↦ X^(B^i)`. -/
def lin (k : Nat) : Chain.Packed :=
  ((List.range k).reverse.map fun i => (2 ^ (Chain.width * i), (1 : Int))) ++ [(0, 1)]

def packedSig (p : Chain.Packed) : String :=
  s!"{p.length}:{p.foldl (fun a t => (a * 31 + hash t.1.toUInt64 + hash t.2) % 1000000007) 7}"

/-! # Endpoint lookup -/

def dyKey : Dyadic → Int × Int
  | .zero => (0, 0)
  | .ofOdd n k _ => (n, k)

/-- A key that separates distinct values with the same minimal polynomial. -/
def canonKey (r : RAN) : List Int × (Int × Int) × (Int × Int) × Int :=
  let s := r.toAlgebraic.rep.1.square
  (r.toAlgebraic.p.coeffs.toList, dyKey s.re, dyKey s.im, s.prec)

def canonTable (es : Array RAN) : Std.HashMap (List Int × (Int × Int) × (Int × Int) × Int) (List Nat) :=
  es.zipIdx.foldl (init := {}) fun m (e, j) =>
    m.insert (canonKey e) (j :: m.getD (canonKey e) [])

def canonIndex (es : Array RAN)
    (t : Std.HashMap (List Int × (Int × Int) × (Int × Int) × Int) (List Nat)) (r : RAN) :
    Option Nat :=
  (t.getD (canonKey r) []).find? fun j => es[j]! == r

/-- `∏_{i=1}^{D} (x - i) - 1`, irreducible. At the screened sizes `D = 8, 12, 16` it has `D` real
roots (the lookup cases record the count); not for every `D` (two at `D = 4`). -/
def schur (D : Nat) : Poly 1 :=
  (List.range D).foldl (fun acc (i : Nat) => acc * (MvPoly.X 0 - MvPoly.C (Int.ofNat i + 1))) 1 - 1

/-! # Coefficient groups after a coordinate -/

def coeffsAfterH (j : Nat) (g : KPoly) : List KPoly := Id.run do
  let mut idx : Std.HashMap (List Nat) Nat := {}
  let mut out : Array (Array (List Nat × Int)) := #[]
  for (e, c) in g do
    let τ := e.drop (j + 1)
    match idx[τ]? with
    | some i => out := out.modify i (·.push (e.take (j + 1), c))
    | none =>
      idx := idx.insert τ out.size
      out := out.push #[(e.take (j + 1), c)]
  return out.toList.map (·.toList)

/-- Dense in `k` coordinates of degree `d`, in descending lexicographic order. -/
def denseK : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k + 1, d => (List.range (d + 1)).reverse.flatMap fun a => (denseK k d).map (a :: ·)

def kdense (k d : Nat) : KPoly := (denseK k d).zipIdx.map fun (e, i) => (e, (i % 7 : Int) - 3)

def kSig (l : List KPoly) : String :=
  let h : UInt64 := l.foldl (fun a q => mixHash a (hash q)) 7
  s!"{l.length}:{h}"

/-! # Specialization -/

open LiteralSample in
def specializeArr (coords : List (ZPoly × Nat)) (j : Nat) (f : KPoly) : BPoly :=
  let tables := powerTables (coords.take (j - 1)) ((degrees f).take (j - 1))
  let D := f.foldl (fun d t => max d (t.1.getD (j - 1) 0)) 0
  let acc := f.foldl (init := Array.replicate (D + 1) (0 : ZPoly)) fun a t =>
    a.modify (t.1.getD (j - 1) 0) (· + constZ t.2 * termValue tables (t.1.take (j - 1)))
  DensePoly.ofCoeffs (if f.isEmpty then #[] else acc)

def zp (l : List Int) : ZPoly := DensePoly.ofCoeffs l.toArray

def bSig (p : BPoly) : String :=
  s!"{p.size}:{p.toArray.foldl (fun a c => (a * 131 + c.toArray.foldl (fun b x => (b * 17 + hash x.toInt64.toUInt64) % 1000000007) 0) % 1000000007) 1}"

/-! # Required families -/

open Covering Cert in
/-- `requiredProjectionM` with the family indexed as an array. -/
def requiredArr {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (fam : List KPoly)
    (fams : List (List Nat)) : m (List KPoly) := do
  let famA := fam.toArray
  let mut out : Array KPoly := #[]
  for q in fams do
    tick
    out := out ++ (← match q with
      | [q] => match famA[q]? with
        | some f => Cert.projectionM tick k [f]
        | none => pure []
      | [q, d] => match famA[q]?, famA[d]? with
        | some f, some g => crossM tick k f g
        | _, _ => pure []
      | _ => pure [])
  return eraseDupsOn id out.toList

/-- `y - (i + 1) x - (i + 1)` as a kernel list in `x, y`. -/
def lineK (i : Nat) : KPoly :=
  [([1, 0], -(Int.ofNat i + 1)), ([0, 1], 1), ([0, 0], -(Int.ofNat i + 1))]

end PrdScreen

open PrdScreen

def main (args : List String) : IO UInt32 := do
  let [trial, order, arm] := args | IO.eprintln "usage: <trial> <order> <arm>"; return 2
  let b := arm == "B"
  let line (case : String) (f : Unit → IO String) : IO Unit := do
    let t0 ← IO.monoNanosNow
    let r ← f ()
    let t1 ← IO.monoNanosNow
    IO.println s!"{trial},{order},{arm},{case},{t1 - t0},{r}"
    (← IO.getStdout).flush
  -- C6: powers of a lead coefficient.
  for (name, p, ns) in [("uni8", uni 8, [8, 32, 128]), ("uni32", uni 32, [8, 32, 128]),
      ("lin3", lin 3, [4, 8, 16, 32]), ("lin6", lin 6, [4, 8, 12])] do
    for n in ns do
      line s!"pow-{name}-{n}" fun _ => pure (packedSig (if b then powSq p n else Chain.pow p n))
  -- C9: one minimal polynomial with D real roots, every root looked up once.
  for D in [8, 12, 16] do
    let es := rootsOver (#[] : Array RAN) (schur D)
    let reps := 200
    line s!"lookup-{D}" fun _ => do
      let mut hits := 0
      for _ in [0:reps] do
        if b then
          let t := canonTable es
          for r in es do if (canonIndex es t r).isSome then hits := hits + 1
        else
          let t := endpointTable es
          for r in es do if (endpointIndex es t r).isSome then hits := hits + 1
      return s!"{es.size}:{hits}"
    line s!"rootindex-{D}" fun _ => do
      let mut acc := 0
      for _ in [0:reps] do
        if b then
          let t := canonTable es
          for r in es do acc := acc + ((canonIndex es t r).getD 0)
        else
          for r in es do acc := acc + ((es.findIdx? (· == r)).getD 0)
      return s!"{acc}"
  -- C11(a): required families indexed in a list of `N` members, every member a singleton.
  for N in [250, 1000, 4000] do
    let fam := (List.range N).map lineK
    let fams := (List.range N).map ([·])
    line s!"required-{N}" fun _ => pure (kSig (if b then Id.run (requiredArr (pure ()) 1 fam fams)
      else Id.run (Covering.requiredProjectionM (pure ()) 1 fam fams)))
  -- C11: coefficient groups of a dense member after its first coordinate.
  for (k, d) in [(3, 8), (3, 16), (4, 6)] do
    let g := kdense k d
    line s!"coeffsAfter-{k}-{d}" fun _ =>
      pure (kSig (if b then coeffsAfterH 0 g else Hex.CAD.Cert.coeffsAfter 0 g))
  -- C3: specialization of a dense member of level 3.
  let coords := [(zp [1, 1], 1), (zp [-2, 0, 1], 2)]
  for d in [8, 16, 32] do
    let f := kdense 3 d
    line s!"specialize-{d}" fun _ =>
      pure (bSig (if b then specializeArr coords 3 f else LiteralSample.specialize coords 3 f))
  return 0
