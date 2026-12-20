/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCoverings.Corpus

/-!
Fallback counter for the sector walks (`Cert.checkSectorWalk`, `Covering.checkSectorWalk`),
measurement only, not a library target. For every unsat corpus case it exports the `Cert`
refutation and the `Covering` refutations under Collins' and McCallum's operators, and at every
sector child counts the members, the children whose members are out of order (the walk falls
back to `checkSector`), and the member reads whose fact at the walk position belongs to another
member (`readAt` falls back to `lookup`).

`hexcoverings_scan_count` prints `format,case,sectors,members,unordered,lookups` per exported
certificate and a `total` line.
-/

open Hex Hex.RealFormula Hex.Coverings

namespace Hex.Coverings.ScanCount

structure Tally where
  sectors : Nat := 0
  members : Nat := 0
  unordered : Nat := 0
  lookups : Nat := 0
  deriving Inhabited

def Tally.add (a b : Tally) : Tally :=
  ⟨a.sectors + b.sectors, a.members + b.members, a.unordered + b.unordered, a.lookups + b.lookups⟩

def increasing : List Nat → Bool
  | a :: b :: rest => a < b && increasing (b :: rest)
  | _ => true

/-- Whether the head of a walk is a fact of `f` at level `j`. -/
def hit (j : Nat) (s : Cert.Counts) (f : KPoly) : Bool :=
  match s with
  | (j', f', _) :: _ => j' == j && f' == f
  | [] => false

/-- Lookups the walk falls back to over increasing members `ms`. -/
def misses (j : Nat) (pts : List (Option Cert.Counts)) : List Nat → Nat → List KPoly →
    Cert.Counts → List Cert.Counts → Nat
  | [], _, _, _, _ => 0
  | _ :: _, _, [], _, _ => 0
  | g :: gs, i, f :: fs, sc, ss =>
    if g == i then
      let here := (if hit j sc f then 0 else 1) +
        ((pts.zip ss).filter fun (p, s) => p.isSome && !hit j s f).length
      here + misses j pts gs (i + 1) fs sc.tail (ss.map (·.tail))
    else misses j pts (g :: gs) (i + 1) fs sc.tail (ss.map (·.tail))

def sector (j : Nat) (fam : List KPoly) (cs : Cert.Counts) (pts : List (Option Cert.Counts))
    (members : List Nat) : Tally :=
  if increasing members then
    { sectors := 1, members := members.length,
      lookups := misses j pts members 0 fam (Cert.levelFacts j cs)
        (pts.map fun p => Cert.boundFacts j (some p)) }
  else { sectors := 1, members := members.length, unordered := 1 }

mutual
partial def certNode (k : Nat) (fam : List KPoly) (pts : List (Cert.Boundary × Cert.Counts)) :
    Cert.Node → Tally
  | .conflict cell ms p _ => here cell ms p
  | .split cell ms p c => (here cell ms p).add (certCover (k + 1) c)
where
  here (cell : Cert.Cell) (ms : List Nat) (p : Cert.Point) : Tally :=
    match cell, p.counts with
    | .sector lo hi, some cs =>
      sector (k + 1) fam cs ((lo.toList ++ hi.toList).map (Cert.boundPoint pts)) ms
    | _, _ => {}

partial def certCover (k : Nat) : Cert.Cover → Tally
  | .mk fam _ chain children _ =>
    let pts := (chain.mapM fun (b : Cert.Boundary) => b.point.counts.map (b, ·)).getD []
    children.foldl (fun t c => t.add (certNode k fam pts c)) {}
end

mutual
partial def covNode (k : Nat) (fam : List KPoly) (pts : List (Covering.Bound × Cert.Counts)) :
    Covering.Node → Tally
  | .conflict cell ms p _ => here cell ms p
  | .split cell ms p c => (here cell ms p).add (covCover (k + 1) c)
where
  here (cell : Covering.Cell) (ms : List Nat) (p : Cert.Point) : Tally :=
    match cell, p.counts with
    | .sector lo hi, some cs =>
      sector (k + 1) fam cs ((lo.toList ++ hi.toList).map fun i => pts[i]?.map (·.2)) ms
    | _, _ => {}

partial def covCover (k : Nat) : Covering.Cover → Tally
  | .mk fam _ chain children _ _ =>
    let pts := (chain.mapM fun (b : Covering.Bound) => b.point.counts.map (b, ·)).getD []
    children.foldl (fun t c => t.add (covNode k fam pts c)) {}
end

def line (fmt name : String) (t : Tally) : String :=
  s!"{fmt},{name},{t.sectors},{t.members},{t.unordered},{t.lookups}"

def run : IO UInt32 := do
  IO.println "format,case,sectors,members,unordered,lookups"
  let mut total : Tally := {}
  for c in Corpus.all do
    let φ := c.formula
    let .unsat cov := search φ | continue
    if let some cert := Cert.refutation φ cov then
      let t := certCover 0 cert
      total := total.add t
      IO.println (line "cert" c.name t)
    for (fmt, op) in [("collins", Covering.Operator.collins), ("mccallum", .mcCallum)] do
      if let .ok cert := Covering.refutation φ cov {} op then
        let t := covCover 0 cert
        total := total.add t
        IO.println (line fmt c.name t)
  IO.println (line "total" "" total)
  return 0

end Hex.Coverings.ScanCount

def main : IO UInt32 := Hex.Coverings.ScanCount.run
