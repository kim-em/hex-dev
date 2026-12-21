/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealClosure.TowerRoots
import HexRealClosure.Trivial
import HexRealClosure.RootPolicy
import HexRealClosure.TowerRootPolicy
import HexRealClosure.RootFrame
import HexRealAlgebraic.Roots
import HexSignDet.Codec.Coefficients
import LeanBench
import Lean.Data.Json

/-!
# Phase-4 tower tables

Fixed input families for the Phase-4 tables in `reports/real-closure-phase4.md`:
the remaining trivial-path families, algebraic-coefficient and tower-depth
families, separated stage costs and certificate sizes.

`run Hex.RealClosure.Tables.<case>.<stage>` times one stage as a lean-bench
fixed benchmark. Each stage reruns one production operation on inputs retained
from one untimed native run of the same case, so stages are measured directly
rather than by subtracting inclusive timings. `emit` prints the functional and
size record of every case. `counts CASE` brackets one complete native root
computation with the markers read by the counting observer
(`scripts/bench/real_closure_tables.py`), then prints the case record and a
fingerprint of that computation's result; `exercise NAME` brackets one
computation that enters a counted path no case reaches.
-/

namespace Hex.RealClosure.Tables
open Hex.SignDet Tower

private def registry : BaseContext.Registry := fun _ => none
private def base : Context registry := Context.base (BaseContext.rational registry)

/-- A native context with one of its values. -/
structure Level where
  context : Context registry
  value : context.Value

/-- One input polynomial over `level.context`, with its exact root count and the
canonical backend's version of the same polynomial. Rational cases also keep
the rational polynomial for the trivial route. -/
structure Input where
  name : String
  family : String
  param : Nat
  level : Level
  poly : DensePoly level.context.Value
  canonical : RealAlgebraicPoly
  rational : Option (DensePoly Rat)
  depth : Nat
  realRoots : Nat

private def x {c : Context registry} : DensePoly c.Value := DensePoly.ofCoeffs #[0, 1]

private def natValue (c : Context registry) (n : Nat) : c.Value := (n : c.Value)

private def ratValue (q : Rat) : base.Value := ⟨q⟩

private def canonicalPoly (coefficients : Array RealAlgebraicNumber) : RealAlgebraicPoly :=
  RealAlgebraicPoly.ofArray coefficients

/-- Coefficient convolution, since the canonical carrier has no decidable equality. -/
private def convolve (a b : Array RealAlgebraicNumber) : Array RealAlgebraicNumber :=
  (Array.range (a.size + b.size - 1)).map fun k =>
    (List.range (k + 1)).foldl (fun acc i =>
      if i < a.size && k - i < b.size then acc + a[i]! * b[k - i]! else acc) 0

private def canonicalProduct (factors : List (Array RealAlgebraicNumber)) : RealAlgebraicPoly :=
  canonicalPoly (factors.foldl convolve #[1])

private def rationalCase (family : String) (param : Nat) (factors : List (Array Rat))
    (real : Nat) : Input :=
  let p : DensePoly Rat := factors.foldl (fun acc f => acc * DensePoly.ofCoeffs f) 1
  { name := s!"{family}{param}", family := family, param := param, level := ⟨base, 0⟩
    poly := DensePoly.ofCoeffs (p.toArray.map ratValue)
    canonical := Trivial.Rational.polynomial p, rational := some p, depth := 0
    realRoots := real }

/-- Degree 8 and squarefree, with the `r` real roots `1..r` and the `(8-r)/2`
irreducible quadratics `X² + j`. -/
private def realCount (r : Nat) : Input :=
  rationalCase "realcount" r
    ((List.range r).map (fun i => #[-((i + 1 : Nat) : Rat), 1]) ++
      (List.range ((8 - r) / 2)).map (fun j => #[((j + 1 : Nat) : Rat), 0, 1])) r

/-- The `k` nondyadic rational roots `i + 4/3`, from `3X - (3i + 4)`. -/
private def nondyadic (k : Nat) : Input :=
  rationalCase "nondyadic" k ((List.range k).map (fun i => #[-((3 * i + 4 : Nat) : Rat), 3])) k

/-- The `n` distinct integer roots `1..n`. -/
private def distinct (n : Nat) : Input :=
  rationalCase "distinct" n ((List.range n).map (fun i => #[-((i + 1 : Nat) : Rat), 1])) n

/-- The positive root of `X² - a` over a native level. -/
private def sqrtLevel (level : Level) : Except String Level := do
  let c := level.context
  let head : DensePoly c.Value := x * x - DensePoly.C level.value
  match c.roots? head with
  | .ok (.finite [_, upper]) => return ⟨upper.root.context, upper.root.value⟩
  | .ok _ => throw "square-root level: expected two roots"
  | .error _ => throw "square-root level: producer failed"

/-- `α₀ = 2`, `α₁ = √2` and `αⱼ₊₁ = √αⱼ`, each the positive root. -/
private def tower : Nat → Except String Level
  | 0 => pure ⟨base, natValue base 2⟩
  | d + 1 => do sqrtLevel (← tower d)

/-- The canonical `αⱼ`: the positive root of `X^(2^j) - 2`. -/
private def canonicalTower (d : Nat) : Except String RealAlgebraicNumber := do
  if d = 0 then return RealAlgebraicNumber.ofRat 2
  let coefficients := ((Array.replicate (2 ^ d + 1) (0 : RealAlgebraicNumber)).set! 0
    (RealAlgebraicNumber.ofRat (-2))).set! (2 ^ d) 1
  match (canonicalPoly coefficients).roots with
  | .finite roots =>
    match roots.toList with
    | [_, upper] => return upper.root
    | _ => throw "canonical tower: expected two real roots"
  | .all => throw "canonical tower: unexpected zero polynomial"

/-- Over `ℚ(√2)`: `∏_{i<k} (X² - (i + 1 + √2))`, with `2k` real roots. -/
private def algebraic (k : Nat) : Except String Input := do
  let level ← tower 1
  let alpha ← match canonicalTower 1 with
    | .ok alpha => pure (ULift.up.{1} alpha)
    | .error e => throw e
  let alpha := alpha.down
  let c := level.context
  let factor (i : Nat) : DensePoly c.Value :=
    x * x - DensePoly.C (natValue c (i + 1) + level.value)
  let p := (List.range k).foldl (fun acc i => acc * factor i) (DensePoly.C 1)
  let canonical := canonicalProduct ((List.range k).map fun i =>
    #[-(RealAlgebraicNumber.ofRat ((i + 1 : Nat) : Rat) + alpha), 0, 1])
  return {
    name := s!"algebraic{k}", family := "algebraic", param := k, level := level, poly := p
    canonical := canonical, rational := none, depth := 1, realRoots := 2 * k }

/-- Over the depth-`d` tower: `X² - α_d`, with two real roots. -/
private def depthCase (d : Nat) : Except String Input := do
  let level ← tower d
  let alpha ← match canonicalTower d with
    | .ok alpha => pure (ULift.up.{1} alpha)
    | .error e => throw e
  let alpha := alpha.down
  return {
    name := s!"depth{d}", family := "depth", param := d, level := level
    poly := x * x - DensePoly.C level.value, canonical := canonicalPoly #[-alpha, 0, 1]
    rational := none, depth := d, realRoots := 2 }

/-- Over `ℚ(√2)`: `(X - s√2)(X - s√2 - 1)`. For `s = 1000` both roots lie
beyond every dyadic candidate, so the coefficient-height bound applies; capped
bisection leaves them in one cell, which BKR completes. -/
private def heightCase (s : Nat) : Except String Input := do
  let level ← tower 1
  let alpha ← match canonicalTower 1 with
    | .ok alpha => pure (ULift.up.{1} alpha)
    | .error e => throw e
  let alpha := alpha.down
  let c := level.context
  let root : c.Value := natValue c s * level.value
  let p : DensePoly c.Value := (x - DensePoly.C root) * (x - DensePoly.C (root + 1))
  let r := RealAlgebraicNumber.ofRat (s : Rat) * alpha
  return {
    name := s!"height{s}", family := "height", param := s, level := level, poly := p
    canonical := canonicalProduct [#[-r, 1], #[-(r + 1), 1]], rational := none, depth := 1
    realRoots := 2 }

/-- The registered case names, in schedule order. -/
def caseNames : List String :=
  ([0, 2, 4, 6, 8].map (s!"realcount{·}")) ++ ([2, 4, 6, 8].map (s!"nondyadic{·}")) ++
    ([10, 12, 14, 16].map (s!"distinct{·}")) ++ ([1, 2, 3, 4].map (s!"algebraic{·}")) ++
    ([1, 2, 3].map (s!"depth{·}")) ++ ["height1000"]

/-- Build one case by name. -/
def case? (name : String) : Except String Input := do
  let number (prefix_ : String) : Option Nat :=
    if name.startsWith prefix_ then (name.drop prefix_.length).toString.toNat? else none
  if let some r := number "realcount" then return realCount r
  if let some k := number "nondyadic" then return nondyadic k
  if let some n := number "distinct" then return distinct n
  if let some k := number "algebraic" then return ← algebraic k
  if let some d := number "depth" then return ← depthCase d
  if let some k := number "height" then return ← heightCase k
  throw s!"unknown case {name}"

/-! ## Retained production data -/

/-- Every node of a replay tree, in preorder: its unshared occurrences. -/
private def Replay.nodes {E : Type} [Zero E] [DecidableEq E] {Ctx : Type} :
    Replay E Ctx → List (Node E Ctx)
  | .leaf n => [n]
  | .split n l r => n :: (Replay.nodes l ++ Replay.nodes r)

/-- Re-solve one replay tree's moment systems with the production solvers: the
direct rational inverse at leaves and the tensor inverse at split nodes.
Returns the number of systems solved, or `none` on a mismatch. -/
private def Replay.solve {E : Type} [Zero E] [DecidableEq E] {Ctx : Type} :
    Replay E Ctx → Option Nat
  | .leaf n =>
    match solveSystem n.queries.length n.system.rows n.system.columns n.system.values with
    | .ok s => if s.counts = n.system.counts then some 1 else none
    | .error _ => none
  | .split n l r => do
    let a ← Replay.solve l
    let b ← Replay.solve r
    if h : (product l.node.rows r.node.rows).length = n.size then
      let inverse : Matrix Int n.size n.size := h ▸ parentInverse l.node r.node
      match solveScaled n.queries.length n.system.rows n.system.columns n.system.values
          (l.node.basis.denom * r.node.basis.denom) inverse with
      | .ok s => if s.counts = n.system.counts then some (a + b + 1) else none
      | .error _ => none
    else none

/-- Query production for one replay tree on its prepared domain: the tree's
query preprocessing, then each row's reduction, moment polynomial and Tarski
query. Returns the sum of the query values. -/
private def Replay.queries {E : Type} [Zero E] [DecidableEq E] [One E] [Add E] [Sub E]
    [Mul E] [NatCast E] [Neg E] [Inv E] {Ctx : Type}
    (domain : Sturm.PreparedDomain E) (t : Replay E Ctx) : Int :=
  let root := t.node
  let prepared := nodePreparation true domain root.queries none
  let start : Int := (QueryReduction.operands root.queries prepared).length
  (Replay.nodes t).foldl (fun acc n =>
    let operands := QueryReduction.operands n.queries n.preparation
    n.system.rows.toList.foldl (fun acc row =>
      let reduction := nodeReduction true domain operands row
      acc + (Sturm.certifyPrepared n.context domain (queryPoly operands row reduction)).value)
      acc) start

/-- Data retained from one untimed native run of a case. -/
structure Retained (c : Context registry) where
  poly : DensePoly c.Value
  factors : List (DensePoly c.Value)
  descriptors : List (Descriptor c.Value Signature c.sign c.signature)
  domains : List (Sturm.PreparedDomain c.Value)
  roots : Nat
  points : Nat

private def Retained.trees {c : Context registry} (r : Retained c) :
    List (Replay c.Value Signature) := r.descriptors.map (·.evidence)

/-- Run the native producer once, untimed, and retain its intermediate data. -/
private def retain (input : Input) : Except String (Retained input.level.context) := do
  let c := input.level.context
  let p := input.poly
  let (q, _) := ZeroFactor.remove p
  let factors := match Yun.decomposeRaw q with
    | .factors _ fs => fs.toList.map (·.1)
    | .zero => []
  match Roots.roots? c.sign c.signature p with
  | .error _ => throw s!"{input.name}: producer failed"
  | .ok .all => throw s!"{input.name}: unexpected all"
  | .ok (.error _) => throw s!"{input.name}: producer failed"
  | .ok (.finite entries) =>
    let descriptors := entries.filterMap fun e => match e.root with
      | .selected d => some d
      | .point _ => none
    let domains := descriptors.filterMap fun d =>
      Sturm.prepare c.sign d.evidence.node.head d.evidence.node.lower d.evidence.node.upper
    unless entries.length == input.realRoots do
      throw s!"{input.name}: expected {input.realRoots} roots, found {entries.length}"
    unless domains.length == descriptors.length do
      throw s!"{input.name}: descriptor domain preparation failed"
    return {
      poly := p, factors := factors, descriptors := descriptors, domains := domains
      roots := entries.length, points := entries.length - descriptors.length }

/-- A graph whose first split entry references the last entry (a forward
reference) or whose last entry references itself (a cycle). Both must be
rejected while validating the prefix, before any tree is expanded. -/
private def Dag.mutate {E : Type} [Zero E] [DecidableEq E] {Ctx : Type}
    (cycle : Bool) (g : Dag E Ctx) : Option (Dag E Ctx) :=
  let last := g.entries.size - 1
  let target := if cycle then
      (if (g.entries[last]?.bind (·.children)).isSome then some last else none)
    else g.entries.findIdx? (·.children.isSome)
  target.map fun i =>
    { g with entries := g.entries.modify i fun e => { e with children := some (last, last) } }

/-! ## Timed stages -/

/-- One timed stage, reading its inputs from a reference on every call. -/
abbrev Op := Unit → IO UInt64

private def expect (label : String) (ok : Bool) : IO UInt64 :=
  if ok then pure 1 else throw (IO.userError s!"tables: {label} mismatch")

/-- The stages of one case, each rerunning production code on retained inputs. -/
private def stages (input : Input) (retained : Retained input.level.context) :
    IO (List (String × Op)) := do
  let c := input.level.context
  -- The same hashing as `Tower.rootData`: values by their encoding, with
  -- exact node equality still checking every context.
  let _hv : Hashable c.Value := ⟨fun a => hash (c.codec.encode a)⟩
  let _hs : Hashable Signature := ⟨fun _ => 0⟩
  let ref ← IO.mkRef retained
  let canonical ← IO.mkRef input.canonical
  let rationalRef ← IO.mkRef input.rational
  let roots := retained.roots
  let complete : Op := fun _ => do
    match c.roots? (← ref.get).poly with
    | .ok (.finite entries) => expect "complete" (entries.length == roots)
    | _ => expect "complete" false
  -- The whole-line route that factors took before the height candidate,
  -- without its failed dyadic search.
  let whole : Op := fun _ => do
    match c.rootsWith? .whole (← ref.get).poly with
    | .ok (.finite entries) => expect "whole" (entries.length == roots)
    | _ => expect "whole" false
  let canonicalOp : Op := fun _ => do
    match (← canonical.get).roots with
    | .finite entries => expect "canonical" (entries.size == roots)
    | .all => expect "canonical" false
  let trivial : Op := fun _ => do
    match ← rationalRef.get with
    | none => expect "trivial input" false
    | some p =>
      match Trivial.Rational.roots 10378 p with
      | .finite entries => expect "trivial" (entries.size == roots)
      | .all => expect "trivial" false
  let yun : Op := fun _ => do
    let r ← ref.get
    let (q, _) := ZeroFactor.remove r.poly
    match Yun.decomposeRaw q with
    | .factors _ fs => expect "yun" (fs.size == r.factors.length)
    | .zero => expect "yun" false
  let isolate : Op := fun _ => do
    let r ← ref.get
    expect "isolate" (r.factors.all fun f => (Isolation.dispatch? c.sign f).isSome)
  let prepare : Op := fun _ => do
    let r ← ref.get
    let domains := r.trees.filterMap fun t =>
      Sturm.prepare c.sign t.node.head t.node.lower t.node.upper
    expect "prepare" (domains.length == r.trees.length)
  let queries : Op := fun _ => do
    let r ← ref.get
    let total := (r.domains.zip r.trees).foldl (fun acc (d, t) => acc + Replay.queries d t) (0 : Int)
    expect "queries" (total ≥ 0)
  let bkr : Op := fun _ => do
    let r ← ref.get
    let solved := r.trees.filterMap Replay.solve
    expect "bkr" (solved.length == r.trees.length)
  let replay : Op := fun _ => do
    let r ← ref.get
    expect "replay" (r.descriptors.all fun d => d.raw.check c.sign c.signature d.evidence)
  let dagReplay : Op := fun _ => do
    let r ← ref.get
    expect "dag replay" (r.descriptors.all fun d =>
      (Dag.replay? c.sign c.signature d.evidence.node.head d.evidence.node.lower
        d.evidence.node.upper d.evidence.node.queries (Dag.encode d.evidence)).isSome)
  let mutated (cycle : Bool) : Op := fun _ => do
    let r ← ref.get
    expect "mutated graph rejection" (r.descriptors.all fun d =>
      match Dag.mutate cycle (Dag.encode d.evidence) with
      | none => true
      | some g => (Dag.replay? c.sign c.signature d.evidence.node.head d.evidence.node.lower
          d.evidence.node.upper d.evidence.node.queries g).isNone)
  let serialize : Op := fun _ => do
    let r ← ref.get
    let bytes := r.descriptors.foldl (fun acc d => acc + (rootData c.codec d).writeBytes.size) 0
    expect "serialize" (bytes > 0 || r.descriptors.isEmpty)
  let child : Op := fun _ => do
    let r ← ref.get
    expect "child" (r.descriptors.all fun d => (c.adjoin? d).isSome)
  let coefficientSigns : Op := fun _ => do
    let r ← ref.get
    let signs := r.poly.toArray.foldl (fun acc v => acc + (c.sign v).natAbs) 0
    expect "coefficient signs" (signs > 0)
  -- Depth cases also time the whole tower: building it from the rational base
  -- (producer), reconstructing its context from the signature through every
  -- level's frame (replay), and reading the top frame over its parent alone.
  let depthOps : List (String × Op) ← if input.family != "depth" then pure [] else do
    let parent := tower (input.depth - 1)
    let some frame := c.signature.roots.getLast? | throw (IO.userError "tables: no top frame")
    let towerRef ← IO.mkRef input.depth
    let signatureRef ← IO.mkRef c.signature
    let frameRef ← IO.mkRef frame
    let build : Op := fun _ => do
      expect "tower" (match tower (← towerRef.get) with | .ok _ => true | .error _ => false)
    let reconstruct : Op := fun _ => do
      expect "reconstruct" (match (Catalog.empty registry).reconstruct (← signatureRef.get) with
        | .ok _ => true | .error _ => false)
    let readTop : Op := fun _ => do
      let frame ← frameRef.get
      expect "frame" (match parent with
        | .ok parent => match parent.context.readFrame frame with | .ok _ => true | .error _ => false
        | .error _ => false)
    pure [("tower", build), ("reconstruct", reconstruct), ("frame", readTop)]
  let common := [("complete", complete), ("whole", whole), ("canonical", canonicalOp), ("yun", yun),
    ("isolate", isolate), ("prepare", prepare), ("queries", queries), ("bkr", bkr),
    ("replay", replay), ("dagreplay", dagReplay), ("dagforward", mutated false),
    ("dagcycle", mutated true), ("serialize", serialize),
    ("child", child), ("coeffsigns", coefficientSigns)]
  let common := common ++ depthOps
  return if input.rational.isSome then common ++ [("trivial", trivial)] else common

/-! ## Functional and size records -/

/-- Maximum numerator or denominator bit length over rational coefficients. -/
private def ratBits (p : DensePoly Rat) : Nat :=
  p.toArray.foldl (fun acc q => max acc (max (q.num.natAbs.log2 + 1) (q.den.log2 + 1))) 0

/-- Functional and size record for one case. Nothing here is timed. -/
private def describe (input : Input) (r : Retained input.level.context) : Lean.Json :=
  let c := input.level.context
  letI : Hashable c.Value := ⟨fun a => hash (c.codec.encode a)⟩
  letI : Hashable Signature := ⟨fun _ => 0⟩
  let trees := r.trees
  let occurrences := trees.foldl (fun acc t => acc + (Replay.nodes t).length) 0
  let graphs := r.descriptors.map fun d => Dag.encode d.evidence
  let nodes := graphs.foldl (fun acc g => acc + g.entries.size) 0
  let edges := graphs.foldl (fun acc g =>
    acc + (g.entries.filter (·.children.isSome)).size * 2) 0
  let rows := trees.foldl (fun acc t =>
    acc + (Replay.nodes t).foldl (fun acc n => acc + n.size) 0) 0
  let maxSize := trees.foldl (fun acc t =>
    (Replay.nodes t).foldl (fun acc n => max acc n.size) acc) 0
  let bytes := r.descriptors.map fun d => (rootData c.codec d).writeBytes.size
  let ctxCodec := contextCodec c.signature
  let graphBytes := r.descriptors.map fun d =>
    (Codec.graph c.codec ctxCodec (Dag.encode d.evidence)).writeBytes.size
  let encodings := r.descriptors.map fun d =>
    (Codec.graph c.codec ctxCodec (Dag.encode d.evidence)).writeBytes.toList
  let distinctEvidence := (encodings.eraseDups).length
  let coefficients := graphs.foldl (fun acc g => acc + (Codec.Coefficients.graph g).length) 0
  let coefficientBytes := graphs.foldl (fun acc g => acc +
    ((Codec.Coefficients.graph g).map fun v => (c.codec.encode v).writeBytes.size).foldl
      (· + ·) 0) 0
  let denominatorBits := trees.foldl (fun acc t =>
    (Replay.nodes t).foldl (fun acc n => max acc (n.system.denominator.natAbs.log2 + 1)) acc) 0
  let maxCount := trees.foldl (fun acc t =>
    (Replay.nodes t).foldl (fun acc n => n.system.counts.toList.foldl
      (fun acc k => max acc k.natAbs) acc) acc) 0
  let signatureBytes := c.signature.literal.toJson.writeBytes.size
  let forward := graphs.filterMap (Dag.mutate false) |>.length
  let cycles := graphs.filterMap (Dag.mutate true) |>.length
  let inputBytes := (input.poly.toArray.map fun v => (c.codec.encode v).writeBytes.size).foldl
    (· + ·) 0
  Lean.Json.mkObj [
    ("case", Lean.toJson input.name), ("family", Lean.toJson input.family),
    ("param", Lean.toJson input.param), ("depth", Lean.toJson input.depth),
    ("degree", Lean.toJson input.poly.natDegree), ("roots", Lean.toJson r.roots),
    ("points", Lean.toJson r.points), ("descriptors", Lean.toJson r.descriptors.length),
    ("factor_degrees", Lean.toJson (r.factors.map (·.natDegree))),
    ("thom_lengths", Lean.toJson (r.descriptors.map (·.raw.signs.length))),
    ("tree_occurrences", Lean.toJson occurrences), ("dag_nodes", Lean.toJson nodes),
    ("dag_edges", Lean.toJson edges), ("moment_rows", Lean.toJson rows),
    ("max_system", Lean.toJson maxSize), ("descriptor_bytes", Lean.toJson bytes),
    ("graph_bytes", Lean.toJson graphBytes), ("distinct_evidence", Lean.toJson distinctEvidence),
    ("graph_coefficients", Lean.toJson coefficients),
    ("graph_coefficient_bytes", Lean.toJson coefficientBytes),
    ("max_denominator_bits", Lean.toJson denominatorBits), ("max_count", Lean.toJson maxCount),
    ("context_signature_bytes", Lean.toJson signatureBytes),
    ("forward_mutations", Lean.toJson forward), ("cycle_mutations", Lean.toJson cycles),
    ("input_coefficient_bytes", Lean.toJson inputBytes),
    ("input_bits", Lean.toJson ((input.rational.map ratBits).getD 0))]

/-- A prepared case: its record, timed stages and the counted region. -/
structure Prepared where
  name : String
  record : Lean.Json
  stages : List (String × Op)

private def prepareCase (name : String) : IO Prepared := do
  match case? name with
  | .error message => throw (IO.userError message)
  | .ok input =>
    match retain input with
    | .error message => throw (IO.userError message)
    | .ok r => return ⟨input.name, describe input r, ← stages input r⟩

/-- Register every stage of a case as a lean-bench fixed benchmark. Each call
returns hash 1 after its exact result check. -/
private def register (case : Prepared) : IO Unit := do
  for (stage, op) in case.stages do
    LeanBench.registerFixed
      { name := (`Hex.RealClosure.Tables).str case.name |>.str stage, hashable := true,
        config := { expectedHash := some 1, warmupFirstIter := true, maxSecondsPerCall := 300.0 } }
      fun count => do
        if count == 0 then return (0, none)
        let t₀ ← IO.monoNanosNow
        let h₀ ← op ()
        LeanBench.blackBox h₀
        for _ in [1:count] do
          LeanBench.blackBox (← op ())
        let t₁ ← IO.monoNanosNow
        return (t₁ - t₀, some h₀)

/-- The case named by a benchmark argument `Hex.RealClosure.Tables.<case>.<stage>`. -/
private def benchCase? (argument : String) : Option String :=
  match argument.splitOn "." with
  | ["Hex", "RealClosure", "Tables", case, _] => some case
  | _ => none

/-- The exact native result: each root's multiplicity, child-context signature
literal and encoded value, as byte sizes and hashes. -/
private def fingerprint {c : Context registry} (entries : List (RootEntry c)) : Lean.Json :=
  Lean.toJson (entries.map fun e =>
    let literal := e.root.context.signature.literal.toJson.writeBytes
    let value := (e.root.context.codec.encode e.root.value).writeBytes
    [e.multiplicity, literal.size, (hash literal).toNat, value.size, (hash value).toNat])

/-- Run one case's complete native root computation between the markers read
by the counting observer, then print its record and the exact result of that
counted computation. -/
private def counted (name : String) (whole := false) : IO Unit := do
  let case ← prepareCase name
  match case? name with
  | .error message => throw (IO.userError message)
  | .ok input =>
    let poly ← IO.mkRef input.poly
    let error ← IO.getStderr
    error.putStr "METI BEGIN\n"
    error.flush
    let c := input.level.context
    let q ← poly.get
    let produced := if whole then c.rootsWith? .whole q else c.roots? q
    match produced with
    | .ok (.finite entries) =>
      error.putStr "METI END\n"
      error.flush
      -- The record describes the standard route; a whole-line count prints
      -- only the case and its own result.
      IO.println (if whole then Lean.Json.mkObj [("case", name), ("policy", "whole")]
        else case.record).compress
      IO.println (fingerprint entries).compress
    | _ => throw (IO.userError s!"tables: {name}: counted computation failed")

/-- The roots of `(X² - 2)(X² - 3)²` over `ℚ`: two squarefree factors whose
roots are ordered against each other. -/
private def mixedPoly : DensePoly base.Value :=
  let q (a : Nat) : DensePoly base.Value := x * x - DensePoly.C (natValue base a)
  q 2 * q 3 * q 3

/-- `√2` as a root of the squarefree, reducible head `(X² - 2)(X² - 3)`. -/
private def reducibleLevel : Except String Level := do
  let q (a : Nat) : DensePoly base.Value := x * x - DensePoly.C (natValue base a)
  match base.roots? (q 2 * q 3) with
  | .ok (.finite [_, _, root, _]) => return ⟨root.root.context, root.root.value⟩
  | .ok _ => throw "reducible level: expected four roots"
  | .error _ => throw "reducible level: producer failed"

/-- Counter exercises: computations outside the measured families that enter
paths those families do not, so that a counter which stops counting fails the
counts capture instead of reading zero. `comparison` orders the roots of two
squarefree factors of `mixedPoly`; `split` inverts `α² - 3` at `α = √2` over
the head `(X² - 2)(X² - 3)`, whose gcd with the head is `X² - 3`. -/
private def exercise (name : String) : IO Unit := do
  let error ← IO.getStderr
  match name with
  | "comparison" =>
    let poly ← IO.mkRef mixedPoly
    let q ← poly.get
    error.putStr "METI BEGIN\n"
    error.flush
    match base.roots? q with
    | .ok (.finite entries) =>
      error.putStr "METI END\n"
      error.flush
      IO.println (Lean.Json.mkObj [("exercise", name)]).compress
      IO.println (fingerprint entries).compress
    | _ => throw (IO.userError "tables: comparison exercise failed")
  | "split" =>
    match reducibleLevel with
    | .error message => throw (IO.userError message)
    | .ok level =>
    let c := level.context
    let operand ← IO.mkRef (level.value * level.value - natValue c 3)
    let a ← operand.get
    error.putStr "METI BEGIN\n"
    error.flush
    let inverse := a⁻¹
    let bytes := (c.codec.encode inverse).writeBytes
    error.putStr "METI END\n"
    error.flush
    IO.println (Lean.Json.mkObj [("exercise", name)]).compress
    IO.println (Lean.toJson [bytes.size, (hash bytes).toNat]).compress
  | _ => throw (IO.userError s!"tables: unknown exercise {name}")

/-- Each root in output order under one isolation policy: a point's encoded
value, or a descriptor's endpoints and Thom sign word. -/
private def rootList (policy : Isolation.Policy) (input : Input) : Lean.Json :=
  let c := input.level.context
  let endpoint : Endpoint c.Value → Lean.Json
    | .finite a => .str (String.fromUTF8! (c.codec.encode a).writeBytes)
    | .negInf => "-inf"
    | .posInf => "+inf"
  match Roots.Policy.roots? policy c.sign c.signature input.poly with
  | .ok (.finite entries) => Lean.toJson (entries.map fun e =>
      match e.root with
      | .point a => Lean.Json.mkObj [("point", .str (String.fromUTF8! (c.codec.encode a).writeBytes)),
          ("multiplicity", Lean.toJson e.multiplicity)]
      | .selected d => Lean.Json.mkObj [("lower", endpoint d.raw.lower),
          ("upper", endpoint d.raw.upper), ("signs", Lean.toJson d.raw.signs),
          ("multiplicity", Lean.toJson e.multiplicity)])
  | _ => "failed"

/-- Root lists under the standard and whole-line policies, for comparing root
counts, order and descriptor intervals. -/
private def intervals (name : String) : IO Unit := do
  match case? name with
  | .error message => throw (IO.userError message)
  | .ok input =>
    IO.println (Lean.Json.mkObj [("case", name),
      ("standard", rootList .standard input), ("whole", rootList .whole input)]).compress

/-- Before a height case is timed: both policies return simple roots with the
same Thom words in the same order. With all derivatives queried, a Thom word
names one root of the head, so the two arms compute the same roots. -/
private def checkPolicies (name : String) : IO Unit := do
  match case? name with
  | .error message => throw (IO.userError message)
  | .ok input =>
    let words (policy : Isolation.Policy) : Option (List (Lean.Json × Lean.Json)) :=
      match rootList policy input with
      | .arr roots => roots.toList.mapM fun root =>
          match root.getObjVal? "signs", root.getObjVal? "multiplicity" with
          | .ok signs, .ok multiplicity => some (signs, multiplicity)
          | _, _ => none
      | _ => none
    match words .standard, words .whole with
    | some standard, some whole =>
      unless standard.length == input.realRoots && standard == whole &&
          standard.all (·.2 == Lean.toJson (1 : Nat)) do
        throw (IO.userError s!"tables: {name}: policies disagree")
    | _, _ => throw (IO.userError s!"tables: {name}: policy roots failed")

end Hex.RealClosure.Tables

open Hex.RealClosure.Tables in
def main (args : List String) : IO UInt32 := do
  match args with
  | ["emit"] =>
    for name in caseNames do
      IO.println (← prepareCase name).record.compress
    return 0
  | ["counts", name] => counted name; return 0
  | ["counts", name, "whole"] => counted name (whole := true); return 0
  | ["exercise", name] => exercise name; return 0
  | ["intervals", name] => intervals name; return 0
  | _ =>
    -- Prepare only the cases a command names; `list` prepares all of them.
    let named := args.filterMap benchCase?
    let names := if named.isEmpty then caseNames else named.eraseDups
    for name in names do
      if name.startsWith "height" then checkPolicies name
      register (← prepareCase name)
    LeanBench.Cli.dispatch args
