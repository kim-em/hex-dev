/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealClosure.AlgebraicCodec
import HexRealClosure.AlgebraicContext
import HexRealClosure.CompleteRoots
import HexRealClosure.BaseJson
import HexRealClosure.RatBase
import LeanBench
import Lean.Data.Json

/-!
# Algebraic five-stage tower over `ℚ(ε)`

The workload keeps the five defining polynomials of the archived `tower8.py`
over one positive infinitesimal `ε` and selects the least real root at every
stage. Z3's `MkRoots` lists `ε − √2` before `−√2` at `r₀`, so the archived
script's index-zero selection is not the least root there.
The archived script's real constants `π` (in the third coefficient of `r₃`)
and `e` (in the second coefficient of `r₄`) are replaced by the integers 3
and 2, so the tower uses no constant whose algebraic independence is unknown.
It is a separate workload, not an execution of the archived `tower8`:

* `r₀`: `(X² − 2)((X − ε)² − 2)` over `ℚ(ε)`;
* `r₁`: `(2ε⁴ − 8ε² + 8)X² + (16 − 20ε² + 8ε⁴ − ε⁶)r₀ − 8ε⁵ + 32ε³ − 32ε`;
* `r₂`: `X⁴ + 3X³ + r₁X² − 1`;
* `r₃`: `X⁵ + r₁X³ + 3r₂X² − 3`;
* `r₄`: `8X⁵ + r₃X⁴ + 2X² + X − 7`.

Each stage runs the production complete-root operation `Roots.roots?` on the
actual stage polynomial over the previous carrier and adjoins its least root.

The two arms differ only in the coefficient cleanliness predicate passed to
`Algebraic.Context.adjoin`. The eager arm passes the predecessor's production
predicate, so a level whose selected defining factor is monic with clean
coefficients reduces every stored value modulo it. The clean arm passes `fun _ => false`,
so no level reduces. Defining polynomials, isolation policy, sign queries and
selected root indices are identical. The common semantic domain of the
`compare` pair is this single tower; each arm returns a hash of the root
counts, multiplicities, Thom signs and isolating endpoints at every stage.
-/

namespace Hex.RealClosure.TowerMeasurements

open SignDet

private def registry : BaseContext.Registry := fun _ => none
private abbrev q := BaseContext.rational registry
private abbrev base := q.infinitesimalRat
private abbrev E₀ := BaseContext.Element base

private def text (j : Codec.Json) : String :=
  (String.fromUTF8? j.writeBytes).getD "<invalid>"

private def endpoint {E : Type} (encode : E → Codec.Json) : Endpoint E → String
  | .negInf => "-inf"
  | .posInf => "+inf"
  | .finite a => text (encode a)

/-- One isolated stage: the adjoined context and the arm-independent record of
the complete-root output and selected descriptor. -/
structure Stage (E : Type) [Zero E] [DecidableEq E] [One E] [Add E] [Neg E]
    [Sub E] [Mul E] [Inv E] [Div E] [NatCast E] (sign : E → Int) where
  context : Algebraic.Context E Unit sign ()
  roots : Nat
  multiplicities : List Nat
  record : String
  headDegree : Nat

/-- Isolate all real roots of `head` with the production operation and adjoin
the least one. `cleanCoeff` is the only arm-dependent input. -/
@[nospecialize] def isolate {E : Type} [Zero E] [DecidableEq E] [One E] [Add E] [Neg E]
    [Sub E] [Mul E] [Inv E] [Div E] [NatCast E] (sign : E → Int)
    (encode : E → Codec.Json) (cleanCoeff : E → Bool) (head : DensePoly E) :
    Except String (Stage E sign) :=
  match Roots.roots? sign () head with
  | .error error => .error s!"isolation failed: {repr error}"
  | .ok (.error error) => .error s!"isolation failed: {repr error}"
  | .ok .all => .error "zero stage polynomial"
  | .ok (.finite entries) =>
    match entries with
    | [] => .error "stage has no real root"
    | first :: _ =>
      match first.root with
      | .point _ => .error "least root lies in the coefficient field"
      | .selected descriptor =>
        let raw := descriptor.raw
        let mults := entries.map (·.multiplicity)
        .ok { context := Algebraic.Context.adjoin descriptor cleanCoeff
              roots := entries.length, multiplicities := mults
              record := s!"{entries.length}|{mults}|{raw.indices}|{raw.signs}|" ++
                s!"{endpoint encode raw.lower}|{endpoint encode raw.upper}"
              headDegree := head.natDegree }

/-- Value of `p` at the generator of `context`, by Horner evaluation. -/
@[nospecialize] def evalAtRoot {E : Type} [Zero E] [DecidableEq E] [One E] [Add E] [Neg E]
    [Sub E] [Mul E] [Inv E] [Div E] [NatCast E] {sign : E → Int}
    {context : Algebraic.Context E Unit sign ()} (p : DensePoly E) :
    Algebraic.Element context :=
  let x : Algebraic.Element context := Algebraic.Element.ofPoly (DensePoly.monomial 1 1)
  p.toArray.foldr (fun c acc => acc * x + Algebraic.Element.ofCoeff c) 0

/-- Per-stage observations. `isolationNanos` covers the complete-root call,
descriptor selection and encoding, and `Context.adjoin`, including any query
preparation it performs at construction. The equation and generator sign
checks run after that interval. -/
structure Observation where
  stage : String
  degree : Nat
  roots : Nat
  multiplicities : List Nat
  record : String
  isolationNanos : Nat
  equationSign : Int
  generatorSign : Int
  definitionReduces : Bool
  deriving Lean.ToJson

private def eps : E₀ := BaseContext.Element.infinitesimalRat q

private def poly {E : Type} [Zero E] [DecidableEq E] (cs : Array E) : DensePoly E :=
  DensePoly.ofCoeffs cs

private def nat {E : Type} [NatCast E] (n : Nat) : E := NatCast.natCast n

/-- The `r₀` defining polynomial over `ℚ(ε)`, ascending. -/
def head₀ : DensePoly E₀ :=
  let e := eps
  poly #[4 - 2 * e * e, 4 * e, e * e - 4, -2 * e, 1]

/-- Run one stage: isolate `head`, record its observation, and return the
adjoined context. -/
@[nospecialize] def step {E : Type} [Zero E] [DecidableEq E] [One E] [Add E] [Neg E]
    [Sub E] [Mul E] [Inv E] [Div E] [NatCast E] (sign : E → Int)
    (encode : E → Codec.Json) (cleanCoeff : E → Bool) (clock : Bool) (name : String)
    (head : DensePoly E) : IO (Algebraic.Context E Unit sign () × Observation) := do
  let input ← IO.mkRef head
  let head ← input.get
  let start ← if clock then IO.monoNanosNow else pure 0
  match isolate sign encode cleanCoeff head with
  | .error e => throw (IO.userError s!"{name}: {e}")
  | .ok s =>
    let stop ← if clock then IO.monoNanosNow else pure 0
    let C := s.context
    let r : Algebraic.Element C := Algebraic.Element.ofPoly (DensePoly.monomial 1 1)
    if clock then
      let err ← IO.getStderr
      err.putStrLn s!"STAGE {name} isolated in {stop - start} ns: {s.record}"
      err.flush
    return (C, ⟨name, s.headDegree, s.roots, s.multiplicities, s.record, stop - start,
      (evalAtRoot (context := C) head).sign, r.sign, C.canReduce⟩)

/-- Cleanliness predicate of the next adjoin: production for eager, none for clean. -/
@[nospecialize] def cleanOf {E : Type} [Zero E] [DecidableEq E] [One E] [Add E] [Neg E]
    [Sub E] [Mul E] [Inv E] [Div E] [NatCast E] {sign : E → Int}
    (eager : Bool) (C : Algebraic.Context E Unit sign ()) : Algebraic.Element C → Bool :=
  if eager then Algebraic.Element.isClean else fun _ => false

private def gen {E : Type} [Zero E] [DecidableEq E] [One E] [Add E] [Neg E]
    [Sub E] [Mul E] [Inv E] [Div E] [NatCast E] {sign : E → Int}
    (C : Algebraic.Context E Unit sign ()) : Algebraic.Element C :=
  Algebraic.Element.ofPoly (DensePoly.monomial 1 1)

/-- The `r₁` defining polynomial over `ℚ(ε)(r₀)`. -/
def head₁ (C₀ : Algebraic.Context E₀ Unit BaseContext.Element.sign ()) :
    DensePoly (Algebraic.Element C₀) :=
  let up (a : E₀) : Algebraic.Element C₀ := Algebraic.Element.ofCoeff a
  let e := eps
  let e2 := e * e
  let e3 := e2 * e
  let e4 := e2 * e2
  poly #[up (16 - 20 * e2 + 8 * e4 - e4 * e2) * gen C₀ + up (-8 * e4 * e + 32 * e3 - 32 * e),
    0, up (2 * e4 - 8 * e2 + 8)]

/-- The leading coefficient `L = 2ε⁴ − 8ε² + 8` of the `r₁` polynomial. -/
def lead₁ : E₀ :=
  let e := eps
  let e2 := e * e
  2 * e2 * e2 - 8 * e2 + 8

/-- The normalized first quadratic: with `Y = L·X`, the `r₁` polynomial
`L·X² + c` becomes the monic `Y² + L·c` with clean coefficients. Its least root
is `L·r₁` because `L > 0`; later stages use `r₁ = Y·L⁻¹`. -/
def head₁Normalized (C₀ : Algebraic.Context E₀ Unit BaseContext.Element.sign ()) :
    DensePoly (Algebraic.Element C₀) :=
  let up (a : E₀) : Algebraic.Element C₀ := Algebraic.Element.ofCoeff a
  let h := head₁ C₀
  poly #[up lead₁ * h.coeff 0, 0, 1]

set_option maxHeartbeats 1000000 in
/-- Build the whole tower. `eager` selects the production cleanliness
predicate; `clock` records each stage's isolation time. `normalized` adjoins
`r₁` through the normalized first quadratic (`Y = L·X`), the same tower in a
different representation. -/
def build (eager clock : Bool) (stages : Nat := 5) (normalized : Bool := false) :
    IO (Array Observation) := do
  let codec₀ := BaseContext.Element.codec base
  let clean₀ : E₀ → Bool := if eager then BaseContext.Element.isClean else fun _ => false
  let (C₀, o₀) ← step BaseContext.Element.sign codec₀.encode clean₀ clock "r0" head₀
  if stages ≤ 1 then return #[o₀]
  let codec₁ := Algebraic.Element.codec (context := C₀) codec₀
  let (C₁, o₁) ← step Algebraic.Element.sign codec₁.encode (cleanOf eager C₀) clock "r1"
    (if normalized then head₁Normalized C₀ else head₁ C₀)
  if stages ≤ 2 then return #[o₀, o₁]
  let r₁ : Algebraic.Element C₁ := if normalized then
      gen C₁ * Algebraic.Element.ofCoeff (Algebraic.Element.ofCoeff lead₁⁻¹)
    else gen C₁
  let codec₂ := Algebraic.Element.codec (context := C₁) codec₁
  let (C₂, o₂) ← step Algebraic.Element.sign codec₂.encode (cleanOf eager C₁) clock "r2"
    (poly #[-1, 0, r₁, nat 3, 1])
  if stages ≤ 3 then return #[o₀, o₁, o₂]
  let codec₃ := Algebraic.Element.codec (context := C₂) codec₂
  let (C₃, o₃) ← step Algebraic.Element.sign codec₃.encode (cleanOf eager C₂) clock "r3"
    (poly #[-(nat 3), 0, nat 3 * gen C₂, Algebraic.Element.ofCoeff r₁, 0, 1])
  if stages ≤ 4 then return #[o₀, o₁, o₂, o₃]
  let codec₄ := Algebraic.Element.codec (context := C₃) codec₃
  let (_, o₄) ← step Algebraic.Element.sign codec₄.encode (cleanOf eager C₃) clock "r4"
    (poly #[-(nat 7), 1, nat 2, 0, gen C₃, nat 8])
  return #[o₀, o₁, o₂, o₃, o₄]

/-- Arm-independent fingerprint of the whole tower. -/
def fingerprint (obs : Array Observation) : UInt64 :=
  hash (obs.toList.map fun o => (o.stage, o.record, o.equationSign, o.generatorSign))

/-! Fixed `compare` pairs on the tower prefix through `rₖ`. Both arms of a
pair build the identical stages; agreement of their hashes is the semantic
check. These are fixed functional registrations without a scaling model: the
stage polynomials are fixed, so there is no parameter to sweep. The per-call
cap is an operational safeguard. -/

def clean1 (_ : Unit) : IO UInt64 := return fingerprint (← build false false 1)
def eager1 (_ : Unit) : IO UInt64 := return fingerprint (← build true false 1)
def clean2 (_ : Unit) : IO UInt64 := return fingerprint (← build false false 2)
def eager2 (_ : Unit) : IO UInt64 := return fingerprint (← build true false 2)

setup_fixed_benchmark clean1 where {
  expectedHash := some 0x512172fdf52148c0, warmupFirstIter := true, minTotalSeconds := 0.5, maxSecondsPerCall := 120.0 }
setup_fixed_benchmark eager1 where {
  expectedHash := some 0x512172fdf52148c0, warmupFirstIter := true, minTotalSeconds := 0.5, maxSecondsPerCall := 120.0 }
setup_fixed_benchmark clean2 where {
  expectedHash := some 0xebf6862164078bb3, warmupFirstIter := true, minTotalSeconds := 0.5, maxSecondsPerCall := 120.0 }
setup_fixed_benchmark eager2 where {
  expectedHash := some 0xebf6862164078bb3, warmupFirstIter := true, minTotalSeconds := 0.5, maxSecondsPerCall := 120.0 }

end Hex.RealClosure.TowerMeasurements

def main (args : List String) : IO UInt32 := do
  match args with
  | ["functional", arm, stages] | ["functional", arm, stages, "normalized"] =>
    unless arm == "clean" || arm == "eager" do throw (IO.userError "arm must be clean|eager")
    let some n := stages.toNat? | throw (IO.userError "stages must be natural")
    unless 1 ≤ n && n ≤ 5 do throw (IO.userError "stages must be 1..5")
    let obs ← Hex.RealClosure.TowerMeasurements.build (arm == "eager") true n
      (args.length == 4)
    for o in obs do
      IO.println (Lean.Json.mkObj [("arm", Lean.toJson arm), ("observation", Lean.toJson o)]).compress
    IO.println (Lean.Json.mkObj [("arm", Lean.toJson arm), ("stages", Lean.toJson n),
      ("fingerprint", Lean.toJson (Hex.RealClosure.TowerMeasurements.fingerprint obs).toNat)]).compress
    return 0
  | _ => LeanBench.Cli.dispatch args
