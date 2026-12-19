/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TowerRoots
public import HexRealClosure.TowerEnlargement
public import HexRealClosure.SignCodec

public section

/-!
Emitter for the `real_closure_basic` oracle (`hexrealclosure_basic_conformance`): the
introductory examples of de Moura and Passmore (CADE 2013, section 4), with selected roots,
arithmetic, signs and a later enlargement, each replayed natively before it is printed.

The oracle does not replay the emitted certificate graphs; independent replay is tracked with
`certify` and `Replay.check` in `reports/deferrals/HexRealClosure.md`
([#10378](https://github.com/kim-em/hex-dev/issues/10378)).
-/

open Hex Hex.RealClosure Hex.RealClosure.Tower
open Hex.SignDet.Codec (Json)

private def registry : BaseContext.Registry := fun _ => none
private def object (fields : List (String × Json)) : Json :=
  .object (fields.foldr (fun entry rest => .cons entry.1 entry.2 rest) .nil)
private def emit (data : Json) : IO Unit := do
  let some text := String.fromUTF8? data.writeBytes | throw (IO.userError "invalid fixture UTF-8")
  IO.println text.trimAsciiEnd.toString

private def descriptor {parent : Context registry} (root : Tower.Root parent) : IO Json := do
  let .selected data _ _ := root | throw (IO.userError "expected a selected algebraic root")
  unless data.raw.check parent.sign parent.signature data.evidence do
    throw (IO.userError "selected-root replay failed")
  return Tower.rootData parent.codec data

/-- The descriptor fields consumed by the oracle, after the native replay check. -/
private def descriptorFields {parent : Context registry} (root : Tower.Root parent) : IO Json := do
  let .selected data _ _ := root | throw (IO.userError "expected a selected algebraic root")
  unless data.raw.check parent.sign parent.signature data.evidence do
    throw (IO.userError "selected-root replay failed")
  let value := parent.codec
  return .arr #[Tower.contextCodec parent.signature |>.encode data.raw.context,
    SignDet.Codec.poly value data.raw.head, SignDet.Codec.endpoint value data.raw.lower,
    SignDet.Codec.endpoint value data.raw.upper, Json.of data.raw.indices, Json.of data.raw.signs]

/-- Exact introductory examples from de Moura–Passmore, CADE 2013, section 4.
The selected square root is retained while adding the later infinitesimal.
The corrected paper Example 3 records its three selected roots and `P'''` signs. -/
def main : IO Unit := do
  let base := Context.base (BaseContext.rational registry)
  let x : base.Poly := DensePoly.ofList [0,1]
  let .finite [negative, positive] := base.roots (x*x-DensePoly.C (1+1))
    | throw (IO.userError "square-root producer result changed")
  unless negative.multiplicity == 1 && positive.multiplicity == 1 &&
      negative.root.compare positive.root == .lt &&
      negative.root.context.sign negative.root.value == -1 &&
      positive.root.context.sign positive.root.value == 1 do
    throw (IO.userError "square-root order or multiplicity changed")
  let owner := positive.root.context
  let alpha := positive.root.value
  let inverse := alpha⁻¹
  let square := alpha*alpha
  let cube := square*alpha+1
  unless square == (1+1 : owner.Value) && alpha*inverse == 1 do
    throw (IO.userError "square-root arithmetic failed")
  let squareSigns := [owner.sign alpha, owner.sign inverse, owner.sign square, owner.sign cube]
  emit (object [("case", .string "basic square root"),
    ("context", owner.signature.literal.toJson),
    ("roots", .array (Json.Values.cons (← descriptor negative.root)
      (Json.Values.cons (← descriptor positive.root) .nil))),
    ("multiplicities", Json.of [negative.multiplicity,positive.multiplicity]),
    ("values", .arr (#[alpha,inverse,square,cube].map owner.codec.encode)),
    ("signs", Json.of squareSigns)])

  let some enlarged := owner.enlargeWithParameter?
    | throw (IO.userError "square-root enlargement failed")
  let parent := enlarged.conversion.context
  let epsilon := enlarged.parameter
  let moved := enlarged.conversion.value alpha
  let transported := #[alpha,inverse,square,cube].map enlarged.conversion.value
  let transportedSigns := transported.map parent.sign
  let huge : parent.Value := NatCast.natCast (10 ^ 27)
  let bound := epsilon⁻¹-huge
  let originalHuge : parent.Value := NatCast.natCast (10 ^ 28)
  let originalBound := epsilon⁻¹-originalHuge
  let ratio := (1+epsilon)/(1-epsilon)
  unless parent.sign (ratio-1) == 1 do
    throw (IO.userError "original ex2 ratio comparison failed")
  unless parent.sign epsilon == 1 && parent.sign (epsilon-1) == -1 &&
      moved*moved == (1+1 : parent.Value) && parent.sign moved == 1 &&
      parent.sign bound == 1 && parent.sign originalBound == 1 && transported == #[moved,moved⁻¹,moved*moved,moved*moved*moved+1] &&
      transportedSigns.toList == squareSigns do
    throw (IO.userError "infinitesimal or transported square root changed")
  let y : parent.Poly := DensePoly.ofList [0,1]
  let head := y*y*y-DensePoly.C epsilon
  let .finite [entry] := parent.roots head
    | throw (IO.userError "infinitesimal cubic producer result changed")
  let child := entry.root.context
  let beta := entry.root.value
  let embeddedEpsilon := entry.root.embed epsilon
  let difference := beta-embeddedEpsilon
  let equation := beta*beta*beta-embeddedEpsilon
  let betaSquare := beta*beta
  let betaFourth := betaSquare*betaSquare
  let values := #[beta,embeddedEpsilon,difference,equation,beta-1,
    betaSquare-embeddedEpsilon,betaFourth-embeddedEpsilon]
  let signs := values.map child.sign
  unless entry.multiplicity == 1 && signs == #[1,1,1,0,-1,1,-1] do
    throw (IO.userError "infinitesimal cube-root arithmetic failed")
  emit (object [("case", .string "basic infinitesimal"),
    ("parent", parent.signature.literal.toJson), ("context", child.signature.literal.toJson),
    ("parameter", parent.codec.encode epsilon), ("transported_values", .arr (transported.map parent.codec.encode)),
    ("transported_signs", Json.of transportedSigns.toList),
    ("bound", parent.codec.encode bound), ("original_bound", parent.codec.encode originalBound), ("ratio", parent.codec.encode ratio),
    ("head", .arr (head.toArray.map parent.codec.encode)), ("root", ← descriptor entry.root),
    ("multiplicity", Json.of entry.multiplicity),
    ("values", .arr (values.map child.codec.encode)), ("signs", Json.of signs.toList)])

  let some successive := child.enlargeWithParameter?
    | throw (IO.userError "original ex2 successive enlargement failed")
  let next := successive.conversion.context
  let epsilon2 := successive.parameter
  let oldEpsilon := successive.conversion.value embeddedEpsilon
  let retained := values.map successive.conversion.value
  let retainedBeta := successive.conversion.value beta
  unless retained.map next.sign == signs &&
      retainedBeta*retainedBeta*retainedBeta == oldEpsilon do
    throw (IO.userError "successive enlargement changed live cubic values")
  let successiveValues := #[oldEpsilon,epsilon2,
    epsilon2-oldEpsilon,epsilon2-(DensePoly.natPow (DensePoly.C oldEpsilon) 10).coeff 0]
  let successiveSigns := successiveValues.map next.sign
  unless successiveSigns == #[1,1,-1,-1] do
    throw (IO.userError "original ex2 successive comparisons failed")
  emit (object [("case", .string "original ex2 successive"),
    ("context", next.signature.literal.toJson),
    ("transported_values", .arr (retained.map next.codec.encode)),
    ("transported_signs", Json.of (retained.map next.sign).toList),
    ("values", .arr (successiveValues.map next.codec.encode)),
    ("signs", Json.of successiveSigns.toList)])

  let base1 := Context.base (BaseContext.rational registry).infinitesimal
  let eps1 : base1.Value := BaseContext.Element.infinitesimal (BaseContext.rational registry)
  let z : base1.Poly := DensePoly.ofList [0,1]
  let example3 := (DensePoly.C eps1*z*z-1)*(DensePoly.C eps1*z*z*z-1)
  let third := example3.derivative.derivative.derivative
  let .finite example3Roots := base1.roots example3
    | throw (IO.userError "corrected Example 3 producer result changed")
  let example3Signs := example3Roots.map (·.root.signAt third)
  unless example3Roots.length == 3 && example3Signs == [1,-1,1] do
    throw (IO.userError "corrected Example 3 roots or Thom signs changed")
  emit (object [("case", .string "paper example 3"),
    ("head", .arr (example3.toArray.map base1.codec.encode)),
    ("roots", .array (← example3Roots.foldrM
      (fun entry rest => return Json.Values.cons (← descriptorFields entry.root) rest) .nil)),
    ("multiplicities", Json.of (example3Roots.map (·.multiplicity))),
    ("third_derivative_signs", Json.of example3Signs)])

  emit (object [("case", .string "basic unsupported"),
    ("cases", Json.of (["pi-infinitesimal-cubic", "pi-infinitesimal-comparison"] : List String)),
    ("cubic_coefficients", Json.of (["-pi", "sqrt(2)+pi", "epsilon", "1"] : List String)),
    ("comparison", .string "2+2*pi+pi^2-2*epsilon-2*pi*epsilon+epsilon^2 < 2+2*pi+pi^2"),
    ("reason", .string "requires a caller-validated pi approximation provider and progress laws")])
