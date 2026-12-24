/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import HexRealClosureTheory.NativeFactory
public import HexRealClosure.SignCodec
public meta import Std.Data.HashSet

public meta section

/-!
# Strict coefficient codecs for native evidence graphs

`NativeCodecs` holds the original owners and their coefficient codecs. `NativeCodecs.values`
recursively proves every nonzero coefficient key occurring in a requested polynomial or its
produced graph: it discovers child keys with `NativePackets.children` and checks each scalar fact
with `NativeFactory.readScalar`. `NativeCodecs.graph` applies this to a whole graph at one
retained owner, giving a strict codec for decoding it.
-/

namespace Hex.RealClosure.Algebraic.KernelReplay.FiniteData
open Lean Meta Hex.SignDet

/-- Ordered original owners and their native coefficient codecs. The reader
callback receives the independently checked predecessor codec for each packet;
its result is checked at the original scalar request by `readScalar`. -/
structure NativeCodecs where
  /-- The original owners, in predecessor order, whose scalar sign facts are read. -/
  factory : NativeFactory
  /-- The coefficient codec expression of the base, used at depth `0`. -/
  base : Expr
  /-- Build an optional scalar sign reader expression from the owner depth, the predecessor
coefficient codec, the polynomial, the claimed sign and the native packet.
`NativeFactory.readScalar` extracts and checks the fact when the reader succeeds. -/
  read : Nat → Expr → Expr → Expr → Expr → MetaM Expr

private def fields (value : Codec.Json) : MetaM (Array Codec.Json) :=
  match value.getArr? with
  | .ok result => pure result
  | .error error => throwError "native coefficient fields: {error}"

/-- Recursively prove every nonzero stored coefficient key. Literal lower
coefficients and graph coefficients are saturated separately, since replay
graphs may contain coefficients absent from the requested polynomial. Native
evaluation exports only JSON; every scalar fact is read and kernel-checked.
Depth counts actual algebraic owners above the supplied base codec. -/
unsafe def NativeCodecs.values (data : NativeCodecs) (depth : Nat)
    (values : Array Codec.Json) : MetaM Expr := do
  match depth with
  | 0 => return data.base
  | depth + 1 =>
    let some owner := data.factory.owners[depth]? |
      throwError "native coefficient codec has no original owner at depth {depth}"
    let mut keys := #[]
    let mut lower := #[]
    let mut seen : Std.HashSet Codec.Json := {}
    for value in values do
      if seen.contains value then continue
      seen := seen.insert value
      let pair ← fields value
      if pair.isEmpty then continue
      unless pair.size == 2 do throwError "stored coefficient has wrong field count"
      lower := lower ++ (← fields pair[0]!)
      keys := keys.push pair
    let coefficientCodec ← data.values depth lower
    let mut facts := #[]
    for pair in keys do
      let polynomial ← checkedRecord (← mkAppM ``Except.toOption
        #[← mkAppM ``Codec.readPoly #[coefficientCodec, jsonExpr pair[0]!]])
      let tag ← match Codec.Json.decode (α := Int) pair[1]! with
        | .ok tag => pure tag
        | .error error => throwError "stored coefficient sign: {error}"
      unless tag != 0 do throwError "noncanonical stored zero coefficient"
      let (claimed, packet) ← NativePackets.sign owner.valueCodec owner.contextCodec
        owner.context polynomial (data.factory.owners.map NativeOwner.context)
      unless claimed == tag do throwError "stored coefficient sign disagrees with native packet"
      let graphCodec ← match depth with
        | 0 => pure data.base
        | previous + 1 => do
          let some predecessor := data.factory.owners[previous]? |
            throwError "native coefficient codec lost its predecessor"
          let children ← NativePackets.children predecessor.valueCodec owner.contextCodec
            owner.context (jsonExpr packet)
          data.values (previous + 1) (← fields children)
      let reader ← data.read depth graphCodec polynomial (toExpr claimed) (jsonExpr packet)
      let fact ← data.factory.readScalar owner polynomial (toExpr claimed) reader
      facts := facts.push fact
    let factsExpr ← mkListLit (← mkAppM ``SignFact #[owner.context]) facts.toList
    mkAppM ``Element.signCodec #[coefficientCodec, factsExpr]

/-- Build a strict coefficient codec for the entire literal graph at one
retained owner. Original domain checks remain in the reader that consumes this
codec (the scalar `read` or an operation reader such as
`NativeOperations.packingReader`), checked by `checkedRecord`. -/
unsafe def NativeCodecs.graph (data : NativeCodecs) (index : Nat)
    (packet : Codec.Json) : MetaM Expr := do
  match index with
  | 0 => return data.base
  | previous + 1 =>
    let some owner := data.factory.owners[index]? |
      throwError "native graph codec has no original owner"
    let some predecessor := data.factory.owners[previous]? |
      throwError "native graph codec has no original predecessor"
    let children ← NativePackets.children predecessor.valueCodec owner.contextCodec
      owner.context (jsonExpr packet)
    data.values (previous + 1) (← fields children)

end Hex.RealClosure.Algebraic.KernelReplay.FiniteData
