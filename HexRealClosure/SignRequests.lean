/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.SignFacts
public import HexSignDet.Codec.Bytes
public import HexSignDet.Codec.Descriptor

public section

/-!
# Sign requests referring to a checked evidence graph

A `SignRequest` is a stored polynomial, a claimed sign and the index of a graph entry, with JSON
`SignRequest.encode` / `decode` (`decode_encode`). `SignRequest.signs?` binds a request to a
checked sign-query memo at the context's selected root: it reads the table row matching the
root's derivative signs and returns a `SignRequest.Checked` slot whose query and sign equal the
request. `SignRequests.codec` is the versioned JSON format for an array of requests together with
the root descriptor binding, with `codec_roundtrip` and `codec_bytes_roundtrip`.
-/

namespace Hex.RealClosure.Algebraic
open SignDet

/-- A stored polynomial and claimed sign referring to one already checked
graph entry. The enclosing reader fixes the selected-root context. -/
structure SignRequest (E : Type) [Zero E] [DecidableEq E] where
  /-- The stored polynomial whose sign is requested. -/
  polynomial : DensePoly E
  /-- The claimed sign of `polynomial` at the selected root. -/
  sign : Int
  /-- The proposed index into the checked graph memo; `signs?` checks that the entry exists and
  contains the requested polynomial with the claimed sign. -/
  entry : Nat

namespace SignRequest
variable {E Ctx : Type} [Zero E] [DecidableEq E]

/-- Encode a request as the JSON triple of its polynomial, claimed sign and entry index. -/
@[expose] def encode (value : ValueCodec E) (request : SignRequest E) : Codec.Json :=
  .arr #[Codec.poly value request.polynomial, Codec.Json.of request.sign,
    Codec.Json.of request.entry]

/-- Parsing supplies literal references only. Bounds and the claimed sign
are checked when selecting from the accepted memo. -/
@[expose] def decode (value : ValueCodec E) (j : Codec.Json) : Except String (SignRequest E) := do
  let fields ← Codec.tuple 3 j
  return ⟨← Codec.readPoly value fields[0], ← Codec.Json.decode fields[1],
    ← Codec.Json.decode fields[2]⟩

/-- `decode` inverts `encode` when the coefficient codec roundtrips every stored coefficient. -/
theorem decode_encode (value : ValueCodec E) (request : SignRequest E)
    (covered : ∀ x ∈ request.polynomial.toArray, value.decode (value.encode x) = .ok x) :
    decode value (encode value request) = .ok request := by
  simp [decode, encode, Codec.tuple, Codec.Json.getArr_arr, Codec.read_poly_of value _ covered,
    bind, Except.bind, pure, Except.pure]

end SignRequest

namespace SignRequest
variable {E Ctx : Type} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Neg E] [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
variable [DecidableEq Ctx] {coeffSign : E → Int} {parent : Ctx}

/-- One literal query slot in a checked joint table at the selected root. -/
structure Checked (context : Context E Ctx coeffSign parent) (request : SignRequest E) where
  /-- The stored queries of the joint entry, after the derivative prefix. -/
  queries : List (DensePoly E)
  /-- The `SelectedSigns` certificate for `queries`, checked against `context.root`. -/
  signs : SelectedSigns context.root queries
  /-- The position of the request in `queries`. -/
  index : Fin queries.length
  /-- The query at `index` is the requested polynomial. -/
  query : queries[index.val] = request.polynomial
  /-- The checked sign at `index` is the claimed sign. -/
  sign : signs.values[index.val] = request.sign

/-- Extract the full selected row, then bind one original stored query slot.
Several requests can share a joint entry, including a nonempty derivative
prefix. Lookup computes no native query reduction. -/
@[expose] def signs? (request : SignRequest E) (context : Context E Ctx coeffSign parent)
    {head : DensePoly E} {lower upper : Endpoint E}
    (memo : Array (Dag.Checked coeffSign parent head lower upper)) :
    Option (Checked context request) := do
  let bound ← Dag.bindDomain? coeffSign parent memo context.root.raw.head
    context.root.raw.lower context.root.raw.upper
  let entry ← bound[request.entry]?
  let prefixLength := context.root.raw.indices.length
  let queries := entry.value.node.queries.drop prefixLength
  let row ← (entry.value.node.system.tableRows.toList.filter fun row =>
    decide (row.1.take prefixLength = context.root.raw.signs)).head?
  let values := row.1.drop prefixLength
  if hv : values.length = queries.length then
    let vector : Vector Int queries.length := ⟨values.toArray, by simpa using hv⟩
    let signs ← SelectedSigns.ofMemo? context.root queries vector bound request.entry
    let index := queries.findIdx (fun p => decide (p = request.polynomial))
    if hi : index < queries.length then
      if hq : queries[index] = request.polynomial then
        if hs : signs.values[index] = request.sign then
          return ⟨queries, signs, ⟨index, hi⟩, hq, hs⟩
        else none
      else none
    else none
  else none

end SignRequest

namespace SignRequests
variable {E Ctx : Type} [Zero E] [DecidableEq E] [DecidableEq Ctx]

/-- Encode the full selected-root subject using the shared upstream format. -/
abbrev binding (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (raw : RawDescriptor E Ctx) := Codec.descriptor value ctx raw

/-- Parse the shared subject without validating its mathematical root. -/
abbrev readRoot (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (j : Codec.Json) := Codec.readDescriptor value ctx j

/-- Require the exact caller subject, including all derivative signs. -/
abbrev readBinding (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (raw : RawDescriptor E Ctx) (j : Codec.Json) := Codec.readDescriptorBinding value ctx raw j

/-- Successful binding retains the complete subject literally. -/
theorem readBinding_checked (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (raw : RawDescriptor E Ctx) (j : Codec.Json)
    (h : readBinding value ctx raw j = .ok ()) : readRoot value ctx j = .ok raw :=
  Codec.readDescriptorBinding_checked value ctx raw j h

omit [DecidableEq Ctx] in
/-- The shared subject reader needs coverage of its stored literals only. -/
theorem readRoot_binding (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (raw : RawDescriptor E Ctx)
    (context : ctx.decode (ctx.encode raw.context) = .ok raw.context)
    (head : ∀ x ∈ raw.head.toArray, value.decode (value.encode x) = .ok x)
    (lower : ∀ x, raw.lower = .finite x → value.decode (value.encode x) = .ok x)
    (upper : ∀ x, raw.upper = .finite x → value.decode (value.encode x) = .ok x) :
    readRoot value ctx (binding value ctx raw) = .ok raw :=
  Codec.read_descriptor_of value ctx raw context head lower upper

/-- Version 1 stores one complete root binding followed by ordered sign
references. It does not embed another copy of the shared graph. -/
@[expose] def codec (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (raw : RawDescriptor E Ctx) : ValueCodec (Array (SignRequest E)) where
  encode requests := .arr #[Codec.Json.of (1 : Nat), binding value ctx raw,
    Codec.array (SignRequest.encode value) requests]
  decode j := do
    let fields ← Codec.tuple 3 j
    if (← Codec.Json.decode (α := Nat) fields[0]) != 1 then
      throw "unsupported sign request version"
    readBinding value ctx raw fields[1]
    Codec.readArray (SignRequest.decode value) fields[2]

/-- Strict predecessor readers need coverage of the actual binding and request
coefficients only. The ordered requests and all their indices roundtrip. -/
theorem codec_roundtrip (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (raw : RawDescriptor E Ctx) (requests : Array (SignRequest E))
    (context : ctx.decode (ctx.encode raw.context) = .ok raw.context)
    (head : ∀ x ∈ raw.head.toArray, value.decode (value.encode x) = .ok x)
    (lower : ∀ x, raw.lower = .finite x → value.decode (value.encode x) = .ok x)
    (upper : ∀ x, raw.upper = .finite x → value.decode (value.encode x) = .ok x)
    (covered : ∀ request ∈ requests, ∀ x ∈ request.polynomial.toArray,
      value.decode (value.encode x) = .ok x) :
    (codec value ctx raw).decode ((codec value ctx raw).encode requests) = .ok requests := by
  have root := readRoot_binding value ctx raw context head lower upper
  have refs := Codec.read_array_of (SignRequest.encode value) (SignRequest.decode value) requests
    (fun request h => SignRequest.decode_encode value request (covered request h))
  have bound := Codec.readDescriptorBinding_of value ctx raw _ root
  simp [codec, Codec.tuple, Codec.Json.getArr_arr, bound, refs,
    bind, Except.bind, pure, Except.pure]

/-- Decoding the encoded bytes returns the original requests under the codec coverage hypotheses
of `codec_roundtrip`, provided the encoded bytes pass `Codec.checkBytes limits`. -/
theorem codec_bytes_roundtrip (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (raw : RawDescriptor E Ctx) (requests : Array (SignRequest E))
    (context : ctx.decode (ctx.encode raw.context) = .ok raw.context)
    (head : ∀ x ∈ raw.head.toArray, value.decode (value.encode x) = .ok x)
    (lower : ∀ x, raw.lower = .finite x → value.decode (value.encode x) = .ok x)
    (upper : ∀ x, raw.upper = .finite x → value.decode (value.encode x) = .ok x)
    (covered : ∀ request ∈ requests, ∀ x ∈ request.polynomial.toArray,
      value.decode (value.encode x) = .ok x)
    (limits : Codec.Limits)
    (bound : Codec.checkBytes limits ((codec value ctx raw).encodeBytes requests) = .ok ()) :
    (codec value ctx raw).decodeBytes ((codec value ctx raw).encodeBytes requests) limits =
      .ok requests :=
  ValueCodec.decode_encode_of _ _ (codec_roundtrip value ctx raw requests
    context head lower upper covered) limits bound

end SignRequests
end Hex.RealClosure.Algebraic
