/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.AlgebraicCodec
public import HexRealClosure.BaseJson
public import HexRealClosure.BaseCatalog
public import HexSignDet.Codec
public import HexSignDet.DagEncode
import all HexSignDet.Codec.Json

public section

/-!
# Tower contexts: staged base followed by algebraic root extensions

A `Signature` is the full identity of a tower context: its base signature and the literal frame of
each root descriptor, with `Signature.literal`, `Signature.ofLiteral` and the lawful
`Signature.codec`; `contextCodec` encodes a reference to the enclosing signature as `[0]`.
`rootData` serializes a descriptor with its evidence graph. A `Chain` builds a tower from a
`BaseContext.Context` by successive `Algebraic.Context.adjoin` extensions, and `Context` packs a
chain with its value type, field operations, `Context.sign`, `Context.signature` and
`Context.codec`. `Context.base` packs a base context, and `Context.adjoin?` adds a root, returning
an `Extension` with the extended context, the embedding of the predecessor, the generator and the
packing map; `Context.adjoin_spec` and `Context.pack_spec` characterize it.
-/

namespace Hex.RealClosure.Tower
open SignDet

/-- Complete ordered context identity within one immutable registry. Every
algebraic frame retains the literal selected-root descriptor and replay graph;
short names and hashes never replace these fields. -/
structure Signature where
  /-- The signature of the base context. -/
  base : BaseContext.Signature
  /-- The literal frame of each adjoined root, in order of adjunction. -/
  roots : List Literal
  deriving DecidableEq, Repr

attribute [-instance] instDecidableEqSignature

/-- Exact equality, with core's compiler-checked pointer shortcut for the
immutable signature shared by every node in one query. -/
instance (priority := high) : DecidableEq Signature := fun a b =>
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b
    (fun _ => instDecidableEqSignature a b)

/-- Encode the signature as an array containing the ordered constant keys as name-version pairs,
the infinitesimal count, and the ordered root frames. -/
@[expose] def Signature.literal (signature : Signature) : Literal :=
  .array (.cons (.array (Literals.ofList (signature.base.constants.map fun key =>
    .array (.cons (.string key.name) (.cons (.number key.version) .nil)))))
    (.cons (.number signature.base.infinitesimals)
      (.cons (.array (Literals.ofList signature.roots)) .nil)))

/-- Append one root frame to a signature. -/
@[expose] def Signature.extend (signature : Signature) (frame : Literal) : Signature :=
  { signature with roots := signature.roots ++ [frame] }

private def readKeysLoop : Literals → List BaseContext.ConstantKey →
    Option (List BaseContext.ConstantKey)
  | .nil, acc => some acc.reverse
  | .cons (.array (.cons (.string name) (.cons (.number version) .nil))) xs, acc =>
    if 0 ≤ version then readKeysLoop xs (⟨name, version.toNat⟩ :: acc)
    else none
  | _, _ => none

private def readKeys (xs : Literals) : Option (List BaseContext.ConstantKey) :=
  readKeysLoop xs []

/-- Read the full structured identity. Reading an identity supplies no root
validation; the catalog must still find its validated native prefix. -/
def Signature.ofLiteral : Literal → Option Signature
  | .array (.cons (.array keys) (.cons (.number count) (.cons (.array roots) .nil))) =>
    if 0 ≤ count then (fun constants => ⟨⟨constants, count.toNat⟩, roots.toList⟩) <$>
      readKeys keys else none
  | _ => none

private theorem readKeysLoop_write (keys : List BaseContext.ConstantKey)
    (acc : List BaseContext.ConstantKey) :
    readKeysLoop (Literals.ofList (keys.map fun key =>
      Codec.Json.Value.array (.cons (.string key.name) (.cons (.number key.version) .nil)))) acc =
      some (acc.reverse ++ keys) := by
  induction keys generalizing acc with
  | nil => simp [Literals.ofList, Codec.Json.Values.ofList, readKeysLoop]
  | cons key keys ih =>
    cases key
    simp only [Literals.ofList, Codec.Json.Values.ofList] at ih ⊢
    simp [readKeysLoop, ih, List.reverse_cons, List.append_assoc]

private theorem readKeys_write (keys : List BaseContext.ConstantKey) :
    readKeys (Literals.ofList (keys.map fun key =>
      Codec.Json.Value.array (.cons (.string key.name) (.cons (.number key.version) .nil)))) =
      some keys := by
  simpa [readKeys] using readKeysLoop_write keys []

/-- `Signature.ofLiteral` inverts `Signature.literal`. -/
theorem Signature.ofLiteral_literal (signature : Signature) :
    Signature.ofLiteral signature.literal = some signature := by
  cases signature with
  | mk base roots =>
    cases base with
    | mk constants infinitesimals =>
      have hk := readKeys_write constants
      simp only [Literals.ofList] at hk
      simp [Signature.literal, Signature.ofLiteral, Literals.ofList, hk,
        Codec.Json.Values.toList_ofList]

private def require {A : Type} (message : String) : Option A → Except String A
  | none => .error message
  | some a => .ok a

/-- A structured signature codec; validation remains the catalog's task. -/
def Signature.codec : ValueCodec Signature where
  encode signature := signature.literal.toJson
  decode j := match Literal.ofJson j with
    | none => .error "unsupported signature literal"
    | some literal => require "invalid full signature" (Signature.ofLiteral literal)

/-- `Signature.codec` is lawful: decoding inverts encoding. -/
theorem Signature.codec_lawful : Signature.codec.Lawful := by
  intro signature
  simp [Signature.codec, Literal.ofJson_toJson, Signature.ofLiteral_literal, require]

/-- The full signature codec writes the complete structured literal. -/
theorem Signature.codec_encode (signature : Signature) :
    Signature.codec.encode signature = signature.literal.toJson := by
  rfl

/-- A full structured literal restores its original signature. Reading the
identity does not validate its context or retained selected roots. -/
theorem Signature.codec_literal (signature : Signature) :
    Signature.codec.decode signature.literal.toJson = .ok signature := by
  exact Signature.codec_lawful signature

/-- A node's reference to the exact enclosing predecessor is encoded once by
that enclosing signature. Other literal contexts are retained in full. This
avoids copying the entire predecessor into every node of its replay graph. -/
def contextCodec (parent : Signature) : ValueCodec Signature where
  encode context := if context = parent then .arr #[.number 0]
    else .arr #[.number 1, context.literal.toJson]
  decode j := match Literal.ofJson j with
    | some (.array (.cons (.number 0) .nil)) => .ok parent
    | some (.array (.cons (.number 1) (.cons literal .nil))) =>
      match Signature.ofLiteral literal with
      | none => .error "invalid context reference"
      | some context =>
        if context = parent then .error "noncanonical context reference" else .ok context
    | _ => .error "invalid relative context reference"

/-- The enclosing signature is encoded as the JSON array `[0]`. -/
@[simp] theorem contextCodec_encode_self (parent : Signature) :
    (contextCodec parent).encode parent = .array (.cons (.number 0) .nil) := by
  simp [contextCodec, Codec.Json.arr, Codec.Json.Values.ofList]

/-- The parent-reference token restores the supplied enclosing signature.
Reading this token does not validate that signature or its selected roots. -/
@[simp] theorem contextCodec_self (parent : Signature) :
    (contextCodec parent).decode (.array (.cons (.number 0) .nil)) = .ok parent := by
  rfl

/-- Exactly the JSON array `[0]` decodes to the enclosing signature. -/
@[simp] theorem contextCodec_self_iff (parent : Signature) (j : Codec.Json) :
    (contextCodec parent).decode j = .ok parent ↔ j = .array (.cons (.number 0) .nil) := by
  simp only [contextCodec, Literal.ofJson]
  split
  · simp_all
  · split
    · simp_all
    · split <;> simp_all
  · simp_all

/-- `contextCodec parent` is lawful: decoding inverts encoding. -/
theorem contextCodec_lawful (parent : Signature) : (contextCodec parent).Lawful := by
  intro context
  by_cases h : context = parent
  · subst context; simp [contextCodec, Literal.ofJson, Codec.Json.arr, Codec.Json.Values.ofList]
  · simp [contextCodec, h, Literal.ofJson, Codec.Json.arr, Codec.Json.Values.ofList,
      Literal.toJson, Signature.ofLiteral_literal]

section

variable {E : Type} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Neg E] [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
variable {sign : E → Int} {binding : Signature}

/-- Serialize the actual finite replay graph, with sharing determined by exact
node equality. Hashing only indexes that equality search. The descriptor's
head, bounds and ordered Thom slots are retained separately from the replay. -/
@[expose] def rootData (value : ValueCodec E) (root : Descriptor E Signature sign binding) : Codec.Json :=
  letI : Hashable E := ⟨fun a => hash (value.encode a)⟩
  -- Accepted nodes have one predecessor; hashing it adds no discrimination.
  -- Exact node equality still checks every context, including malformed data.
  letI : Hashable Signature := ⟨fun _ => 0⟩
  let ctx := contextCodec binding
  .arr #[ctx.encode root.raw.context, Codec.poly value root.raw.head,
    Codec.endpoint value root.raw.lower, Codec.endpoint value root.raw.upper,
    Codec.Json.of root.raw.indices, Codec.Json.of root.raw.signs,
    Codec.graph value ctx (Dag.encode root.evidence)]

/-- Finite staged tower. All coefficient operations are the ordinary native
operations selected by these constructors. The base is completed before the
first algebraic root; every subsequent root uses the whole previous carrier.
The only extra erased premise records exact structured serialization. -/
inductive Chain (registry : BaseContext.Registry) :
    (E : Type) → [Zero E] → [DecidableEq E] → [One E] → [Add E] → [Neg E] →
    [Sub E] → [Mul E] → [Inv E] → [Div E] → [NatCast E] →
    (E → Int) → (E → Bool) → ValueCodec E → Signature → Type 1
  | base {K : Type} [Lean.Grind.Field K] [DecidableEq K] {sign : K → Int}
      (context : BaseContext.Context registry K sign) :
      Chain registry (BaseContext.Element context)
        BaseContext.Element.sign BaseContext.Element.isClean
        (BaseContext.Element.codec context) ⟨context.signature, []⟩
  | root {E : Type} [Zero E] [DecidableEq E] [One E] [Add E] [Neg E]
      [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
      {sign : E → Int} {clean : E → Bool} {codec : ValueCodec E} {binding : Signature}
      (parent : Chain registry E sign clean codec binding)
      (descriptor : Descriptor E Signature sign binding) (frame : Literal)
      (encoded : Literal.ofJson (rootData codec descriptor) = some frame) :
      Chain registry (Algebraic.Element (Algebraic.Context.adjoin descriptor clean))
        Algebraic.Element.sign Algebraic.Element.isClean (Algebraic.Element.codec codec)
        (binding.extend frame)

variable {registry : BaseContext.Registry} {clean : E → Bool} {codec : ValueCodec E}

/-- Every tower's actual recursive coefficient reader restores literal forms.
No ring or field instance on algebraic representatives is needed. -/
theorem Chain.codec_lawful (chain : Chain registry E sign clean codec binding) :
    codec.Lawful := by
  induction chain with
  | base context => exact BaseContext.Element.codec_lawful context
  | root parent descriptor frame encoded ih => exact Algebraic.Element.codec_lawful _ ih

omit [Neg E] [Inv E] [Div E] in
/-- The checked frame retains the entire structured descriptor and replay. -/
theorem Chain.frame_data (descriptor : Descriptor E Signature sign binding) (frame : Literal)
    (h : Literal.ofJson (rootData codec descriptor) = some frame) :
    frame.toJson = rootData codec descriptor := Literal.toJson_ofJson _ _ h

end

variable {registry : BaseContext.Registry}

/-- A dynamically reconstructed context still owns its complete native tower.
The existential operation instances come only from the staged constructors. -/
inductive Context (registry : BaseContext.Registry) : Type 1
  | pack {E : Type} [Zero E] [DecidableEq E] [One E] [Add E] [Neg E]
      [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
      {sign : E → Int} {clean : E → Bool} {codec : ValueCodec E} {binding : Signature}
      (chain : Chain registry E sign clean codec binding)

/-- The value type of a context. -/
@[expose, reducible] def Context.Value (context : Context registry) : Type := by
  cases context with
  | @pack E => exact E

@[instance_reducible] instance (context : Context registry) : Zero context.Value := by
  cases context with
  | @pack E => change Zero E; exact inferInstance
@[instance_reducible] instance (context : Context registry) : DecidableEq context.Value := by
  cases context with
  | @pack E => change DecidableEq E; exact inferInstance
@[instance_reducible] instance (context : Context registry) : One context.Value := by
  cases context with
  | @pack E => change One E; exact inferInstance
@[instance_reducible] instance (context : Context registry) : Add context.Value := by
  cases context with
  | @pack E => change Add E; exact inferInstance
@[instance_reducible] instance (context : Context registry) : Neg context.Value := by
  cases context with
  | @pack E => change Neg E; exact inferInstance
@[instance_reducible] instance (context : Context registry) : Sub context.Value := by
  cases context with
  | @pack E => change Sub E; exact inferInstance
@[instance_reducible] instance (context : Context registry) : Mul context.Value := by
  cases context with
  | @pack E => change Mul E; exact inferInstance
@[instance_reducible] instance (context : Context registry) : Inv context.Value := by
  cases context with
  | @pack E => change Inv E; exact inferInstance
@[instance_reducible] instance (context : Context registry) : Div context.Value := by
  cases context with
  | @pack E => change Div E; exact inferInstance
@[instance_reducible] instance (context : Context registry) : NatCast context.Value := by
  cases context with
  | @pack E => change NatCast E; exact inferInstance

/-- The full signature of a context. -/
@[expose, reducible] def Context.signature (context : Context registry) : Signature := by
  cases context with
  | @pack _ _ _ _ _ _ _ _ _ _ _ _ _ _ binding => exact binding

/-- The sign of a value of a context. -/
@[expose, reducible] def Context.sign (context : Context registry) : context.Value → Int := by
  cases context with
  | @pack _ _ _ _ _ _ _ _ _ _ _ sign => exact sign

/-- Test whether a value's stored representation is clean. A root extension reduces
representatives when its defining polynomial is monic and every coefficient passes this test. -/
@[expose, reducible] def Context.isClean (context : Context registry) : context.Value → Bool := by
  cases context with
  | @pack _ _ _ _ _ _ _ _ _ _ _ _ clean => exact clean

/-- The JSON codec for values of a context. -/
@[expose, reducible] def Context.codec (context : Context registry) : ValueCodec context.Value := by
  cases context with
  | @pack _ _ _ _ _ _ _ _ _ _ _ _ _ codec => exact codec

/-- The codec of every context is lawful: decoding inverts encoding. -/
theorem Context.codec_lawful (context : Context registry) : context.codec.Lawful := by
  cases context with
  | pack chain => exact chain.codec_lawful

/-- No real or infinitesimal extension can be added after this base is packed.
Those stages are assembled through the native base-context constructors. -/
@[expose] def Context.base {K : Type} [Lean.Grind.Field K] [DecidableEq K] {sign : K → Int}
    (context : BaseContext.Context registry K sign) : Context registry := .pack (.base context)

-- A public theorem whose body is literally `rfl` is checked as `@[defeq]` in the exported
-- context, where non-exposed definitions do not unfold; such proofs stay in private wrappers.
private theorem Context.base_codec_proof {K : Type} [Lean.Grind.Field K] [DecidableEq K]
    {sign : K → Int} (context : BaseContext.Context registry K sign) :
    (Context.base context).codec = BaseContext.Element.codec context := rfl

/-- Packing a base context retains its original coefficient codec. -/
theorem Context.base_codec {K : Type} [Lean.Grind.Field K] [DecidableEq K]
    {sign : K → Int} (context : BaseContext.Context registry K sign) :
    (Context.base context).codec = BaseContext.Element.codec context :=
  Context.base_codec_proof context

private theorem Context.base_signature_proof {K : Type} [Lean.Grind.Field K] [DecidableEq K]
    {sign : K → Int} (context : BaseContext.Context registry K sign) :
    (Context.base context).signature = ⟨context.signature, []⟩ := rfl

/-- `Context.base` retains the original base signature and sets the tower's root-frame list to
empty. -/
theorem Context.base_signature {K : Type} [Lean.Grind.Field K] [DecidableEq K]
    {sign : K → Int} (context : BaseContext.Context registry K sign) :
    (Context.base context).signature = ⟨context.signature, []⟩ :=
  Context.base_signature_proof context

/-- One persistent root extension with explicit predecessor inclusion and a
selected generator. The old context and its values retain their ownership. -/
structure Extension (parent : Context registry)
    (descriptor : Descriptor parent.Value Signature parent.sign parent.signature) : Type 1 where
  private mk ::
  /-- The literal frame of the adjoined root. -/
  frame : Literal
  /-- `frame` is the literal form of the descriptor's root data. -/
  encoded : Literal.ofJson (rootData parent.codec descriptor) = some frame
  /-- The extended context. -/
  context : Context registry
  /-- The extended signature is the parent's extended by `frame`. -/
  binding : context.signature = parent.signature.extend frame
  /-- The embedding of the parent's values. -/
  embed : parent.Value → context.Value
  /-- The generator of the extended context. -/
  generator : context.Value
  /-- Pack a polynomial over `parent` at the selected generator. Apply the extension's reduction
  rule, return canonical zero if the computed sign is zero, and otherwise store the resulting
  polynomial with its sign. -/
  pack : DensePoly parent.Value → context.Value

/-- The descriptor uses this context's exact value type, sign and signature.
The returned embedding is the actual constant-polynomial packing operation. -/
def Context.adjoin? (context : Context registry)
    (descriptor : Descriptor context.Value Signature context.sign context.signature) :
    Option (Extension context descriptor) := by
  cases context with
  | @pack E zeroE decE oneE addE negE subE mulE invE divE natE sign clean codec binding chain =>
    dsimp only [Context.Value, Context.sign, Context.signature,
      instZeroValue, instDecidableEqValue, instOneValue, instAddValue,
      instSubValue, instMulValue, instNatCastValue] at descriptor
    exact match he : Literal.ofJson (rootData codec descriptor) with
      | none => none
      | some frame =>
        -- Use the chain's own instances, as the packed child does, so compiled
        -- code prepares the child's root queries once rather than twice.
        let native := @Algebraic.Context.adjoin E Signature zeroE decE oneE addE negE subE mulE
          invE divE natE _ sign binding descriptor clean
        let handle : Context registry := .pack (.root chain descriptor frame he)
        some ⟨frame, he, handle, rfl, Algebraic.Element.ofCoeff (context := native),
          Algebraic.Element.ofPoly (context := native) (DensePoly.ofCoeffs #[0, 1]),
          Algebraic.Element.ofPoly (context := native)⟩

section
variable {E : Type} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Neg E] [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
variable {sign : E → Int} {clean : E → Bool} {codec : ValueCodec E} {binding : Signature}

/-- Characterize the returned native context and both maps without unfolding
its private constructor. Rewriting the context equation restores the concrete
value type for subsequent transport or interpretation proofs. -/
theorem Context.adjoin_spec (chain : Chain registry E sign clean codec binding)
    (descriptor : Descriptor E Signature sign binding)
    (extension : Extension (.pack chain) descriptor)
    (h : Context.adjoin? (.pack chain) descriptor = some extension) :
    extension.context = .pack (.root chain descriptor extension.frame extension.encoded) ∧
      HEq extension.embed (Algebraic.Element.ofCoeff
        (context := Algebraic.Context.adjoin descriptor clean)) ∧
      HEq extension.generator (Algebraic.Element.ofPoly
        (context := Algebraic.Context.adjoin descriptor clean) (DensePoly.ofCoeffs #[0, 1])) := by
  simp only [Context.adjoin?] at h
  split at h
  · contradiction
  · cases h
    exact ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- The packing closure captures the actual native child context. -/
theorem Context.pack_spec (chain : Chain registry E sign clean codec binding)
    (descriptor : Descriptor E Signature sign binding)
    (extension : Extension (.pack chain) descriptor)
    (h : Context.adjoin? (.pack chain) descriptor = some extension) :
    HEq extension.pack (Algebraic.Element.ofPoly
      (context := Algebraic.Context.adjoin descriptor clean)) := by
  simp only [Context.adjoin?] at h
  split at h
  · contradiction
  · cases h
    exact HEq.rfl

end

end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Chain.codec_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Chain.codec_lawful
