/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexSignDet.Codec.Node
public import HexSignDet.Codec.Bytes
public import HexSignDet.DagSigns
public import HexSignDet.DagSelectedSigns

public section

namespace Hex.SignDet
open Codec (Json)

variable {E Ctx : Type} [Zero E] [DecidableEq E]

namespace Codec

/-- A graph entry stores its complete node and zero or one child-index pair. -/
def entry (value : ValueCodec E) (context : ValueCodec Ctx) (e : Dag.Entry E Ctx) : Json :=
  .arr #[node value context e.node,
    option (fun (i, j) => Json.arr #[Json.of i, Json.of j]) e.children]

/-- Version 1 is `[1, root, entries]`. Coefficient/context codecs use JSON
values with integer numeric tokens. Every record has an exact positional
field count, so extra fields cannot be silently ignored. -/
@[expose] def graph (value : ValueCodec E) (context : ValueCodec Ctx) (d : Dag E Ctx) : Json :=
  .arr #[Json.of (1 : Nat), Json.of d.root, array (entry value context) d.entries]

/-- The literal entry fields, without validating the node or child references. -/
theorem entry_eq (value : ValueCodec E) (context : ValueCodec Ctx) (e : Dag.Entry E Ctx) :
    entry value context e = .arr #[node value context e.node,
      option (fun (i, j) => Json.arr #[Json.of i, Json.of j]) e.children] := (rfl)

/-- The entry encoder as a function, for rewriting beneath array maps. -/
theorem entry_fn (value : ValueCodec E) (context : ValueCodec Ctx) :
    entry value context = fun e => .arr #[node value context e.node,
      option (fun (i, j) => Json.arr #[Json.of i, Json.of j]) e.children] := (rfl)

/-- The version, root and ordered entries of every encoded graph. Encoding
does not validate the graph; decoding and mathematical replay remain separate. -/
theorem graph_eq (value : ValueCodec E) (context : ValueCodec Ctx) (d : Dag E Ctx) :
    graph value context d =
      .arr #[Json.of (1 : Nat), Json.of d.root, array (entry value context) d.entries] := (rfl)

/-- Read an optional ordered pair, requiring both child indices below the actual prefix size. -/
@[expose] def readChildren (earlier : Nat) (j : Json) : Except String (Option (Nat × Nat)) :=
  readOption (fun j => do
    let a ← tuple 2 j
    let left ← index earlier a[0]
    let right ← index earlier a[1]
    return (left.val, right.val)) j

/-- Decode one entry against its position and the caller's exact root domain. -/
@[expose] def readEntry [DecidableEq Ctx] (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (context : Ctx) (p : DensePoly E) (lo hi : Endpoint E) (earlier : Nat) (j : Json) :
    Except String (Dag.Entry E Ctx) := do
  let fields ← tuple 2 j
  let children ← readChildren earlier fields[1]
  let n ← readNode value ctx fields[0]
  if !bindings context p lo hi n then throw "graph context or domain mismatch"
  return ⟨n, children⟩

/-- Validate all references, including unreachable entries, and bind every
node and query certificate to the supplied full context and root domain.
This constructs raw graph data; integer identities and support completeness
are still checked by independent replay. -/
@[expose] def readGraph [DecidableEq Ctx] (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (context : Ctx) (p : DensePoly E) (lo hi : Endpoint E) (j : Json) :
    Except String (Dag E Ctx) := do
  let a ← tuple 3 j
  if (← Json.decode (α := Nat) a[0]) != 1 then throw "unsupported graph version"
  let root ← Json.decode (α := Nat) a[1]
  let raw ← a[2].getArr?
  if root ≥ raw.size then throw "graph root out of range"
  let entries ← raw.foldlM (init := #[]) fun entries j => do
    return entries.push (← readEntry value ctx context p lo hi entries.size j)
  return ⟨entries, root⟩

/-- Decode versioned UTF-8 graph data after bounded lexical validation. -/
def decodeGraph [DecidableEq Ctx] (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (context : Ctx) (p : DensePoly E) (lo hi : Endpoint E) (input : ByteArray)
    (limits : Limits := {}) : Except String (Dag E Ctx) := do
  readGraph value ctx context p lo hi (← parse limits input)

end Codec

/-- Serialize every literal graph field, without running a producer or checker.
Malformed graph data can be encoded; decoding and replay still reject it. -/
def Dag.encodeBytes (value : ValueCodec E) (context : ValueCodec Ctx) (d : Dag E Ctx) : ByteArray :=
  (Codec.graph value context d).writeBytes

variable [One E] [Add E] [Sub E] [Mul E] [NatCast E] [DecidableEq Ctx]

/-- Decode and independently replay supplied graph bytes. Parsing failures and
false certificates return errors, never a mathematical root-nonexistence
result. Success retains ordinary finite tree-checker evidence. -/
def Dag.decodeBytes (value : ValueCodec E) (ctx : ValueCodec Ctx) (sign : E → Int)
    (context : Ctx) (p : DensePoly E) (lo hi : Endpoint E) (qs : List (DensePoly E))
    (input : ByteArray) (limits : Codec.Limits := {}) :
    Except String { t : Replay E Ctx // t.check sign context p lo hi qs = true } := do
  let dag ← Codec.decodeGraph value ctx context p lo hi input limits
  match dag.replay? sign context p lo hi qs with
  | none => throw "graph replay rejected"
  | some checked => return checked

/-- Decode graph bytes for an exact caller-supplied Thom descriptor. Formal
derivatives are derived from that descriptor's head and indices by the existing
checker; no serialized derivative vector or count-one claim is trusted. -/
def Dag.decodeDescriptor (value : ValueCodec E) (ctx : ValueCodec Ctx) (sign : E → Int)
    (context : Ctx) (raw : RawDescriptor E Ctx) (input : ByteArray)
    (limits : Codec.Limits := {}) : Except String (Descriptor E Ctx sign context) := do
  let dag ← Codec.decodeGraph value ctx context raw.head raw.lower raw.upper input limits
  match dag.descriptor? sign context raw with
  | none => throw "descriptor replay rejected"
  | some d => return d

/-- Decode supplied graph bytes and independently check the exact claimed
query signs at a validated selected root. The graph supplies all query,
support and matrix evidence; no selected-sign producer is called. -/
def Dag.decodeSigns (value : ValueCodec E) (ctx : ValueCodec Ctx)
    {sign : E → Int} {context : Ctx} (d : Descriptor E Ctx sign context)
    (qs : List (DensePoly E)) (values : Vector Int qs.length) (input : ByteArray)
    (limits : Codec.Limits := {}) : Except String (SelectedSigns d qs) := do
  let dag ← Codec.decodeGraph value ctx context d.raw.head d.raw.lower d.raw.upper input limits
  match dag.selectedSigns? d qs values with
  | none => throw "selected-sign graph replay rejected"
  | some s => return s

/-- Successful byte replay preserves the caller's claimed signs and obtains its
selected-root evidence from the actual decoded graph. This applies to arbitrary
accepted bytes, without assuming a printer/parser roundtrip. -/
theorem Dag.decodeSigns_evidence (value : ValueCodec E) (ctx : ValueCodec Ctx)
    {sign : E → Int} {context : Ctx} (d : Descriptor E Ctx sign context)
    (qs : List (DensePoly E)) (values : Vector Int qs.length) (input : ByteArray)
    (limits : Codec.Limits) {s : SelectedSigns d qs}
    (h : decodeSigns value ctx d qs values input limits = .ok s) :
    ∃ dag, Codec.decodeGraph value ctx context d.raw.head d.raw.lower d.raw.upper
        input limits = .ok dag ∧ dag.selectedSigns? d qs values = some s ∧ s.values = values := by
  unfold decodeSigns at h
  cases hd : Codec.decodeGraph value ctx context d.raw.head d.raw.lower d.raw.upper
      input limits with
  | error e => simp [hd, bind, Except.bind] at h
  | ok dag =>
    simp only [hd, bind, Except.bind] at h
    cases hr : dag.selectedSigns? d qs values with
    | none => simp [hr] at h
    | some result =>
      simp only [hr, pure, Except.pure, Except.ok.injEq] at h
      subst s
      obtain ⟨_, _, hv, _⟩ := Dag.selectedSigns_evidence hr
      exact ⟨dag, rfl, hr, hv⟩

/-- Agreement on the actual decoded graph preserves exact parse/replay errors
and the returned tree. This does not assert any parser/printer roundtrip. -/
theorem Dag.decodeBytes_sign_congr (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (sign sign' : E → Int) (context : Ctx) (p : DensePoly E) (lo hi : Endpoint E)
    (qs : List (DensePoly E)) (input : ByteArray) (limits : Codec.Limits)
    (h : ∀ dag, Codec.decodeGraph value ctx context p lo hi input limits = .ok dag →
      ∀ x ∈ dag.signOperands p lo hi, sign x = sign' x) :
    (Dag.decodeBytes value ctx sign context p lo hi qs input limits).map Subtype.val =
      (Dag.decodeBytes value ctx sign' context p lo hi qs input limits).map Subtype.val := by
  unfold Dag.decodeBytes
  cases hd : Codec.decodeGraph value ctx context p lo hi input limits with
  | error err => rfl
  | ok dag =>
    have he := dag.replay_sign_congr sign sign' context p lo hi qs (h dag hd)
    simp only [bind, Except.bind]
    cases ht : dag.replay? sign context p lo hi qs with
    | none =>
      have ht' : dag.replay? sign' context p lo hi qs = none := by
        simpa only [ht, Option.map_none, Option.map_eq_none_iff] using he.symm
      simp only [ht', Except.map]
      rfl
    | some tree =>
      cases ht' : dag.replay? sign' context p lo hi qs with
      | none => simp [ht, ht'] at he
      | some tree' =>
        simp only [pure, Except.map]
        exact congrArg Except.ok (by simpa [ht, ht'] using he)

/-- Byte decoding preserves errors, exact claimed signs and literal evidence
under finite sign agreement on every entry of the actual decoded graph. Both
validated descriptors must have the same raw selected-root identity. -/
theorem Dag.decodeSigns_sign_congr (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (sign sign' : E → Int) (context : Ctx)
    (d : Descriptor E Ctx sign context) (d' : Descriptor E Ctx sign' context)
    (hraw : d'.raw = d.raw) (qs : List (DensePoly E)) (values : Vector Int qs.length)
    (input : ByteArray) (limits : Codec.Limits)
    (h : ∀ dag, Codec.decodeGraph value ctx context d.raw.head d.raw.lower d.raw.upper
      input limits = .ok dag →
      ∀ x ∈ dag.signOperands d.raw.head d.raw.lower d.raw.upper, sign x = sign' x) :
    (Dag.decodeSigns value ctx d qs values input limits).map
        (fun s => (s.values, s.evidence)) =
      (Dag.decodeSigns value ctx d' qs values input limits).map
        (fun s => (s.values, s.evidence)) := by
  unfold Dag.decodeSigns
  cases hd : Codec.decodeGraph value ctx context d.raw.head d.raw.lower d.raw.upper
      input limits with
  | error err =>
    have hd' : Codec.decodeGraph value ctx context d'.raw.head d'.raw.lower d'.raw.upper
        input limits = .error err := by rw [hraw]; exact hd
    simp only [hd', bind, Except.bind, Except.map]
  | ok dag =>
    have hd' : Codec.decodeGraph value ctx context d'.raw.head d'.raw.lower d'.raw.upper
        input limits = .ok dag := by rw [hraw]; exact hd
    have he := dag.selectedSigns_sign_congr sign sign' context d d' hraw qs values (h dag hd)
    simp only [hd', bind, Except.bind]
    cases ht : dag.selectedSigns? d qs values with
    | none =>
      have ht' : dag.selectedSigns? d' qs values = none := by
        simpa only [ht, Option.map_none, Option.map_eq_none_iff] using he.symm
      simp only [ht', Except.map]
      rfl
    | some s =>
      cases ht' : dag.selectedSigns? d' qs values with
      | none => simp [ht, ht'] at he
      | some s' =>
        simp only [pure, Except.map]
        exact congrArg Except.ok (by simpa [ht, ht'] using he)

/-- Descriptor byte replay preserves exact errors, raw root identity and
literal evidence under finite agreement on every decoded entry. -/
theorem Dag.decodeDescriptor_sign_congr (value : ValueCodec E) (ctx : ValueCodec Ctx)
    (sign sign' : E → Int) (context : Ctx) (raw : RawDescriptor E Ctx)
    (input : ByteArray) (limits : Codec.Limits)
    (h : ∀ dag, Codec.decodeGraph value ctx context raw.head raw.lower raw.upper input limits =
      .ok dag → ∀ x ∈ dag.signOperands raw.head raw.lower raw.upper, sign x = sign' x) :
    (Dag.decodeDescriptor value ctx sign context raw input limits).map
        (fun d => (d.raw, d.evidence)) =
      (Dag.decodeDescriptor value ctx sign' context raw input limits).map
        (fun d => (d.raw, d.evidence)) := by
  unfold Dag.decodeDescriptor
  cases hd : Codec.decodeGraph value ctx context raw.head raw.lower raw.upper input limits with
  | error err => rfl
  | ok dag =>
    have he := dag.descriptor_sign_congr sign sign' context raw (h dag hd)
    simp only [bind, Except.bind]
    cases ht : dag.descriptor? sign context raw with
    | none =>
      have ht' : dag.descriptor? sign' context raw = none := by
        simpa only [ht, Option.map_none, Option.map_eq_none_iff] using he.symm
      simp only [ht', Except.map]
      rfl
    | some d =>
      cases ht' : dag.descriptor? sign' context raw with
      | none => simp [ht, ht'] at he
      | some d' =>
        simp only [pure, Except.map]
        exact congrArg Except.ok (by simpa [ht, ht'] using he)

/-- Descriptor byte replay preserves the entire requested root identity,
including its exact derivative slots and signs. -/
theorem Dag.decodeDescriptor_raw (value : ValueCodec E) (ctx : ValueCodec Ctx) (sign : E → Int)
    (context : Ctx) (raw : RawDescriptor E Ctx) (input : ByteArray) (limits : Codec.Limits)
    {d : Descriptor E Ctx sign context}
    (h : decodeDescriptor value ctx sign context raw input limits = .ok d) : d.raw = raw := by
  unfold decodeDescriptor at h
  cases hd : Codec.decodeGraph value ctx context raw.head raw.lower raw.upper input limits with
  | error e => simp [hd, bind, Except.bind] at h
  | ok dag =>
    simp only [hd, bind, Except.bind] at h
    cases hr : dag.descriptor? sign context raw with
    | none => simp [hr] at h
    | some result =>
      simp only [hr, pure, Except.pure, Except.ok.injEq] at h
      subst d
      exact Dag.descriptor_raw hr

/-- Acceptance comes from replay of the actual decoded graph. This finite
correspondence theorem applies to arbitrary supplied bytes and value codecs;
it does not assume that the bytes were produced by the encoder. -/
theorem Dag.decode_replays (value : ValueCodec E) (ctx : ValueCodec Ctx) (sign : E → Int)
    (context : Ctx) (p : DensePoly E) (lo hi : Endpoint E) (qs : List (DensePoly E))
    (input : ByteArray) (limits : Codec.Limits)
    {t : { t : Replay E Ctx // t.check sign context p lo hi qs = true }}
    (h : decodeBytes value ctx sign context p lo hi qs input limits = .ok t) :
    ∃ dag, Codec.decodeGraph value ctx context p lo hi input limits = .ok dag ∧
      dag.replay? sign context p lo hi qs = some t := by
  unfold decodeBytes at h
  cases hd : Codec.decodeGraph value ctx context p lo hi input limits with
  | error e => simp [hd, bind, Except.bind] at h
  | ok dag =>
    simp only [hd, bind, Except.bind] at h
    cases hr : dag.replay? sign context p lo hi qs with
    | none => simp [hr] at h
    | some checked =>
      simp only [hr, pure, Except.pure, Except.ok.injEq] at h
      subst t
      exact ⟨dag, rfl, hr⟩

end Hex.SignDet
