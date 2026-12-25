/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TowerContext

public section

/-!
# Serialized tower values and the context catalog

`Serialized` pairs a context `Signature` with a JSON payload. `Context.write` / `Context.read` and
`Context.writePoly` / `Context.readPoly` serialize values and polynomials of a tower context,
rejecting a payload whose signature does not match (`Context.read_stale`). `PackedElement` and
`PackedPolynomial` bundle a value or polynomial with its context. A `Catalog` holds a base catalog
and installed tower contexts keyed by signature; `Catalog.lookup` and `Catalog.insert` manage it,
and `Catalog.readElement` / `readPolynomial` resolve a serialized value's context before decoding
it, with roundtrip theorems `Catalog.read_write` and `Catalog.readPolynomial_write`.
-/

namespace Hex.RealClosure.Tower
open SignDet
open SignDet.Codec (Json)
variable {registry : BaseContext.Registry}

/-- The exact whole-context binding is checked before decoding the payload. -/
structure Serialized where
  /-- The signature of the context the payload belongs to. -/
  binding : Signature
  /-- The JSON payload. -/
  value : Json

/-- Serialize a value with this context's signature. -/
@[expose] def Context.write (context : Context registry) (a : context.Value) : Serialized :=
  ⟨context.signature, context.codec.encode a⟩

/-- Read a value, rejecting a payload bound to a different signature. -/
@[expose] def Context.read (context : Context registry) (raw : Serialized) :
    Except String context.Value :=
  if raw.binding = context.signature then context.codec.decode raw.value
  else .error "context binding mismatch"

/-- Reading a written value returns it. -/
theorem Context.read_write (context : Context registry) (a : context.Value) :
    context.read (context.write a) = .ok a := by
  simp [Context.read, Context.write, context.codec_lawful a]

/-- A payload bound to a different signature is rejected. -/
theorem Context.read_stale (context : Context registry) (raw : Serialized)
    (h : raw.binding ≠ context.signature) :
    context.read raw = .error "context binding mismatch" := by simp [Context.read, h]

/-- Polynomials over the values of a context. -/
@[expose, reducible] def Context.Poly (context : Context registry) : Type := DensePoly context.Value

/-- Serialize a polynomial with this context's signature. -/
@[expose] def Context.writePoly (context : Context registry) (p : context.Poly) : Serialized :=
  ⟨context.signature, Codec.poly context.codec p⟩

/-- Read a polynomial, rejecting a payload bound to a different signature. -/
@[expose] def Context.readPoly (context : Context registry) (raw : Serialized) :
    Except String context.Poly :=
  if raw.binding = context.signature then Codec.readPoly context.codec raw.value
  else .error "context binding mismatch"

/-- Reading a written polynomial returns it. -/
theorem Context.readPoly_write (context : Context registry) (p : context.Poly) :
    context.readPoly (context.writePoly p) = .ok p := by
  simp only [Context.readPoly, Context.writePoly, ↓reduceIte]
  exact Codec.read_poly context.codec context.codec_lawful p

/-- A reconstructed scalar retains the entire returned context. -/
structure PackedElement (registry : BaseContext.Registry) : Type 1 where
  /-- The context of the value. -/
  context : Context registry
  /-- The value. -/
  value : context.Value

/-- Serialize a packed element in its own context. -/
@[expose] def PackedElement.write (a : PackedElement registry) : Serialized :=
  a.context.write a.value

/-- The sign of a packed element in its own context. -/
@[expose] def PackedElement.sign (a : PackedElement registry) : Int := a.context.sign a.value

/-- A polynomial together with its context. -/
structure PackedPolynomial (registry : BaseContext.Registry) : Type 1 where
  /-- The context of the coefficients. -/
  context : Context registry
  /-- The polynomial. -/
  value : context.Poly

/-- Serialize a packed polynomial in its own context. -/
@[expose] def PackedPolynomial.write (p : PackedPolynomial registry) : Serialized :=
  p.context.writePoly p.value

/-- The tower context with no adjoined roots over a packed base context. -/
@[expose] def Context.ofBase (entry : BaseContext.PackedContext registry) : Context registry := by
  cases entry with
  | pack context => exact Context.base context

/-- The signature of `Context.ofBase` has the base's signature and no roots. -/
theorem Context.ofBase_signature (entry : BaseContext.PackedContext registry) :
    (Context.ofBase entry).signature = ⟨entry.signature, []⟩ := by
  cases entry
  rfl

/-- An installed context with the hash of its signature literal, which `find` compares
before the full signature. -/
private structure CatalogItem (registry : BaseContext.Registry) : Type 1 where
  digest : UInt64
  context : Context registry

/-- Immutable catalog of native validated prefixes. Entries retain exact real
search progress and every checked algebraic descriptor. A binding can never be
rebound; the separate base catalog reconstructs uninstalled base stages. -/
structure Catalog (registry : BaseContext.Registry) : Type 1 where
  private mk ::
  private base : BaseContext.Catalog registry
  private entries : List (CatalogItem registry)

namespace Catalog

/-- The catalog with the given base catalog and no installed prefixes. -/
def ofBase (base : BaseContext.Catalog registry) : Catalog registry := ⟨base, []⟩
/-- The catalog with the empty base catalog and no installed prefixes. -/
def empty (registry : BaseContext.Registry) : Catalog registry := ofBase (.empty registry)

/-- The installed context whose signature is `binding`. `digest` is the hash of the binding's
literal; an entry's full signature is compared only when its stored digest matches. -/
private def find (binding : Signature) (digest : UInt64) :
    List (CatalogItem registry) → Option (Context registry)
  | [] => none
  | entry :: rest =>
    if entry.digest = digest then
      if entry.context.signature = binding then some entry.context else find binding digest rest
    else find binding digest rest

/-- Compare the full ordered literal binding. Unknown algebraic signatures
are rejected; a reader does not manufacture new progress proofs or roots. -/
def lookup (catalog : Catalog registry) (binding : Signature) : Option (Context registry) :=
  match find binding (hash binding.literal) catalog.entries with
  | some context => some context
  | none => if binding.roots = [] then (catalog.base.read binding.base).map Context.ofBase
    else none

/-- A catalog containing only validated bases has no installed algebraic
prefix. Its root reader must reconstruct every nonempty root suffix. -/
theorem lookup_ofBase (base : BaseContext.Catalog registry) (binding : Signature)
    (nonempty : binding.roots ≠ []) : (ofBase base).lookup binding = none := by
  simp [lookup, ofBase, find, nonempty]

/-- An available validated base is returned with its exact original handle. -/
theorem lookup_base (catalog : BaseContext.Catalog registry)
    (base : BaseContext.PackedContext registry)
    (available : catalog.read base.signature = some base) :
    (ofBase catalog).lookup (Context.ofBase base).signature = some (Context.ofBase base) := by
  rw [Context.ofBase_signature]
  simp [lookup, ofBase, find, available]

/-- Install an already constructed prefix, retaining the exact native handle. -/
def insert (catalog : Catalog registry) (entry : Context registry) : Option (Catalog registry) :=
  match catalog.lookup entry.signature with
  | none => some ⟨catalog.base, ⟨hash entry.signature.literal, entry⟩ :: catalog.entries⟩
  | some _ => none

/-- Resolve the context first, then check every recursively stored coefficient. -/
@[expose] def readElement (catalog : Catalog registry) (raw : Serialized) :
    Except String (PackedElement registry) :=
  match catalog.lookup raw.binding with
  | none => .error "unknown context"
  | some context => match context.codec.decode raw.value with
    | .error message => .error message
    | .ok value => .ok ⟨context, value⟩

/-- Look up the packet's binding and decode its polynomial in that context. Return `unknown
context` if lookup fails, propagate decoding errors, and pack a successful result with its
context. -/
@[expose] def readPolynomial (catalog : Catalog registry) (raw : Serialized) :
    Except String (PackedPolynomial registry) :=
  match catalog.lookup raw.binding with
  | none => .error "unknown context"
  | some context => match Codec.readPoly context.codec raw.value with
    | .error message => .error message
    | .ok value => .ok ⟨context, value⟩

private theorem find_signature (binding : Signature) (digest : UInt64)
    (entries : List (CatalogItem registry))
    (context : Context registry) (h : find binding digest entries = some context) :
    context.signature = binding := by
  induction entries with
  | nil => simp [find] at h
  | cons first rest ih =>
    simp only [find] at h
    split at h
    · split at h
      · cases h; assumption
      · exact ih h
    · exact ih h

/-- A context returned by `lookup` has the requested signature. -/
theorem lookup_signature (catalog : Catalog registry) (binding : Signature)
    (context : Context registry) (h : catalog.lookup binding = some context) :
    context.signature = binding := by
  simp only [lookup] at h
  cases he : find binding (hash binding.literal) catalog.entries with
  | some entry =>
    simp only [he, Option.some.injEq] at h
    subst context
    exact find_signature binding _ _ entry he
  | none =>
    simp only [he] at h
    split at h
    · rename_i hr
      cases hb : catalog.base.read binding.base with
      | none => simp [hb] at h
      | some entry =>
        simp only [hb, Option.map] at h
        cases h
        rw [Context.ofBase_signature, catalog.base.read_signature binding.base entry hb]
        cases binding
        simp_all
    · contradiction

/-- A successful scalar reader returns exactly the requested full binding. -/
theorem readElement_signature (catalog : Catalog registry) (raw : Serialized)
    (result : PackedElement registry) (h : catalog.readElement raw = .ok result) :
    result.context.signature = raw.binding := by
  simp only [readElement] at h
  cases hl : catalog.lookup raw.binding with
  | none => simp [hl] at h
  | some context =>
    simp only [hl] at h
    cases hr : context.codec.decode raw.value with
    | error message => simp [hr] at h
    | ok value =>
      simp only [hr, Except.ok.injEq] at h
      subst result
      exact catalog.lookup_signature _ context hl

/-- When `readPolynomial` succeeds, the returned polynomial's context has the packet's full
signature. -/
theorem readPolynomial_signature (catalog : Catalog registry) (raw : Serialized)
    (result : PackedPolynomial registry) (h : catalog.readPolynomial raw = .ok result) :
    result.context.signature = raw.binding := by
  simp only [readPolynomial] at h
  cases hl : catalog.lookup raw.binding with
  | none => simp [hl] at h
  | some context =>
    simp only [hl] at h
    cases hr : Codec.readPoly context.codec raw.value with
    | error message => simp [hr] at h
    | ok value =>
      simp only [hr, Except.ok.injEq] at h
      subst result
      exact catalog.lookup_signature _ context hl

/-- Reading fails with "unknown context" when the binding is not in the catalog. -/
theorem readElement_missing (catalog : Catalog registry) (raw : Serialized)
    (h : catalog.lookup raw.binding = none) :
    catalog.readElement raw = .error "unknown context" := by simp [readElement, h]

/-- Reading a polynomial fails with "unknown context" when the binding is not in the catalog. -/
theorem readPolynomial_missing (catalog : Catalog registry) (raw : Serialized)
    (h : catalog.lookup raw.binding = none) :
    catalog.readPolynomial raw = .error "unknown context" := by simp [readPolynomial, h]

/-- After installing a context whose signature is new, `lookup` returns it. -/
theorem lookup_insert (catalog : Catalog registry) (entry : Context registry)
    (h : catalog.lookup entry.signature = none) :
    (catalog.insert entry).bind (fun next => next.lookup entry.signature) = some entry := by
  simp only [insert, h, Option.bind]
  simp [lookup, find]

/-- Installing a context whose signature is already present fails. -/
theorem insert_existing (catalog : Catalog registry) (entry found : Context registry)
    (h : catalog.lookup entry.signature = some found) : catalog.insert entry = none := by
  simp [insert, h]

/-- Installing a context with a new signature does not change `lookup` at other signatures. -/
theorem lookup_insert_other (catalog : Catalog registry) (entry : Context registry)
    (binding : Signature) (h : catalog.lookup entry.signature = none)
    (hne : entry.signature ≠ binding) :
    (catalog.insert entry).bind (fun next => next.lookup binding) = catalog.lookup binding := by
  simp only [insert, h, Option.bind]
  simp [lookup, find, hne]

/-- If catalog lookup returns the writing context at its signature, reading the written value
returns it packed with that context. -/
theorem read_write (catalog : Catalog registry) (context : Context registry) (a : context.Value)
    (h : catalog.lookup context.signature = some context) :
    catalog.readElement (context.write a) = .ok ⟨context, a⟩ := by
  simp [readElement, Context.write, h, context.codec_lawful a]

/-- If catalog lookup returns the writing context at its signature, reading the written
polynomial returns it packed with that context. -/
theorem readPolynomial_write (catalog : Catalog registry) (context : Context registry)
    (p : context.Poly) (h : catalog.lookup context.signature = some context) :
    catalog.readPolynomial (context.writePoly p) = .ok ⟨context, p⟩ := by
  simp [readPolynomial, Context.writePoly, h,
    Codec.read_poly context.codec context.codec_lawful p]

end Catalog
end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Catalog.read_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Catalog.read_write
