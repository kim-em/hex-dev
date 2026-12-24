/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.BasePolynomial

public section

/-!
# Catalog of real prefixes and reconstruction of serialized base values

`Catalog` is an immutable list of installed `RealPrefix` entries, keyed by their constant paths
and always containing the rational prefix; `Catalog.insert` rejects an already installed path and
`Catalog.lookup` resolves a path exactly. `Catalog.read` rebuilds a `PackedContext` from a
`Signature` by looking up its real prefix and extending by the declared number of infinitesimals.
`Catalog.readElement` and `Catalog.readPolynomial` then decode a `PackedElement` or
`PackedPolynomial` in that context, checking its binding first.

The lookup lemmas (`lookup_insert`, `lookup_of_insert`, `lookup_insert_other`) describe
insertion, and `Catalog.read_write` and `Catalog.readPolynomial_write` prove roundtrips for any
value whose real prefix is installed.
-/

namespace Hex.RealClosure.BaseContext

namespace PackedContext

/-- The type of base-field values of a packed context. -/
@[expose] def Value {registry : Registry} (entry : PackedContext registry) : Type := by
  cases entry with
  | pack context => exact Element context

/-- Print a base-field value of a packed context as recursive syntax. -/
@[expose] def write {registry : Registry} (context : PackedContext registry) :
    context.Value → Syntax := by
  cases context with
  | pack context => exact fun a => context.write a.stored

/-- Read a base-field value of a packed context from recursive syntax. -/
@[expose] def readPayload {registry : Registry} (context : PackedContext registry) :
    Syntax → Option context.Value := by
  cases context with
  | pack context => exact fun raw => (context.read raw).map Element.mk

/-- Apply the packed context's sign operation to a value of that context. -/
@[expose] def sign {registry : Registry} (context : PackedContext registry) :
    context.Value → Int := by
  cases context with
  | pack context => exact Element.sign

/-- Reading the printed syntax of a value returns that value. -/
theorem readPayload_write {registry : Registry} (context : PackedContext registry)
    (a : context.Value) : context.readPayload (context.write a) = some a := by
  cases context with
  | pack context =>
    simp only [readPayload, write, Context.read_write]
    rfl

/-- Check the full binding before reading a scalar payload in a supplied context. -/
@[expose] def readElement {registry : Registry} (context : PackedContext registry)
    (raw : Serialized) : Option context.Value :=
  if raw.binding = context.signature then context.readPayload raw.value else none

/-- Reading the pair of the context's signature and the syntax written for an element returns that
element. -/
theorem readElement_write {registry : Registry} (context : PackedContext registry)
    (a : context.Value) :
    context.readElement ⟨context.signature, context.write a⟩ = some a := by
  simp [readElement, readPayload_write]

/-- The type of polynomials over the base field of a packed context. -/
@[expose] def Poly {registry : Registry} (entry : PackedContext registry) : Type := by
  cases entry with
  | pack context => exact Polynomial context

/-- Serialize a polynomial over a packed context. -/
@[expose] def writePoly {registry : Registry} (context : PackedContext registry) :
    context.Poly → Polynomial.Serialized := by
  cases context with
  | pack context => exact Polynomial.write

/-- Read a serialized polynomial over a packed context, checking its binding. -/
@[expose] def readPoly {registry : Registry} (context : PackedContext registry) :
    Polynomial.Serialized → Option context.Poly := by
  cases context with
  | pack context => exact Polynomial.read context

/-- The binding written by a packed context's polynomial serializer equals that context's signature.
-/
theorem writePoly_binding {registry : Registry} (context : PackedContext registry)
    (p : context.Poly) : (context.writePoly p).binding = context.signature := by
  cases context
  rfl

/-- Reading the output of the polynomial writer in the same context returns the original polynomial.
-/
theorem readPoly_write {registry : Registry} (context : PackedContext registry)
    (p : context.Poly) : context.readPoly (context.writePoly p) = some p := by
  cases context with
  | pack context => exact Polynomial.read_write p

end PackedContext

/-- A reconstructed value retains the entire context returned by the reader. -/
structure PackedElement (registry : Registry) : Type 1 where
  /-- The context the value belongs to. -/
  context : PackedContext registry
  /-- The value in `context`. -/
  value : context.Value

/-- Serialize a packed element with its context signature and payload. -/
@[expose] def PackedElement.write {registry : Registry} (a : PackedElement registry) :
    Serialized := ⟨a.context.signature, a.context.write a.value⟩

/-- Apply the element's context sign operation to its stored value. -/
@[expose] def PackedElement.sign {registry : Registry} (a : PackedElement registry) : Int :=
  a.context.sign a.value

/-- A polynomial whose coefficients belong to the reconstructed context. -/
structure PackedPolynomial (registry : Registry) : Type 1 where
  /-- The context the coefficients belong to. -/
  context : PackedContext registry
  /-- The polynomial over `context`. -/
  value : context.Poly

/-- Serialize a packed polynomial with its context signature. -/
@[expose] def PackedPolynomial.write {registry : Registry} (p : PackedPolynomial registry) :
    Polynomial.Serialized := p.context.writePoly p.value

/-- Immutable catalog of caller-constructed real prefixes. Insertion rejects
an already installed path; the rational prefix is always available. -/
structure Catalog (registry : Registry) : Type 1 where
  private mk ::
  private entries : List (RealPrefix registry)

namespace Catalog

/-- The catalog with no installed prefixes beyond the rational prefix. -/
def empty (registry : Registry) : Catalog registry := ⟨[]⟩

/-- Enumerate the immutable validated prefixes, including the always available
rational prefix. Entries retain their original predecessor progress proofs. -/
def prefixes {registry : Registry} (catalog : Catalog registry) :
    List (RealPrefix registry) := .pack (.rational registry) :: catalog.entries

/-- The rational prefix belongs to every catalog's `prefixes`. -/
theorem rational_mem {registry : Registry} (catalog : Catalog registry) :
    RealPrefix.pack (.rational registry) ∈ catalog.prefixes := List.mem_cons_self

/-- The prefixes of the empty catalog consist of the rational prefix alone. -/
theorem prefixes_empty (registry : Registry) :
    (empty registry).prefixes = [.pack (.rational registry)] := by simp [empty, prefixes]

private def findPrefix {registry : Registry} (keys : List ConstantKey) :
    List (RealPrefix registry) → Option (RealPrefix registry)
  | [] => none
  | entry :: rest => if entry.keys = keys then some entry else findPrefix keys rest

/-- Resolve the complete predecessor path in one fixed immutable registry. -/
def lookup {registry : Registry} (catalog : Catalog registry)
    (keys : List ConstantKey) : Option (RealPrefix registry) :=
  if keys = [] then some (.pack (.rational registry)) else findPrefix keys catalog.entries

/-- Install an existing prefix without rebinding another entry. Its native
constructor has already stored progress for every exact predecessor. -/
def insert {registry : Registry} (catalog : Catalog registry)
    (entry : RealPrefix registry) : Option (Catalog registry) :=
  match catalog.lookup entry.keys with
  | none => some ⟨entry :: catalog.entries⟩
  | some _ => none

/-- Insertion adds exactly the new prefix and preserves every earlier one. -/
theorem mem_prefixes_of_insert {registry : Registry} (catalog next : Catalog registry)
    (entry candidate : RealPrefix registry) (inserted : catalog.insert entry = some next) :
    candidate ∈ next.prefixes ↔ candidate = entry ∨ candidate ∈ catalog.prefixes := by
  unfold insert at inserted
  split at inserted
  · cases Option.some.inj inserted
    simp only [prefixes, List.mem_cons]
    rw [or_left_comm]
  · cases inserted

/-- Resolve the real prefix, then reconstruct the declared infinitesimal order.
No convergence or relative-transcendence proposition is decided by this reader. -/
@[expose] def read {registry : Registry} (catalog : Catalog registry) (raw : Signature) :
    Option (PackedContext registry) := do
  let entry ← catalog.lookup raw.constants
  return entry.finish.extend raw.infinitesimals

/-- Read the full context before checking recursive scalar data. -/
@[expose] def readElement {registry : Registry} (catalog : Catalog registry)
    (raw : Serialized) : Option (PackedElement registry) := do
  let context ← catalog.read raw.binding
  match context.readElement raw with
  | none => none
  | some value => some ⟨context, value⟩

/-- Resolve the complete context before invoking its checked polynomial reader. -/
@[expose] def readPolynomial {registry : Registry} (catalog : Catalog registry)
    (raw : Polynomial.Serialized) : Option (PackedPolynomial registry) := do
  let context ← catalog.read raw.binding
  match context.readPoly raw with
  | none => none
  | some value => some ⟨context, value⟩

private theorem findPrefix_keys {registry : Registry} (keys : List ConstantKey)
    (entries : List (RealPrefix registry)) (entry : RealPrefix registry)
    (h : findPrefix keys entries = some entry) : entry.keys = keys := by
  induction entries with
  | nil => simp [findPrefix] at h
  | cons first rest ih =>
    simp only [findPrefix] at h
    split at h
    · cases h; assumption
    · exact ih h

/-- A prefix returned by `lookup keys` has key path `keys`. -/
theorem lookup_keys {registry : Registry} (catalog : Catalog registry)
    (keys : List ConstantKey) (entry : RealPrefix registry)
    (h : catalog.lookup keys = some entry) : entry.keys = keys := by
  simp only [lookup] at h
  split at h
  · cases h
    simpa [RealPrefix.keys, RealContext.keys, RealContext.keys_rational] using ‹keys = []›.symm
  · exact findPrefix_keys keys catalog.entries entry h

/-- A successful lookup returns an actual retained prefix. -/
theorem lookup_mem {registry : Registry} (catalog : Catalog registry)
    (keys : List ConstantKey) (entry : RealPrefix registry)
    (found : catalog.lookup keys = some entry) : entry ∈ catalog.prefixes := by
  have find_mem : ∀ entries : List (RealPrefix registry),
      findPrefix keys entries = some entry → entry ∈ entries := by
    intro entries
    induction entries with
    | nil => simp [findPrefix]
    | cons first rest ih =>
      simp only [findPrefix]
      split
      · intro same; cases same; exact List.mem_cons_self
      · intro same; exact List.mem_cons_of_mem _ (ih same)
  unfold lookup at found
  split at found
  · cases found; exact catalog.rational_mem
  · exact List.mem_cons_of_mem _ (find_mem _ found)

/-- Looking up the empty path returns the rational prefix. -/
theorem lookup_rational {registry : Registry} (catalog : Catalog registry) :
    catalog.lookup [] = some (.pack (.rational registry)) := by simp [lookup]

/-- The empty catalog has no prefix for a nonempty path. -/
theorem lookup_empty (registry : Registry) (keys : List ConstantKey) (h : keys ≠ []) :
    (empty registry).lookup keys = none := by simp [lookup, empty, h, findPrefix]

/-- A successful insertion returns the exact installed prefix, not an entry
identified by a shortened name or a hash. -/
theorem lookup_insert {registry : Registry} (catalog : Catalog registry)
    (entry : RealPrefix registry) (h : catalog.lookup entry.keys = none) :
    (catalog.insert entry).bind (fun next => next.lookup entry.keys) = some entry := by
  have hk : entry.keys ≠ [] := by
    intro he
    simp [lookup, he] at h
  simp only [insert, h, Option.bind]
  simp [lookup, hk, findPrefix]

/-- Inserting a prefix whose path is already installed fails. -/
theorem insert_existing {registry : Registry} (catalog : Catalog registry)
    (entry found : RealPrefix registry) (h : catalog.lookup entry.keys = some found) :
    catalog.insert entry = none := by simp [insert, h]

/-- Inserting another path preserves every previously installed lookup. -/
theorem lookup_insert_other {registry : Registry} (catalog : Catalog registry)
    (entry : RealPrefix registry) (keys : List ConstantKey)
    (h : catalog.lookup entry.keys = none) (hne : entry.keys ≠ keys) :
    (catalog.insert entry).bind (fun next => next.lookup keys) = catalog.lookup keys := by
  simp only [insert, h, Option.bind]
  simp [lookup, findPrefix, hne]

/-- Insertion succeeds exactly when the prefix's path is not already installed. -/
theorem insert_isSome_iff {registry : Registry} (catalog : Catalog registry)
    (entry : RealPrefix registry) :
    (catalog.insert entry).isSome = true ↔ catalog.lookup entry.keys = none := by
  cases h : catalog.lookup entry.keys <;> simp [insert, h]

/-- Every lookup in the returned catalog is determined by the successful insert. -/
theorem lookup_of_insert {registry : Registry} (catalog next : Catalog registry)
    (entry : RealPrefix registry) (keys : List ConstantKey)
    (h : catalog.insert entry = some next) :
    next.lookup keys = if keys = entry.keys then some entry else catalog.lookup keys := by
  have he : catalog.lookup entry.keys = none :=
    (insert_isSome_iff catalog entry).mp (by rw [h]; rfl)
  by_cases hk : keys = entry.keys
  · subst keys
    have hl := lookup_insert catalog entry he
    simpa [h] using hl
  · have hl := lookup_insert_other catalog entry keys he (Ne.symm hk)
    simpa [h, hk] using hl

/-- Reconstruction reuses the exact registered prefix and native stages. -/
theorem read_prefix {registry : Registry} (catalog : Catalog registry)
    (entry : RealPrefix registry) (n : Nat) (h : catalog.lookup entry.keys = some entry) :
    catalog.read ⟨entry.keys, n⟩ = some (entry.finish.extend n) := by
  simp [read, h]

/-- If lookup by the prefix's keys returns that prefix, reading the signature of its extension by
`n` infinitesimals returns the same extended context. -/
theorem read_extend {registry : Registry} (catalog : Catalog registry)
    (entry : RealPrefix registry) (n : Nat) (h : catalog.lookup entry.keys = some entry) :
    catalog.read (entry.finish.extend n).signature = some (entry.finish.extend n) := by
  rw [PackedContext.extend_signature, RealPrefix.finish_signature]
  simpa only [Nat.zero_add] using read_prefix catalog entry n h

/-- Installing a context's actual real prefix suffices for exact reconstruction,
regardless of how the native context was constructed. -/
theorem read_self {registry : Registry} (catalog : Catalog registry)
    (context : PackedContext registry)
    (h : catalog.lookup context.realPrefix.keys = some context.realPrefix) :
    catalog.read context.signature = some context := by
  have hr := read_extend catalog context.realPrefix context.depth h
  simpa only [PackedContext.reconstruct] using hr

/-- A context read from a signature has that signature. -/
theorem read_signature {registry : Registry} (catalog : Catalog registry)
    (raw : Signature) (context : PackedContext registry)
    (h : catalog.read raw = some context) : context.signature = raw := by
  simp only [read] at h
  cases he : catalog.lookup raw.constants with
  | none => simp [he] at h
  | some entry =>
    simp only [he, bind, Option.bind, pure, Pure.pure] at h
    cases h
    simp [PackedContext.extend_signature, RealPrefix.finish_signature,
      lookup_keys catalog raw.constants entry he]

/-- Reading a signature returns `none` if looking up its constant keys returns `none`. -/
theorem read_missing {registry : Registry} (catalog : Catalog registry)
    (raw : Signature) (h : catalog.lookup raw.constants = none) :
    catalog.read raw = none := by simp [read, h]

/-- Reading an element fails when its binding cannot be read as a context. -/
theorem readElement_missing {registry : Registry} (catalog : Catalog registry)
    (raw : Serialized) (h : catalog.read raw.binding = none) :
    catalog.readElement raw = none := by simp [readElement, h]

/-- An element read from serialized data has a context whose signature is the data's binding. -/
theorem readElement_signature {registry : Registry} (catalog : Catalog registry)
    (raw : Serialized) (a : PackedElement registry)
    (h : catalog.readElement raw = some a) : a.context.signature = raw.binding := by
  cases hc : catalog.read raw.binding with
  | none => simp [readElement, hc] at h
  | some context =>
    simp only [readElement, hc, bind, Option.bind] at h
    cases hv : context.readElement raw with
    | none => simp [hv] at h
    | some value =>
      simp only [hv] at h
      cases h
      exact read_signature catalog raw.binding context hc

/-- The same catalog reconstructs the same context before any coefficient is
read. Canonical scalar readers then return the original value. -/
theorem read_write {registry : Registry} (catalog : Catalog registry)
    (a : PackedElement registry)
    (h : catalog.lookup a.context.realPrefix.keys = some a.context.realPrefix) :
    catalog.readElement a.write = some a := by
  cases a with
  | mk context value =>
    simp only [readElement, PackedElement.write, read_self catalog context h, bind, Option.bind,
      PackedContext.readElement_write]

/-- If lookup by the keys of the polynomial's real prefix returns that prefix, reading the output of
its writer returns the original packed polynomial. -/
theorem readPolynomial_write {registry : Registry} (catalog : Catalog registry)
    (p : PackedPolynomial registry)
    (h : catalog.lookup p.context.realPrefix.keys = some p.context.realPrefix) :
    catalog.readPolynomial p.write = some p := by
  cases p with
  | mk context value =>
    simp only [readPolynomial, PackedPolynomial.write, PackedContext.writePoly_binding,
      read_self catalog context h, bind, Option.bind, PackedContext.readPoly_write]

end Catalog
end Hex.RealClosure.BaseContext

/-- info: 'Hex.RealClosure.BaseContext.Catalog.read_signature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.BaseContext.Catalog.read_signature
/-- info: 'Hex.RealClosure.BaseContext.Catalog.read_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.BaseContext.Catalog.read_write
/-- info: 'Hex.RealClosure.BaseContext.Catalog.readPolynomial_write' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.BaseContext.Catalog.readPolynomial_write
