/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.CompleteRoots
public import HexRealClosure.TowerPolynomial
public import HexRealClosure.TowerTransport

public section

/-!
# Real roots over tower contexts

A tower `Root parent` is either a point of `parent` or a selected root given by a descriptor and
the extension `parent.adjoin descriptor`. `Root.context`, `Root.value`, `Root.embed`,
`Root.conversion` and `Root.embedPoly` give its owning context, its value there and the embedding
of `parent`; `Root.signAt` evaluates polynomial signs at the root, and `Root.compare?` /
`Root.compare` order roots through their isolating descriptors. `Context.roots` runs
`Roots.roots` and `Context.roots?` runs `Roots.roots?` (which keeps producer errors) over a tower
context, materializing the output as a `RootSet` of `RootEntry`s with multiplicities.
-/

namespace Hex.RealClosure.Tower

variable {registry : BaseContext.Registry}

/-- A root represented in its immutable native context. A selected root retains
the actual child returned by adjoining its descriptor; its predecessor stays
valid and enters that child through the explicit embedding. -/
inductive Root (parent : Context registry) : Type 1 where
  | point (value : parent.Value)
  | selected
      (descriptor : SignDet.Descriptor parent.Value Signature parent.sign parent.signature)
      (extension : Extension parent descriptor)
      (built : extension = parent.adjoin descriptor)

/-- The coefficient point or descriptor used to find this native root. -/
@[expose] def Root.selection {parent : Context registry} :
    Root parent → Isolation.Root parent.sign parent.signature
  | .point value => .point value
  | .selected descriptor _ _ => .selected descriptor

/-- Materialize one root, caching its actual extension and selected generator. -/
@[expose] def Root.ofSelection (parent : Context registry) :
    Isolation.Root parent.sign parent.signature → Root parent
  | .point value => .point value
  | .selected descriptor => .selected descriptor (parent.adjoin descriptor) rfl

/-- `Root.selection` recovers the selection a root was materialized from. -/
theorem Root.selection_ofSelection (parent : Context registry)
    (root : Isolation.Root parent.sign parent.signature) :
    (Root.ofSelection parent root).selection = root := by cases root <;> rfl

/-- The context that owns the represented root value. -/
@[expose] def Root.context {parent : Context registry} : Root parent → Context registry
  | .point _ => parent
  | .selected _ extension _ => extension.context

/-- The root's native value, owned by its root context. -/
@[expose] def Root.value {parent : Context registry} (root : Root parent) : root.context.Value :=
  match root with
  | .point value => value
  | .selected _ extension _ => extension.generator

/-- Enter the root's context through the actual predecessor embedding. -/
@[expose] def Root.embed {parent : Context registry} (root : Root parent) :
    parent.Value → root.context.Value :=
  match root with
  | .point _ => id
  | .selected _ extension _ => extension.embed

/-- The explicit coefficient inclusion as a recorded native conversion.
It retains the actual cached extension and composes with other transports. -/
@[expose] def Root.conversion {parent : Context registry} (root : Root parent) :
    Conversion parent :=
  match root with
  | .point _ => Conversion.identity parent
  | .selected descriptor extension built =>
    Conversion.includeRoot parent descriptor extension built

/-- The conversion of a root ends in the root's context and its value map is `Root.embed`. -/
theorem Root.conversion_spec {parent : Context registry} (root : Root parent) :
    root.conversion.context = root.context ∧ HEq root.conversion.value root.embed := by
  cases root with
  | point value => exact Conversion.identity_spec parent
  | selected descriptor extension built =>
    exact Conversion.includeRoot_spec parent descriptor extension built

/-- The conversion of a root ends in the root's context. -/
theorem Root.conversion_context {parent : Context registry} (root : Root parent) :
    root.conversion.context = root.context := root.conversion_spec.1

/-- The root's own value with the ownership expected by subsequent conversions. -/
@[expose] def Root.convertedValue {parent : Context registry} (root : Root parent) :
    root.conversion.context.Value :=
  _root_.cast (congrArg Context.Value root.conversion_context.symm) root.value

/-- Embed every coefficient into the context owning this root. -/
@[expose] def Root.embedPoly {parent : Context registry} (root : Root parent)
    (p : DensePoly parent.Value) : DensePoly root.context.Value :=
  DensePoly.ofCoeffs (p.toArray.map root.embed)

/-- Polynomial sign at the native root, using ordinary arithmetic in its
actual extension context. -/
@[expose] def Root.signAt {parent : Context registry} (root : Root parent)
    (p : DensePoly parent.Value) : Int :=
  root.context.sign ((root.embedPoly p).eval root.value)

/-- The diagnostic root comparison through compatible descriptors over the
shared input context. Values in different child contexts retain ownership. -/
@[expose] def Root.compare? {parent : Context registry} (a b : Root parent) :
    Except SignDet.BuildError Ordering := a.selection.compare b.selection

/-- Ordinary total comparison of native roots. The companion excludes the
internal diagnostic fallback under the coefficient model laws. -/
@[expose] def Root.compare {parent : Context registry} (a b : Root parent) : Ordering :=
  match a.compare? b with
  | .ok order => order
  | .error error =>
    letI : Inhabited Ordering := ⟨.eq⟩
    panic! s!"Tower.Root.compare: internal error {repr error}"

/-- A native root and its positive multiplicity in the original polynomial. -/
structure RootEntry (parent : Context registry) where
  /-- The root. -/
  root : Root parent
  /-- The positive multiplicity label copied from the underlying `Roots.Entry` when materializing
  a root result. -/
  multiplicity : Nat
  /-- The multiplicity is positive. -/
  positive : 0 < multiplicity

/-- Materialize the original root and retain its exact multiplicity. -/
@[expose] def RootEntry.ofEntry (parent : Context registry)
    (entry : Roots.Entry parent.sign parent.signature) : RootEntry parent :=
  ⟨Root.ofSelection parent entry.root, entry.multiplicity, entry.positive⟩

/-- Native root results, retaining the universal set of roots for zero.
Finite entries returned by `Context.roots` are strictly increasing under
their common ambient interpretation. -/
inductive RootSet (parent : Context registry) : Type 1 where
  | all
  | finite (entries : List (RootEntry parent))

/-- Materialize a complete root result without changing its order or labels.
On `.error` it prints a diagnostic and returns `.all`. Its callers
`Context.roots` and `Context.rootsWith` pass the output of `Roots.roots` and
`Roots.Policy.roots` at the context sign, which is never `.error` when the
context has a `Tower.Model` (`Roots.roots_success`, `Roots.Policy.roots_success`
with `roots?_ne_error`). -/
@[expose] def RootSet.ofOutput (parent : Context registry) :
    Roots.Output parent.sign parent.signature → RootSet parent
  | .all => .all
  | .finite entries => .finite (entries.map (RootEntry.ofEntry parent))
  | .error error =>
    letI : Inhabited (RootSet parent) := ⟨.all⟩
    panic! s!"Tower.RootSet.ofOutput: internal error {repr error}"

/-- Complete roots over a native tower. Each entry carries its actual extension
context, native root value and explicit embedding of the input coefficients. -/
@[expose] def Context.roots (parent : Context registry) (p : DensePoly parent.Value) :
    RootSet parent :=
  RootSet.ofOutput parent (Roots.roots parent.sign parent.signature p)

/-- Diagnostic complete roots, retaining internal producer errors for checked
readers and conformance emitters before native materialization. -/
@[expose] def Context.roots? (parent : Context registry) (p : DensePoly parent.Value) :
    Except SignDet.BuildError (RootSet parent) :=
  (Roots.roots? parent.sign parent.signature p).map (RootSet.ofOutput parent)

/-- A finite native result is the materialization of the actual generic output. -/
theorem Context.roots_finite {parent : Context registry} (p : DensePoly parent.Value)
    {out : List (RootEntry parent)} (returned : parent.roots p = .finite out) :
    ∃ entries, Roots.roots parent.sign parent.signature p = .finite entries ∧
      out = entries.map (RootEntry.ofEntry parent) := by
  cases produced : Roots.roots parent.sign parent.signature p with
  | all => simp [Context.roots, RootSet.ofOutput, produced] at returned
  | finite entries =>
    exact ⟨entries, rfl, by simpa [Context.roots, RootSet.ofOutput, produced] using returned.symm⟩
  | error error =>
    simp only [Context.roots, RootSet.ofOutput, produced] at returned
    exact nomatch returned

end Hex.RealClosure.Tower
