/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TowerRoots

public section

/-!
# Moving tower roots along a coefficient conversion

`Root.move?` carries a tower root along a `Conversion`: a coefficient point is mapped directly,
and a selected root's descriptor is mapped and revalidated over the converted context,
producing a `Moved` record: the root over the converted context together with conversions from the
converted coefficient context and from the original root context into the moved root's context.
A coefficient point keeps the converted context with its identity conversion; only a selected root
adjoins a level.
`Moved.point` and `Moved.selected` build the two cases, and `Root.move?_point` /
`Root.move?_selected` state the result for each.
-/

namespace Hex.RealClosure.Tower

variable {registry : BaseContext.Registry} {parent : Context registry}

/-- A root over converted coefficients, with inclusions of the new
coefficient context and the entire original root context into its actual child.
Semantic preservation is proved for the result returned by `Root.move?`. -/
structure Moved (conversion : Conversion parent) (source : Root parent) : Type 1 where
  /-- The moved root, over the converted coefficients. -/
  root : Root conversion.context
  /-- The inclusion of the converted coefficient context into the root's context. -/
  input : Conversion conversion.context
  /-- `input` ends in the root's context. -/
  input_context : input.context = root.context
  /-- The inclusion of the original root's context into the moved root's context. -/
  transported : Conversion source.context
  /-- `transported` ends in the moved root's context. -/
  transported_context : transported.context = root.context

/-- Moving a coefficient point retains the converted coefficient context. -/
@[expose] def Moved.point (conversion : Conversion parent) (a : parent.Value) :
    Moved conversion (.point a) :=
  ⟨.point (conversion.value a), Conversion.identity conversion.context,
    (Conversion.identity_spec conversion.context).1, conversion, rfl⟩

/-- Moving a selected root uses the actually validated converted descriptor
and the native packing closure for its original root context. -/
@[expose] def Moved.selected (conversion : Conversion parent)
    (descriptor : SignDet.Descriptor parent.Value Signature parent.sign parent.signature)
    (converted : SignDet.Descriptor conversion.context.Value Signature
      conversion.context.sign conversion.context.signature)
    (accepted : SignDet.Descriptor.validate conversion.context.sign conversion.context.signature
      (parent.mapDescriptor conversion.context conversion.value descriptor) = some converted) :
    Moved conversion (Root.ofSelection parent (.selected descriptor)) :=
  let child := conversion.context.adjoin converted
  ⟨.selected converted child rfl,
    Conversion.includeRoot conversion.context converted child rfl,
    (Conversion.includeRoot_spec conversion.context converted child rfl).1,
    conversion.adjoinCached descriptor converted accepted child rfl,
    (conversion.adjoinCached_spec descriptor converted accepted child rfl).1⟩

/-- Revalidate a root after converting its coefficients. The returned maps
retain every old value's owner, while permitting transport of the whole old
root context and the current coefficient context into one actual child. -/
@[expose] def Root.move? (conversion : Conversion parent) (source : Root parent) :
    Option (Moved conversion source) := by
  cases source with
  | point a => exact some (Moved.point conversion a)
  | selected descriptor child built =>
    cases built
    exact match accepted : SignDet.Descriptor.validate conversion.context.sign
        conversion.context.signature
        (parent.mapDescriptor conversion.context conversion.value descriptor) with
      | none => none
      | some converted => some (Moved.selected conversion descriptor converted accepted)

/-- Moving a coefficient point succeeds with `Moved.point`. -/
theorem Root.move?_point (conversion : Conversion parent) (a : parent.Value) :
    (.point a : Root parent).move? conversion = some (Moved.point conversion a) := rfl

/-- Moving a selected root whose mapped descriptor validates succeeds with `Moved.selected`. -/
theorem Root.move?_selected (conversion : Conversion parent)
    (descriptor : SignDet.Descriptor parent.Value Signature parent.sign parent.signature)
    (converted : SignDet.Descriptor conversion.context.Value Signature
      conversion.context.sign conversion.context.signature)
    (accepted : SignDet.Descriptor.validate conversion.context.sign conversion.context.signature
      (parent.mapDescriptor conversion.context conversion.value descriptor) = some converted) :
    (Root.ofSelection parent (.selected descriptor)).move? conversion =
      some (Moved.selected conversion descriptor converted accepted) := by
  simp only [Root.ofSelection, Root.move?]
  split
  · rename_i rejected
    cases rejected.symm.trans accepted
  · rename_i output returned
    have same : output = converted := Option.some.inj (returned.symm.trans accepted)
    cases same
    rfl

end Hex.RealClosure.Tower
