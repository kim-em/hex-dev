/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.LiveRequest
public import HexRealClosure.TowerEnlarge

public section

/-!
# Transport of live frames

Transport of submitted live frames along checked conversions, and checked
enlargement of a context together with a submitted frame.

`Context.transport?` carries the values, polynomials and root descriptors of
a frame into the target of a returned conversion, revalidating every
descriptor there. `Context.enlarge` is the enlargement returned by
`Context.enlarge?` when that check succeeded, and `Context.enlargeFrame?`
enlarges a context and transports one submitted frame into the new context.
-/

namespace Hex.RealClosure.Tower

variable {registry : BaseContext.Registry}

/-- Transport a submitted live frame into the target of a returned
conversion. Every root descriptor is validated again in the target. -/
@[expose] def Context.transport? {source : Context registry} (conversion : Conversion source)
    (frame : Live.Frame source) : Option (Live.Frame conversion.context) :=
  frame.transport? ⟨conversion, rfl⟩

/-- The checked enlargement of a context, given that `Context.enlarge?`
succeeded on it. -/
@[expose] def Context.enlarge (context : Context registry)
    (h : context.enlarge?.isSome = true) : Conversion context :=
  context.enlarge?.get h

/-- `Context.enlarge` is the conversion returned by `Context.enlarge?`. -/
theorem Context.enlarge_eq (context : Context registry)
    (h : context.enlarge?.isSome = true) :
    context.enlarge? = some (context.enlarge h) :=
  (Option.some_get h).symm

/-- Enlarge a context and transport one submitted live frame into the
enlarged context. -/
@[expose] def Context.enlargeFrame? (source : Context registry) (frame : Live.Frame source) :
    Option (Σ conversion : Conversion source, Live.Frame conversion.context) :=
  match source.enlarge? with
  | none => none
  | some conversion => (Context.transport? conversion frame).map fun moved => ⟨conversion, moved⟩

end Hex.RealClosure.Tower
