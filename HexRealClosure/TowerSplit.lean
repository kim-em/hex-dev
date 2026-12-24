/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TowerPresentation
public import HexRealClosure.LiveTransport

public section

/-!
# Splitting a selected root

Persisted splitting of a selected root. Inverting an operand at a root level
computes the gcd `g` of the defining polynomial and the operand's
representative and the complementary factor `h`. `Split.build?` replaces the
defining polynomial by `h`: it re-encodes the selected root as a root of `h` on
the same interval, rebuilds every level of the supplied suffix over the new root context, and
transports a submitted frame of live values, polynomials and descriptors from
the old final context. The old contexts remain valid.
-/

namespace Hex.RealClosure.Tower

variable {registry : BaseContext.Registry} {parent : Context registry}

/-- A persisted split at one root level of a validated suffix. The level is
re-encoded by `head`; `rebuilt` reconstructs every level of the supplied suffix, and `frame`
holds the submitted live operands in the new final context. -/
structure Split (first : Suffix parent)
    (descriptor : SignDet.Descriptor first.context.Value Signature
      first.context.sign first.context.signature)
    (later : Suffix (first.context.adjoin descriptor).context) : Type 1 where
  /-- The polynomial that re-encodes the split root level. -/
  head : DensePoly first.context.Value
  /-- The checked re-encoding of the descriptor by `head`, on the same interval. -/
  encoding : SignDet.Reencoding descriptor head descriptor.raw.lower descriptor.raw.upper
  /-- The reconstruction of every later level over the re-encoded level. -/
  rebuilt : Rebuilt (Conversion.refine first.context encoding) later
  /-- The frame in the rebuilt final context. `Split.build?` fills it by transporting the input
  values and polynomials and revalidating the input descriptors there. -/
  frame : Live.Frame rebuilt.result.context

namespace Split

variable {first : Suffix parent}
variable {descriptor : SignDet.Descriptor first.context.Value Signature
  first.context.sign first.context.signature}
variable {later : Suffix (first.context.adjoin descriptor).context}

/-- The checked inclusion of the old final context into the new one. -/
@[expose] def inclusion (split : Split first descriptor later) :
    Inclusion later.context split.rebuilt.result.context :=
  ⟨split.rebuilt.result, rfl⟩

/-- The complementary factor of the defining polynomial for an operand
representative `p`: the defining polynomial divided by its monic gcd with `p`. -/
@[expose] def cofactor (p : DensePoly first.context.Value) : DensePoly first.context.Value :=
  (Algebraic.Element.inverseFactors descriptor.raw.head p).2

/-- Persist the split for the operand representative `p` at `descriptor` and
transport `frame`. Absence reports a constant gcd (no degree decrease), or a
failed re-encoding, reconstruction or descriptor revalidation. -/
@[expose] def build? (first : Suffix parent)
    (descriptor : SignDet.Descriptor first.context.Value Signature
      first.context.sign first.context.signature)
    (later : Suffix (first.context.adjoin descriptor).context)
    (p : DensePoly first.context.Value) (frame : Live.Frame later.context) :
    Option (Split first descriptor later) :=
  let head := cofactor (descriptor := descriptor) p
  if head.natDegree < descriptor.raw.head.natDegree then
    match descriptor.buildReencoding head descriptor.raw.lower descriptor.raw.upper with
    | .ok (some encoding) =>
      match (Conversion.refine first.context encoding).rebuild? later with
      | none => none
      | some rebuilt =>
        match Context.transport? rebuilt.result frame with
        | none => none
        | some moved => some ⟨head, encoding, rebuilt, moved⟩
    | _ => none
  else none

end Split

end Hex.RealClosure.Tower
