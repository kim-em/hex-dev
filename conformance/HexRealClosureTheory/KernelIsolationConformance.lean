/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.Bisection
public meta import HexRealClosure.Bisection
public import HexRealClosure.Bounds
public meta import HexRealClosure.Bounds
public import HexRealClosure.Deflation
public import HexRealClosure.Sample
public meta import HexRealClosure.Sample
public import HexOrderedFn.Real
public meta import HexOrderedFn.Real
public import HexRealClosure.BaseHistory
public meta import HexRealClosure.BaseHistory
public import HexRealClosureTheory.TowerRoots
public import HexRealClosure.TowerRepr
-- `import all` is limited to the libraries whose bodies these kernel reductions need.
import all HexRealClosure.Deflation
import all HexRealClosure.Bisection
import all HexRealClosure.Bounds
import all HexRealClosure.Sample
import all HexRealClosure.BaseContext

/-!
# Kernel-checked isolation and sample instances

Kernel-checked deflation, failed dyadic bounds, section and sector kinds, an inconclusive sign attempt, an unregistered stage and the companion form of the root text round trip.
-/

public section

namespace Hex.RealClosure.KernelConformance.Deflation

open scoped Hex

@[expose] def head : DensePoly Rat := DensePoly.ofCoeffs #[-1, 0, 1]

/-- A cut exactly at the root `1` of `X² - 1` is classified as a root cut and deflates
the head to `X + 1`; a cut at the nonroot `1/2` is regular. -/
theorem deflation_root :
    ((Bisection.Mode.read? Sturm.orderSign head 1).map Bisection.Mode.head) =
      some (DensePoly.ofCoeffs #[1, 1]) ∧
    ((Bisection.Mode.read? Sturm.orderSign head 1).bind Bisection.Mode.removed) = some 1 ∧
    ((Bisection.Mode.read? Sturm.orderSign head (1 / 2)).map Bisection.Mode.head) = some head := by
  simp only [Bisection.Mode.read?, deflate?]
  decide +kernel

/-- Negative regression: deflation at a nonroot (nonzero remainder) and of the zero
polynomial is refused. -/
theorem deflation_rejected :
    (deflate? head 2).isNone = true ∧ (deflate? (0 : DensePoly Rat) 1).isNone = true := by
  simp only [deflate?]
  decide +kernel

end Hex.RealClosure.KernelConformance.Deflation

namespace Hex.RealClosure.KernelConformance.DyadicBounds

open scoped Hex

/-- Negative regression (failed dyadic bounds): for `X - 1000` every dyadic candidate
`2, 4, 8, 16` tried by `Bounds.find?` fails the strict Cauchy check, and the search falls
back to the coefficient-height bound `1002`. -/
theorem dyadic_failed :
    (List.range 4).all (fun i =>
      !Bounds.check Sturm.orderSign (linearFactor (1000 : Rat)) ((2 ^ (i + 1) : Nat))) = true ∧
    Bounds.height Sturm.orderSign (linearFactor (1000 : Rat)) = 1002 ∧
    ((Bounds.find? Sturm.orderSign (linearFactor (1000 : Rat))).map (·.value)) = some 1002 := by
  simp only [Bounds.find?]
  decide +kernel

end Hex.RealClosure.KernelConformance.DyadicBounds

namespace Hex.RealClosure.Tower.Sample.KernelConformance.SectionSector

open scoped Hex

@[expose] def registry : BaseContext.Registry := fun _ => none
@[expose] def base := Context.base (BaseContext.rational registry)

/-- The cell label of a region, forgetting its root handles. -/
@[expose] def kind : Region base → Nat
  | .section _ => 0
  | .whole => 1
  | .left _ => 2
  | .right _ => 3
  | .between _ _ => 4

@[expose] def lin0 : DensePoly base.Value := DensePoly.ofCoeffs #[0, 1]

/-- Over `ℚ`, the family `{X}` has one section, the left ray and the right ray; a nonzero
constant has the whole line as its only sector. The bounded sector between two roots is
checked natively and proved generically. -/
theorem cell_kinds :
    (family base [lin0]).cells.map kind = [0, 2, 3] ∧
    (family base [DensePoly.ofCoeffs #[1]]).cells.map kind = [1] := by
  decide +kernel

end Hex.RealClosure.Tower.Sample.KernelConformance.SectionSector

namespace Hex.OrderedFn.Real.KernelConformance.Inconclusive

open Hex.OrderedFn.Oracle

/-- A provider whose enclosures of the new constant are `[-δ, δ]` (δ ≥ 0) and `[0, 0]`
otherwise: every enclosure at a positive precision request contains zero with positive
width. -/
@[expose] def straddle (δ : Rat) : Bounds :=
  if h : 0 ≤ δ then { lower := -δ, upper := δ, ordered := by grind } else Bounds.singleton 0

@[expose] def provider : Approximation Rat := Approximation.ofConstant straddle

/-- Negative regression (optional inconclusive sign attempt): with this provider the
bounded finite attempt on `X` decides no sign at fuel 6, while
`X + 2` is decided positive at the first precision. -/
theorem inconclusive :
    sign? provider (RationalFn.X : RationalFn Rat) 6 = none ∧
    sign? provider (RationalFn.X + RationalFn.ofPoly (DensePoly.C (2 : Rat))) 1 = some 1 := by
  decide +kernel

end Hex.OrderedFn.Real.KernelConformance.Inconclusive

namespace Hex.RealClosure.BaseContext.KernelConformance.InvalidStage

@[expose] def registry0 : Registry := fun _ => none
@[expose] def pi : ConstantKey := ⟨"pi", 1⟩

/-- Negative regression (invalid stage): a stage key with no registered provider can never
be built, whatever stage reader is offered; `RealPrefix.extend?` rejects the request and
reuses nothing. -/
theorem unregistered_rejected
    (read : (parent : RealPrefix registry0) → (key : ConstantKey) → Option (parent.Step key)) :
    RealPrefix.extend? read (RealPrefix.pack (RealContext.rational registry0)) [pi] = none := by
  have fresh : pi ∉ (RealPrefix.pack (RealContext.rational registry0)).keys := by decide +kernel
  simp only [RealPrefix.extend?, fresh, ite_false]
  cases h : read (RealPrefix.pack (RealContext.rational registry0)) pi with
  | none => rfl
  | some step => exact absurd step.present (by decide +kernel)

end Hex.RealClosure.BaseContext.KernelConformance.InvalidStage

namespace Hex.RealClosure.Tower.KernelConformance.ReprRoundtrip

variable {registry : BaseContext.Registry} {parent : Context registry} {K : Type u}
variable [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- The printed reconstruction of a root, read in its original indexed predecessor,
denotes the same selected root under every model of that predecessor. -/
theorem Root.repr_denote (model : Model parent K) (root : Root parent) :
    (parent.readRootText! root.writeText).denote model = root.denote model := by
  rw [Root.repr_roundtrip]

@[expose] def registry0 : BaseContext.Registry := fun _ => none
@[expose] def base := Context.base (BaseContext.rational registry0)
@[expose] def lin0 : DensePoly base.Value := DensePoly.ofCoeffs #[0, 1]

/-- One tower instance: the root `0` of `X` over `ℚ`, which the kernel computes, has
exactly one boundary, and every boundary reads back from its printed text. -/
theorem zero_root_roundtrip :
    (Sample.family base [lin0]).boundaries.length = 1 ∧
    (Sample.family base [lin0]).boundaries.map (fun r => base.readRootText! r.writeText) =
      (Sample.family base [lin0]).boundaries := by
  refine ⟨by decide +kernel, ?_⟩
  simp only [Root.repr_roundtrip, List.map_id']

end Hex.RealClosure.Tower.KernelConformance.ReprRoundtrip
