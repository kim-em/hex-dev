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
public meta import HexRealClosure.TowerRepr
-- `import all` is limited to the libraries whose bodies these kernel reductions need.
import all HexRealClosure.Deflation
import all HexRealClosure.Bisection
import all HexRealClosure.Bounds
import all HexRealClosure.Sample
import all HexRealClosure.BaseContext

/-!
# Kernel-checked isolation and sample instances

Kernel-checked deflation, failed and successful dyadic bounds, section and sector kinds, inconclusive and decided sign attempts, an unregistered stage and the companion form of the root text round trip. The root text round trip of rational point roots and of the selected roots of `X² - 2` is checked natively by `#guard`.
-/

public section

namespace Hex.RealClosure.KernelConformance.Deflation

open scoped Hex

@[expose] def head : DensePoly Rat := DensePoly.ofCoeffs #[-1, 0, 1]

/-- A cut exactly at the root `1` of `X² - 1` is classified as a root cut and deflates
the head to `X + 1`, a cut at the root `-1` deflates it to `X - 1`, and a cut at the nonroot
`1/2` is regular; the zero polynomial has no cut mode, since it cannot be deflated. -/
theorem deflation_root :
    ((Bisection.Mode.read? Sturm.orderSign head 1).map Bisection.Mode.head) =
      some (DensePoly.ofCoeffs #[1, 1]) ∧
    ((Bisection.Mode.read? Sturm.orderSign head 1).bind Bisection.Mode.removed) = some 1 ∧
    ((Bisection.Mode.read? Sturm.orderSign head (1 / 2)).map Bisection.Mode.head) = some head ∧
    ((Bisection.Mode.read? Sturm.orderSign head (-1)).map Bisection.Mode.head) =
      some (DensePoly.ofCoeffs #[-1, 1]) ∧
    (Bisection.Mode.read? Sturm.orderSign (0 : DensePoly Rat) 1).isNone = true := by
  simp only [Bisection.Mode.read?, deflate?]
  decide +kernel

/-- Negative regression: deflation at a nonroot (nonzero remainder) and of the zero
polynomial is refused. -/
theorem deflation_rejected :
    (deflate? head 2).isNone = true ∧ (deflate? (0 : DensePoly Rat) 1).isNone = true := by
  simp only [deflate?]
  decide +kernel

/-- Direct deflation at each root of `X² - 1`: the quotient is `X + 1` at `1` and `X - 1`
at `-1`. -/
theorem deflation_direct :
    ((deflate? head 1).map Deflation.quotient) = some (DensePoly.ofCoeffs #[1, 1]) ∧
    ((deflate? head (-1)).map Deflation.quotient) = some (DensePoly.ofCoeffs #[-1, 1]) := by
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

/-- Dyadic successes and the zero polynomial: `X - 1` and `X² - 2` first pass at `4`, the
nonmonic `2X - 1` at `2`, and the zero polynomial has no bound. The coefficient heights of
`X² - 2` and `2X - 1` are `4` and `3`. `Bounds.check` accepts `4` and rejects `2` for `X - 1`,
and rejects the zero polynomial. -/
theorem dyadic_found :
    ((Bounds.find? Sturm.orderSign (linearFactor (1 : Rat))).map (·.value)) = some 4 ∧
    ((Bounds.find? Sturm.orderSign (DensePoly.ofCoeffs #[-2, 0, 1] : DensePoly Rat)).map
      (·.value)) = some 4 ∧
    ((Bounds.find? Sturm.orderSign (DensePoly.ofCoeffs #[-1, 2] : DensePoly Rat)).map
      (·.value)) = some 2 ∧
    (Bounds.find? Sturm.orderSign (0 : DensePoly Rat)).isNone = true ∧
    Bounds.height Sturm.orderSign (DensePoly.ofCoeffs #[-2, 0, 1] : DensePoly Rat) = 4 ∧
    Bounds.height Sturm.orderSign (DensePoly.ofCoeffs #[-1, 2] : DensePoly Rat) = 3 ∧
    Bounds.check Sturm.orderSign (linearFactor (1 : Rat)) 4 = true ∧
    Bounds.check Sturm.orderSign (linearFactor (1 : Rat)) 2 = false ∧
    Bounds.check Sturm.orderSign (0 : DensePoly Rat) 4 = false := by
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

theorem cell_kinds_double : (family base [lin0 * lin0]).cells.map kind = [0, 2, 3] := by
  decide +kernel

theorem cell_kinds_repeated : (family base [lin0, lin0]).cells.map kind = [0, 2, 3] := by
  decide +kernel

theorem cell_kinds_mixed :
    (family base [lin0, DensePoly.ofCoeffs #[1]]).cells.map kind = [0, 2, 3] := by
  decide +kernel

theorem cell_kinds_zero : (family base [(0 : DensePoly base.Value)]).cells.map kind = [1] := by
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

/-- With the same provider, `X - 2` is decided negative at the first precision. -/
theorem decided_negative :
    sign? provider (RationalFn.X - RationalFn.ofPoly (DensePoly.C (2 : Rat))) 1 = some (-1) := by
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

-- The rational point roots `1` and `-1/2` read back from their text as points with the
-- original value.
#guard ([(1 : base.Value), -1 / 2].all fun v =>
  match base.readRootText! (Root.point (parent := base) v).writeText with
  | .point w => w == v
  | .selected .. => false)

@[expose] def quad2 : DensePoly base.Value := DensePoly.ofCoeffs #[-2, 0, 1]

-- The two selected roots `±√2` of `X² - 2` have distinct texts, and each reads back as a
-- selected root whose text is the original text.
#guard (Sample.family base [quad2]).boundaries.length == 2 &&
  ((Sample.family base [quad2]).boundaries.map Root.writeText).eraseDups.length == 2 &&
  (Sample.family base [quad2]).boundaries.all fun r =>
    match base.readRootText! r.writeText with
    | .selected .. => (base.readRootText! r.writeText).writeText == r.writeText
    | .point _ => false

end Hex.RealClosure.Tower.KernelConformance.ReprRoundtrip
