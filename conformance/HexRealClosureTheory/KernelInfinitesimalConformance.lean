/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TowerRoots
public import HexRealClosure.TowerEnlargement
-- `import all` is limited to the libraries whose bodies these kernel reductions need.
import all Init.Data.Array.Basic
import all Init.Data.Rat.Basic
import all HexOrderedFn.Extension
import all HexOrderedFn.Infinitesimal
import all HexOrderedFn.Oracle
import all HexOrderedFn.Real
import all HexOrderedFn.Search
import all HexRealClosure.Algebraic
import all HexRealClosure.AlgebraicCodec
import all HexRealClosure.BaseCatalog
import all HexRealClosure.BaseCodec
import all HexRealClosure.BaseContext
import all HexRealClosure.BaseEvaluate
import all HexRealClosure.BaseInclusion
import all HexRealClosure.BaseJson
import all HexRealClosure.BaseMap
import all HexRealClosure.BasePermutation
import all HexRealClosure.BasePermutationTotal
import all HexRealClosure.BasePolynomial
import all HexRealClosure.BasePresentation
import all HexRealClosure.BaseReconciliation
import all HexRealClosure.BaseStagedReorder
import all HexRealClosure.BaseSubsequence
import all HexRealClosure.BaseTower
import all HexRealClosure.Basic
import all HexRealClosure.Bisection
import all HexRealClosure.BisectionFrontier
import all HexRealClosure.Bounds
import all HexRealClosure.Canonical
import all HexRealClosure.CompleteRoots
import all HexRealClosure.ContextData
import all HexRealClosure.Deflation
import all HexRealClosure.Element
import all HexRealClosure.FrameFormat
import all HexRealClosure.Isolation
import all HexRealClosure.IsolationRoots
import all HexRealClosure.RootFactors
import all HexRealClosure.RootMerge
import all HexRealClosure.RootOrder
import all HexRealClosure.Scaled
import all HexRealClosure.TowerCatalog
import all HexRealClosure.TowerContext
import all HexRealClosure.TowerEnlarge
import all HexRealClosure.TowerEnlargement
import all HexRealClosure.TowerPolynomial
import all HexRealClosure.TowerRefinement
import all HexRealClosure.TowerRoots
import all HexRealClosure.TowerSuffix
import all HexRealClosure.TowerTransport
import all HexRealClosure.Yun
import all HexRealClosure.ZeroFactor
import all HexRealRoots.Basic
import all HexRealRoots.Chain
import all HexRealRoots.Map
import all HexRealRoots.Sign
import all HexRealRoots.SignOperands
import all HexRealRoots.SignedRemainderChain
import all HexRealRoots.Tarski
import all HexRealRoots.TarskiShared
import all HexRealRoots.Var
import all HexRowReduce.Api
import all HexRowReduce.Inverse
import all HexRowReduce.Kernel
import all HexRowReduce.Loop
import all HexRowReduce.Nullspace
import all HexRowReduce.Pivot
import all HexRowReduce.RowEchelon
import all HexRowReduce.RowEchelon.Contracts
import all HexRowReduce.RowEchelon.Elementary
import all HexRowReduce.Solve
import all HexRowReduce.Span
import all HexRowReduce.Witness
import all HexSignDet.Codec
import all HexSignDet.Codec.Basic
import all HexSignDet.Codec.Bytes
import all HexSignDet.Codec.Decimal
import all HexSignDet.Codec.Evidence
import all HexSignDet.Codec.Json
import all HexSignDet.Codec.Laws
import all HexSignDet.Codec.Node
import all HexSignDet.Codec.String
import all HexSignDet.Codec.Token
import all HexSignDet.Codec.Value
import all HexSignDet.CommonProduct
import all HexSignDet.Compare
import all HexSignDet.Complete
import all HexSignDet.Counts
import all HexSignDet.Dag
import all HexSignDet.DagEncode
import all HexSignDet.DagExpand
import all HexSignDet.DagMemo
import all HexSignDet.DagReplay
import all HexSignDet.DagSelectedSigns
import all HexSignDet.DagSigns
import all HexSignDet.Descriptor
import all HexSignDet.Induction
import all HexSignDet.Matrix
import all HexSignDet.Moment
import all HexSignDet.MomentCache
import all HexSignDet.MomentReplay
import all HexSignDet.Produce
import all HexSignDet.QueryHandle
import all HexSignDet.QueryReduction
import all HexSignDet.Reduction
import all HexSignDet.Reencode
import all HexSignDet.Replay
import all HexSignDet.RootList
import all HexSignDet.SelectedSigns
import all HexSignDet.SignOperands
import all HexSignDet.Support
import all HexSignDet.Table
import all HexSignDet.TableProducer
import all HexSignDet.Tensor
import all HexSignDet.Thom
import all HexSignDet.ThomOrder
import all HexSturm.Basic
import all HexSturm.DomainOperations
import all HexSturm.Reduced
import all HexSturm.Transport

/-!
# Kernel-checked infinitesimal instances

Kernel-checked root isolation over infinitesimal bases: `√ε > ε`, an integer bound below `ε⁻¹`, two infinitesimals, an infinite root, the two simple ordered roots of `(X-ε)(X-2ε)`, and the Example 3 derivative and cube root, with rejected root claims.
-/

public section

/-! ## Instances for SPEC bullet 2 (infinitesimal bases)

Fixtures from `conformance/HexRealClosure/{Conformance,ExplorationTests}.lean`. -/

namespace Hex.RealClosure.KernelConformance.Infinitesimal

open Hex.RealClosure Hex.RealClosure.Tower SignDet


@[expose] def registry : BaseContext.Registry := fun _ => none
@[expose] def small : Context registry := Context.base (BaseContext.rational registry).infinitesimal
@[expose] def ε : small.Value := BaseContext.Element.infinitesimal (BaseContext.rational registry)
@[expose] def z : small.Poly := DensePoly.ofCoeffs #[0, 1]

/-! ## 2c integer inverse bound -/

theorem inv_gt_big : small.sign (ε⁻¹ - NatCast.natCast (10 ^ 40)) = 1 := by decide +kernel

/-! ## 2b `√ε > ε` -/

theorem sqrt_gt :
    (match small.roots (z * z - DensePoly.C ε) with
      | .finite [_, positive] =>
          (positive.root.signAt (z - DensePoly.C ε), positive.root.signAt (z - 1))
      | _ => (0, 0)) = (1, -1) := by
  decide +kernel

/-! ## 2f `(X - ε)(X - 2ε)` -/

theorem close_roots :
    (match small.roots ((z - DensePoly.C ε) * (z - DensePoly.C (ε + ε))) with
      | .finite [a, b] =>
          [a.multiplicity, b.multiplicity] == [1, 1] &&
            a.root.signAt (z - DensePoly.C ε) == 0 && b.root.signAt (z - DensePoly.C ε) == 1
      | _ => false) = true := by
  decide +kernel

/-! ## 2b negative: no root of `X² - ε` in `(0, ε)`, so a descriptor placing `√ε` there is rejected -/

theorem sqrt_le_rejected :
    (match Descriptor.build small.sign small.signature
        { context := small.signature, head := z * z - DensePoly.C ε,
          lower := .finite 0, upper := .finite ε, indices := [], signs := [] } with
      | .ok (.error .absent) => true | _ => false) = true := by
  decide +kernel

/-- Positive control: `(ε, 1)` isolates `√ε`, by `Descriptor.validate` and by
`Descriptor.build`. -/
theorem sqrt_between_accepted :
    (Descriptor.validate small.sign small.signature
        { context := small.signature, head := z * z - DensePoly.C ε,
          lower := .finite ε, upper := .finite 1, indices := [], signs := [] }).isSome = true ∧
    (match Descriptor.build small.sign small.signature
        { context := small.signature, head := z * z - DensePoly.C ε,
          lower := .finite ε, upper := .finite 1, indices := [], signs := [] } with
      | .ok (.ok _) => true | _ => false) = true := by
  decide +kernel

end Hex.RealClosure.KernelConformance.Infinitesimal

/-! ## infinite root `X - 1/ε` (SPEC bullet 2) -/

namespace Hex.RealClosure.KernelConformance.Infinite

open Hex.RealClosure Hex.RealClosure.Tower SignDet


@[expose] def registry : BaseContext.Registry := fun _ => none
@[expose] def small : Context registry := Context.base (BaseContext.rational registry).infinitesimal
@[expose] def ε : small.Value := BaseContext.Element.infinitesimal (BaseContext.rational registry)
@[expose] def z : small.Poly := DensePoly.ofCoeffs #[0, 1]


/-- The single root `1/ε` of `X - 1/ε` exceeds `10⁴⁰`. -/
theorem infinite_root :
    (match small.roots (z - DensePoly.C ε⁻¹) with
      | .finite [r] => r.multiplicity == 1 && r.root.signAt (z - DensePoly.C (NatCast.natCast (10 ^ 40))) == 1
      | _ => false) = true := by
  decide +kernel

end Hex.RealClosure.KernelConformance.Infinite

/-! ## root isolation over `ℚ(ε, δ)` (SPEC bullet 2) -/

namespace Hex.RealClosure.KernelConformance.TwoInfinitesimals

open Hex.RealClosure Hex.RealClosure.Tower SignDet


@[expose] def registry : BaseContext.Registry := fun _ => none
@[expose] def small : Context registry := Context.base (BaseContext.rational registry).infinitesimal
@[expose] def ε : small.Value := BaseContext.Element.infinitesimal (BaseContext.rational registry)
@[expose] def z : small.Poly := DensePoly.ofCoeffs #[0, 1]


@[expose] def smaller : Context registry :=
  Context.base (BaseContext.rational registry).infinitesimal.infinitesimal
@[expose] def δ : smaller.Value :=
  BaseContext.Element.infinitesimal (BaseContext.rational registry).infinitesimal
@[expose] def ε' : smaller.Value :=
  (BaseContext.Element.infinitesimal (BaseContext.rational registry)).embed
@[expose] def w : smaller.Poly := DensePoly.ofCoeffs #[0, 1]

/-- `(X - δ)(X - ε)` over `ℚ(ε, δ)`: two simple roots, `δ` first. -/
theorem two_roots :
    (match smaller.roots ((w - DensePoly.C δ) * (w - DensePoly.C ε')) with
      | .finite [a, b] =>
          [a.multiplicity, b.multiplicity] == [1, 1] &&
            a.root.signAt (w - DensePoly.C δ) == 0 && b.root.signAt (w - DensePoly.C ε') == 0
      | _ => false) = true := by
  decide +kernel

end Hex.RealClosure.KernelConformance.TwoInfinitesimals

/-! ## corrected paper Example 3 (SPEC bullet 2) -/

namespace Hex.RealClosure.KernelConformance.Example3

open Hex.RealClosure Hex.RealClosure.Tower SignDet


@[expose] def registry : BaseContext.Registry := fun _ => none
@[expose] def small : Context registry := Context.base (BaseContext.rational registry).infinitesimal
@[expose] def ε : small.Value := BaseContext.Element.infinitesimal (BaseContext.rational registry)
@[expose] def z : small.Poly := DensePoly.ofCoeffs #[0, 1]


@[expose] def square : small.Poly := DensePoly.C ε * z * z - 1
@[expose] def cube : small.Poly := DensePoly.C ε * z * z * z - 1

@[expose] def P : small.Poly := square * cube
@[expose] def integer (n : Nat) : small.Value := NatCast.natCast n

/-- The third derivative is `60ε²X² - 6ε`. -/
theorem third_derivative :
    (P.derivative.derivative.derivative ==
      DensePoly.C (integer 60 * ε * ε) * z * z - DensePoly.C (integer 6 * ε)) = true := by
  decide +kernel

/-- Negative: `P` has no root in `(0, 1)`, so a descriptor claiming one is rejected. -/
theorem unit_interval_absent :
    (match Descriptor.build small.sign small.signature
        { context := small.signature, head := P,
          lower := .finite 0, upper := .finite 1, indices := [], signs := [] } with
      | .ok (.error .absent) => true | _ => false) = true := by
  decide +kernel

/-- The cube factor alone: one simple root `u = ε^(-1/3)`, above `1`. -/
theorem cube_root :
    (match small.roots cube with
      | .finite [r] => r.multiplicity == 1 && r.root.signAt (z - 1) == 1
      | _ => false) = true := by
  decide +kernel

end Hex.RealClosure.KernelConformance.Example3
