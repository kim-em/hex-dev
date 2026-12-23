/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TowerRoots
public import HexRealClosure.TowerEnlargement
public import HexRealClosure.InversePacking
public import HexRealClosure.TowerSplit
public import HexRealClosure.Yun
public import HexRealClosure.TowerOrder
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
import all HexRealClosure.InversePacking
import all HexRealClosure.Isolation
import all HexRealClosure.IsolationRoots
import all HexRealClosure.LiveContext
import all HexRealClosure.LiveRequest
import all HexRealClosure.LiveTransport
import all HexRealClosure.Packing
import all HexRealClosure.RootFactors
import all HexRealClosure.RootMerge
import all HexRealClosure.RootOrder
import all HexRealClosure.Scaled
import all HexRealClosure.SignFacts
import all HexRealClosure.TowerCache
import all HexRealClosure.TowerCatalog
import all HexRealClosure.TowerContext
import all HexRealClosure.TowerEnlarge
import all HexRealClosure.TowerEnlargement
import all HexRealClosure.TowerIdentity
import all HexRealClosure.TowerInclusion
import all HexRealClosure.TowerPolynomial
import all HexRealClosure.TowerPresentation
import all HexRealClosure.TowerRefinement
import all HexRealClosure.TowerReuse
import all HexRealClosure.TowerRoots
import all HexRealClosure.TowerSplit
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
# Kernel-checked tower instances

Kernel-checked instances over algebraic towers: semantic leading cancellation over `ℚ(√2)`, the reducible head `(X-1)(X+1)` at `1` (zero of `X-1`, rejection of its inverse, inversion of `X+1` after splitting, acceptance of the native cofactor `X/2` of `2X` and rejection of the value-correct cofactor `1/2`), and the persistent split of `(X²-2)(X²-3)` at `√2` built by `Split.build?` with operand `X²-3`, with rejected splits.
-/

public section

/-! ## semantic leading cancellation over `ℚ(√2)` (SPEC bullet 1) -/

namespace Hex.RealClosure.KernelConformance.Cancellation

open Hex.RealClosure SignDet


@[expose] def a : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]

/-- `√2` on `(1, 2)` with the reducible clean monic head `(X² - 2)(X - 3)`
(`Conformance.lean` `policies`, first entry): `X² - 2` is not reduced by the head. -/
@[expose] def ctx? : Option (Algebraic.Context Rat Nat Sturm.orderSign 7) :=
  (Descriptor.validate Sturm.orderSign 7
    { context := 7, head := (a * a - DensePoly.C 2) * (a - DensePoly.C 3),
      lower := .finite 1, upper := .finite 2, indices := [], signs := [] }).map
    fun root => Algebraic.Context.adjoin root fun c => c.den == 1

/-- The representative `X² - 2` of zero as a leading coefficient: the stored polynomial
`(X² - 2)Y² + Y - √2` is trimmed to degree `1`. -/
theorem leading_cancel :
    (ctx?.map fun context =>
      let e (p : DensePoly Rat) := Algebraic.Element.ofPoly (context := context) p
      (DensePoly.ofCoeffs #[-(e a), 1, e (a * a - DensePoly.C 2)]).natDegree) = some 1 := by
  decide +kernel

/-- Yun on `u(Y - √2)²` with the noncanonical one `u = X³ - 2X + 1`: unit semantically `1`,
one factor of multiplicity `2` vanishing at `√2`. -/
theorem noncanonical_unit :
    (ctx?.map fun context =>
      let e (p : DensePoly Rat) := Algebraic.Element.ofPoly (context := context) p
      let u := e (a * a * a - DensePoly.C 2 * a + 1)
      let y : DensePoly (Algebraic.Element context) := DensePoly.ofCoeffs #[0, 1]
      let linear := y - DensePoly.C (e a)
      !decide (u = 1) && u.equal 1 &&
      match Yun.decomposeRaw (DensePoly.C u * linear * linear) with
      | .factors unit #[(f, 2)] => unit.equal 1 && (f.eval (e a)).equal 0
      | _ => false) = some true := by
  decide +kernel

end Hex.RealClosure.KernelConformance.Cancellation

/-! ## reducible head `(X - 1)(X + 1)` at `1` (SPEC bullet 3) -/

namespace Hex.RealClosure.KernelConformance.Reducible

open Hex.RealClosure SignDet



@[expose] def a : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]

/-- `(X - 1)(X + 1)` selecting `1` on `(0, 2)`, coefficient predicate `den = 1`
(`Conformance.lean` `unitRow`). -/
@[expose] def unit? : Option (Algebraic.Context Rat Nat Sturm.orderSign 7) :=
  (Descriptor.validate Sturm.orderSign 7
    { context := 7, head := (a - DensePoly.C 1) * (a + DensePoly.C 1),
      lower := .finite 0, upper := .finite 2, indices := [], signs := [] }).map
    fun root => Algebraic.Context.adjoin root fun c => c.den == 1

@[expose] def packingFor {context : Algebraic.Context Rat Nat Sturm.orderSign 7} (p : DensePoly Rat) :
    Option (Algebraic.Packing context) :=
  Algebraic.Packing.build? context.reduce rfl
    [⟨context.reduce p, context.signPoly (context.reduce p), rfl⟩] p

/-- `(X - 1)(X + 1)` selecting `1` on the whole line by the sign of its first derivative. -/
@[expose] def whole? : Option (Algebraic.Context Rat Nat Sturm.orderSign 7) :=
  (Descriptor.validate Sturm.orderSign 7
    { context := 7, head := (a - DensePoly.C 1) * (a + DensePoly.C 1),
      lower := .negInf, upper := .posInf, indices := [1], signs := [1] }).map
    fun root => Algebraic.Context.adjoin root fun c => c.den == 1

/-- The context of `1` on `(0, 2)` counts the one root of its head there; the context of `1`
on the whole line counts both roots `±1`. -/
theorem unit_rootCount :
    (unit?.map fun context => context.rootCount) = some (some 1) ∧
    (whole?.map fun context => context.rootCount) = some (some 2) := by
  decide +kernel

/-- 3a: `X - 1` is the canonical zero with sign `0` and no `inv?`. -/
theorem lower_zero :
    (unit?.map fun context =>
      let lower := Algebraic.Element.ofPoly (context := context) (a - DensePoly.C 1)
      decide (lower = 0) && lower.sign == 0 && lower.inv?.isNone) = some true := by
  decide +kernel

/-- 3b negative: the checked inverse record for `X - 1` is rejected by `Packing.Inverse.build?`.
The packing entry and the sign replay both succeed; `Inverse.make?` rejects the record at its
first guard, since `X - 1` has sign `0`. -/
theorem lower_inverse_rejected :
    (unit?.map fun context =>
      let lower := Algebraic.Element.ofPoly (context := context) (a - DensePoly.C 1)
      match packingFor (context := context) lower.inverseCandidate with
      | some entry =>
        (Algebraic.Packing.Inverse.build? lower entry).toOption.isNone &&
        match context.buildSigns
            [lower.polynomial, lower.polynomial * entry.value.polynomial - 1] with
        | .ok signs => (Algebraic.Packing.Inverse.make? lower entry signs).isNone
        | .error _ => false
      | none => false) = some true := by
  decide +kernel

/-- 3c: `X + 1` splits off `X - 1` and inverts to `1/2`; its checked inverse record builds. -/
theorem upper_inverse :
    (unit?.map fun context =>
      let e (p : DensePoly Rat) := Algebraic.Element.ofPoly (context := context) p
      let upper := e (a + DensePoly.C 1)
      decide (upper.inverseFactor = (a + DensePoly.C 1, a - DensePoly.C 1)) &&
        (upper.inv?.map fun i => i.equal (e (DensePoly.C (1 / 2)))) == some true &&
        match packingFor (context := context) upper.inverseCandidate with
        | some entry => (Algebraic.Packing.Inverse.build? upper entry).toOption.isSome
        | none => false) = some true := by
  decide +kernel

/-- 3d: the native cofactor of `2X` at `1` is `X/2`; its packing record, with the replayed
signs `[1, 0]` of `[2X, 2X · X/2 - 1]`, is accepted by `Inverse.make?` and by
`Inverse.build?`. -/
theorem nativeCofactor_accepted :
    (unit?.map fun context =>
      let operand := Algebraic.Element.ofPoly (context := context) (DensePoly.C 2 * a)
      decide (operand.inverseCandidate = DensePoly.ofCoeffs #[0, 1 / 2]) &&
        match packingFor (context := context) operand.inverseCandidate with
        | some entry =>
          match context.buildSigns
              [operand.polynomial, operand.polynomial * entry.value.polynomial - 1] with
          | .ok signs => signs.values.toList == [1, 0] &&
              (Algebraic.Packing.Inverse.make? operand entry signs).isSome &&
              (Algebraic.Packing.Inverse.build? operand entry).toOption.isSome
          | .error _ => false
        | none => false) = some true := by
  decide +kernel

/-- 3d negative (false cofactor): `1/2` is a value-correct cofactor of `2X` at `1`, since
`2X · 1/2 - 1 = X - 1` vanishes there, and its replayed signs are `[1, 0]`; `Inverse.make?`
and `Inverse.build?` still reject it, because the record's original polynomial is not the
native cofactor `X/2`. -/
theorem falseCofactor_rejected :
    (unit?.map fun context =>
      let operand := Algebraic.Element.ofPoly (context := context) (DensePoly.C 2 * a)
      match packingFor (context := context) (DensePoly.C (1 / 2)) with
      | some entry =>
        match context.buildSigns
            [operand.polynomial, operand.polynomial * entry.value.polynomial - 1] with
        | .ok signs => signs.values.toList == [1, 0] &&
            (Algebraic.Packing.Inverse.make? operand entry signs).isNone &&
            (Algebraic.Packing.Inverse.build? operand entry).toOption.isNone
        | .error _ => false
      | none => false) = some true := by
  decide +kernel

end Hex.RealClosure.KernelConformance.Reducible

/-! ## persistent split of `(X² - 2)(X² - 3)` at `√2` (SPEC bullet 3) -/

namespace Hex.RealClosure.Tower.KernelConformance.ScratchSplit

open SignDet


@[expose] def registry : BaseContext.Registry := fun _ => none

@[expose] def base : Context registry := Context.base (BaseContext.rational registry)
@[expose] def two : base.Value := 1 + 1
@[expose] def three : base.Value := two + 1
@[expose] def x : DensePoly base.Value := DensePoly.ofCoeffs #[0, 1]

/-- `√2` selected by the quartic `(X² - 2)(X² - 3)` on `(1, 3/2)` with its four-sign Thom
word (`TowerRefinementTests.lean` `splitSample`). -/
@[expose] def d₁? :=
  Descriptor.validate base.sign base.signature
    { context := base.signature, head := (x * x - DensePoly.C two) * (x * x - DensePoly.C three),
      lower := .finite 1, upper := .finite (three / two), indices := [1, 2, 3, 4],
      signs := [-1, 1, 1, 1] }

@[expose] def empty : Suffix base := .nil

theorem source_word : (d₁?.map fun d => d.raw.indices.length) = some 4 := by decide +kernel

/-- Negative: `X - 3` shares no factor with the quartic, so no split is built. -/
theorem split_constant_rejected :
    (d₁?.map fun d => (Split.build? empty d .nil (x - DensePoly.C three) {}).isNone) = some true := by
  decide +kernel

/-- Negative: `Split.build?` with operand `X² - 2` (zero at `√2`) would re-encode by
`X² - 3` on `(1, 3/2)`, which has no root there, so no split is built. -/
theorem split_factor_rejected :
    (d₁?.map fun d => (Split.build? empty d .nil (x * x - DensePoly.C two) {}).isNone) = some true := by
  decide +kernel

/-- 3e: `Split.build?` with operand `X² - 3` at `√2` builds a split whose re-encoded target
carries the recomputed two-slot Thom encoding `[1, 2] ↦ [1, 1]`. -/
theorem split_reencoded :
    (d₁?.bind fun d => (Split.build? empty d .nil (x * x - DensePoly.C three) {}).map fun split =>
      (split.encoding.target.raw.indices, split.encoding.target.raw.signs)) =
      some ([1, 2], [1, 1]) := by
  decide +kernel

end Hex.RealClosure.Tower.KernelConformance.ScratchSplit
