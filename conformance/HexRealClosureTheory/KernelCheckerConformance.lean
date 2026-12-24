/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.CoefficientSignsConformance
public meta import HexRealClosureTheory.CoefficientSignsConformance
public import HexRealClosureTheory.NestedSignsConformance
public meta import HexRealClosureTheory.NestedSignsConformance
public import HexRealClosure.InverseEquation
public import HexSignDetTheory.SelectedRoot
-- `import all` is limited to the libraries whose bodies these kernel reductions need.
import all HexRealClosure.Algebraic
import all HexRealClosure.InverseEquation

/-!
# Kernel-checked checker regressions

Kernel-checked acceptance and rejection by the executable checkers: non-monic clean definitions, high-degree representatives, wrong scales, a false remainder identity, false inverse equations, root endpoints and the endpoint guard, omitted realizable BKR rows, incompatible root choices and cyclic graphs.
-/

public section

namespace Hex.RealClosure.Algebraic.KernelConformance.Nonmonic

open Hex.SignDet Hex.SignDet.Conformance
open scoped Hex

/-- The nonmonic head `2X² - 2`, selecting `1` on `(0, 2)`. -/
@[expose] def head : DensePoly Rat := 2 * Sturm.Fixtures.p

/-- `1·(1·(4X)) = 0·head + 4·X`, `1·head = 2X·X - 2·1`, `1·X = X·1`. -/
@[expose] def chain : SignedRemainderChain Rat where
  chain := #[head, Sturm.Fixtures.x, 1]
  degrees := #[2, 1, 0]
  initial := ⟨1, 0, 4⟩
  steps := #[⟨1, 2 * Sturm.Fixtures.x, 2⟩]
  terminal := some (1, Sturm.Fixtures.x)

@[expose] def count : TarskiCertificate Rat Rat Nat :=
  {singletonQuery with head := head, squarefree := chain, remainders := chain}

@[expose] def node : Node Rat Nat :=
  {singletonNode with head := head, moments := #v[count]}

@[expose] def raw : RawDescriptor Rat Nat := ⟨7, head, .finite 0, .finite 2, [], []⟩

set_option maxRecDepth 32768 in
theorem raw_checked : raw.check Sturm.orderSign 7 (.leaf node) = true := by
  simp only [RawDescriptor.check, Replay.check, Node.check_eq, checkMoment_eq, queryPoly,
    Sturm.check, TarskiCertificate.check_eq, SignedRemainderChain.check,
    ← Array.all_toList]
  decide +kernel

@[expose] def source : Descriptor Rat Nat Sturm.orderSign 7 := by
  have h := RawDescriptor.check_eq raw_checked
  have hc : (Replay.leaf node).check Sturm.orderSign 7 raw.head raw.lower raw.upper
      raw.queries = true := by
    obtain ⟨hc, _⟩ := h.2.2
    exact hc
  exact Descriptor.ofTable raw (.leaf node) h.1 h.2.1 hc (by
    obtain ⟨_, hone⟩ := h.2.2
    exact hone)

theorem source_raw : source.raw = raw := by
  simp only [source, Descriptor.ofTable_raw]

/-- Integral (clean) coefficients, but a nonmonic head. -/
@[expose] def context := Context.adjoin source (fun c => c.den == 1)

/-- A nonmonic clean definition does not reduce stored forms: no eager reduction,
and the degree-three representative `X³` is kept literally. -/
theorem nonmonic_noReduce :
    context.canReduce = false ∧
    context.reduce (Sturm.Fixtures.x * Sturm.Fixtures.x * Sturm.Fixtures.x) =
      Sturm.Fixtures.x * Sturm.Fixtures.x * Sturm.Fixtures.x := by
  have h : context.canReduce = false := by
    rw [context.reduce_checked]
    simp only [context, Context.root_adjoin, source_raw, raw, ← Array.all_toList]
    decide +kernel
  refine ⟨h, Context.reduce_nonmonic _ _ ?_⟩
  simp only [context, Context.root_adjoin, source_raw, raw]
  decide +kernel

set_option maxRecDepth 32768 in
/-- Negative regression: the same chain with the monic head's data (`X² - 1`) is
rejected for the nonmonic head, because the head binding is literal. -/
theorem monicChain_rejected :
    raw.check Sturm.orderSign 7 (.leaf {node with moments := #v[{count with
      squarefree := Sturm.Fixtures.literalChain}]}) = false := by
  simp only [RawDescriptor.check, Replay.check, Node.check_eq, checkMoment_eq, queryPoly,
    Sturm.check, TarskiCertificate.check_eq, SignedRemainderChain.check,
    ← Array.all_toList]
  decide +kernel

end Hex.RealClosure.Algebraic.KernelConformance.Nonmonic

namespace Hex.RealClosure.Algebraic.KernelConformance.HighDegree

open Hex.SignDet Hex.SignDet.Conformance CoefficientSignsConformance
open scoped Hex

/-- The degree-ten representative `X¹⁰ + 2X⁹`, far above the head `X² - 1`. -/
@[expose] def tenth : DensePoly Rat :=
  DensePoly.ofCoeffs #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1]

private theorem canReduce : context.canReduce = true := by
  rw [context.reduce_checked]
  simp only [context, Context.root_adjoin, Context.clean_adjoin, source_raw, singletonRaw,
    ← Array.all_toList]
  decide +kernel

/-- Packing a degree-ten representative reduces it to the linear `2X + 1`. -/
theorem tenth_reduce : context.reduce tenth = 2 * Sturm.Fixtures.x + 1 := by
  rw [Context.reduce, dite_eq_left canReduce]
  simp only [context, Context.root_adjoin, source_raw, singletonRaw, DensePoly.divModMonic]
  decide +kernel

set_option maxRecDepth 32768 in
theorem linear_sign : context.signPoly (2 * Sturm.Fixtures.x + 1) = 1 := by
  simp only [Context.signPoly, Context.queryPoly, Context.queryRemainder,
    Context.intervalSign?, context, Context.root_adjoin, source_raw, singletonRaw,
    DensePoly.pseudoDivMod, ← Array.foldl_toList, Array.toList_range]
  decide +kernel

/-- Packing equals proof-directed restoration of the linear remainder (value `3` at the
root `1`), and its stored form is not the degree-ten input. -/
theorem tenth_packed :
    Element.ofPoly (context := context) tenth =
      Element.restore (2 * Sturm.Fixtures.x + 1) 1 linear_sign (by decide) ∧
    (Element.ofPoly (context := context) tenth).polynomial ≠ tenth := by
  have checked : context.signPoly (context.reduce tenth) = 1 := by
    rw [tenth_reduce]; exact linear_sign
  have h := Element.ofPoly_restore tenth 1 checked (by decide)
  simp only [tenth_reduce] at h
  refine ⟨h, ?_⟩
  rw [h, Element.restore_polynomial]
  decide +kernel

/-- Negative regression: a stale negative sign for the same remainder is rejected. -/
theorem tenth_stale :
    Element.restore? (context := context) (2 * Sturm.Fixtures.x + 1) (-1) = none :=
  Element.restore?_stale _ _ (by rw [linear_sign]; decide)

end Hex.RealClosure.Algebraic.KernelConformance.HighDegree

section
open Hex Hex.SignDet Hex.SignDet.Conformance

/-- The first-derivative chain `4X² = 4(X²-1) + 4·1` with both scales negated:
`-(4X²) = -4(X²-1) + (-4)·1` is still a true polynomial identity, but the checker
requires positive scales. -/
@[expose] def negChain : SignedRemainderChain Rat :=
  {firstQuery.remainders with initial := ⟨-1, -4, -4⟩}

set_option maxRecDepth 32768 in
theorem negScale_rejected :
    SignedRemainderChain.check Sturm.orderSign Sturm.Fixtures.p (2 * Sturm.Fixtures.x)
        firstQuery.remainders = true ∧
    SignedRemainderChain.check Sturm.orderSign Sturm.Fixtures.p (2 * Sturm.Fixtures.x)
        negChain = false ∧
    singletonRaw.checkSigns Sturm.orderSign 7 [2 * Sturm.Fixtures.x] #v[1]
        (.leaf {firstNode with
          moments := #v[singletonQuery, {firstQuery with remainders := negChain}, firstSquare]})
      = false := by
  simp only [RawDescriptor.checkSigns, Replay.check, Node.check_eq, checkMoment_eq, queryPoly,
    Sturm.check, TarskiCertificate.check_eq, SignedRemainderChain.check,
    ← Array.all_toList]
  decide +kernel

/-- The same first-derivative chain with a false initial identity: `4X² = 4(X²-1) + 5·1`
fails, although every scale is positive. -/
@[expose] def falseChain : SignedRemainderChain Rat :=
  {firstQuery.remainders with initial := ⟨1, 4, 5⟩}

set_option maxRecDepth 32768 in
/-- Negative regression (false remainder identity). -/
theorem falseIdentity_rejected :
    SignedRemainderChain.check Sturm.orderSign Sturm.Fixtures.p (2 * Sturm.Fixtures.x)
      falseChain = false := by
  simp only [SignedRemainderChain.check]
  decide +kernel
end

namespace Hex.RealClosure.Algebraic.KernelConformance.FalseInverse

open Hex.SignDet Hex.SignDet.Conformance CoefficientSignsConformance
open scoped Hex

/-- The joint node for `[2X, 2X - 1]` at the root `1` of `X² - 1`: both signs positive. -/
@[expose] def jointNode : Node Rat Nat :=
  {singletonNode with
    queries := [2 * Sturm.Fixtures.x, NestedSignsConformance.endpointQuery]
    system := {literalSystem with
      rows := #v[[0, 0]], columns := #v[[1, 1]], counts := #v[1], values := #v[1]}}

@[expose] def jointReplay : Replay Rat Nat :=
  .split jointNode (.leaf firstNode) (.leaf NestedSignsConformance.endpointNode)

set_option maxRecDepth 32768 in
theorem joint_checked :
    source.checkSigns [2 * Sturm.Fixtures.x, NestedSignsConformance.endpointQuery] #v[1, 1]
      jointReplay = true := by
  simp only [Descriptor.checkSigns, source_raw, RawDescriptor.checkSigns, jointReplay,
    Replay.check, Node.check_eq, checkMoment_eq, queryPoly, Sturm.check,
    TarskiCertificate.check_eq, SignedRemainderChain.check, ← Array.all_toList]
  decide +kernel

private theorem rational_sign (x : Rat) :
    Sturm.orderSign x = (SignType.sign (x : ℝ) : Int) := by
  rw [HexSturmTheory.orderSign_eq]
  congr 1
  exact (StrictMono.sign_comp (f := Rat.castHom ℝ) Rat.cast_strictMono x).symm

/-- Negative regression (false inverse equation): `2X · 1 - 1` is not zero at the root,
so no supplied joint sign evidence lets `Equation.make?` accept `1` as the inverse of
`2X`, whatever packing record carries it. -/
theorem falseInverse_rejected (entry : Packing context)
    (hv : entry.value.polynomial = 1)
    (signs : SelectedSigns context.root
      [PackingConformance.small.polynomial,
        PackingConformance.small.polynomial * entry.value.polynomial - 1]) :
    Packing.Inverse.Equation.make? PackingConformance.small entry signs = none := by
  have hq : [PackingConformance.small.polynomial,
      PackingConformance.small.polynomial * entry.value.polynomial - 1] =
      [2 * Sturm.Fixtures.x, NestedSignsConformance.endpointQuery] := by
    rw [hv, PackingConformance.small, Element.restore_polynomial]
    decide +kernel
  let known0 : SelectedSigns context.root
      [2 * Sturm.Fixtures.x, NestedSignsConformance.endpointQuery] :=
    ⟨#v[1, 1], jointReplay, joint_checked⟩
  let known : SelectedSigns context.root
      [PackingConformance.small.polynomial,
        PackingConformance.small.polynomial * entry.value.polynomial - 1] := hq ▸ known0
  have hknown : known.values.toList = [1, 1] := by
    have cast : ∀ {qs qs' : List (DensePoly Rat)} (h : qs = qs')
        (s : SelectedSigns context.root qs'), (h ▸ s).values.toList = s.values.toList := by
      intro qs qs' h s
      subst h
      rfl
    exact cast hq known0
  have hs := signs.values_at_root (fun q : Rat => (q : ℝ))
    (fun _ => Rat.cast_eq_zero) (by simp)
    (fun _ _ => Rat.cast_add _ _) (fun _ _ => Rat.cast_sub _ _)
    (fun _ _ => Rat.cast_mul _ _) (fun _ => by simp) rational_sign
  have hk := known.values_at_root (fun q : Rat => (q : ℝ))
    (fun _ => Rat.cast_eq_zero) (by simp)
    (fun _ _ => Rat.cast_add _ _) (fun _ _ => Rat.cast_sub _ _)
    (fun _ _ => Rat.cast_mul _ _) (fun _ => by simp) rational_sign
  have hvals : signs.values.toList = [1, 1] := by
    rw [hs, ← hk, hknown]
  have hsmall : PackingConformance.small.sign = 1 := Element.restore_sign _ _ _ _
  unfold Packing.Inverse.Equation.make?
  simp [hsmall, hvals]

end Hex.RealClosure.Algebraic.KernelConformance.FalseInverse

namespace Hex.RealClosure.Algebraic.KernelConformance.RootEndpoint

open Hex.SignDet Hex.SignDet.Conformance
open scoped Hex

/-- The count certificate for `X² - 1` moved to `(1, 2)`: the root `1` is the lower
endpoint, so the head's lower sign is `0`. The other fields are the accepted `(0, 2)` data. -/
@[expose] def onEndpoint : TarskiCertificate Rat Rat Nat :=
  {singletonQuery with
    lower := .finite 1
    lowerSigns := #[0, 1, 1]}

@[expose] def onEndpointNode : Node Rat Nat :=
  {singletonNode with
    lower := .finite 1
    moments := #v[onEndpoint]}

set_option maxRecDepth 32768 in
/-- Negative regression: a descriptor whose interval has a root exactly on its lower
endpoint is rejected, while the same root on `(0, 2)` is accepted. The endpoint guard
itself rejects `(1, 2)` (endpoints must be nonroots) and accepts `(0, 2)`. -/
theorem rootEndpoint_rejected :
    TarskiCertificate.checkEndpoints (EndpointSigns.ofSign Sturm.orderSign) Sturm.Fixtures.p
      (.finite 1) (.finite 2) = false ∧
    TarskiCertificate.checkEndpoints (EndpointSigns.ofSign Sturm.orderSign) Sturm.Fixtures.p
      (.finite 0) (.finite 2) = true ∧
    singletonRaw.check Sturm.orderSign 7 (.leaf singletonNode) = true ∧
    (⟨7, Sturm.Fixtures.p, .finite 1, .finite 2, [], []⟩ : RawDescriptor Rat Nat).check
      Sturm.orderSign 7 (.leaf onEndpointNode) = false := by
  simp only [RawDescriptor.check, Replay.check, Node.check_eq, checkMoment_eq, queryPoly,
    Sturm.check, TarskiCertificate.check_eq, SignedRemainderChain.check,
    ← Array.all_toList]
  decide +kernel

/-- The endpoint guard on further intervals for `X² - 1`: a root on the upper endpoint
`(0, 1)` and the reversed interval `(2, 0)` are rejected; the whole line and the ray
`(0, +∞)` are accepted. -/
theorem endpoint_cases :
    TarskiCertificate.checkEndpoints (EndpointSigns.ofSign Sturm.orderSign) Sturm.Fixtures.p
      (.finite 0) (.finite 1) = false ∧
    TarskiCertificate.checkEndpoints (EndpointSigns.ofSign Sturm.orderSign) Sturm.Fixtures.p
      (.finite 2) (.finite 0) = false ∧
    TarskiCertificate.checkEndpoints (EndpointSigns.ofSign Sturm.orderSign) Sturm.Fixtures.p
      .negInf .posInf = true ∧
    TarskiCertificate.checkEndpoints (EndpointSigns.ofSign Sturm.orderSign) Sturm.Fixtures.p
      (.finite 0) .posInf = true := by
  decide +kernel

end Hex.RealClosure.Algebraic.KernelConformance.RootEndpoint

namespace Hex.RealClosure.Algebraic.KernelConformance.OmittedRows

open Hex.SignDet Hex.SignDet.Conformance CoefficientSignsConformance
open scoped Hex

/-- The joint parent for `[2X, 2X - 1]` at the root `1` of `X² - 1`: one realizable row. -/
@[expose] def jointNode : Node Rat Nat :=
  {singletonNode with
    queries := [2 * Sturm.Fixtures.x, NestedSignsConformance.endpointQuery]
    system := {literalSystem with
      rows := #v[[0, 0]], columns := #v[[1, 1]], counts := #v[1], values := #v[1]}}

/-- The same parent with its only realizable row `(+, +)` omitted: an empty system. -/
@[expose] def omittedNode : Node Rat Nat where
  context := 7
  head := Sturm.Fixtures.p
  lower := .finite 0
  upper := .finite 2
  queries := [2 * Sturm.Fixtures.x, NestedSignsConformance.endpointQuery]
  size := 0
  system := emptySystem
  moments := #v[]
  basis := {rank := 0, rows := #v[], cols := #v[], denom := 1, adj := Matrix.identity 0}

set_option maxRecDepth 32768 in
/-- Negative regression: the selected-root joint replay with the realizable BKR row
omitted from the Cartesian parent is rejected, by the BKR replay itself and hence by
`checkSigns`; the complete parent is accepted. -/
theorem omittedRow_rejected :
    source.checkSigns [2 * Sturm.Fixtures.x, NestedSignsConformance.endpointQuery] #v[1, 1]
      (.split jointNode (.leaf firstNode) (.leaf NestedSignsConformance.endpointNode)) = true ∧
    (Replay.split omittedNode (.leaf firstNode) (.leaf NestedSignsConformance.endpointNode)).check
      Sturm.orderSign 7 source.raw.head source.raw.lower source.raw.upper
      (source.raw.queries ++ [2 * Sturm.Fixtures.x, NestedSignsConformance.endpointQuery]) =
      false ∧
    source.checkSigns [2 * Sturm.Fixtures.x, NestedSignsConformance.endpointQuery] #v[1, 1]
      (.split omittedNode (.leaf firstNode) (.leaf NestedSignsConformance.endpointNode)) =
      false := by
  simp only [Descriptor.checkSigns, source_raw, RawDescriptor.checkSigns,
    Replay.check, Node.check_eq, checkMoment_eq, queryPoly, Sturm.check,
    TarskiCertificate.check_eq, SignedRemainderChain.check, ← Array.all_toList]
  decide +kernel

end Hex.RealClosure.Algebraic.KernelConformance.OmittedRows

namespace Hex.RealClosure.Algebraic.KernelConformance.RootChoice

open Hex.SignDet Hex.SignDet.Conformance
open scoped Hex

set_option maxRecDepth 32768 in
/-- Negative regression (incompatible root choice): on `(0, 2)` the root `1` of `X² - 1`
has `p' = 2X > 0`. Choosing it by the derivative sign `+` is accepted; the
incompatible choice `p' < 0`, which no root in the interval realizes, is rejected for the
same replay. -/
theorem rootChoice_rejected :
    ({singletonRaw with indices := [1], signs := [1]} : RawDescriptor Rat Nat).check
      Sturm.orderSign 7 (.leaf firstNode) = true ∧
    ({singletonRaw with indices := [1], signs := [-1]} : RawDescriptor Rat Nat).check
      Sturm.orderSign 7 (.leaf firstNode) = false := by
  simp only [RawDescriptor.check, Replay.check, Node.check_eq, checkMoment_eq, queryPoly,
    Sturm.check, TarskiCertificate.check_eq, SignedRemainderChain.check,
    ← Array.all_toList]
  decide +kernel

end Hex.RealClosure.Algebraic.KernelConformance.RootChoice

namespace Hex.RealClosure.Algebraic.KernelConformance.CyclicDag

open Hex.SignDet Hex.SignDet.Conformance
open scoped Hex

/-- The full two-derivative tree as a three-entry DAG: two leaves, then their parent. -/
@[expose] def acyclic : Dag Rat Nat :=
  ⟨#[⟨firstNode, none⟩, ⟨derivativeNode, none⟩, ⟨fullNode, some (0, 1)⟩], 2⟩

/-- The same parent nodes referring to each other: entry `0` has children `(1, 1)` and
entry `1` has children `(0, 0)`. -/
@[expose] def twoCycle : Dag Rat Nat :=
  ⟨#[⟨fullNode, some (1, 1)⟩, ⟨fullNode, some (0, 0)⟩], 0⟩

set_option maxRecDepth 32768 in
/-- Negative regression (cyclic DAG): the acyclic encoding of the full tree replays; a
two-cycle between parent entries is rejected. -/
theorem twoCycle_rejected :
    acyclic.check Sturm.orderSign 7 singletonRaw.head singletonRaw.lower singletonRaw.upper
      (singletonRaw.full []).queries = true ∧
    twoCycle.check Sturm.orderSign 7 singletonRaw.head singletonRaw.lower singletonRaw.upper
      (singletonRaw.full []).queries = false := by
  simp only [Dag.check, Dag.replay_eq, Dag.step_eq, Replay.check, Node.check_eq,
    checkMoment_eq, queryPoly, Sturm.check, TarskiCertificate.check_eq,
    SignedRemainderChain.check, ← Array.all_toList]
  decide +kernel

end Hex.RealClosure.Algebraic.KernelConformance.CyclicDag
