/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.BaseContext
public import HexRealClosureTheory.BaseProvider
public import HexRealClosureTheory.BaseStagedRealization
public import HexRealClosureTheory.BaseModels
public import HexRealClosure.BaseInclusion
public meta import HexRealClosure.BaseInclusion
public meta import HexRealClosure.BaseSubsequence
public import HexRealClosure.BasePermutation
public meta import HexRealClosure.BasePermutation
public import HexRealClosure.BaseStagedReorder
public meta import HexRealClosure.BaseStagedReorder
public import HexRealClosure.TowerInclusion
public meta import HexRealClosure.TowerInclusion
public import HexRealClosure.ReconciledGather
public meta import HexRealClosure.ReconciledGather
public import HexRealClosure.LiveContext
public meta import HexRealClosure.LiveContext
public import HexRealClosure.AlgebraicContext
public import HexRealClosure.BasePolynomial
public import HexRealClosure.BaseCatalog
public import HexRealClosure.SharedBase
public import HexRealClosure.ReconciledBase
public meta import HexRealClosure.ReconciledBase
public import HexOrderedFnTheory.LiouvilleTests
public meta import HexRealClosure.BaseCodec
public meta import HexRealClosure.BasePolynomial
public meta import HexRealClosure.BaseCatalog
public meta import HexRealClosure.SharedBase
public meta import HexOrderedFnTheory.LiouvilleTests

public section

/-!
# Staged base-field conformance checks

Checks the staged base fields of `HexRealClosure.BaseContext` and their companion theorems on a
registry with one Liouville-number provider (`liouvilleNumber 2`, under keys of different versions),
with `#guard`s, `#eval` and `example`s.

- **Oracle:** none (expected values are hand calculations from the field operations and the
  order of infinitesimals, and theorem statements proved from the library lemmas)
- **Mode:** always
- **Covered operations:**
  - `RealPrefix.Model.register`, `RealPrefix.Model.staged`, `PackedContext.Realization.restrict?`
  - `PackedContext.subsequence?`, `RealChain.reorder?`, `Chain.reorder?`,
    `PackedContext.reconcile?`, `Tower.Inclusion.reconcileBase?`, `Tower.BaseInclusion.make?`
  - `Element` arithmetic, `sign`, `compare`, `equal`, `inv?`, `embed`, `embedConstant`,
    `Element.infinitesimal`
  - `Polynomial.eval`, `Polynomial.embedConstant`, `Element.read`/`write`,
    `Polynomial.read`/`write`
  - `Catalog.insert`, `Catalog.read`, `Catalog.readElement`, `Catalog.readPolynomial`,
    `Tower.SharedBase.choose?`, `Tower.SharedBase.chooseReconciled?`
  - `Tower.Shared.gather?`, `Tower.Shared.gatherReconciled?`, `addReconciled?`
  - `RealContext.constant_sign`, `constant_zero`, `constant_contains`, `constant_orderSign`,
    `RealContext.register`, `Element.infinitesimal_sign`, `Element.embed_sign`,
    `Element.embed_compare`, `Element.infinitesimal_pos`, `Element.infinitesimal_lt`,
    `Element.embedConstant_compare`
- **Covered properties:**
  - inclusions, reorderings and reconciliations succeed for compatible keys and depths and reject
    otherwise, and map `X` and sample fractions to the expected elements
  - a square root of `positive + ε + 2` in `(1, 2)` has the expected signs for itself, its square
    minus the radicand, its offsets from `1` and `2`, and its inverse
  - gathering keeps an adjoined square root's defining equation and the order of earlier and later
    infinitesimals
  - signs and zero tests of registered constants and infinitesimals match their real and Hahn
    series models, with the adjoined infinitesimal below positive old elements
  - element and polynomial codecs roundtrip in the right context and reject others; elements of
    different contexts do not typecheck together
  - catalog installation, lookup and shared-base choice accept registered prefixes and reject
    duplicates, unknown keys and empty catalogs
  - a second arbitrary provider over a registered first one gives keys `[k₁, k₂]` and correct
    signs and comparisons
- **Covered edge cases:**
  - zero and `positive - positive`, including `inv?` of zero
  - empty catalog, duplicate catalog insertion and repeated key `[key 1, key 1]`
  - unregistered key names
  - inclusion into a shorter real prefix or an unrelated provider version
-/

namespace Hex.RealClosure.BaseContext.RealTests

open OrderedFn OrderedFn.Oracle

local instance (priority := 2000) : Lean.Grind.Field Rat := Lean.Grind.instFieldRat

private def key (version : Nat) : ConstantKey := ⟨"liouville", version⟩
private def registry : Registry := fun k =>
  if k.name = "liouville" then some OrderedFn.LiouvilleTests.provider else none
private abbrev prefixContext := RealContext.rational registry

private theorem present (version : Nat) : (registry (key version)).isSome = true := by
  simp [registry, key]

private noncomputable abbrev rationalModel := RealPrefix.Model.rational registry

private theorem providerTranscendence :
    letI : Field rationalModel.context.Carrier := HexPolyTheory.fieldOfGrind
    Real.RelativeTranscendence rationalModel.interpretation.hom (liouvilleNumber 2) := by
  let : Field Rat := HexPolyTheory.fieldOfGrind
  change Real.RelativeTranscendence (Rat.castHom ℝ) (liouvilleNumber 2)
  exact OrderedFn.LiouvilleTests.transcendence

private theorem providerContained (δ : Rat) (_positive : 0 < δ) :
    Contains ((registry (key 1)).get (present 1) δ) (liouvilleNumber 2) :=
  OrderedFn.LiouvilleTests.provider_contains δ

private theorem providerWidth (δ : Rat) (positive : 0 < δ) :
    ((registry (key 1)).get (present 1) δ).width ≤ δ :=
  OrderedFn.LiouvilleTests.provider_width δ positive

/-- This constructs the full native prefix and its coherent predecessor model
using only the actual Liouville provider's analytic premises. -/
private noncomputable def providerModel := rationalModel.register (key 1) (present 1)
  (liouvilleNumber 2) providerContained providerWidth providerTranscendence

noncomputable example : (providerModel.context.finish.extend 2).Realization := providerModel.staged 2

example : ((providerModel.staged 2).restrict?
    (rationalModel.context.finish.extend 1)).isSome = true := by
  rw [PackedContext.Realization.restrict?_isSome]
  simp only [PackedContext.extend_signature, RealPrefix.finish_signature]
  constructor
  · have keys : rationalModel.context.keys = [] := by
      simp only [rationalModel, RealPrefix.Model.rational_context,
        RealPrefix.keys_rational]
    rw [keys]
    exact List.nil_sublist _
  · decide

example : providerModel.context.keys = [key 1] := by
  exact (RealPrefix.Model.register_keys rationalModel (key 1) (present 1) (liouvilleNumber 2)
    providerContained providerWidth providerTranscendence).trans (by
      simp only [rationalModel, RealPrefix.Model.rational_context,
        RealPrefix.keys_rational,
        List.nil_append])

private theorem cast_source (F G : Lean.Grind.Field Rat) (h : F = G)
    (he : @Real.Registration Rat F inferInstance = @Real.Registration Rat G inferInstance)
    (r : @Real.Registration Rat F inferInstance) :
    @Real.Registration.source Rat G inferInstance
      (cast he r) =
      @Real.Registration.source Rat F inferInstance r := by
  cases h
  rfl

private theorem source_eq (version : Nat) :
    prefixContext.source (key version) (present version) =
      OrderedFn.LiouvilleCoreTests.registered.source := by
  simp only [OrderedFn.LiouvilleCoreTests.registered,
    cast_source _ _ HexRationalFnTheory.ratField_eq]
  rfl

private theorem signProgress (version : Nat) (f : RationalFn Rat) :
    Acc (Next (Real.attempt (prefixContext.source (key version) (present version)) f)) 0 := by
  rw [source_eq]
  exact OrderedFn.LiouvilleCoreTests.registered.signProgress f

private theorem approxProgress (version : Nat) (f : RationalFn Rat) (δ : Rat) :
    Acc (Next (Real.approxAttempt (prefixContext.source (key version) (present version))
      f (Real.requestWidth δ))) 0 := by
  rw [source_eq]
  exact OrderedFn.LiouvilleCoreTests.registered.approxProgress f δ

private abbrev realContext (version : Nat) := Context.real
  (prefixContext.constant (key version) (present version)
    (signProgress version) (approxProgress version))

-- These execute the checked native factory on one actual validated provider.
-- Successful non-prefix gathering is checked under its provider premises in
-- BaseGatherTests; this file supplies no independent second provider.
#guard (PackedContext.pack (BaseContext.rational registry)).subsequence?
  (.pack (realContext 1)) |>.isSome
#guard (PackedContext.pack (realContext 1)).subsequence? (.pack (realContext 1)) |>.isSome
#guard !((PackedContext.pack (realContext 2)).subsequence? (.pack (realContext 1))).isSome
#guard !((PackedContext.pack (realContext 1)).subsequence?
  (.pack (BaseContext.rational registry))).isSome

private def mappedVariable : Option Bool := do
  let map ← (PackedContext.pack (realContext 1)).subsequence? (.pack (realContext 1))
  return map.value RationalFn.X == RationalFn.X

#guard mappedVariable == some true

private abbrev registeredChain (version : Nat) :=
  (prefixContext.constant (key version) (present version)
    (signProgress version) (approxProgress version)).chain

-- Execute the positional encode/inclusion/decode path on actual provider chains.
#guard ((registeredChain 1).reorder? (registeredChain 1)).isSome
#guard ((registeredChain 1).reorder? (RealChain.base (registry := registry))).isSome
#guard !((registeredChain 1).reorder? (registeredChain 2)).isSome

private def reorderedVariable : Option Bool := do
  let map ← (registeredChain 1).reorder? (registeredChain 1)
  let fraction : RationalFn Rat := (RationalFn.X + 3) / (RationalFn.X - 2)
  return map.value RationalFn.X == RationalFn.X && map.value fraction == fraction

private def reorderedRational : Option Bool := do
  let map ← (registeredChain 1).reorder? (RealChain.base (registry := registry))
  return map.value 3 == RationalFn.C 3

#guard reorderedVariable == some true
#guard reorderedRational == some true

private def stagedVariables : Option Bool := do
  let map ← (PackedContext.pack (realContext 1).infinitesimal).subsequence?
    (.pack (realContext 1).infinitesimal.infinitesimal)
  return map.value RationalFn.X == RationalFn.C RationalFn.X

#guard stagedVariables == some true

private def stagedReordered : Option Bool := do
  let source := (realContext 1).infinitesimal
  let target := source.infinitesimal
  let map ← target.chain.reorder? source.chain
  let fraction : RationalFn Rat := (RationalFn.X + 3) / (RationalFn.X - 2)
  return map.value RationalFn.X == RationalFn.C RationalFn.X &&
    map.value (RationalFn.C fraction) == RationalFn.C (RationalFn.C fraction)

private def stagedReconciled : Option Bool := do
  let source := (realContext 1).infinitesimal
  let target := source.infinitesimal
  let map ← (PackedContext.pack source).reconcile? (.pack target)
  return map.value RationalFn.X == RationalFn.C RationalFn.X

#guard stagedReordered == some true
#guard stagedReconciled == some true

private def nominalReconciled : Option Bool :=
  let source := (realContext 1).infinitesimal
  let target := source.infinitesimal
  match Tower.Inclusion.reconcileBase? (.pack source) (.pack target) with
  | none => none
  | some map =>
    let epsilon : Element source := ⟨RationalFn.X⟩
    let fraction : RationalFn Rat := (RationalFn.X + 3) / (RationalFn.X - 2)
    let coefficient : Element source := ⟨RationalFn.C fraction⟩
    some (map.value epsilon == epsilon.embed && map.value coefficient == coefficient.embed)

#guard nominalReconciled == some true
#guard !((PackedContext.pack (realContext 1).infinitesimal).reconcile?
  (.pack (realContext 1))).isSome
#guard !((PackedContext.pack (realContext 2).infinitesimal).reconcile?
  (.pack (realContext 1).infinitesimal.infinitesimal)).isSome

private def positive : Element (realContext 1) := ⟨OrderedFn.LiouvilleCoreTests.positive.val⟩
private abbrev mixed := (realContext 1).infinitesimal
private def epsilon : Element mixed := Element.infinitesimal (realContext 1)

/-- The complete stage order supports a selected algebraic root whose
coefficient uses both a registered real constant and an infinitesimal. -/
private def stagedRoot : Option (Array Int) := do
  let coefficient : Element mixed := positive.embed + epsilon + 2
  let y : DensePoly (Element mixed) := DensePoly.ofCoeffs #[0, 1]
  let p := y * y - DensePoly.C coefficient
  let d ← SignDet.Descriptor.validate Element.sign mixed.signature
    { context := mixed.signature, head := p, lower := .finite 1,
      upper := .finite 2, indices := [], signs := [] }
  let context := mixed.adjoin d
  let root := Algebraic.Element.ofPoly (context := context) y
  let target := Algebraic.Element.ofCoeff (context := context) coefficient
  return #[root.sign, (root * root - target).sign, (root - 1).sign,
    (root - 2).sign, (root⁻¹).sign, (root * root⁻¹ - 1).sign]

#guard stagedRoot == some #[1, 0, 1, -1, 1, 0]

/-- Gathering rebuilds an algebraic dependency over a proper real-prefix
enlargement while retaining the old infinitesimal and its defining equation. -/
private def gatheredPrefix : Option (Array Int) := do
  let original := Tower.Context.base (BaseContext.rational registry).infinitesimal
  let e : original.Value := Element.infinitesimal (BaseContext.rational registry)
  let x : DensePoly original.Value := DensePoly.ofCoeffs #[0, 1]
  let descriptor ← SignDet.Descriptor.validate original.sign original.signature
    { context := original.signature, head := x * x - DensePoly.C (2 + e),
      lower := .finite 1, upper := .finite 2, indices := [], signs := [] }
  let child := original.adjoin descriptor
  let target := Tower.Context.base mixed.infinitesimal
  match Tower.Shared.gather? (.pack mixed.infinitesimal) [child.context, target] with
  | none => none
  | some shared =>
    if shared.input.context.signature.roots.length != 1 then none else
    let root := shared.value 0 child.generator
    let retained := shared.value 0 (child.embed e)
    let expected : target.Value := epsilon.embed
    let next : target.Value := Element.infinitesimal mixed
    some #[shared.input.context.sign root,
      shared.input.context.sign (root * root - (2 + retained)),
      shared.input.context.sign (retained - shared.value 1 expected),
      shared.input.context.sign (shared.value 1 next - retained),
      shared.input.context.sign retained]

#guard gatheredPrefix == some #[1, 0, 0, -1, 1]

/-- Execute provider coefficient transport while rebuilding a selected root
into a target with two new infinitesimals. The provider is the actual validated
Liouville source; a different version key must reject. -/
private def gatheredReconciled : Option (Array Int) := do
  let original := Tower.Context.base (realContext 1)
  let provider : original.Value := Tower.Context.baseValue (.pack (realContext 1)) positive.stored
  let coefficient : original.Value := provider + 2
  let x : original.Poly := DensePoly.ofCoeffs #[0, 1]
  let p := x * x - DensePoly.C coefficient
  let descriptor ← SignDet.Descriptor.validate original.sign original.signature
    { context := original.signature, head := p, lower := .finite 1,
      upper := .finite 2, indices := [], signs := [] }
  let child := original.adjoin descriptor
  match Tower.Shared.gatherReconciled?
      (.pack (realContext 1).infinitesimal.infinitesimal) [child.context, original] with
  | none => none
  | some shared =>
    if shared.input.context.signature.roots.length != 1 then none else
    if (shared.addReconciled? (Tower.Context.base (realContext 2))).isSome then none else
    let root := shared.value 0 child.generator
    let retained := shared.value 1 coefficient
    let poly := shared.polynomial 1 p
    some #[shared.input.context.sign root,
      shared.input.context.sign (root * root - retained),
      shared.input.context.sign (poly.eval root),
      shared.input.context.sign (shared.value 0 (child.embed provider) - shared.value 1 provider)]

#guard gatheredReconciled == some #[1, 0, 0, 0]

private theorem source_correct (version : Nat) :
    ApproximationCorrect (Rat.castHom ℝ) (liouvilleNumber 2)
      (prefixContext.source (key version) (present version)) := by
  change ApproximationCorrect (Rat.castHom ℝ) (liouvilleNumber 2)
    OrderedFn.LiouvilleTests.source
  exact OrderedFn.LiouvilleTests.source_correct

example (f : RationalFn Rat) :
    (⟨f⟩ : Element (realContext 1)).sign =
      sgn (Real.eval (Rat.castHom ℝ) (liouvilleNumber 2)
        (modelFraction HexRationalFnTheory.ratField_eq f)) :=
  prefixContext.constant_sign HexRationalFnTheory.ratField_eq (key 1) (present 1)
    (signProgress 1) (approxProgress 1) (source_correct 1) f

example (f : RationalFn Rat) :
    (⟨f⟩ : Element (realContext 1)).sign = 0 ↔ (⟨f⟩ : Element (realContext 1)) = 0 :=
  prefixContext.constant_zero HexRationalFnTheory.ratField_eq (key 1) (present 1)
    (signProgress 1) (approxProgress 1) (source_correct 1)
    OrderedFn.LiouvilleTests.transcendence f

example (f : RationalFn Rat) (δ : Rat) :
    Contains ((prefixContext.constant (key 1) (present 1)
      (signProgress 1) (approxProgress 1)).approx f δ)
      (Real.eval (Rat.castHom ℝ) (liouvilleNumber 2)
        (modelFraction HexRationalFnTheory.ratField_eq f)) :=
  prefixContext.constant_contains HexRationalFnTheory.ratField_eq (key 1) (present 1)
    (signProgress 1) (approxProgress 1) (source_correct 1) f δ

private theorem valid (version : Nat) : Real.Valid
    (prefixContext.source (key version) (present version)) :=
  ⟨Rat.castHom ℝ, liouvilleNumber 2, source_correct version,
    OrderedFn.LiouvilleTests.source_width, OrderedFn.LiouvilleTests.transcendence⟩

private abbrev derived := Context.real
  (RealContext.register HexRationalFnTheory.ratField_eq prefixContext (key 1) (present 1) (valid 1))

-- The exposed companion helper builds the same context as the core constructor.
example (a : Element (realContext 1)) : Element derived := a
#guard (⟨positive.stored⟩ : Element derived).sign = 1

section MixedModel

local instance : Field (RationalFn Rat) := HexPolyTheory.fieldOfGrind
noncomputable local instance : LinearOrder (RationalFn Rat) :=
  RealModel.linearOrder HexRationalFnTheory.ratField_eq OrderedFn.LiouvilleTests.transcendence
local instance : IsStrictOrderedRing (RationalFn Rat) :=
  RealModel.strictOrderedRing HexRationalFnTheory.ratField_eq OrderedFn.LiouvilleTests.transcendence

private theorem real_sign (f : RationalFn Rat) :
    (⟨f⟩ : Element (realContext 1)).sign = (SignType.sign f : Int) :=
  prefixContext.constant_orderSign HexRationalFnTheory.ratField_eq (key 1) (present 1)
    (signProgress 1) (approxProgress 1) (source_correct 1) OrderedFn.LiouvilleTests.transcendence f

example (a : Element mixed) : a.sign =
    (SignType.sign (OrderedFn.Infinitesimal.embed
      (modelFraction HexPolyTheory.toGrind_fieldOfGrind a.stored)) : Int) :=
  Element.infinitesimal_sign HexPolyTheory.toGrind_fieldOfGrind (realContext 1) real_sign a

example (a : Element (realContext 1)) : a.embed.sign = a.sign :=
  Element.embed_sign HexPolyTheory.toGrind_fieldOfGrind (realContext 1) real_sign a

example (a b : Element (realContext 1)) : a.embed.compare b.embed = a.compare b :=
  Element.embed_compare HexPolyTheory.toGrind_fieldOfGrind (realContext 1) real_sign a b

example : epsilon.sign = 1 :=
  Element.infinitesimal_pos HexPolyTheory.toGrind_fieldOfGrind (realContext 1) real_sign

example (a : Element (realContext 1)) (ha : 0 < a.stored) :
    epsilon.compare a.embed = .lt :=
  Element.infinitesimal_lt HexPolyTheory.toGrind_fieldOfGrind (realContext 1) real_sign a ha

section SecondInfinitesimal

local instance : Field (RationalFn (RationalFn Rat)) := HexPolyTheory.fieldOfGrind
noncomputable local instance : LinearOrder (RationalFn (RationalFn Rat)) :=
  InfinitesimalModel.linearOrder HexPolyTheory.toGrind_fieldOfGrind
local instance : IsStrictOrderedRing (RationalFn (RationalFn Rat)) :=
  InfinitesimalModel.strictOrderedRing HexPolyTheory.toGrind_fieldOfGrind

private theorem mixed_sign (f : RationalFn (RationalFn Rat)) :
    (⟨f⟩ : Element mixed).sign = (SignType.sign f : Int) :=
  Element.infinitesimal_orderSign HexPolyTheory.toGrind_fieldOfGrind
    (realContext 1) real_sign ⟨f⟩

example (a : Element mixed.infinitesimal) : a.sign =
    (SignType.sign (Infinitesimal.embed
      (modelFraction HexPolyTheory.toGrind_fieldOfGrind a.stored)) : Int) :=
  Element.infinitesimal_sign HexPolyTheory.toGrind_fieldOfGrind mixed mixed_sign a

example (a b : Element mixed) : a.embed.compare b.embed = a.compare b :=
  Element.embed_compare HexPolyTheory.toGrind_fieldOfGrind mixed mixed_sign a b

example : (Element.infinitesimal mixed).sign = 1 :=
  Element.infinitesimal_pos HexPolyTheory.toGrind_fieldOfGrind mixed mixed_sign

example (a : Element mixed) (ha : 0 < a.stored) :
    (Element.infinitesimal mixed).compare a.embed = .lt :=
  Element.infinitesimal_lt HexPolyTheory.toGrind_fieldOfGrind mixed mixed_sign a ha

end SecondInfinitesimal

end MixedModel

example (a : Element (rational registry).infinitesimal) : a.sign =
    (SignType.sign (Infinitesimal.embed
      (modelFraction HexRationalFnTheory.ratField_eq a.stored)) : Int) :=
  Element.infinitesimal_sign HexRationalFnTheory.ratField_eq (rational registry)
    Infinitesimal.orderSign_eq a

private def rationalValue : Element (.real prefixContext) := ⟨3⟩
private def included : Element (realContext 1) :=
  Element.embedConstant prefixContext (key 1) (present 1)
    (signProgress 1) (approxProgress 1) rationalValue

private def rationalPolynomial : Polynomial (.real prefixContext) :=
  Polynomial.ofCoeffs #[rationalValue, 1, 2]

private def realPolynomial : Polynomial (realContext 1) :=
  rationalPolynomial.embedConstant prefixContext (key 1) (present 1)
    (signProgress 1) (approxProgress 1)

private def namedPolynomial : Polynomial (realContext 1) :=
  Polynomial.ofCoeffs #[positive, 1]

example (p : Polynomial (.real prefixContext)) (a : Element (.real prefixContext)) :
    (p.embedConstant prefixContext (key 1) (present 1) (signProgress 1) (approxProgress 1)).eval
      (Element.embedConstant prefixContext (key 1) (present 1) (signProgress 1) (approxProgress 1) a) =
    Element.embedConstant prefixContext (key 1) (present 1) (signProgress 1) (approxProgress 1)
      (p.eval a) :=
  Polynomial.embedConstant_eval prefixContext (key 1) (present 1)
    (signProgress 1) (approxProgress 1) p a

private theorem rational_sign (a : Rat) : orderSign a = sgn ((Rat.castHom ℝ) a) := by
  rw [Infinitesimal.orderSign_eq]
  change (SignType.sign a : Int) = (SignType.sign (a : ℝ) : Int)
  simp only [sign_apply, Rat.cast_pos, Rat.cast_lt_zero]

example (a b : Element (.real prefixContext)) :
    (Element.embedConstant prefixContext (key 1) (present 1)
      (signProgress 1) (approxProgress 1) a).compare
    (Element.embedConstant prefixContext (key 1) (present 1)
      (signProgress 1) (approxProgress 1) b) = a.compare b :=
  Element.embedConstant_compare HexRationalFnTheory.ratField_eq prefixContext
    (key 1) (present 1) (signProgress 1) (approxProgress 1)
    (source_correct 1) OrderedFn.LiouvilleTests.transcendence rational_sign a b

#guard positive.sign = 1
#guard included.sign = 1
#guard included.equal 3
#guard positive.equal positive
#guard !(positive.equal 0)
#guard (0 : Element (realContext 1)).inv?.isNone
#guard positive.inv?.isSome
#guard (positive - positive).sign = 0
#guard (epsilon - positive.embed).sign = -1
#guard epsilon.sign = 1
#guard (Element.infinitesimal mixed - epsilon.embed).sign = -1
#guard (realPolynomial.eval included).equal 24
#guard (namedPolynomial.eval positive).equal (positive + positive)
#guard ((Polynomial.ofCoeffs #[-positive, 1]).eval positive).sign = 0
#guard (Polynomial.read (realContext 1) namedPolynomial.write).map Polynomial.stored =
  some namedPolynomial.stored
#guard (Polynomial.read (realContext 2) namedPolynomial.write).isNone
#guard (Polynomial.read (realContext 1) realPolynomial.write).map Polynomial.stored =
  some realPolynomial.stored
#guard (Polynomial.read (realContext 2) realPolynomial.write).isNone
#guard (Element.read (realContext 1) positive.write).map Element.stored = some positive.stored
#guard (Element.read (realContext 2) positive.write).isNone
#guard (Element.read mixed positive.write).isNone
#guard (Element.read mixed epsilon.write).map Element.stored = some epsilon.stored
#check_failure (fun (a : Element (realContext 1)) => (a : Element (realContext 2)))
#check_failure (fun (p : Polynomial (realContext 1)) => (p : Polynomial (realContext 2)))
#check_failure (fun (p : Polynomial (realContext 1)) (q : Polynomial (realContext 2)) => p + q)

example (p : Polynomial (realContext 1)) : Polynomial derived := p

private abbrev entry (version : Nat) : RealPrefix registry := .pack
  (prefixContext.constant (key version) (present version)
    (signProgress version) (approxProgress version))
private def installed := (Catalog.empty registry).insert (entry 1)
private def catalog := installed.getD (Catalog.empty registry)
private def extendedCatalog := (catalog.insert (entry 2)).getD catalog

#guard (Tower.SharedBase.choose? extendedCatalog
  [.pack (realContext 1), .pack (rational registry).infinitesimal]).map
    (fun shared => shared.target.signature) = some ⟨[key 1], 1⟩
#guard (Tower.SharedBase.choose? extendedCatalog
  [.pack (realContext 1), .pack (realContext 2)]).isNone
#guard (Tower.SharedBase.choose? (Catalog.empty registry) [.pack (realContext 1)]).isNone

#guard (Tower.SharedBase.chooseReconciled? extendedCatalog
  [.pack (realContext 1), .pack (rational registry).infinitesimal.infinitesimal]).map
    (fun shared => shared.target.signature) = some ⟨[key 1], 2⟩
#guard (Tower.SharedBase.chooseReconciled? extendedCatalog
  [.pack (realContext 1), .pack (realContext 2)]).isNone
#guard (Tower.SharedBase.chooseReconciled? (Catalog.empty registry) [.pack (realContext 1)]).isNone

#guard installed.isSome
#guard (catalog.insert (entry 1)).isNone
#guard (catalog.readElement positive.write).map PackedElement.sign = some 1
#guard (catalog.readElement (positive - positive).write).map PackedElement.sign = some 0
#guard (catalog.readElement epsilon.write).map PackedElement.sign = some 1
#guard (catalog.readElement (Element.infinitesimal mixed - epsilon.embed).write).map
  PackedElement.sign = some (-1)
#guard ((Catalog.empty registry).read (realContext 1).signature).isNone
#guard (catalog.read (realContext 2).signature).isNone
#guard (extendedCatalog.read (realContext 2).signature).isSome
#guard (extendedCatalog.readElement positive.write).map PackedElement.sign = some 1
#guard (catalog.read ⟨[key 1, key 1], 0⟩).isNone
#guard (catalog.read ⟨[⟨"other", 1⟩], 0⟩).isNone
#guard (catalog.readElement ⟨(realContext 1).signature, .rational 1⟩).isNone
#guard (catalog.readPolynomial namedPolynomial.write).isSome
#guard ((Catalog.empty registry).readPolynomial namedPolynomial.write).isNone
#guard (catalog.readPolynomial { namedPolynomial.write with binding :=
  (realContext 2).signature }).isNone
#guard (catalog.readPolynomial { namedPolynomial.write with coefficients :=
  [.rational 1] }).isNone

private theorem entry_keys (version : Nat) : (entry version).keys = [key version] := by
  rw [RealPrefix.keys_pack]
  have h := RealContext.keys_constant prefixContext (key version) (present version)
    (signProgress version) (approxProgress version)
  have hp : prefixContext.chain.keys = [] := RealContext.keys_rational registry
  simpa only [RealContext.keys, hp, List.nil_append] using h

private theorem installed_some : installed.isSome = true :=
  (Catalog.insert_isSome_iff (Catalog.empty registry) (entry 1)).mpr
    (Catalog.lookup_empty registry (entry 1).keys (by rw [entry_keys]; simp))

private theorem installed_eq : installed = some catalog := by
  cases h : installed with
  | none =>
    have hs := installed_some
    simp [h] at hs
  | some c => simp [catalog, h]

private theorem catalog_lookup : catalog.lookup (entry 1).keys = some (entry 1) := by
  simpa using Catalog.lookup_of_insert (Catalog.empty registry) catalog (entry 1)
    (entry 1).keys installed_eq

private theorem named_prefix :
    (PackedContext.pack (realContext 1)).realPrefix = entry 1 :=
  Context.realPrefix_real _

example : catalog.readElement positive.write =
    some (⟨.pack (realContext 1), positive⟩ : PackedElement registry) := by
  exact Catalog.read_write catalog (⟨.pack (realContext 1), positive⟩ : PackedElement registry)
    (by simpa only [named_prefix] using catalog_lookup)

example : catalog.readPolynomial namedPolynomial.write =
    some (⟨.pack (realContext 1), namedPolynomial⟩ : PackedPolynomial registry) := by
  exact Catalog.readPolynomial_write catalog
    (⟨.pack (realContext 1), namedPolynomial⟩ : PackedPolynomial registry)
    (by simpa only [named_prefix] using catalog_lookup)

example : (registry ⟨"unknown", 1⟩).isSome = false := by decide +kernel

section TwoConstants

local instance : Field (RationalFn Rat) := HexPolyTheory.fieldOfGrind

-- The second provider is arbitrary: repeating the first constant would not
-- satisfy relative transcendence over the whole predecessor field.
example (r : Registry) (k₁ k₂ : ConstantKey)
    (p₁ : (r k₁).isSome = true) (p₂ : (r k₂).isSome = true) (τ σ : ℝ)
    (ha : ApproximationCorrect (Rat.castHom ℝ) τ
      ((RealContext.rational r).source k₁ p₁))
    (hw : ApproximationWidth ((RealContext.rational r).source k₁ p₁))
    (ht : Real.RelativeTranscendence (Rat.castHom ℝ) τ)
    (hc₂ : ∀ δ, 0 < δ → Contains ((r k₂).get p₂ δ) σ)
    (hw₂ : ∀ δ, 0 < δ → ((r k₂).get p₂ δ).width ≤ δ)
    (ht₂ : Real.RelativeTranscendence
      (RealModel.evalHom HexRationalFnTheory.ratField_eq ht) σ) :
    let first := RealContext.register HexRationalFnTheory.ratField_eq
      (RealContext.rational r) k₁ p₁ ⟨Rat.castHom ℝ, τ, ha, hw, ht⟩
    ∃ (sp : ∀ f : RationalFn (RationalFn Rat),
        Acc (Next (Real.attempt (first.source k₂ p₂) f)) 0)
      (ap : ∀ (f : RationalFn (RationalFn Rat)) (δ : Rat),
        Acc (Next (Real.approxAttempt (first.source k₂ p₂) f (Real.requestWidth δ))) 0),
      (Context.real (first.constant k₂ p₂ sp ap)).signature.constants = [k₁, k₂] ∧
      (∀ f : RationalFn (RationalFn Rat),
        (⟨f⟩ : Element (.real (first.constant k₂ p₂ sp ap))).sign =
          sgn (Real.eval (RealModel.evalHom HexRationalFnTheory.ratField_eq ht) σ
            (modelFraction HexPolyTheory.toGrind_fieldOfGrind f)) ∧
        ((⟨f⟩ : Element (.real (first.constant k₂ p₂ sp ap))).sign = 0 ↔
          (⟨f⟩ : Element (.real (first.constant k₂ p₂ sp ap))) = 0)) ∧
      (letI : Field (RationalFn (RationalFn Rat)) := HexPolyTheory.fieldOfGrind
       letI : LinearOrder (RationalFn (RationalFn Rat)) :=
         RealModel.linearOrder HexPolyTheory.toGrind_fieldOfGrind ht₂
       ∀ f : RationalFn (RationalFn Rat),
         (⟨f⟩ : Element (.real (first.constant k₂ p₂ sp ap))).sign = (SignType.sign f : Int)) ∧
      (∀ a b : Element (.real first),
        (Element.embedConstant first k₂ p₂ sp ap a).compare
          (Element.embedConstant first k₂ p₂ sp ap b) = a.compare b) ∧
      ∀ a : Element (.real (first.constant k₂ p₂ sp ap)), Element.read _ a.write = some a := by
  let first := RealContext.register HexRationalFnTheory.ratField_eq
    (RealContext.rational r) k₁ p₁ ⟨Rat.castHom ℝ, τ, ha, hw, ht⟩
  have ha₂ : ApproximationCorrect
      (RealModel.evalHom HexRationalFnTheory.ratField_eq ht) σ (first.source k₂ p₂) :=
    (RealContext.rational r).source_correct HexRationalFnTheory.ratField_eq
      k₁ p₁ _ _ ha ht k₂ p₂ σ hc₂
  have width₂ : ApproximationWidth (first.source k₂ p₂) :=
    (RealContext.rational r).source_width k₁ p₁ _ _ k₂ p₂ hw₂
  let reg₂ := first.registration HexPolyTheory.toGrind_fieldOfGrind k₂ p₂
    ⟨RealModel.evalHom HexRationalFnTheory.ratField_eq ht, σ, ha₂, width₂, ht₂⟩
  refine ⟨reg₂.signProgress, reg₂.approxProgress, ?_, ?_, ?_, ?_, ?_⟩
  · have firstKeys : first.chain.keys = [k₁] :=
      ((RealContext.rational r).keys_constant k₁ p₁ _ _).trans
        (congrArg (fun ks => ks ++ [k₁]) (RealContext.keys_rational r))
    have secondKeys := first.keys_constant k₂ p₂ reg₂.signProgress reg₂.approxProgress
    exact congrArg Signature.constants (Context.signature_real _)
      |>.trans (secondKeys.trans (congrArg (fun ks => ks ++ [k₂]) firstKeys))
  · intro f
    exact ⟨first.constant_sign HexPolyTheory.toGrind_fieldOfGrind k₂ p₂
      reg₂.signProgress reg₂.approxProgress ha₂ f,
      first.constant_zero HexPolyTheory.toGrind_fieldOfGrind k₂ p₂
        reg₂.signProgress reg₂.approxProgress ha₂ ht₂ f⟩
  · intro f
    exact first.constant_orderSign HexPolyTheory.toGrind_fieldOfGrind k₂ p₂
      reg₂.signProgress reg₂.approxProgress ha₂ ht₂ f
  · intro a b
    have firstSign (f : RationalFn Rat) :
        (⟨f⟩ : Element (.real first)).sign =
          sgn (RealModel.evalHom HexRationalFnTheory.ratField_eq ht f) := by
      rw [RealModel.evalHom_apply]
      exact (RealContext.rational r).constant_sign HexRationalFnTheory.ratField_eq
        k₁ p₁ _ _ ha f
    exact Element.embedConstant_compare HexPolyTheory.toGrind_fieldOfGrind first k₂ p₂
      reg₂.signProgress reg₂.approxProgress ha₂ ht₂ firstSign a b
  · intro a
    exact Element.read_write a

end TwoConstants

private def prefixInclusions : IO Unit := do
  let source := (rational registry).infinitesimal
  let target := (realContext 1).infinitesimal.infinitesimal
  let some inclusion := Tower.BaseInclusion.make? (.pack source) (.pack target)
    | throw (IO.userError "proper real-prefix inclusion failed")
  let epsilon : (Tower.Context.ofBase (.pack source)).Value :=
    Element.infinitesimal (rational registry)
  let expected : (Tower.Context.ofBase (.pack target)).Value :=
    (Element.infinitesimal (realContext 1)).embed
  unless inclusion.value epsilon == expected do
    throw (IO.userError "adjoining a real constant moved the earlier infinitesimal")
  let targetContext := Tower.Context.ofBase (.pack target)
  let delta : targetContext.Value := Element.infinitesimal (realContext 1).infinitesimal
  unless targetContext.sign (delta - inclusion.value epsilon) == -1 do
    throw (IO.userError "proper real-prefix inclusion changed infinitesimal order")
  unless (Tower.BaseInclusion.make? (.pack (realContext 1))
      (.pack (realContext 2).infinitesimal)).isNone do
    throw (IO.userError "base inclusion accepted unrelated real-prefix paths")
  unless (Tower.BaseInclusion.make? (.pack target) (.pack source)).isNone do
    throw (IO.userError "base inclusion accepted a shorter real prefix")

#eval prefixInclusions

end Hex.RealClosure.BaseContext.RealTests
