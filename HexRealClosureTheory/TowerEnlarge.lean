/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TowerEnlarge
public import HexRealClosureTheory.TowerNaturality

public section

/-!
# Correctness of tower enlargement by an infinitesimal

`Context.enlarge?` from `HexRealClosure.TowerEnlarge` rebuilds a tower over its base enlarged by
an additional infinitesimal. This file proves that it succeeds and preserves interpretations.
`Context.enlarge?_exists` and `Context.enlarge?_suffix` show success whenever the staged base has
a sign-compatible map into an ordered field. `Context.enlarge?_model`,
`Context.enlarge?_preserves` and `Context.enlarge?_mapped` show that a compatible model of the
enlarged base extends to a `Conversion.Model` of the result, so every old value keeps its
interpretation; `Context.enlarge?_aligned` and `Context.enlarge?_interpreted` also identify the
rebuilt descriptors.

`Context.enlarge?_ambient`, `Context.enlarge?_constructed` and `Context.enlarge?_hom` lift an
arbitrary old model into an ordered algebraic ambient over its rational-function field, using
`Tower.Model.liftInfinitesimal`, without a caller-supplied model of the enlarged base.
-/

namespace Hex.RealClosure.Tower

universe u

variable {registry : BaseContext.Registry}

/-- A compatible semantic model of the new base extends through the stored
root suffix. Every old value has the same interpretation after conversion. -/
theorem Context.enlarge?_model {context : Context registry}
    {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
    (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base))
    (target_eq : suffix.context = context)
    {K : Type u} [Field K] [LinearOrder K] [DecidableEq K]
    [IsStrictOrderedRing K] [IsRealClosed K]
    (old : Tower.Model (Context.base base) K)
    (model : Conversion.Model (Conversion.infinitesimal base) old) :
    ∃ result : Conversion context, context.enlarge? = some result ∧
      Nonempty (Conversion.Model result (target_eq ▸ old.extend suffix)) := by
  obtain ⟨result, hresult, ⟨preserved⟩⟩ := model.extend_exists suffix
  refine ⟨result.cast target_eq, ?_, ⟨preserved.cast target_eq⟩⟩
  rw [Context.enlarge?_eq base suffix target_eq, hresult]
  rfl

/-- Checked enlargement preserves the canonical interpretation of every
value in a supplied validated root suffix. -/
theorem Context.enlarge?_suffix_model
    {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
    (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base))
    {K : Type u} [Field K] [LinearOrder K] [DecidableEq K]
    [IsStrictOrderedRing K] [IsRealClosed K]
    (old : Tower.Model (Context.base base) K)
    (model : Conversion.Model (Conversion.infinitesimal base) old) :
    ∃ result : Conversion suffix.context,
      suffix.context.enlarge? = some result ∧
        Nonempty (Conversion.Model result (old.extend suffix)) := by
  exact Context.enlarge?_model base suffix rfl old model

/-- The checked result uses the supplied enlarged base interpretation and
the actual rebuilt descriptors at every later root. -/
theorem Context.enlarge?_aligned
    {context : Context registry}
    {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
    (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base))
    (target_eq : suffix.context = context)
    {K : Type u} [Field K] [LinearOrder K] [DecidableEq K]
    [IsStrictOrderedRing K] [IsRealClosed K]
    (old : Tower.Model (Context.base base) K)
    (model : Conversion.Model (Conversion.infinitesimal base) old) :
    ∃ rebuilt : Rebuilt (Conversion.infinitesimal base) suffix,
      (Conversion.infinitesimal base).rebuild? suffix = some rebuilt ∧
        context.enlarge? = some (rebuilt.result.cast target_eq) ∧
        ∃ witness : Conversion.Model (rebuilt.result.cast target_eq)
            (target_eq ▸ old.extend suffix),
          HEq witness.target (model.target.extend rebuilt.suffix) := by
  obtain ⟨rebuilt, hrebuilt⟩ := model.rebuild_exists suffix
  have hresult : (Conversion.infinitesimal base).extend? suffix =
      some rebuilt.result := by
    rw [← Conversion.rebuild_result, hrebuilt]
    rfl
  have henlarge : context.enlarge? = some (rebuilt.result.cast target_eq) := by
    rw [Context.enlarge?_eq base suffix target_eq, hresult]
    rfl
  let witness := (model.extend suffix rebuilt.result hresult).cast target_eq
  have halign : HEq witness.target (model.target.extend rebuilt.suffix) :=
    (model.extend suffix rebuilt.result hresult).cast_target target_eq |>.trans
      (model.extend_target suffix rebuilt hrebuilt hresult)
  exact ⟨rebuilt, hrebuilt, henlarge,
    ⟨witness, halign⟩⟩

/-- Preservation of an arbitrary old model retains the exact rebuilt
descriptors and the supplied enlarged base interpretation at every root. -/
theorem Context.enlarge?_interpreted {context : Context registry}
    {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
    (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base)) (target_eq : suffix.context = context)
    {K : Type u} [Field K] [LinearOrder K] [DecidableEq K]
    [IsStrictOrderedRing K] [IsRealClosed K]
    (initial : Tower.Model (Context.base base) K) (old : Tower.Model context K)
    (compatible : ∀ a, old.value
      (_root_.cast (congrArg Context.Value target_eq) (suffix.embed a)) = initial.value a)
    (model : Conversion.Model (Conversion.infinitesimal base) initial) :
    ∃ rebuilt : Rebuilt (Conversion.infinitesimal base) suffix,
      (Conversion.infinitesimal base).rebuild? suffix = some rebuilt ∧
        context.enlarge? = some (rebuilt.result.cast target_eq) ∧
        ∃ witness : Conversion.Model (rebuilt.result.cast target_eq) old,
          HEq witness.target (model.target.extend rebuilt.suffix) := by
  have identified : old = target_eq ▸ initial.extend suffix := by
    cases target_eq
    exact initial.extend_unique suffix old compatible
  rw [identified]
  exact Context.enlarge?_aligned base suffix target_eq initial model

/-- Checked enlargement preserves an arbitrary lawful old tower model.
Given a compatible new-base conversion, only agreement on the initial
base is supplied for the old root levels; their agreement follows from the
actual native operations and descriptor constraints. -/
theorem Context.enlarge?_preserves {context : Context registry}
    {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
    (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base))
    (target_eq : suffix.context = context)
    {K : Type u} [Field K] [LinearOrder K] [DecidableEq K]
    [IsStrictOrderedRing K] [IsRealClosed K]
    (initial : Tower.Model (Context.base base) K)
    (old : Tower.Model context K)
    (compatible : ∀ a, old.value
      (_root_.cast (congrArg Context.Value target_eq) (suffix.embed a)) = initial.value a)
    (model : Conversion.Model (Conversion.infinitesimal base) initial) :
    ∃ result : Conversion context, context.enlarge? = some result ∧
      Nonempty (Conversion.Model result old) := by
  obtain ⟨rebuilt, _, enlarged, preserved, _⟩ :=
    Context.enlarge?_interpreted base suffix target_eq initial old compatible model
  exact ⟨rebuilt.result.cast target_eq, enlarged, ⟨preserved⟩⟩

/-- An ordered ambient embedding of any compatible old tower model is
preserved by the actual checked enlargement in the larger real closed field. -/
theorem Context.enlarge?_mapped {context : Context registry}
    {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
    (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base))
    (target_eq : suffix.context = context)
    {R : Type u} {K : Type v}
    [Field R] [LinearOrder R]
    [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]
    (initial : Tower.Model (Context.base base) R) (old : Tower.Model context R)
    (compatible : ∀ a, old.value
      (_root_.cast (congrArg Context.Value target_eq) (suffix.embed a)) = initial.value a)
    (embedding : R →+* K) (ordered : StrictMono embedding)
    (model : Conversion.Model (Conversion.infinitesimal base) (initial.map embedding ordered)) :
    ∃ result : Conversion context, context.enlarge? = some result ∧
      Nonempty (Conversion.Model result (old.map embedding ordered)) := by
  cases target_eq
  apply Context.enlarge?_preserves base suffix rfl (initial.map embedding ordered)
    (old.map embedding ordered) _ model
  intro a
  change embedding (old.value (suffix.embed a)) = embedding (initial.value a)
  exact congrArg embedding (compatible a)

private theorem cast_source_target {source : Context registry} {conversion : Conversion source}
    {K : Type u} [Field K] [LinearOrder K] {left right : Tower.Model source K}
    (same : left = right) (model : Conversion.Model conversion left) :
    HEq (same ▸ model).target model.target := by
  cases same
  rfl

open scoped Hex.OrderedFn.Infinitesimal in
/-- Ambient enlargement retains the actual rebuilt descriptors and their
interpretation through the constructed native new-base model. The independent
reference supplies only existence of the initial native inclusion laws. -/
theorem Context.enlarge?_constructed {context : Context registry}
    {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
    (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base)) (target_eq : suffix.context = context)
    {R : Type u} [Field R] [LinearOrder R] [DecidableEq R] [IsStrictOrderedRing R]
    {S : Type w} [Field S] [LinearOrder S] [DecidableEq S]
    [IsStrictOrderedRing S] [IsRealClosed S]
    (witness : Tower.Model (Context.base base) S) (old : Tower.Model context R)
    (ambient : Ambient (Hex.RationalFn R)) :
    let initial := suffix.restrict witness (target_eq.symm ▸ old)
    let input := Conversion.Model.infinitesimalMapped base (initial.baseHom base)
      (Tower.Model.baseHom_sign base initial) ambient
    ∃ rebuilt : Rebuilt (Conversion.infinitesimal base) suffix,
      (Conversion.infinitesimal base).rebuild? suffix = some rebuilt ∧
        context.enlarge? = some (rebuilt.result.cast target_eq) ∧
        ∃ model : Conversion.Model (rebuilt.result.cast target_eq)
            (old.liftInfinitesimal ambient),
          HEq model.target (input.target.extend rebuilt.suffix) := by
  cases target_eq
  let initial := suffix.restrict witness old
  let f := initial.baseHom base
  let input := Conversion.Model.infinitesimalMapped base f
    (Tower.Model.baseHom_sign base initial) ambient
  have same : Tower.Model.base base ((Ambient.coefficientHom ambient).comp f)
      (Conversion.Model.mapped_base_sign f (Tower.Model.baseHom_sign base initial) ambient) =
        initial.map (Ambient.coefficientHom ambient)
          (Ambient.coefficientHom_strictMono ambient) := by
    apply Tower.Model.value_ext
    intro a
    change BaseContext.Element base at a
    rw [Tower.Model.base_value base ((Ambient.coefficientHom ambient).comp f)
      (Conversion.Model.mapped_base_sign f (Tower.Model.baseHom_sign base initial) ambient) a]
    exact congrArg (Ambient.coefficientHom ambient) (Tower.Model.baseHom_value base initial a)
  let converted : Conversion.Model (Conversion.infinitesimal base)
      (initial.map (Ambient.coefficientHom ambient)
        (Ambient.coefficientHom_strictMono ambient)) := same ▸ input
  have compatible : ∀ a, (old.liftInfinitesimal ambient).value (suffix.embed a) =
      (initial.map (Ambient.coefficientHom ambient)
        (Ambient.coefficientHom_strictMono ambient)).value a := fun _ => rfl
  obtain ⟨rebuilt, produced, enlarged, model, aligned⟩ := Context.enlarge?_interpreted
    base suffix rfl _ (old.liftInfinitesimal ambient) compatible converted
  have target : converted.target = input.target := eq_of_heq (cast_source_target same input)
  refine ⟨rebuilt, produced, enlarged, model, ?_⟩
  simpa only [target] using aligned

open scoped Hex.OrderedFn.Infinitesimal in
/-- An arbitrary old model extends through checked enlargement in an actual
ordered algebraic ambient over its infinitesimal rational-function field.
A reference base model in any independent ordered real closed field supplies
existence for the native inclusion laws. The source base interpretation is
extracted from the old model, which may live in any ordered field; no agreement
at later roots or compatible new-base model is supplied by the caller. -/
theorem Context.enlarge?_ambient {context : Context registry}
    {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
    (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base))
    (target_eq : suffix.context = context)
    {R : Type u} [Field R] [LinearOrder R] [DecidableEq R]
    [IsStrictOrderedRing R]
    {S : Type w} [Field S] [LinearOrder S] [DecidableEq S]
    [IsStrictOrderedRing S] [IsRealClosed S]
    (witness : Tower.Model (Context.base base) S)
    (old : Tower.Model context R)
    (ambient : Ambient (Hex.RationalFn R)) :
    ∃ result : Conversion context, context.enlarge? = some result ∧
      Nonempty (Conversion.Model result (old.liftInfinitesimal ambient)) := by
  obtain ⟨rebuilt, _, enlarged, model, _⟩ :=
    Context.enlarge?_constructed base suffix target_eq witness old ambient
  exact ⟨rebuilt.result.cast target_eq, enlarged, ⟨model⟩⟩

open scoped Hex.OrderedFn.Infinitesimal in
/-- A sign-compatible base map into an ordered field supplies the reference
interpretation through its proved ordered real closure. No reference model in
a real closed field needs to be chosen by the caller. -/
theorem Context.enlarge?_hom {context : Context registry}
    {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
    (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base)) (target_eq : suffix.context = context)
    {R : Type u} [Field R] [LinearOrder R] [DecidableEq R] [IsStrictOrderedRing R]
    (f : letI : Field B := HexPolyTheory.fieldOfGrind; B →+* R)
    (hsign : ∀ a, sign a = (SignType.sign (f a) : Int))
    (old : Tower.Model context R) (ambient : Ambient (Hex.RationalFn R)) :
    ∃ result : Conversion context, context.enlarge? = some result ∧
      Nonempty (Conversion.Model result (old.liftInfinitesimal ambient)) := by
  let reference := Ambient.ofField R
  letI : Field B := HexPolyTheory.fieldOfGrind
  let embedding := reference.inclusion.comp f
  have compatible : ∀ a, sign a = (SignType.sign (embedding a) : Int) := by
    intro a
    rw [RingHom.comp_apply, reference.inclusion_sign]
    exact hsign a
  exact Context.enlarge?_ambient base suffix target_eq
    (Tower.Model.base base embedding compatible) old ambient

/-- A sign-compatible interpretation of the extracted staged base makes
checked enlargement succeed for its stored root suffix. -/
theorem Context.enlarge?_exists {context : Context registry}
    {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
    (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base))
    (target_eq : suffix.context = context)
    {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [DecidableEq R]
    (f : letI : Field B := HexPolyTheory.fieldOfGrind; B →+* R)
    (hsign : ∀ a, sign a = (SignType.sign (f a) : Int)) :
    ∃ result : Conversion context, context.enlarge? = some result := by
  let model := Conversion.Model.infinitesimalMapped base f hsign
    (Ambient.infinitesimal R)
  obtain ⟨result, hresult, _⟩ :=
    Context.enlarge?_model base suffix target_eq _ model
  exact ⟨result, hresult⟩

/-- Checked enlargement succeeds at any finite algebraic depth over a staged
base with a sign-compatible ordered-field interpretation. -/
theorem Context.enlarge?_suffix
    {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
    (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base))
    {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [DecidableEq R]
    (f : letI : Field B := HexPolyTheory.fieldOfGrind; B →+* R)
    (hsign : ∀ a, sign a = (SignType.sign (f a) : Int)) :
    ∃ result : Conversion suffix.context,
      suffix.context.enlarge? = some result := by
  let model := Conversion.Model.infinitesimalMapped base f hsign
    (Ambient.infinitesimal R)
  obtain ⟨result, hresult, _⟩ :=
    Context.enlarge?_suffix_model base suffix _ model
  exact ⟨result, hresult⟩

end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Context.enlarge?_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Context.enlarge?_model

/-- info: 'Hex.RealClosure.Tower.Context.enlarge?_suffix_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Context.enlarge?_suffix_model

/-- info: 'Hex.RealClosure.Tower.Context.enlarge?_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Context.enlarge?_aligned

/-- info: 'Hex.RealClosure.Tower.Context.enlarge?_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Context.enlarge?_exists

/-- info: 'Hex.RealClosure.Tower.Context.enlarge?_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Context.enlarge?_suffix

/-- info: 'Hex.RealClosure.Tower.Context.enlarge?_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Context.enlarge?_preserves

/-- info: 'Hex.RealClosure.Tower.Context.enlarge?_mapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Context.enlarge?_mapped

/-- info: 'Hex.RealClosure.Tower.Context.enlarge?_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Context.enlarge?_ambient

/-- info: 'Hex.RealClosure.Tower.Context.enlarge?_interpreted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Context.enlarge?_interpreted

/-- info: 'Hex.RealClosure.Tower.Context.enlarge?_constructed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Context.enlarge?_constructed

/-- info: 'Hex.RealClosure.Tower.Context.enlarge?_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Context.enlarge?_hom
