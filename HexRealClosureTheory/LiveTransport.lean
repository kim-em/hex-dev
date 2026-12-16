/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.LiveTransport
public import HexRealClosureTheory.LiveRequest
public import HexRealClosureTheory.TowerEnlarge

public section

/-!
Correctness of frame transport along a returned conversion and of checked
enlargement with a submitted frame.

Along a conversion with a value-preserving interpretation,
`Context.transport?` always succeeds (`Context.transport?_success`), and the
transported frame has the same values, interpreted polynomials and selected
roots, in order, while native comparison is preserved
(`Context.transport?_sound`). Under a sign-compatible ordered-field map of
the staged base, `Context.enlarge?` and `Context.enlargeFrame?` succeed
(`Context.enlarge?_isSome`, `Context.enlargeFrame?_exists`). Given also a
model of the old tower, the total `Context.enlarge` and the combined
enlargement preserve every old value in the infinitesimal extension
(`Context.enlarge_spec`, `Context.enlargeFrame?_success`).
-/

namespace Hex.RealClosure.Tower

universe u

variable {registry : BaseContext.Registry}

section Transport

variable {K : Type u} [Field K] [LinearOrder K] [DecidableEq K]
variable [IsStrictOrderedRing K] [IsRealClosed K]
variable {source : Context registry} {conversion : Conversion source}
variable {original : Model source K}

private noncomputable def inclusionModel (model : Conversion.Model conversion original) :
    Inclusion.Model (⟨conversion, rfl⟩ : Inclusion source conversion.context) original :=
  ⟨model⟩

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem inclusionModel_target (model : Conversion.Model conversion original) :
    (inclusionModel model).target = model.target :=
  eq_of_heq (Inclusion.Model.target_heq (inclusionModel model))

/-- Descriptor revalidation adds no failure along a conversion with a
value-preserving interpretation in a real closed field. -/
theorem Context.transport?_success (model : Conversion.Model conversion original)
    (frame : Live.Frame source) :
    ∃ moved, Context.transport? conversion frame = some moved :=
  Live.Frame.transport?_success frame ⟨conversion, rfl⟩ original (inclusionModel model)

/-- A transported frame has the same values, interpreted polynomials and
selected roots as the submitted frame, in order, and native comparison is
preserved by the conversion. -/
theorem Context.transport?_sound (model : Conversion.Model conversion original)
    (frame : Live.Frame source) (moved : Live.Frame conversion.context)
    (produced : Context.transport? conversion frame = some moved) :
    moved.values.map model.target.value = frame.values.map original.value ∧
      moved.polynomials.map
          (HexPolyTheory.Interpret.interpret model.target.value model.target.zero_iff) =
        frame.polynomials.map
          (HexPolyTheory.Interpret.interpret original.value original.zero_iff) ∧
      (moved.descriptors.map fun d => d.root model.target.value model.target.zero_iff
        model.target.one model.target.add model.target.sub model.target.mul
        model.target.nat model.target.sign) =
      (frame.descriptors.map fun d => d.root original.value original.zero_iff
        original.one original.add original.sub original.mul original.nat original.sign) ∧
      ∀ x y, conversion.context.compare (conversion.value x) (conversion.value y) =
        source.compare x y := by
  have values := Live.Frame.transport?_value (inclusionModel model) frame moved produced
  have polynomials := Live.Frame.transport?_polynomial (inclusionModel model) frame moved produced
  have roots := Live.Frame.transport?_root (inclusionModel model) frame moved produced
  rw [inclusionModel_target] at values polynomials roots
  exact ⟨values, polynomials, roots, (inclusionModel model).compare⟩

end Transport

section Enlarge

open scoped Hex.OrderedFn.Infinitesimal

variable {context : Context registry}
variable {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}

/-- Checked enlargement succeeds over a staged base with a sign-compatible
ordered-field interpretation, so `Context.enlarge` applies. -/
theorem Context.enlarge?_isSome (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base)) (target_eq : suffix.context = context)
    {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [DecidableEq R]
    (f : letI : Field B := HexPolyTheory.fieldOfGrind; B →+* R)
    (hsign : ∀ a, sign a = (SignType.sign (f a) : Int)) :
    context.enlarge?.isSome = true := by
  obtain ⟨result, produced⟩ := Context.enlarge?_exists base suffix target_eq f hsign
  rw [produced]
  rfl

/-- The total enlargement preserves every old tower value in the
infinitesimal extension of the ordered field. -/
theorem Context.enlarge_spec (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base)) (target_eq : suffix.context = context)
    {R : Type u} [Field R] [LinearOrder R] [DecidableEq R] [IsStrictOrderedRing R]
    (f : letI : Field B := HexPolyTheory.fieldOfGrind; B →+* R)
    (hsign : ∀ a, sign a = (SignType.sign (f a) : Int))
    (old : Tower.Model context R) (ambient : Ambient (Hex.RationalFn R))
    (h : context.enlarge?.isSome = true) :
    Nonempty (Conversion.Model (context.enlarge h) (old.liftInfinitesimal ambient)) := by
  obtain ⟨result, produced, model⟩ :=
    Context.enlarge?_hom base suffix target_eq f hsign old ambient
  rw [Context.enlarge_eq context h, Option.some.injEq] at produced
  rw [produced]
  exact model

/-- Over a staged base with a sign-compatible ordered-field interpretation,
the combined enlargement succeeds for every submitted frame. -/
theorem Context.enlargeFrame?_exists (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base)) (target_eq : suffix.context = context)
    {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [DecidableEq R]
    (f : letI : Field B := HexPolyTheory.fieldOfGrind; B →+* R)
    (hsign : ∀ a, sign a = (SignType.sign (f a) : Int)) (frame : Live.Frame context) :
    ∃ result, context.enlargeFrame? frame = some result := by
  let model := Conversion.Model.infinitesimalMapped base f hsign (Ambient.infinitesimal R)
  obtain ⟨conversion, enlarged, ⟨preserved⟩⟩ :=
    Context.enlarge?_model base suffix target_eq _ model
  obtain ⟨moved, transported⟩ := Context.transport?_success preserved frame
  exact ⟨⟨conversion, moved⟩, by
    simp only [Context.enlargeFrame?, enlarged, transported, Option.map_some]⟩

/-- A successful combined enlargement returns the conversion of
`Context.enlarge?` and the transport of the frame along it. -/
theorem Context.enlargeFrame?_spec {frame : Live.Frame context}
    {result : Σ conversion : Conversion context, Live.Frame conversion.context}
    (produced : context.enlargeFrame? frame = some result) :
    context.enlarge? = some result.1 ∧ Context.transport? result.1 frame = some result.2 := by
  unfold Context.enlargeFrame? at produced
  cases enlarged : context.enlarge? with
  | none => simp [enlarged] at produced
  | some conversion =>
    cases moved : Context.transport? conversion frame with
    | none => simp [enlarged, moved] at produced
    | some frame' =>
      simp only [enlarged, moved, Option.map_some, Option.some.injEq] at produced
      subst produced
      exact ⟨rfl, moved⟩

/-- Given a sign-compatible ordered-field map of the staged base and a model
of the old tower, the combined enlargement succeeds for every submitted frame
through the conversion returned by `Context.enlarge?`, which preserves the
old tower values in the infinitesimal extension. -/
theorem Context.enlargeFrame?_success (base : BaseContext.Context registry B sign)
    (suffix : Suffix (Context.base base)) (target_eq : suffix.context = context)
    {R : Type u} [Field R] [LinearOrder R] [DecidableEq R] [IsStrictOrderedRing R]
    (f : letI : Field B := HexPolyTheory.fieldOfGrind; B →+* R)
    (hsign : ∀ a, sign a = (SignType.sign (f a) : Int))
    (old : Tower.Model context R) (ambient : Ambient (Hex.RationalFn R))
    (frame : Live.Frame context) :
    ∃ (conversion : Conversion context) (moved : Live.Frame conversion.context),
      context.enlarge? = some conversion ∧
        Context.transport? conversion frame = some moved ∧
        context.enlargeFrame? frame = some ⟨conversion, moved⟩ ∧
        Nonempty (Conversion.Model conversion (old.liftInfinitesimal ambient)) := by
  obtain ⟨conversion, enlarged, ⟨model⟩⟩ :=
    Context.enlarge?_hom base suffix target_eq f hsign old ambient
  obtain ⟨moved, transported⟩ := Context.transport?_success model frame
  refine ⟨conversion, moved, enlarged, transported, ?_, ⟨model⟩⟩
  simp only [Context.enlargeFrame?, enlarged, transported, Option.map_some]

end Enlarge

end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Context.transport?_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Context.transport?_sound

/-- info: 'Hex.RealClosure.Tower.Context.enlarge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Context.enlarge_spec

/-- info: 'Hex.RealClosure.Tower.Context.enlargeFrame?_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Context.enlargeFrame?_success
