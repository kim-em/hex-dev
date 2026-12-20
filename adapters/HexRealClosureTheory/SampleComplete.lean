/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.SampleExport
public import HexRealClosureTheory.Packing

public section

/-!
# Completeness of the nested sample checker

`Sample.check?` (`adapters/HexRealClosureTheory/SampleExport.lean`) accepts exactly the
claims that hold in an interpretation of their context in an ordered real closed
field. A term claim holds when every operand of an inversion and every divisor
its expression reaches is nonzero, and its value has the claimed sign. A selected-root claim holds when
the claimed signs are the signs of its queries at the descriptor's selected root.
A packing record's representative and original polynomial agree at that root,
and `Packing.build?` accepts exactly such representatives. `Nested.check?`
accepts exactly when every owner's claims hold in that owner's interpretation.
-/

namespace Hex.RealClosure.Tower
open Hex.SignDet HexPolyTheory.Interpret

variable {registry : BaseContext.Registry}
variable {K : Type} [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K]
  [IsRealClosed K]

namespace Sample

variable {parent : Context registry}

/-- An expression is defined in an interpretation when every operand of an
inversion and every divisor it reaches has a nonzero value. -/
@[expose] def Term.Defined (model : Model parent K) : Term parent → Prop
  | .value _ => True
  | .nat _ => True
  | .add a b => a.Defined model ∧ b.Defined model
  | .sub a b => a.Defined model ∧ b.Defined model
  | .mul a b => a.Defined model ∧ b.Defined model
  | .neg a => a.Defined model
  | .inv a => a.Defined model ∧ model.value a.eval ≠ 0
  | .div a b => a.Defined model ∧ b.Defined model ∧ model.value b.eval ≠ 0

/-- The expression in `K`, reading each leaf through the interpretation. -/
@[expose] noncomputable def Term.interp (model : Model parent K) : Term parent → K
  | .value a => model.value a
  | .nat n => n
  | .add a b => a.interp model + b.interp model
  | .sub a b => a.interp model - b.interp model
  | .mul a b => a.interp model * b.interp model
  | .neg a => -a.interp model
  | .inv a => (a.interp model)⁻¹
  | .div a b => a.interp model / b.interp model

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
/-- The interpretation of an expression's native value is the expression in `K`. -/
theorem Term.value_eval (model : Model parent K) :
    ∀ t : Term parent, model.value t.eval = t.interp model
  | .value _ => rfl
  | .nat n => model.nat n
  | .add a b => by
    rw [Term.eval, model.add, a.value_eval model, b.value_eval model]; rfl
  | .sub a b => by
    rw [Term.eval, model.sub, a.value_eval model, b.value_eval model]; rfl
  | .mul a b => by
    rw [Term.eval, model.mul, a.value_eval model, b.value_eval model]; rfl
  | .neg a => by
    rw [Term.eval, model.neg, a.value_eval model]; rfl
  | .inv a => by
    rw [Term.eval, model.inv, a.value_eval model]; rfl
  | .div a b => by
    rw [Term.eval, model.div, a.value_eval model, b.value_eval model]; rfl

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem value_zero (model : Model parent K) : model.value 0 = 0 :=
  (model.zero_iff 0).mpr rfl

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem int_sign_zero (x : K) : (SignType.sign x : Int) = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply sign_eq_zero_iff.mp
    cases hx : SignType.sign x <;> simp_all
  · intro h
    subst x
    simp

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
/-- A defined expression is accepted with its native value. -/
theorem Term.check?_defined (model : Model parent K) :
    ∀ t : Term parent, t.Defined model → ∃ gs, t.check? = some (t.eval, gs)
  | .value a, _ => ⟨[a], rfl⟩
  | .nat _, _ => ⟨[], rfl⟩
  | .add a b, ⟨da, db⟩ => by
    obtain ⟨ga, ha⟩ := a.check?_defined model da
    obtain ⟨gb, hb⟩ := b.check?_defined model db
    exact ⟨ga ++ gb, by simp only [Term.check?_add, ha, hb]; rfl⟩
  | .sub a b, ⟨da, db⟩ => by
    obtain ⟨ga, ha⟩ := a.check?_defined model da
    obtain ⟨gb, hb⟩ := b.check?_defined model db
    exact ⟨ga ++ gb, by simp only [Term.check?_sub, ha, hb]; rfl⟩
  | .mul a b, ⟨da, db⟩ => by
    obtain ⟨ga, ha⟩ := a.check?_defined model da
    obtain ⟨gb, hb⟩ := b.check?_defined model db
    exact ⟨ga ++ gb, by simp only [Term.check?_mul, ha, hb]; rfl⟩
  | .neg a, da => by
    obtain ⟨ga, ha⟩ := a.check?_defined model da
    have zero : -a.eval + a.eval = 0 :=
      (model.zero_iff _).mp (by rw [model.add, model.neg, neg_add_cancel])
    exact ⟨ga ++ [-a.eval], by simp only [Term.check?_neg, ha, zero, ↓reduceIte]; rfl⟩
  | .inv a, ⟨da, nonzero⟩ => by
    obtain ⟨ga, ha⟩ := a.check?_defined model da
    have zero : a.eval⁻¹ * a.eval - 1 = 0 :=
      (model.zero_iff _).mp (by
        rw [model.sub, model.mul, model.inv, model.one, inv_mul_cancel₀ nonzero, sub_self])
    exact ⟨ga ++ [a.eval⁻¹], by simp only [Term.check?_inv, ha, zero, ↓reduceIte]; rfl⟩
  | .div a b, ⟨da, db, nonzero⟩ => by
    obtain ⟨ga, ha⟩ := a.check?_defined model da
    obtain ⟨gb, hb⟩ := b.check?_defined model db
    have divisor : b.eval ≠ 0 := fun zero => nonzero (by rw [zero, value_zero])
    have zero : a.eval / b.eval * b.eval - a.eval = 0 :=
      (model.zero_iff _).mp (by
        rw [model.sub, model.mul, model.div, div_mul_cancel₀ _ nonzero, sub_self])
    exact ⟨ga ++ gb ++ [b.eval, a.eval / b.eval], by
      simp only [Term.check?_div, ha, hb, divisor, zero, ↓reduceIte]; rfl⟩

omit [DecidableEq K] [IsRealClosed K] in
/-- An accepted expression is defined and returns its native value. -/
theorem Term.defined_of_check? (model : Model parent K) :
    ∀ (t : Term parent) {v : parent.Value} {gs : List parent.Value},
      t.check? = some (v, gs) → v = t.eval ∧ t.Defined model
  | .value _, _, _, accepted => by
    simp only [Term.check?_value, Option.some.injEq, Prod.mk.injEq] at accepted
    exact ⟨accepted.1.symm, trivial⟩
  | .nat _, _, _, accepted => by
    simp only [Term.check?_nat, Option.some.injEq, Prod.mk.injEq] at accepted
    exact ⟨accepted.1.symm, trivial⟩
  | .add a b, _, _, accepted => by
    cases ha : a.check? with
    | none => simp [Term.check?_add, ha] at accepted
    | some first =>
      cases hb : b.check? with
      | none => simp [Term.check?_add, ha, hb] at accepted
      | some second =>
        obtain ⟨x, gx⟩ := first
        obtain ⟨y, gy⟩ := second
        simp only [Term.check?_add, ha, hb, Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨ex, da⟩ := a.defined_of_check? model ha
        obtain ⟨ey, db⟩ := b.defined_of_check? model hb
        exact ⟨by rw [← accepted.1, ex, ey]; rfl, da, db⟩
  | .sub a b, _, _, accepted => by
    cases ha : a.check? with
    | none => simp [Term.check?_sub, ha] at accepted
    | some first =>
      cases hb : b.check? with
      | none => simp [Term.check?_sub, ha, hb] at accepted
      | some second =>
        obtain ⟨x, gx⟩ := first
        obtain ⟨y, gy⟩ := second
        simp only [Term.check?_sub, ha, hb, Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨ex, da⟩ := a.defined_of_check? model ha
        obtain ⟨ey, db⟩ := b.defined_of_check? model hb
        exact ⟨by rw [← accepted.1, ex, ey]; rfl, da, db⟩
  | .mul a b, _, _, accepted => by
    cases ha : a.check? with
    | none => simp [Term.check?_mul, ha] at accepted
    | some first =>
      cases hb : b.check? with
      | none => simp [Term.check?_mul, ha, hb] at accepted
      | some second =>
        obtain ⟨x, gx⟩ := first
        obtain ⟨y, gy⟩ := second
        simp only [Term.check?_mul, ha, hb, Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨ex, da⟩ := a.defined_of_check? model ha
        obtain ⟨ey, db⟩ := b.defined_of_check? model hb
        exact ⟨by rw [← accepted.1, ex, ey]; rfl, da, db⟩
  | .neg a, _, _, accepted => by
    cases ha : a.check? with
    | none => simp [Term.check?_neg, ha] at accepted
    | some first =>
      obtain ⟨x, gx⟩ := first
      simp only [Term.check?_neg, ha] at accepted
      split at accepted
      · simp only [Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨ex, da⟩ := a.defined_of_check? model ha
        exact ⟨by rw [← accepted.1, ex]; rfl, da⟩
      · cases accepted
  | .inv a, _, _, accepted => by
    cases ha : a.check? with
    | none => simp [Term.check?_inv, ha] at accepted
    | some first =>
      obtain ⟨x, gx⟩ := first
      simp only [Term.check?_inv, ha] at accepted
      split at accepted
      · next zero =>
        simp only [Option.some.injEq, Prod.mk.injEq] at accepted
        obtain ⟨ex, da⟩ := a.defined_of_check? model ha
        refine ⟨by rw [← accepted.1, ex]; rfl, da, fun vanishing => ?_⟩
        have unit := congrArg model.value zero
        rw [model.sub, model.mul, model.inv, model.one, ex, vanishing, value_zero] at unit
        simp at unit
      · cases accepted
  | .div a b, _, _, accepted => by
    cases ha : a.check? with
    | none => simp [Term.check?_div, ha] at accepted
    | some first =>
      cases hb : b.check? with
      | none => simp [Term.check?_div, ha, hb] at accepted
      | some second =>
        obtain ⟨x, gx⟩ := first
        obtain ⟨y, gy⟩ := second
        simp only [Term.check?_div, ha, hb] at accepted
        split at accepted
        · cases accepted
        next divisor =>
        split at accepted
        · simp only [Option.some.injEq, Prod.mk.injEq] at accepted
          obtain ⟨ex, da⟩ := a.defined_of_check? model ha
          obtain ⟨ey, db⟩ := b.defined_of_check? model hb
          refine ⟨by rw [← accepted.1, ex, ey]; rfl, da, db, fun vanishing => ?_⟩
          exact divisor ((model.zero_iff _).mp (by rw [ey]; exact vanishing))
        · cases accepted

omit [DecidableEq K] [IsRealClosed K] in
/-- The expression checker accepts exactly the defined expressions. -/
theorem Term.check?_isSome (model : Model parent K) (t : Term parent) :
    t.check?.isSome = true ↔ t.Defined model := by
  constructor
  · intro accepted
    obtain ⟨⟨v, gs⟩, found⟩ := Option.isSome_iff_exists.mp accepted
    exact (t.defined_of_check? model found).2
  · intro defined
    obtain ⟨gs, found⟩ := t.check?_defined model defined
    rw [found]
    rfl

/-- The selected root of a descriptor in an interpretation. -/
noncomputable abbrev root (model : Model parent K)
    (d : Descriptor parent.Value Signature parent.sign parent.signature) : K :=
  d.root model.value model.zero_iff model.one model.add model.sub model.mul model.nat model.sign

/-- The signs of the queries at the selected root of a descriptor. -/
noncomputable abbrev rootSigns (model : Model parent K)
    (d : Descriptor parent.Value Signature parent.sign parent.signature)
    (queries : List parent.Poly) : List Int :=
  signsAt model.value model.zero_iff queries (root model d)

/-- The interpretation of a polynomial evaluated at a point of `K`. -/
noncomputable abbrev evalAt (model : Model parent K) (p : parent.Poly) (x : K) : K :=
  (interpret model.value model.zero_iff p).eval x

/-- Selected-sign construction succeeds with the signs at the selected root. -/
theorem buildSigns_model (model : Model parent K)
    (d : Descriptor parent.Value Signature parent.sign parent.signature)
    (queries : List parent.Poly) :
    ∃ s : SelectedSigns d queries, d.buildSigns queries = .ok s ∧
      s.values.toList = rootSigns model d queries :=
  d.buildSigns_roots model.value model.zero_iff model.one model.add model.sub model.mul
    model.nat model.sign model.neg model.inv queries

/-- A packing record's original polynomial and representative agree at the
selected root, and the record's sign is the representative's sign there. -/
theorem Packing.equation_model (model : Model parent K)
    {d : Descriptor parent.Value Signature parent.sign parent.signature} (entry : Packing d) :
    evalAt model entry.original (root model d) = evalAt model entry.representative (root model d) ∧
      (SignType.sign (evalAt model entry.representative (root model d)) : Int) = entry.sign := by
  have values := entry.signs.values_at_root model.value model.zero_iff model.one model.add
    model.sub model.mul model.nat model.sign
  rw [entry.observed] at values
  simp only [signsAt, List.map_cons, List.map_nil, List.cons.injEq, and_true] at values
  obtain ⟨sign, difference⟩ := values
  refine ⟨?_, sign.symm⟩
  rw [interpret_sub model.value model.zero_iff model.sub, Polynomial.eval_sub] at difference
  have zero : (SignType.sign (evalAt model entry.original (root model d) -
      evalAt model entry.representative (root model d)) : Int) = 0 := difference.symm
  exact sub_eq_zero.mp ((int_sign_zero _).mp zero)

/-- A packing record is built exactly when the supplied representative agrees
with the original polynomial at the selected root. -/
theorem Packing.build?_isSome (model : Model parent K)
    (d : Descriptor parent.Value Signature parent.sign parent.signature)
    (original representative : parent.Poly) :
    (Packing.build? d original representative).isSome = true ↔
      evalAt model original (root model d) = evalAt model representative (root model d) := by
  obtain ⟨s, built, values⟩ := buildSigns_model model d [representative, original - representative]
  simp only [rootSigns, signsAt, List.map_cons, List.map_nil] at values
  rw [interpret_sub model.value model.zero_iff model.sub, Polynomial.eval_sub] at values
  unfold Packing.build?
  rw [built]
  simp only
  split
  · next sign observed =>
    rw [observed, List.cons.injEq, List.cons.injEq] at values
    have zero := values.2.1
    simp only [Option.isSome_some, true_iff]
    exact sub_eq_zero.mp ((int_sign_zero _).mp zero.symm)
  · next mismatch =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro same
    apply mismatch (SignType.sign (evalAt model representative (root model d)) : Int)
    rw [values]
    simp only [evalAt] at same
    simp [same]

/-- The meaning of a claim in an interpretation of its context. Unlike
`Claim.Holds`, a term claim also requires the expression to be defined: field
inversion is total, so `(0 : K)⁻¹ = 0` would otherwise satisfy a claim the
checker rejects. A packing claim states the record's equation at the selected
root; its sign is already fixed by the record's joint replay. -/
@[expose] noncomputable def Claim.HoldsIn (model : Model parent K) : Claim parent → Prop
  | .sign a expected => (SignType.sign (model.value a) : Int) = expected
  | .term t expected => t.Defined model ∧ (SignType.sign (t.interp model) : Int) = expected
  | .selected d queries expected => rootSigns model d queries = expected
  | .packing (descriptor := d) entry =>
    evalAt model entry.original (root model d) = evalAt model entry.representative (root model d)

/-- The checker accepts a claim exactly when it holds in the interpretation. -/
theorem Claim.check?_isSome (model : Model parent K) (claim : Claim parent) :
    claim.check?.isSome = true ↔ claim.HoldsIn model := by
  cases claim with
  | sign a expected =>
    simp only [Claim.check?, Claim.HoldsIn, model.sign]
    split <;> simp_all
  | term t expected =>
    simp only [Claim.HoldsIn]
    constructor
    · intro accepted
      simp only [Claim.check?] at accepted
      split at accepted
      · next v gs traced =>
        obtain ⟨evaluated, defined⟩ := t.defined_of_check? model traced
        split at accepted
        · next same =>
          refine ⟨defined, ?_⟩
          rw [← t.value_eval model, ← evaluated, ← model.sign]
          exact same
        · cases accepted
      · cases accepted
    · rintro ⟨defined, signed⟩
      obtain ⟨gs, traced⟩ := t.check?_defined model defined
      have same : parent.sign t.eval = expected := by
        rw [model.sign, t.value_eval model]
        exact signed
      simp only [Claim.check?, traced, same, ↓reduceIte, Option.isSome_some]
  | selected d queries expected =>
    obtain ⟨s, built, values⟩ := buildSigns_model model d queries
    simp only [Claim.check?, Claim.HoldsIn, built, ← values]
    split <;> simp_all
  | packing entry =>
    simp only [Claim.check?, Claim.HoldsIn, Option.isSome_some, true_iff]
    exact (Packing.equation_model model entry).1

/-- The checker accepts a list of claims exactly when every claim holds in the
interpretation. -/
theorem check?_isSome (model : Model parent K) :
    ∀ claims : List (Claim parent),
      (check? claims).isSome = true ↔ ∀ claim ∈ claims, claim.HoldsIn model
  | [] => by simp [check?]
  | claim :: rest => by
    have head := claim.check?_isSome model
    have tail := check?_isSome model rest
    simp only [check?, List.mem_cons, forall_eq_or_imp]
    cases hc : claim.check? with
    | none => simp_all
    | some first =>
      cases hr : check? rest with
      | none => simp_all
      | some later => simp_all [bind, Option.bind, pure]

/-- Native packing at the level adjoining a descriptor always produces its record. -/
theorem Native.build?_isSome (model : Model parent K)
    (d : Descriptor parent.Value Signature parent.sign parent.signature) (p : parent.Poly) :
    (Native.build? d p).isSome = true := by
  cases parent with
  | pack chain =>
    let native := Algebraic.Context.adjoin d (Context.pack chain).isClean
    obtain ⟨entry, found⟩ := Algebraic.Packing.build?_success (context := native)
      model.value model.zero_iff model.one model.add model.sub model.mul model.nat model.sign
      model.neg model.inv native.reduce rfl [⟨native.reduce p, native.signPoly _, rfl⟩] p
      (by simp [Algebraic.SignFact.find])
    change (Algebraic.Packing.build? native.reduce rfl
      [⟨native.reduce p, native.signPoly _, rfl⟩] p).isSome = true
    rw [found]
    rfl

end Sample

namespace Live

/-- The nested checker accepts exactly when every owner's claims hold in that
owner's interpretation. -/
theorem Nested.check?_isSome : ∀ (nested : Nested registry)
    (models : ∀ index : Fin nested.length, Model (nested.get index).owner K),
    (Nested.check? nested).isSome = true ↔
      ∀ index : Fin nested.length, ∀ claim : Sample.Claim (nested.get index).owner,
        claim ∈ (nested.get index).claims → claim.HoldsIn (models index)
  | [], _ => by simp [Nested.check?]
  | entry :: rest, models => by
    have head := Sample.check?_isSome (models ⟨0, by simp⟩) entry.claims
    have tail := Nested.check?_isSome rest fun index => models index.succ
    unfold Nested.check?
    constructor
    · intro accepted
      split at accepted
      · next first later hf hl =>
        intro index
        match index with
        | ⟨0, _⟩ => exact head.mp (by rw [hf]; rfl)
        | ⟨n + 1, valid⟩ =>
          exact tail.mp (by rw [hl]; rfl) ⟨n, Nat.lt_of_succ_lt_succ valid⟩
      · cases accepted
    · intro holds
      obtain ⟨first, hf⟩ := Option.isSome_iff_exists.mp (head.mpr (holds ⟨0, by simp⟩))
      obtain ⟨later, hl⟩ := Option.isSome_iff_exists.mp (tail.mpr fun index =>
        holds index.succ)
      simp only [hf, hl, Option.isSome_some]

/-- For owners compatible with a realized target base, the nested exporter
succeeds exactly when every owner's claims hold in that owner's
interpretation. -/
theorem Nested.export?_isSome {base : BaseContext.PackedContext registry}
    (following : base.Realization) (reference : Model (Context.ofBase base) K)
    (nested : Nested registry)
    (compatible : ∀ source ∈ nested.request.owners,
      source.origin.base.signature.constants.Sublist base.signature.constants ∧
      source.origin.base.signature.infinitesimals ≤ base.signature.infinitesimals)
    (models : ∀ index : Fin nested.length, Model (nested.get index).owner K) :
    (Nested.export? base nested).isSome = true ↔
      ∀ index : Fin nested.length, ∀ claim : Sample.Claim (nested.get index).owner,
        claim ∈ (nested.get index).claims → claim.HoldsIn (models index) := by
  rw [← Nested.check?_isSome nested models]
  obtain ⟨collection, gathered, _⟩ :=
    Request.gather?_models following reference nested.request compatible
  unfold Nested.export?
  cases nested.check? with
  | none => rfl
  | some owners => simp only [gathered, Option.isSome_some]

/-- For owners whose provider keys embed, after permutation, in a realized
target base, the reconciled exporter succeeds exactly when every owner's
claims hold in that owner's interpretation. -/
theorem Nested.exportReconciled?_isSome {base : BaseContext.PackedContext registry}
    (following : base.Realization) (reference : Model (Context.ofBase base) K)
    (nested : Nested registry)
    (compatible : ∀ source ∈ nested.request.owners,
      source.origin.base.signature.constants.Nodup ∧
      source.origin.base.signature.constants ⊆ base.signature.constants ∧
      source.origin.base.signature.infinitesimals ≤ base.signature.infinitesimals)
    (models : ∀ index : Fin nested.length, Model (nested.get index).owner K) :
    (Nested.exportReconciled? base nested).isSome = true ↔
      ∀ index : Fin nested.length, ∀ claim : Sample.Claim (nested.get index).owner,
        claim ∈ (nested.get index).claims → claim.HoldsIn (models index) := by
  rw [← Nested.check?_isSome nested models]
  obtain ⟨collection, gathered, _⟩ :=
    Request.gatherReconciled?_models following reference nested.request compatible
  unfold Nested.exportReconciled?
  cases nested.check? with
  | none => rfl
  | some owners => simp only [gathered, Option.isSome_some]

end Live

end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Sample.check?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Sample.check?_isSome

/-- info: 'Hex.RealClosure.Tower.Sample.Packing.build?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Sample.Packing.build?_isSome

/-- info: 'Hex.RealClosure.Tower.Sample.Native.build?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Sample.Native.build?_isSome

/-- info: 'Hex.RealClosure.Tower.Live.Nested.check?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Live.Nested.check?_isSome

/-- info: 'Hex.RealClosure.Tower.Live.Nested.export?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Live.Nested.export?_isSome

/-- info: 'Hex.RealClosure.Tower.Live.Nested.exportReconciled?_isSome' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RealClosure.Tower.Live.Nested.exportReconciled?_isSome
