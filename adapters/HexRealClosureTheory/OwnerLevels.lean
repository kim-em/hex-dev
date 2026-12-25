/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.ReplayRealization
public import HexRealClosureTheory.SharedRealization

/-!
Selected levels and packing records of a context's stored suffix at an
arbitrary interpretation of a model of that context. At every level the
generator, read back through the remaining suffix embedding, is the root of the
level's descriptor at the coefficients read through the actual embedding of the
level's source. The descriptor's derivative queries stay source polynomials:
each is mapped coefficientwise into the context and evaluated at the
generator there, so no derivative is taken on the context side.
-/

public section

open scoped Hex.OrderedFn.Infinitesimal

namespace Hex.RealClosure.Tower
open Hex.SignDet

variable {registry : BaseContext.Registry}
variable {K : Type} [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- Map a source polynomial coefficientwise into another context. -/
@[expose] def mapPoly {S T : Type} [Zero S] [DecidableEq S] [Zero T] [DecidableEq T] (φ : S → T) (q : DensePoly S) :
    DensePoly T :=
  DensePoly.ofCoeffs (q.toArray.map φ)

theorem mapPoly_coeff {S T : Type} [Zero S] [DecidableEq S] [Zero T] [DecidableEq T] (φ : S → T)
    (q : DensePoly S) (i : Nat) : (mapPoly φ q).coeff i = (q.toArray[i]?.map φ).getD 0 := by
  rw [mapPoly, DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  rfl

theorem coeff_getElem? {S : Type} [Zero S] [DecidableEq S] (q : DensePoly S) (i : Nat) :
    q.coeff i = q.toArray[i]?.getD 0 := by
  rw [← DensePoly.toArray_getD, Array.getD_eq_getD_getElem?]
  rfl

/-- Reading a mapped polynomial reads the source polynomial through the composite. -/
theorem polynomial_mapPoly {S T : Type} [Zero S] [DecidableEq S] [Zero T] [DecidableEq T] {G : Type} [Zero G]
    [DecidableEq G] (read : T → G) (zero : read 0 = 0) (φ : S → T) (q : DensePoly S) :
    Transport.polynomial read (mapPoly φ q) = Transport.polynomial (fun a => read (φ a)) q := by
  rw [mapPoly, Transport.polynomial_ofCoeffs read zero, Transport.polynomial, Array.map_map]
  rfl

/-- `v` minus a finite endpoint mapped into the context, if any. -/
@[expose] def mappedDifference {S T : Type} [Sub T] (φ : S → T) (v : T) :
    Hex.Endpoint S → List T
  | .finite a => [v - φ a]
  | _ => []

/-- The context values read when checking that `v` is the root selected by a
source descriptor `d` mapped through `φ`: `v`, the mapped head and query
coefficients and finite endpoints, the mapped head and every mapped query
evaluated at `v`, and `v` minus each mapped finite endpoint. -/
@[expose] def mappedSelection {source target : Context registry} (φ : source.Value → target.Value)
    (d : Descriptor source.Value Signature source.sign source.signature) (v : target.Value) :
    List target.Value :=
  v :: ((levelValues d).map φ ++
    ((d.raw.head :: d.raw.queries).map (fun q => (mapPoly φ q).eval v) ++
      (mappedDifference φ v d.raw.lower ++ mappedDifference φ v d.raw.upper)))

namespace Model

variable {source target : Context registry}

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
/-- A model whose values extend a source model through `φ` reads the source
closedly through `φ` at every interpretation. -/
theorem closed_comp (model : Model target K) (original : Model source K)
    (φ : source.Value → target.Value) (compatible : ∀ a, model.value (φ a) = original.value a)
    (interpretation : CoefficientMap model.field ℝ) :
    Transport.Closed (fun a => model.read interpretation (φ a))
      (fun a => model.domain interpretation (φ a)) := by
  let hom : original.field →+* model.field := Subfield.inclusion (by
    rintro x ⟨a, rfl⟩
    exact ⟨φ a, compatible a⟩)
  have value : ∀ a, hom (original.toValue a) = model.toValue (φ a) := fun a =>
    Subtype.ext (compatible a).symm
  have reads : original.read (interpretation.comap hom) =
      fun a => model.read interpretation (φ a) := by
    funext a
    rw [read_apply, CoefficientMap.comap_map, value, read_apply]
  have domains : original.domain (interpretation.comap hom) =
      fun a => model.domain interpretation (φ a) := by
    funext a
    apply propext
    rw [domain_iff, CoefficientMap.comap_domain, value, domain_iff]
  rw [← reads, ← domains]
  exact original.closed _

omit [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K] in
/-- Agreement with the context's native signs on mapped values is agreement
with the source's native signs through `φ`. -/
theorem agreement_comp (model : Model target K) (original : Model source K)
    (φ : source.Value → target.Value) (compatible : ∀ a, model.value (φ a) = original.value a)
    {read : target.Value → ℝ} {domain : target.Value → Prop} {values : List source.Value}
    (agree : Transport.Inventory.Agreement read domain target.sign
      (fun x : ℝ => (SignType.sign x : Int)) (values.map φ)) :
    Transport.Inventory.Agreement (fun a => read (φ a)) (fun a => domain (φ a)) source.sign
      (fun x : ℝ => (SignType.sign x : Int)) values := by
  intro a inside
  have entry := agree (φ a) (List.mem_map.mpr ⟨a, inside, rfl⟩)
  refine ⟨entry.1, ?_, ?_⟩
  · have signed : (SignType.sign (read (φ a)) : Int) = target.sign (φ a) := entry.2.1
    change (SignType.sign (read (φ a)) : Int) = source.sign a
    rw [signed, model.sign, compatible, ← original.sign]
  · change read (φ a) = 0 ↔ a = 0
    rw [entry.2.2, ← model.zero_iff, compatible, original.zero_iff]

open HexPolyTheory.Interpret HexRealRootsTheory in
/-- `Model.read_root` through a map: a context value interpreted as the
selected root of a source descriptor `d`, whose coefficients the context
interprets through `φ` as the source model does, is read as a root of `d` at
the coefficients read through `φ`. The derivative queries of `d` are mapped
coefficientwise and evaluated in the context. -/
theorem read_mapped_root (model : Model target K) (interpretation : CoefficientMap model.field ℝ)
    (original : Model source K) (φ : source.Value → target.Value)
    (compatible : ∀ a, model.value (φ a) = original.value a)
    (d : Descriptor source.Value Signature source.sign source.signature) (v : target.Value)
    (root : model.value v = d.root original.value original.zero_iff original.one original.add
      original.sub original.mul original.nat original.sign)
    (agree : Transport.Inventory.Agreement (model.read interpretation)
      (model.domain interpretation) target.sign (fun x : ℝ => (SignType.sign x : Int))
      (mappedSelection φ d v)) :
    model.read interpretation v ∈ Transport.roots (fun a => model.read interpretation (φ a))
      d.raw.head d.raw.lower d.raw.upper d.raw.queries d.raw.signs := by
  have closed := model.closed interpretation
  have spec := d.root_spec original.value original.zero_iff original.one original.add
    original.sub original.mul original.nat original.sign
  rw [← root] at spec
  obtain ⟨rootIn, rootSigns⟩ := spec
  rw [Tarski.mem_rootsIn] at rootIn
  have level : ∀ a ∈ levelValues d, φ a ∈ mappedSelection φ d v := fun a inside =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨a, inside, rfl⟩))
  have hv : model.domain interpretation v := (agree v (List.mem_cons_self ..)).1
  have evalAt : ∀ q ∈ d.raw.head :: d.raw.queries,
      (interpret (fun x : ℝ => x) (fun _ => Iff.rfl)
          (Transport.polynomial (fun a => model.read interpretation (φ a)) q)).eval
          (model.read interpretation v) =
        model.read interpretation ((mapPoly φ q).eval v) ∧
      (SignType.sign (model.read interpretation ((mapPoly φ q).eval v)) : Int) =
        SignType.sign ((interpret original.value original.zero_iff q).eval (model.value v)) ∧
      (model.read interpretation ((mapPoly φ q).eval v) = 0 ↔
        (interpret original.value original.zero_iff q).eval (model.value v) = 0) := by
    intro q member
    let p := mapPoly φ q
    have coefficients : ∀ i < p.size, model.domain interpretation (p.coeff i) := by
      intro i _
      change model.domain interpretation ((mapPoly φ q).coeff i)
      rw [mapPoly_coeff]
      cases found : q.toArray[i]? with
      | none => exact closed.zero
      | some c =>
        obtain ⟨bound, same⟩ := Array.getElem?_eq_some_iff.mp found
        have coefficient : q.coeff i = c := by rw [coeff_getElem?, found]; rfl
        have stored : q.coeff i ∈ Transport.Inventory.coefficients q :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr (by simpa using bound), rfl⟩
        rw [coefficient] at stored
        apply (agree _ (level _ _)).1
        rcases List.mem_cons.mp member with same | query
        · subst same
          exact List.mem_append_left _ stored
        · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨q, query, stored⟩)))
    have evaluation := Transport.Evaluation.of_closed _ _ closed p v hv coefficients
    have readEval := Transport.Ring.polynomial_eval (model.read interpretation) closed.read_zero
      p v evaluation.products evaluation.sums
    have valueEval := eval_interpret model.value model.zero_iff model.add model.mul p v
    have interpreted : interpret model.value model.zero_iff p =
        interpret original.value original.zero_iff q := by
      ext i
      rw [coeff_interpret, coeff_interpret]
      change model.value ((mapPoly φ q).coeff i) = original.value (q.coeff i)
      rw [mapPoly_coeff, coeff_getElem?]
      cases q.toArray[i]? with
      | none => exact ((model.zero_iff 0).mpr rfl).trans ((original.zero_iff 0).mpr rfl).symm
      | some c => exact compatible c
    have entry := agree (p.eval v) (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.mpr ⟨q, member, rfl⟩))))
    have signEntry : (SignType.sign (model.read interpretation (p.eval v)) : Int) =
        target.sign (p.eval v) := entry.2.1
    refine ⟨?_, ?_, ?_⟩
    · rw [← polynomial_mapPoly _ closed.read_zero]
      exact (eval_interpret (fun x : ℝ => x) (fun _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (Transport.polynomial (model.read interpretation) p) (model.read interpretation v)).trans
        readEval.symm
    · change (SignType.sign (model.read interpretation (p.eval v)) : Int) = _
      rw [signEntry, model.sign, ← interpreted, valueEval]
    · change model.read interpretation (p.eval v) = 0 ↔ _
      rw [entry.2.2, ← interpreted, valueEval, model.zero_iff]
  have gap : ∀ a, model.domain interpretation (φ a) → v - φ a ∈ mappedSelection φ d v →
      (SignType.sign (model.read interpretation v - model.read interpretation (φ a)) : Int) =
        SignType.sign (model.value v - original.value a) := by
    intro a ha inside
    have entry : (SignType.sign (model.read interpretation (v - φ a)) : Int) =
        target.sign (v - φ a) := (agree (v - φ a) inside).2.1
    rw [← closed.read_sub v (φ a) hv ha, entry, model.sign, model.sub, compatible]
  rw [Transport.mem_roots]
  refine ⟨?_, ?_⟩
  · have nonzero : interpret (fun x : ℝ => x) (fun _ => Iff.rfl)
        (Transport.polynomial (fun a => model.read interpretation (φ a)) d.raw.head) ≠ 0 := by
      have head : d.raw.head ≠ 0 := fun zero => by
        have positive := Polynomial.ne_zero_of_mem_roots rootIn.1
        rw [zero, interpret_zero] at positive
        exact positive rfl
      have coefficients := model.agreement_comp original φ compatible
        (values := Transport.Inventory.coefficients d.raw.head) (agree.mono fun _ inside => by
          obtain ⟨a, member, rfl⟩ := List.mem_map.mp inside
          exact level a (List.mem_append_left _ member))
      have size := Transport.polynomial_size (fun a => model.read interpretation (φ a))
        (model.closed_comp original φ compatible interpretation).read_zero d.raw.head
        coefficients.leading
      intro zero
      rw [interpret_eq_zero] at zero
      rw [zero, DensePoly.size_zero] at size
      exact head ((DensePoly.size_eq_zero_iff _).mp size.symm)
    rw [Tarski.mem_rootsIn_iff _ nonzero]
    obtain ⟨evaluated, -, zero⟩ := evalAt d.raw.head (List.mem_cons_self ..)
    refine ⟨evaluated.trans (zero.mpr (Polynomial.isRoot_of_mem_roots rootIn.1)), ?_⟩
    obtain ⟨lowerK, upperK⟩ := (Tarski.inInterval_iff _ _ _).mp rootIn.2
    refine (Tarski.inInterval_iff _ _ _).mpr ⟨?_, ?_⟩
    · revert lowerK
      cases lower : d.raw.lower with
      | negInf => intro; trivial
      | posInf => intro impossible; exact impossible
      | finite a =>
        intro below
        change original.value a < model.value v at below
        change model.read interpretation (φ a) < model.read interpretation v
        have ha : model.domain interpretation (φ a) := (agree (φ a) (level a (by
          simp [levelValues, Transport.rootValues, Transport.endpointValue, lower]))).1
        have signed := gap a ha (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ (by
            simp [mappedDifference, lower])))))
        rw [sign_pos (sub_pos.mpr below)] at signed
        have positive : SignType.sign
            (model.read interpretation v - model.read interpretation (φ a)) = 1 := by
          cases value : SignType.sign
            (model.read interpretation v - model.read interpretation (φ a)) <;> simp_all
        exact sub_pos.mp (sign_eq_one_iff.mp positive)
    · revert upperK
      cases upper : d.raw.upper with
      | posInf => intro; trivial
      | negInf => intro impossible; exact impossible
      | finite b =>
        intro above
        change model.value v < original.value b at above
        change model.read interpretation v < model.read interpretation (φ b)
        have hb : model.domain interpretation (φ b) := (agree (φ b) (level b (by
          simp [levelValues, Transport.rootValues, Transport.endpointValue, upper]))).1
        have signed := gap b hb (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_right _ (by
            simp [mappedDifference, upper])))))
        rw [sign_neg (sub_neg.mpr above)] at signed
        have negative : SignType.sign
            (model.read interpretation v - model.read interpretation (φ b)) = -1 := by
          cases value : SignType.sign
            (model.read interpretation v - model.read interpretation (φ b)) <;> simp_all
        exact sub_neg.mp (sign_eq_neg_one_iff.mp negative)
  · rw [← rootSigns]
    unfold signsAt
    rw [List.map_map]
    apply List.map_congr_left
    intro q member
    obtain ⟨evaluated, signed, -⟩ := evalAt q (List.mem_cons_of_mem _ member)
    simp only [Function.comp_apply]
    rw [evaluated]
    exact signed

end Model

/-- Every final-context value whose native sign the level and packing laws of
a suffix read: at each level, the `mappedSelection` of the level's descriptor at
its generator read through the remaining embedding, and the level's packing
records mapped through the actual embedding of the level's source. -/
@[expose] def Suffix.levels : {source : Context registry} → (suffix : Suffix source) →
    suffix.Packings → List suffix.context.Value
  | _, .nil, _ => []
  | source, .root d rest, (entries, more) =>
    let φ : source.Value → rest.context.Value := fun a => rest.embed ((source.adjoin d).embed a)
    mappedSelection φ d (rest.embed (source.adjoin d).generator) ++
      ((entries.flatMap Sample.Packing.inventory).map φ ++ rest.levels more)

namespace Model

/-- At any interpretation of the extension of a source model through a
suffix, agreement with the native signs on `Suffix.levels` binds every
selected level of the suffix and every packing record at it. Each level's
generator, read through the remaining embedding, is a root of the level's
descriptor at its coefficients read through the actual embedding. -/
theorem levels_packed {source : Context registry} (model : Model source K)
    (suffix : Suffix source) (packings : suffix.Packings)
    (interpretation : CoefficientMap (model.extend suffix).field ℝ)
    (agree : Transport.Inventory.Agreement ((model.extend suffix).read interpretation)
      ((model.extend suffix).domain interpretation) suffix.context.sign
      (fun x : ℝ => (SignType.sign x : Int)) (suffix.levels packings)) :
    suffix.Bound ((model.extend suffix).read interpretation)
        ((model.extend suffix).domain interpretation) ∧
      suffix.Packed ((model.extend suffix).read interpretation)
        ((model.extend suffix).domain interpretation) packings := by
  induction suffix with
  | nil => exact ⟨trivial, trivial⟩
  | @root parent d rest ih =>
    obtain ⟨entries, more⟩ := packings
    let final := (model.adjoin d).extend rest
    let φ : parent.Value → rest.context.Value := fun a => rest.embed ((parent.adjoin d).embed a)
    change Transport.Inventory.Agreement (final.read interpretation) (final.domain interpretation)
      rest.context.sign (fun x : ℝ => (SignType.sign x : Int))
      (mappedSelection φ d (rest.embed (parent.adjoin d).generator) ++
        ((entries.flatMap Sample.Packing.inventory).map φ ++ rest.levels more)) at agree
    obtain ⟨boundTail, packedTail⟩ := ih (model.adjoin d) more interpretation
      (agree.mono fun _ inside => List.mem_append_right _ (List.mem_append_right _ inside))
    have compatible : ∀ a, final.value (φ a) = model.value a := fun a =>
      ((model.adjoin d).extend_embed rest _).trans (model.adjoin_embed d a)
    have rooted : final.value (rest.embed (parent.adjoin d).generator) =
        d.root model.value model.zero_iff model.one model.add model.sub model.mul model.nat
          model.sign :=
      ((model.adjoin d).extend_embed rest _).trans (model.adjoin_generator d)
    have mapped : Transport.Inventory.Agreement (fun a => final.read interpretation (φ a))
        (fun a => final.domain interpretation (φ a)) parent.sign
        (fun x : ℝ => (SignType.sign x : Int))
        (entries.flatMap Sample.Packing.inventory) :=
      final.agreement_comp model φ compatible (agree.mono fun _ inside =>
        List.mem_append_right _ (List.mem_append_left _ inside))
    have closed := final.closed_comp model φ compatible interpretation
    have root := final.read_mapped_root interpretation model φ compatible d _ rooted
      (agree.mono fun _ inside => List.mem_append_left _ inside)
    have selection := agree.mono fun _ inside => List.mem_append_left _ inside
    refine ⟨⟨(selection _ (List.mem_cons_self ..)).1, fun a inside =>
        (selection _ (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_map.mpr ⟨a, inside, rfl⟩)))).1, root, boundTail⟩,
      fun entry member => ?_, packedTail⟩
    have entryAgree := mapped.mono fun _ inside => List.mem_flatMap.mpr ⟨entry, member, inside⟩
    refine ⟨fun a inside => (entryAgree a (List.mem_append_right _ inside)).1, ?_⟩
    exact entry.realized closed entryAgree root

end Model

/-- Packing records at every level of a suffix, chosen per level descriptor. -/
@[expose] def Suffix.Packings.build
    (records : ∀ {parent : Context registry},
      (d : Descriptor parent.Value Signature parent.sign parent.signature) → List (Sample.Packing d)) :
    {source : Context registry} → (suffix : Suffix source) → suffix.Packings
  | _, .nil => PUnit.unit
  | _, .root d rest => (records d, Suffix.Packings.build records rest)

/-- Packing records at every level of a context's stored suffix, chosen per
level descriptor. -/
@[expose] def Origin.Packings.build {context : Context registry}
    (records : ∀ {parent : Context registry},
      (d : Descriptor parent.Value Signature parent.sign parent.signature) → List (Sample.Packing d))
    (origin : Origin context) : origin.Packings := by
  cases origin with
  | pack base suffix same =>
    cases same
    exact Suffix.Packings.build records suffix

/-- `Suffix.levels` of a context's stored suffix. -/
@[expose] def Origin.levels {context : Context registry} (origin : Origin context) :
    origin.Packings → List context.Value := by
  cases origin with
  | pack base suffix same =>
    cases same
    exact suffix.levels

/-- A reader's model of a suffix's final context extends its model of the
suffix's source through the suffix. -/
theorem OwnerReader.read_extend (reader : OwnerReader registry K) :
    ∀ {source : Context registry} (suffix : Suffix source),
      reader.read suffix.context = (reader.read source).map (·.extend suffix)
  | source, .nil => by
    change reader.read source = (reader.read source).map (·.extend .nil)
    cases reader.read source <;> rfl
  | source, .root d rest => by
    change reader.read rest.context = _
    rw [OwnerReader.read_extend reader rest, reader.adjoin, Option.map_map]
    rfl

/-- At any interpretation of a reader's model of a context, agreement with the
native signs on `Origin.levels` binds every selected level of the context's
stored suffix and every packing record at it (`Origin.Bound`,
`Origin.Packed`). -/
theorem OwnerReader.levels_packed (reader : OwnerReader registry K) {context : Context registry}
    (origin : Origin context) (model : Model context K)
    (canonical : reader.read context = some model) (packings : origin.Packings)
    (interpretation : CoefficientMap model.field ℝ)
    (agree : Transport.Inventory.Agreement (model.read interpretation)
      (model.domain interpretation) context.sign (fun x : ℝ => (SignType.sign x : Int))
      (origin.levels packings)) :
    origin.Bound (model.read interpretation) (model.domain interpretation) ∧
      origin.Packed (model.read interpretation) (model.domain interpretation) packings := by
  cases origin with
  | pack base suffix same =>
    cases same
    rw [reader.read_extend suffix] at canonical
    obtain ⟨original, -, extended⟩ := Option.map_eq_some_iff.mp canonical
    subst extended
    exact original.levels_packed suffix packings interpretation agree

end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.OwnerReader.levels_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.OwnerReader.levels_packed

/-- info: 'Hex.RealClosure.Tower.Model.levels_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Model.levels_packed
