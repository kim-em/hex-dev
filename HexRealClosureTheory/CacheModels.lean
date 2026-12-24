/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.ContextModel
public import HexRealClosureTheory.OwnerReader
public import HexRealClosureTheory.LiveContext
public import HexRealClosureTheory.TowerReuse
import all HexRealClosure.TowerCache

public section

/-!
# Models of inclusion-cache entries

Interprets the entries of an `InclusionCache` in a fixed target model over a real closed field.
`EntryModel` records, for one cached inclusion, the original owner's model as read from the
`OwnerReader` and the agreement of the target with it on every value; `Models` asks this for every
entry of a cache.

Entry models are built for the identity (`EntryModel.identity`), checked base inclusions
(`EntryModel.ofBase`), freshly adjoined roots (`EntryModel.adjoin`) and reused roots
(`EntryModel.reuseRoot`), and are carried through further inclusions (`comp`, `transport`,
`extend`), reader morphisms (`withReader`) and field embeddings into the next infinitesimal base
(`mapBase`, `nextBase`). `Models.parent_agree` shows that a cache hit agrees with the incoming
parent inclusion on every parent value, and `Suffix.prefixesModels` models the predecessor cache
of a suffix of root adjunctions. `CacheRebuild` and `CacheGather` build on these.
-/

namespace Hex.RealClosure.Tower.InclusionCache

variable {registry : BaseContext.Registry} {base : BaseContext.PackedContext registry}
variable {R : Type u} [Field R] [LinearOrder R] [DecidableEq R]
variable [IsStrictOrderedRing R] [IsRealClosed R]
variable (following : base.Realization) (reference : Tower.Model (Context.ofBase base) R)

/-- An actual cached inclusion preserves the canonical interpretation of its
original owner in the fixed target field. The owner model comes from the
provider-history factory, rather than an independently chosen interpretation. -/
structure EntryModel {source destination : Context registry}
    (target : Tower.Model destination R) (inclusion : Inclusion source destination)
    (reader : OwnerReader registry R := OwnerReader.ordered following reference) where
  /-- The model of the source context. -/
  original : Tower.Model source R
  /-- The owner reader returns `original` as its model of the source context. -/
  produced : reader.read source = some original
  /-- The target model sends the image of each source value under the inclusion to the value
that `original` assigns to it. -/
  value : ∀ a, target.value (inclusion.value a) = original.value a

/-- Every actual cache entry has its factory-derived owner interpretation and
preserves values in the same target model. -/
@[expose] def Models {destination : Context registry} (target : Tower.Model destination R)
    (cache : InclusionCache destination)
    (reader : OwnerReader registry R := OwnerReader.ordered following reference) :=
  ∀ entry, entry ∈ cache.entries → EntryModel following reference target entry.2 reader

variable {following reference}
variable {reader : OwnerReader registry R}

/-- The identity cache entry retains the canonical target interpretation. -/
noncomputable def EntryModel.identity {source : Context registry}
    (target : Tower.Model source R)
    (produced : reader.read source = some target) :
    EntryModel (reader := reader) following reference target (Inclusion.identity source) where
  original := target
  produced := produced
  value := by intro a; rw [Inclusion.identity_value]

/-- The exact cached native conversion preserves its canonical source model. -/
noncomputable def EntryModel.native {source destination : Context registry}
    {target : Tower.Model destination R} {inclusion : Inclusion source destination}
    (model : EntryModel (reader := reader) following reference target inclusion) :
    Conversion.Model inclusion.native model.original where
  target := target
  value := model.value

/-- The `rfl` proof of `EntryModel.native_target`, kept private: a public theorem whose body is
literally `rfl` is checked as `@[defeq]` in the exported context, where non-exposed
definitions do not unfold. -/
private theorem EntryModel.native_target_proof {source destination : Context registry}
    {target : Tower.Model destination R} {inclusion : Inclusion source destination}
    (model : EntryModel (reader := reader) following reference target inclusion) :
    model.native.target = target := rfl

/-- The cached native conversion uses the fixed target interpretation. -/
theorem EntryModel.native_target {source destination : Context registry}
    {target : Tower.Model destination R} {inclusion : Inclusion source destination}
    (model : EntryModel (reader := reader) following reference target inclusion) :
    model.native.target = target := model.native_target_proof

/-- Reconcile the cached conversion's returned context with its declared
owner, retaining the same target interpretation. -/
noncomputable def EntryModel.inclusion {source destination : Context registry}
    {target : Tower.Model destination R} {inclusion : Inclusion source destination}
    (model : EntryModel (reader := reader) following reference target inclusion) :
    Inclusion.Model inclusion model.original := by
  rcases inclusion with ⟨conversion, same⟩
  cases same
  exact ⟨⟨target, model.value⟩⟩

/-- Packaging a cache entry as an inclusion model retains the fixed target. -/
theorem EntryModel.inclusion_target {source destination : Context registry}
    {target : Tower.Model destination R} {inclusion : Inclusion source destination}
    (model : EntryModel (reader := reader) following reference target inclusion) :
    model.inclusion.target = target := by
  rcases inclusion with ⟨conversion, same⟩
  cases same
  exact eq_of_heq model.inclusion.target_heq

/-- A checked base inclusion supplies the canonical original-owner model
and every source coefficient agreement directly from the provider factory. -/
noncomputable def EntryModel.ofBase (source : BaseContext.PackedContext registry)
    (following : base.Realization) (reference : Tower.Model (Context.ofBase base) R)
    (inclusion : BaseInclusion source base)
    (produced : BaseInclusion.make? source base = some inclusion) :
    EntryModel following reference reference
      ⟨Conversion.base inclusion, (Conversion.base_spec inclusion).1⟩ where
  original := (BaseInclusion.Model.derive following inclusion reference).source
  produced := Context.model?_baseMap source following reference inclusion produced
  value := by
    intro a
    have preserved := (BaseInclusion.Model.derive following inclusion reference).value a
    rw [BaseInclusion.Model.derive_target] at preserved
    exact preserved

/-- A freshly validated root map preserves the canonical child owner in
the actual target extension. Its predecessor agreement is already derived by
the incoming cache entry. -/
noncomputable def EntryModel.adjoin {source destination : Context registry}
    {target : Tower.Model destination R} {initial : Inclusion source destination}
    (model : EntryModel (reader := reader) following reference target initial)
    (descriptor : SignDet.Descriptor source.Value Signature source.sign source.signature)
    (converted : SignDet.Descriptor destination.Value Signature destination.sign destination.signature)
    (checked : SignDet.Descriptor.validate destination.sign destination.signature
      (source.mapDescriptor destination initial.value descriptor) = some converted) :
    EntryModel (reader := reader) following reference (target.adjoin converted)
      ⟨initial.native.adjoinCached descriptor converted checked
        (destination.adjoin converted) rfl,
        (initial.native.adjoinCached_spec descriptor converted checked
          (destination.adjoin converted) rfl).1⟩ := by
  let result := initial.native.adjoinCached descriptor converted checked
    (destination.adjoin converted) rfl
  let spec := initial.native.adjoinCached_spec descriptor converted checked
    (destination.adjoin converted) rfl
  let binding := SignDet.Descriptor.build_raw (SignDet.Descriptor.validate_eq_some.mp checked)
  let interpreted := model.native.adjoinWith descriptor converted binding result spec.1 spec.2
  let included : Inclusion.Model ⟨result, spec.1⟩ (model.original.adjoin descriptor) :=
    ⟨interpreted⟩
  have aligned : included.target = target.adjoin converted := by
    have native := model.native.adjoinWith_target descriptor converted binding result spec.1 spec.2
    rw [model.native_target] at native
    exact eq_of_heq (included.target_heq.trans native)
  refine ⟨model.original.adjoin descriptor, ?_, ?_⟩
  · rw [reader.adjoin, model.produced, Option.map_some]
  · intro a
    rw [← aligned]
    exact included.value a

/-- A checked existing generator gives the canonical child owner without
changing the fixed target model or adjoining an algebraic level. -/
noncomputable def EntryModel.reuseRoot {source destination : Context registry}
    {target : Tower.Model destination R} {initial : Inclusion source destination}
    (model : EntryModel (reader := reader) following reference target initial)
    (descriptor : SignDet.Descriptor source.Value Signature source.sign source.signature)
    (converted : SignDet.Descriptor destination.Value Signature destination.sign destination.signature)
    (binding : converted.raw = source.mapDescriptor destination initial.value descriptor)
    (matched : RootMatch destination converted) :
    EntryModel (reader := reader) following reference target (initial.reuseRoot descriptor converted binding matched) := by
  let interpreted := model.native.reuseRoot descriptor converted binding matched.value matched.selected
  refine ⟨model.original.adjoin descriptor, ?_, ?_⟩
  · rw [reader.adjoin, model.produced, Option.map_some]
  · intro a
    exact interpreted.value a

/-- Compose a canonical owner's interpretation through the next actual
inclusion. The source interpretation remains the same factory result. -/
noncomputable def EntryModel.comp {source destination later : Context registry}
    {target : Tower.Model destination R} {inclusion : Inclusion source destination}
    (model : EntryModel (reader := reader) following reference target inclusion)
    (next : Inclusion destination later) (nextModel : Inclusion.Model next target) :
    EntryModel (reader := reader) following reference nextModel.target (inclusion.comp next) where
  original := model.original
  produced := model.produced
  value := by
    intro a
    rw [Inclusion.comp_value, nextModel.value, model.value]

/-- Carry a canonical owner through one further native inclusion into the
specified target interpretation. -/
noncomputable def EntryModel.transport {source destination later : Context registry}
    {target : Tower.Model destination R} {inclusion : Inclusion source destination}
    (model : EntryModel (reader := reader) following reference target inclusion)
    (next : Inclusion destination later) (nextTarget : Tower.Model later R)
    (preserved : ∀ a, nextTarget.value (next.value a) = target.value a) :
    EntryModel (reader := reader) following reference nextTarget (inclusion.comp next) where
  original := model.original
  produced := model.produced
  value := by intro a; rw [Inclusion.comp_value, preserved, model.value]

/-- The empty cache has no owner maps to certify. -/
def Models.empty {destination : Context registry} (target : Tower.Model destination R) :
    Models (reader := reader) following reference target ⟨[], []⟩ := by
  intro entry present
  exact False.elim (List.not_mem_nil present)

/-- Combine two actual caches certified in the same target interpretation. -/
noncomputable def Models.append {destination : Context registry}
    {target : Tower.Model destination R} {first second : InclusionCache destination}
    (left : Models (reader := reader) following reference target first)
    (right : Models (reader := reader) following reference target second) :
    Models (reader := reader) following reference target (first.append second) := by
  intro entry present
  exact Classical.choice (by
    rcases List.mem_append.mp present with first | second
    · exact ⟨left entry first⟩
    · exact ⟨right entry second⟩)

/-- Retain the canonical owner interpretation for a newly inserted actual map. -/
noncomputable def Models.insert {destination source : Context registry}
    {target : Tower.Model destination R} {cache : InclusionCache destination}
    (models : Models (reader := reader) following reference target cache)
    (next : Inclusion source destination)
    (model : EntryModel (reader := reader) following reference target next) :
    Models (reader := reader) following reference target (cache.insert next) := by
  intro entry present
  exact Classical.choice (by
    rcases List.mem_cons.mp present with same | present
    · cases same
      exact ⟨model⟩
    · exact ⟨models entry present⟩)

/-- Carry every cache entry through the same subsequent checked inclusion. -/
noncomputable def Models.extend {destination later : Context registry}
    {target : Tower.Model destination R} {cache : InclusionCache destination}
    (models : Models (reader := reader) following reference target cache)
    (next : Inclusion destination later) (nextModel : Inclusion.Model next target) :
    Models (reader := reader) following reference nextModel.target (cache.extend next) := by
  intro entry present
  exact Classical.choice (by
    obtain ⟨previous, stored, same⟩ := List.mem_map.mp present
    cases same
    exact ⟨(models previous stored).comp next nextModel⟩)

/-- Preserve every original cached owner under the same specified target
interpretation and the same native value inclusion. -/
noncomputable def Models.transport {destination later : Context registry}
    {target : Tower.Model destination R} {cache : InclusionCache destination}
    (models : Models (reader := reader) following reference target cache)
    (next : Inclusion destination later) (nextTarget : Tower.Model later R)
    (preserved : ∀ a, nextTarget.value (next.value a) = target.value a) :
    Models (reader := reader) following reference nextTarget (cache.extend next) := by
  intro entry present
  exact Classical.choice (by
    obtain ⟨previous, stored, same⟩ := List.mem_map.mp present
    cases same
    exact ⟨(models previous stored).transport next nextTarget preserved⟩)

/-- A reader morphism over the identity field embedding preserves the exact
original model of an already checked cache entry. -/
noncomputable def EntryModel.withReader
    {nextReader : OwnerReader registry R}
    (morphism : OwnerReader.Morphism reader nextReader (RingHom.id R) strictMono_id)
    {source destination : Context registry}
    {target : Tower.Model destination R} {inclusion : Inclusion source destination}
    (model : EntryModel (reader := reader) following reference target inclusion) :
    EntryModel (reader := nextReader) following reference target inclusion where
  original := model.original
  produced := morphism.same_model source model.original model.produced
  value := model.value

/-- Change the canonical reader of every accepted cache entry without changing
its original field interpretation or any native inclusion. -/
noncomputable def Models.withReader
    {nextReader : OwnerReader registry R}
    (morphism : OwnerReader.Morphism reader nextReader (RingHom.id R) strictMono_id)
    {destination : Context registry} {target : Tower.Model destination R}
    {cache : InclusionCache destination}
    (models : Models (reader := reader) following reference target cache) :
    Models (reader := nextReader) following reference target cache :=
  fun entry member => (models entry member).withReader morphism

/-- Transport an accepted cached owner through a reader morphism and one
actual native inclusion of the common target. -/
noncomputable def EntryModel.mapBase
    {S : Type v} [Field S] [LinearOrder S] [DecidableEq S]
    [IsStrictOrderedRing S] [IsRealClosed S]
    {nextBase : BaseContext.PackedContext registry}
    {nextFollowing : nextBase.Realization}
    {nextReference : Tower.Model (Context.ofBase nextBase) S}
    {nextReader : OwnerReader registry S}
    (embedding : R →+* S) (ordered : StrictMono embedding)
    (morphism : OwnerReader.Morphism reader nextReader embedding ordered)
    {source destination later : Context registry}
    {target : Tower.Model destination R} {inclusion : Inclusion source destination}
    (model : EntryModel (reader := reader) following reference target inclusion)
    (next : Inclusion destination later) (nextTarget : Tower.Model later S)
    (preserved : ∀ a, nextTarget.value (next.value a) = embedding (target.value a)) :
    EntryModel (reader := nextReader) nextFollowing nextReference nextTarget (inclusion.comp next) where
  original := model.original.map embedding ordered
  produced := morphism.model source model.original model.produced
  value := by
    intro a
    rw [Inclusion.comp_value, preserved, model.value]
    rfl

/-- Preserve every accepted cached owner through the same reader morphism and
common-target inclusion, retaining all original predecessor entries. -/
noncomputable def Models.mapBase
    {S : Type v} [Field S] [LinearOrder S] [DecidableEq S]
    [IsStrictOrderedRing S] [IsRealClosed S]
    {nextBase : BaseContext.PackedContext registry}
    {nextFollowing : nextBase.Realization}
    {nextReference : Tower.Model (Context.ofBase nextBase) S}
    {nextReader : OwnerReader registry S}
    (embedding : R →+* S) (ordered : StrictMono embedding)
    (morphism : OwnerReader.Morphism reader nextReader embedding ordered)
    {destination later : Context registry}
    {target : Tower.Model destination R} {cache : InclusionCache destination}
    (models : Models (reader := reader) following reference target cache)
    (next : Inclusion destination later) (nextTarget : Tower.Model later S)
    (preserved : ∀ a, nextTarget.value (next.value a) = embedding (target.value a)) :
    Models (reader := nextReader) nextFollowing nextReference nextTarget (cache.extend next) := by
  intro entry present
  exact Classical.choice (by
    obtain ⟨previous, stored, same⟩ := List.mem_map.mp present
    cases same
    exact ⟨(models previous stored).mapBase embedding ordered morphism next nextTarget preserved⟩)

open scoped Hex.OrderedFn.Infinitesimal in
/-- Transport one old cache entry to the constructed next base. Its original
owner interpretation is the actual next canonical factory result. -/
noncomputable def EntryModel.nextBase
    {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
    (base : BaseContext.Context registry B sign)
    (original : (BaseContext.PackedContext.pack base).Realization)
    (reference : Tower.Model (Context.base base) R)
    (ambient : Ambient (Hex.RationalFn R))
    {source destination later : Context registry}
    {target : Tower.Model destination R} {inclusion : Inclusion source destination}
    (model : EntryModel original reference target inclusion)
    (next : Inclusion destination later) (nextTarget : Tower.Model later ambient.Carrier)
    (preserved : ∀ a, nextTarget.value (next.value a) =
      Ambient.coefficientHom ambient (target.value a)) :
    EntryModel original.infinitesimal (Tower.Model.nextBase base reference ambient)
      nextTarget (inclusion.comp next) :=
  model.mapBase (Ambient.coefficientHom ambient)
    (Ambient.coefficientHom_strictMono ambient)
    (OwnerReader.morphism_ordered base original reference ambient) next nextTarget preserved

open scoped Hex.OrderedFn.Infinitesimal in
/-- Ordered specialization of `Models.mapBase`, preserving every cached
predecessor through the actual common-context inclusion into the next base. -/
noncomputable def Models.nextBase
    {B : Type} [Lean.Grind.Field B] [DecidableEq B] {sign : B → Int}
    (base : BaseContext.Context registry B sign)
    (original : (BaseContext.PackedContext.pack base).Realization)
    (reference : Tower.Model (Context.base base) R)
    (ambient : Ambient (Hex.RationalFn R))
    {destination later : Context registry}
    {target : Tower.Model destination R} {cache : InclusionCache destination}
    (models : Models original reference target cache)
    (next : Inclusion destination later) (nextTarget : Tower.Model later ambient.Carrier)
    (preserved : ∀ a, nextTarget.value (next.value a) =
      Ambient.coefficientHom ambient (target.value a)) :
    Models original.infinitesimal (Tower.Model.nextBase base reference ambient)
      nextTarget (cache.extend next) := by
  exact models.mapBase (Ambient.coefficientHom ambient)
    (Ambient.coefficientHom_strictMono ambient)
    (OwnerReader.morphism_ordered base original reference ambient) next nextTarget preserved

/-- A hit retrieves the interpretation of that exact stored owner inclusion. -/
noncomputable def Models.get {destination source : Context registry}
    {target : Tower.Model destination R} {cache : InclusionCache destination}
    (models : Models (reader := reader) following reference target cache)
    (found : Inclusion source destination) (produced : cache.find? source = some found) :
    EntryModel (reader := reader) following reference target found :=
  models ⟨source, found⟩ (cache.find?_mem found produced)

/-- A cached child and an incoming parent agree on every original parent
value. This follows from their factory-derived interpretations, so cache hits
need no additional coefficient agreement from the caller. -/
theorem Models.parent_agree {destination source : Context registry}
    {target : Tower.Model destination R} {cache : InclusionCache destination}
    (models : Models (reader := reader) following reference target cache)
    (initial : Inclusion source destination)
    (incoming : EntryModel (reader := reader) following reference target initial)
    (descriptor : SignDet.Descriptor source.Value Signature source.sign source.signature)
    (found : Inclusion (source.adjoin descriptor).context destination)
    (present : cache.find? (source.adjoin descriptor).context = some found)
    (a : source.Value) :
    target.value (found.value ((source.adjoin descriptor).embed a)) =
      target.value (initial.value a) := by
  let child := models.get found present
  rw [child.value, incoming.value]
  exact reader.embed source descriptor incoming.original child.original
    incoming.produced child.produced a

end Hex.RealClosure.Tower.InclusionCache

namespace Hex.RealClosure.Tower.Suffix

variable {registry : BaseContext.Registry} {base : BaseContext.PackedContext registry}
variable {R : Type u} [Field R] [LinearOrder R] [DecidableEq R]
variable [IsStrictOrderedRing R] [IsRealClosed R]
variable {reader : OwnerReader registry R}

/-- By induction on `suffix`: if `reader` reads `model` at `source`, build
`InclusionCache.Models` for the predecessor cache `suffix.prefixes.cache` in the extended model
`model.extend suffix`. -/
private noncomputable def prefixesModelsProof
    (following : base.Realization) (reference : Tower.Model (Context.ofBase base) R)
    {source : Context registry} (suffix : Suffix source) :
    ∀ (model : Tower.Model source R), reader.read source = some model →
      InclusionCache.Models (reader := reader) following reference (model.extend suffix) suffix.prefixes.cache := by
  induction suffix with
  | nil =>
    intro model canonical
    exact (InclusionCache.Models.empty model).insert (Inclusion.identity _)
      (InclusionCache.EntryModel.identity model canonical)
  | @root parent descriptor rest ih =>
    intro model canonical
    let child := parent.adjoin descriptor
    let first : Inclusion parent child.context :=
      ⟨Conversion.includeRoot parent descriptor child rfl,
        (Conversion.includeRoot_spec parent descriptor child rfl).1⟩
    have childCanonical : reader.read child.context =
        some (model.adjoin descriptor) := by
      rw [reader.adjoin, canonical, Option.map_some]
    let later := ih (model.adjoin descriptor) childCanonical
    let inclusion := first.comp rest.prefixes.inclusion
    have retained : InclusionCache.EntryModel (reader := reader) following reference
        ((model.adjoin descriptor).extend rest) inclusion :=
      ⟨model, canonical, by
        intro a
        rw [Inclusion.comp_value, rest.prefixes_value]
        have firstValue := Inclusion.value_eq
          (Conversion.includeRoot parent descriptor child rfl)
          (Conversion.includeRoot_spec parent descriptor child rfl).1 child.embed
          (Conversion.includeRoot_spec parent descriptor child rfl).2 a
        exact ((model.adjoin descriptor).extend_embed rest (first.value a)).trans
          ((congrArg (model.adjoin descriptor).value firstValue).trans
            (model.adjoin_embed descriptor a))⟩
    exact later.insert inclusion retained

/-- The actual native predecessor cache of a suffix has canonical owner
models at every retained level in its final interpretation. -/
noncomputable def prefixesModels
    (following : base.Realization) (reference : Tower.Model (Context.ofBase base) R)
    {source : Context registry} (suffix : Suffix source) (model : Tower.Model source R)
    (canonical : reader.read source = some model) :
    InclusionCache.Models (reader := reader) following reference (model.extend suffix) suffix.prefixes.cache :=
  prefixesModelsProof following reference suffix model canonical

end Hex.RealClosure.Tower.Suffix

/-- info: 'Hex.RealClosure.Tower.InclusionCache.Models.parent_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.InclusionCache.Models.parent_agree

/-- info: 'Hex.RealClosure.Tower.InclusionCache.EntryModel.adjoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.InclusionCache.EntryModel.adjoin

/-- info: 'Hex.RealClosure.Tower.InclusionCache.EntryModel.mapBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.InclusionCache.EntryModel.mapBase

/-- info: 'Hex.RealClosure.Tower.InclusionCache.Models.mapBase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.InclusionCache.Models.mapBase

/-- info: 'Hex.RealClosure.Tower.InclusionCache.EntryModel.withReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.InclusionCache.EntryModel.withReader

/-- info: 'Hex.RealClosure.Tower.InclusionCache.Models.withReader' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.InclusionCache.Models.withReader
