/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.AlgebraicEvaluation
public import HexRealClosureTheory.TowerTransport
public import HexRealClosureTheory.TransportSample
public import HexRealClosureTheory.TransportInventory
public import HexRealClosureTheory.FrozenReplay
public import HexRealClosureTheory.ModelInventory

public section

/-!
# Interpreting values at the end of an algebraic tower suffix

`Tower.Model.extend_inventory` shows that every finite family of values at the end of a validated
algebraic suffix has a finite inventory in the source context: any sign-correct interpretation
of that inventory extends through the selected roots of the suffix, preserving signs and the
previously interpreted coefficients. `Tower.Model.extend_packed` strengthens this with
`Suffix.Bound`, saying each level's generator is a root of its interpreted descriptor with the
recorded Thom signs, and `Suffix.Packed`, saying each packing record keeps its original equation
and sign at that generator.

The supporting lemmas `Transport.polynomial_congr`, `Transport.endpoint_congr` and
`Transport.roots_congr` show that interpretation reads only the listed coefficients and finite
endpoints, and `Transport.checkedDescriptor_root` places the root of a checked target
descriptor among the roots of the interpreted source descriptor.
-/

namespace Hex.RealClosure.Transport

open Hex.SignDet HexRealRootsTheory HexPolyTheory.Interpret

variable {E : Type u} {K : Type v} [Zero E] [DecidableEq E]

/-- The finite endpoint value, if any. -/
@[expose] def endpointValue : Hex.Endpoint E → List E
  | .finite x => [x]
  | _ => []

/-- The source values read by `roots`: head and query coefficients and
finite endpoints. -/
@[expose] def rootValues (p : Hex.DensePoly E) (a b : Hex.Endpoint E)
    (qs : List (Hex.DensePoly E)) : List E :=
  Inventory.coefficients p ++ (endpointValue a ++ (endpointValue b ++
    qs.flatMap Inventory.coefficients))

variable [Field K] [DecidableEq K]

/-- Interpretation reads only the stored coefficients. -/
theorem polynomial_congr {read read' : E → K} (p : Hex.DensePoly E)
    (agree : ∀ x ∈ Inventory.coefficients p, read x = read' x) :
    polynomial read p = polynomial read' p := by
  unfold polynomial
  congr 1
  apply Array.ext (by simp)
  intro i inside _
  simp only [Array.getElem_map]
  have bound : i < p.toArray.size := by simpa using inside
  apply agree
  refine List.mem_map.mpr ⟨i, List.mem_range.mpr (by simpa using bound), ?_⟩
  rw [← Hex.DensePoly.toArray_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem bound]
  rfl

omit [Zero E] [DecidableEq E] [DecidableEq K] [Field K] in
/-- Interpretation reads only the finite endpoint value. -/
theorem endpoint_congr [CommRing K] {read read' : E → K} (a : Hex.Endpoint E)
    (agree : ∀ x ∈ endpointValue a, read x = read' x) :
    endpoint read a = endpoint read' a := by
  cases a with
  | finite x => simp only [endpoint, agree x (by simp [endpointValue])]
  | negInf => rfl
  | posInf => rfl

variable [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

omit [IsStrictOrderedRing K] [IsRealClosed K] in
/-- `roots` reads only the head and query coefficients and finite endpoints. -/
theorem roots_congr {read read' : E → K} (p : Hex.DensePoly E) (a b : Hex.Endpoint E)
    (qs : List (Hex.DensePoly E)) (condition : List Int)
    (agree : ∀ x ∈ rootValues p a b qs, read x = read' x) :
    roots read p a b qs condition = roots read' p a b qs condition := by
  have head := polynomial_congr p fun x member => agree x (List.mem_append_left _ member)
  have lower := endpoint_congr a fun x member =>
    agree x (List.mem_append_right _ (List.mem_append_left _ member))
  have upper := endpoint_congr b fun x member => agree x (List.mem_append_right _
    (List.mem_append_right _ (List.mem_append_left _ member)))
  have queries : qs.map (polynomial read) = qs.map (polynomial read') :=
    List.map_congr_left fun q member => polynomial_congr q fun x inside =>
      agree x (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨q, member, inside⟩))))
  unfold roots
  rw [head, lower, upper, queries]

variable {C : Type w} {D : Type z} [One E] [Add E] [Sub E] [Mul E] [NatCast E]
variable [DecidableEq C] [DecidableEq D]

/-- The root of the actual checked target descriptor realizes the original
descriptor's root condition at the interpreted coefficients. -/
theorem checkedDescriptor_root (read : E → K) (S : E → Prop) (closed : Closed read S)
    (contextMap : C → D) (sourceSign : E → Int) (context : C)
    (d : Descriptor E C sourceSign context)
    (data : DescriptorData read S sourceSign (fun x : K => (SignType.sign x : Int))
      d.raw d.evidence) :
    (checkedDescriptor read S closed contextMap sourceSign
        (fun x : K => (SignType.sign x : Int)) context d data).root
        (fun x : K => x) (fun _ => Iff.rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) ∈
      roots read d.raw.head d.raw.lower d.raw.upper d.raw.queries d.raw.signs := by
  let mapped := checkedDescriptor read S closed contextMap sourceSign
    (fun x : K => (SignType.sign x : Int)) context d data
  have raw : mapped.raw = descriptor read contextMap d.raw :=
    checkedDescriptor_raw read S closed contextMap sourceSign _ context d data
  have queries := descriptor_queries read S closed contextMap d.raw data.members data.head
  have spec := mapped.root_spec (fun y : K => y) (fun _ => Iff.rfl) rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [raw, queries] at spec
  rw [mem_roots]
  simpa only [descriptor] using spec

end Hex.RealClosure.Transport

namespace Hex.RealClosure.Tower

variable {registry : BaseContext.Registry}

/-- The source values read by a descriptor's root condition. -/
@[expose] def levelValues {source : Context registry}
    (d : SignDet.Descriptor source.Value Signature source.sign source.signature) :
    List source.Value :=
  Transport.rootValues d.raw.head d.raw.lower d.raw.upper d.raw.queries

/-- Every selected level of `suffix` is realized by `read` on `domain`: at each
level, the generator, read through the remaining embedding, lies in `domain`
and among the real roots of that level's interpreted descriptor with its Thom
signs. The level's coefficients lie in `domain` and are read by `read` through
the actual embedding of that level into the final context. -/
@[expose] noncomputable def Suffix.Bound {G : Type} [Field G] [DecidableEq G] [LinearOrder G]
    [IsStrictOrderedRing G] [IsRealClosed G] :
    {source : Context registry} → (suffix : Suffix source) → (suffix.context.Value → G) →
      (suffix.context.Value → Prop) → Prop
  | _, .nil, _, _ => True
  | source, .root d rest, read, domain =>
      domain (rest.embed (source.adjoin d).generator) ∧
      (∀ a ∈ levelValues d, domain (Suffix.embed (.root d rest) a)) ∧
      read (rest.embed (source.adjoin d).generator) ∈
        Transport.roots (fun a => read (Suffix.embed (.root d rest) a))
          d.raw.head d.raw.lower d.raw.upper d.raw.queries d.raw.signs ∧
      rest.Bound read domain

/-- Packing records at every selected level of a suffix, each over the
level's own source context and descriptor. -/
@[expose] def Suffix.Packings : {source : Context registry} → Suffix source → Type
  | _, .nil => PUnit
  | _, .root d rest => List (Sample.Packing d) × rest.Packings

/-- No packing records at any level. -/
@[expose] def Suffix.Packings.none : {source : Context registry} → (suffix : Suffix source) →
    suffix.Packings
  | _, .nil => PUnit.unit
  | _, .root _ rest => ([], Suffix.Packings.none rest)

open HexPolyTheory.Interpret in
/-- Every packing record of every level is realized at the level's generator:
reading the level's coefficients through the actual suffix embedding, the
record's coefficients lie in `domain`, its original polynomial evaluates at
the generator to the representative's value, and has the recorded sign. A
canonical-zero record therefore retains its original equation. -/
@[expose] noncomputable def Suffix.Packed {G : Type} [Field G] [DecidableEq G] [LinearOrder G] :
    {source : Context registry} → (suffix : Suffix source) → (suffix.context.Value → G) →
      (suffix.context.Value → Prop) → suffix.Packings → Prop
  | _, .nil, _, _, _ => True
  | source, .root d rest, read, domain, (entries, more) =>
      (∀ entry ∈ entries,
        let coefficient := fun a => read (Suffix.embed (.root d rest) a)
        let x := read (rest.embed (source.adjoin d).generator)
        (∀ a ∈ Transport.Inventory.coefficients entry.original ++
            Transport.Inventory.coefficients entry.representative,
          domain (Suffix.embed (.root d rest) a)) ∧
        (interpret (fun y : G => y) (fun _ => Iff.rfl)
            (Transport.polynomial coefficient entry.original)).eval x =
          (interpret (fun y : G => y) (fun _ => Iff.rfl)
            (Transport.polynomial coefficient entry.representative)).eval x ∧
        (SignType.sign ((interpret (fun y : G => y) (fun _ => Iff.rfl)
            (Transport.polynomial coefficient entry.original)).eval x) : Int) = entry.sign) ∧
      rest.Packed read domain more

namespace Model

variable {K G : Type}
variable [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]
variable [Field G] [LinearOrder G] [DecidableEq G] [IsStrictOrderedRing G] [IsRealClosed G]

/-- `extend_inventory`, additionally binding every selected level and every
packing record at it: the final reader realizes each level's descriptor at its
generator and each record's original equation and sign there, reading the
level's coefficients through the actual suffix embedding. -/
theorem extend_packed {source : Context registry} (model : Model source K)
    (suffix : Suffix source) (packings : suffix.Packings) (values : List suffix.context.Value) :
    ∃ inventory : List source.Value,
      ∀ interpretation : CoefficientMap model.field G,
        (∀ a ∈ inventory, model.domain interpretation a) →
        (∀ a ∈ inventory,
          (SignType.sign (model.read interpretation a) : Int) = source.sign a) →
        ∃ extended : CoefficientMap (model.extend suffix).field G,
          (∀ a ∈ values, (model.extend suffix).domain extended a ∧
            (SignType.sign ((model.extend suffix).read extended a) : Int) =
              suffix.context.sign a) ∧
          (∀ a : source.Value, model.domain interpretation a →
            (model.extend suffix).domain extended (suffix.embed a) ∧
              (model.extend suffix).read extended (suffix.embed a) =
                model.read interpretation a) ∧
          suffix.Bound ((model.extend suffix).read extended)
            ((model.extend suffix).domain extended) ∧
          suffix.Packed ((model.extend suffix).read extended)
            ((model.extend suffix).domain extended) packings := by
  induction suffix with
  | nil =>
    refine ⟨values, ?_⟩
    intro interpretation members signs
    exact ⟨interpretation, fun a member => ⟨members a member, signs a member⟩,
      fun a member => ⟨member, rfl⟩, trivial, trivial⟩
  | @root parent descriptor rest ih =>
    obtain ⟨entries, more⟩ := packings
    obtain ⟨inventory, realizeTail⟩ := ih (model.adjoin descriptor) more values
    obtain ⟨q, minimal, selected, built, realizeRoot⟩ :=
      model.adjoin_inventory (G := G) descriptor inventory
    refine ⟨adjoinCoefficients descriptor q inventory selected ++ (levelValues descriptor ++
      entries.flatMap Sample.Packing.inventory), ?_⟩
    intro interpretation members signs
    obtain ⟨data, middle, finite, coefficients, generatorMem, generator, -⟩ :=
      realizeRoot interpretation (fun a member => members a (List.mem_append_left _ member))
        (fun a member => signs a (List.mem_append_left _ member))
    obtain ⟨extended, finiteTail, oldTail, boundTail, packedTail⟩ := realizeTail middle
      (fun a member => (finite a member).1) (fun a member => (finite a member).2)
    have old : ∀ a : parent.Value, model.domain interpretation a →
        ((model.adjoin descriptor).extend rest).domain extended
            (rest.embed ((parent.adjoin descriptor).embed a)) ∧
          ((model.adjoin descriptor).extend rest).read extended
              (rest.embed ((parent.adjoin descriptor).embed a)) =
            model.read interpretation a := by
      intro a member
      have level := coefficients a member
      have middleMember := (model.adjoin descriptor).domain_iff middle _ |>.mpr level.1
      have tail := oldTail ((parent.adjoin descriptor).embed a) middleMember
      exact ⟨tail.1, tail.2.trans (by simpa only [read_apply] using level.2)⟩
    have top := oldTail (parent.adjoin descriptor).generator
      ((model.adjoin descriptor).domain_iff middle _ |>.mpr generatorMem)
    have levelMem : ∀ a ∈ levelValues descriptor, model.domain interpretation a :=
      fun a member => members a (List.mem_append_right _ (List.mem_append_left _ member))
    have selectedRoot := Transport.checkedDescriptor_root _ _ (model.closed interpretation) id _ _
      descriptor data
    refine ⟨extended, finiteTail, old, ⟨top.1,
      fun a member => (old a (levelMem a member)).1, ?_, boundTail⟩, ⟨?_, packedTail⟩⟩
    · change ((model.adjoin descriptor).extend rest).read extended
          (rest.embed (parent.adjoin descriptor).generator) ∈
        Transport.roots (fun a => ((model.adjoin descriptor).extend rest).read extended
            (rest.embed ((parent.adjoin descriptor).embed a)))
          descriptor.raw.head descriptor.raw.lower descriptor.raw.upper descriptor.raw.queries
          descriptor.raw.signs
      rw [top.2, read_apply, generator, Transport.roots_congr (read' := model.read interpretation) _ _ _ _ _ fun a member =>
          (old a (levelMem a member)).2]
      exact selectedRoot
    · intro entry member
      have entryMem : ∀ a ∈ entry.inventory, model.domain interpretation a ∧
          (SignType.sign (model.read interpretation a) : Int) = parent.sign a := fun a inside =>
        have total : a ∈ adjoinCoefficients descriptor q inventory selected ++
            (levelValues descriptor ++ entries.flatMap Sample.Packing.inventory) :=
          List.mem_append_right _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨entry, member, inside⟩))
        ⟨members a total, signs a total⟩
      have agreement := model.inventory_agreement interpretation entry.inventory
        (fun a inside => (entryMem a inside).1) (fun a inside => (entryMem a inside).2)
      obtain ⟨equal, signed⟩ := entry.realized (model.closed interpretation) agreement selectedRoot
      have stored : ∀ a ∈ Transport.Inventory.coefficients entry.original ++
          Transport.Inventory.coefficients entry.representative,
          model.domain interpretation a := fun a inside =>
        (entryMem a (List.mem_append_right _ inside)).1
      have congr : ∀ p : parent.Poly, (∀ a ∈ Transport.Inventory.coefficients p,
          model.domain interpretation a) →
          Transport.polynomial (fun a => ((model.adjoin descriptor).extend rest).read extended
            (rest.embed ((parent.adjoin descriptor).embed a))) p =
          Transport.polynomial (model.read interpretation) p := fun p inside =>
        Transport.polynomial_congr p fun a mem => (old a (inside a mem)).2
      refine ⟨fun a inside => (old a (stored a inside)).1, ?_⟩
      change (HexPolyTheory.Interpret.interpret (fun y : G => y) (fun _ => Iff.rfl)
            (Transport.polynomial (fun a => ((model.adjoin descriptor).extend rest).read extended
              (rest.embed ((parent.adjoin descriptor).embed a))) entry.original)).eval
            (((model.adjoin descriptor).extend rest).read extended
              (rest.embed (parent.adjoin descriptor).generator)) =
          (HexPolyTheory.Interpret.interpret (fun y : G => y) (fun _ => Iff.rfl)
            (Transport.polynomial (fun a => ((model.adjoin descriptor).extend rest).read extended
              (rest.embed ((parent.adjoin descriptor).embed a))) entry.representative)).eval
            (((model.adjoin descriptor).extend rest).read extended
              (rest.embed (parent.adjoin descriptor).generator)) ∧
        (SignType.sign ((HexPolyTheory.Interpret.interpret (fun y : G => y) (fun _ => Iff.rfl)
            (Transport.polynomial (fun a => ((model.adjoin descriptor).extend rest).read extended
              (rest.embed ((parent.adjoin descriptor).embed a))) entry.original)).eval
            (((model.adjoin descriptor).extend rest).read extended
              (rest.embed (parent.adjoin descriptor).generator))) : Int) = entry.sign
      rw [top.2, read_apply, generator, congr _ fun a inside => stored a (List.mem_append_left _ inside),
        congr _ fun a inside => stored a (List.mem_append_right _ inside)]
      exact ⟨equal, signed⟩

end Model
end Hex.RealClosure.Tower

namespace Hex.RealClosure.Tower.Model

variable {registry : BaseContext.Registry} {K G : Type}
variable [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]
variable [Field G] [LinearOrder G] [DecidableEq G] [IsStrictOrderedRing G] [IsRealClosed G]

/-- Every finite family at the end of a validated algebraic suffix has a
finite inventory in its original native context. Interpreting that inventory
with the correct signs extends the partial interpretation through the actual
selected roots and retains every previously interpreted coefficient exactly.
The inventory is chosen before the coefficient interpretation. -/
theorem extend_inventory {source : Context registry} (model : Model source K)
    (suffix : Suffix source) (values : List suffix.context.Value) :
    ∃ inventory : List source.Value,
      ∀ interpretation : CoefficientMap model.field G,
        (∀ a ∈ inventory, model.domain interpretation a) →
        (∀ a ∈ inventory,
          (SignType.sign (model.read interpretation a) : Int) = source.sign a) →
        ∃ extended : CoefficientMap (model.extend suffix).field G,
          (∀ a ∈ values, (model.extend suffix).domain extended a ∧
            (SignType.sign ((model.extend suffix).read extended a) : Int) =
              suffix.context.sign a) ∧
          (∀ a : source.Value, model.domain interpretation a →
            (model.extend suffix).domain extended (suffix.embed a) ∧
              (model.extend suffix).read extended (suffix.embed a) =
                model.read interpretation a) := by
  obtain ⟨inventory, realize⟩ := model.extend_packed (G := G) suffix (.none suffix) values
  refine ⟨inventory, fun interpretation members signs => ?_⟩
  obtain ⟨extended, finite, old, -, -⟩ := realize interpretation members signs
  exact ⟨extended, finite, old⟩

end Hex.RealClosure.Tower.Model

/-- info: 'Hex.RealClosure.Tower.Model.extend_inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Model.extend_inventory

/-- info: 'Hex.RealClosure.Transport.roots_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.roots_congr

/-- info: 'Hex.RealClosure.Transport.checkedDescriptor_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.checkedDescriptor_root



/-- info: 'Hex.RealClosure.Tower.Model.extend_packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Model.extend_packed
