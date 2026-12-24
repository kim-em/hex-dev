/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.TransportInventory
public import HexRealClosureTheory.TransportSample
public import HexRealClosure.TowerPolynomial
public import HexRealClosure.TowerCatalog
public import HexRealClosure.Packing

/-!
Frozen selected-root replays over one native context and their realization
under any closed coefficient reader agreeing on the reached inventory.
-/

public section

namespace Hex.RealClosure.Tower
open Hex.SignDet

variable {registry : BaseContext.Registry}
variable {G : Type} [Field G] [LinearOrder G] [DecidableEq G] [IsStrictOrderedRing G]
  [IsRealClosed G]

namespace Sample

/-- An ordered field element has integer sign zero exactly when it is zero. -/
theorem signCast_eq_zero {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) : ((SignType.sign x : Int)) = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply sign_eq_zero_iff.mp
    cases hs : SignType.sign x <;> simp_all
  · rintro rfl
    simp

/-- A frozen selected-root replay over `parent`: a checked descriptor with
checked joint signs for further queries. -/
structure Frozen (parent : Context registry) where
  /-- The checked descriptor of the selected root. -/
  descriptor : Descriptor parent.Value Signature parent.sign parent.signature
  /-- The further query polynomials whose signs at the root are recorded. -/
  queries : List parent.Poly
  /-- The checked joint signs of `queries` at the descriptor's root. -/
  signs : SelectedSigns descriptor queries

/-- The frozen replay's sign condition holds at exactly one real root of the
interpreted head in the interpreted interval. The condition is the descriptor's
signs on its mapped derivative queries followed by the recorded query signs.
For a closed reader, `Transport.descriptor_queries` identifies the mapped
derivative queries with derivatives of the interpreted head. -/
@[expose] noncomputable def Frozen.Realized {parent : Context registry} (replay : Frozen parent)
    (read : parent.Value → G) : Prop :=
  ∃! x, x ∈ Transport.roots read replay.descriptor.raw.head replay.descriptor.raw.lower
    replay.descriptor.raw.upper (replay.descriptor.raw.queries ++ replay.queries)
    (replay.descriptor.raw.signs ++ replay.signs.values.toList)

/-- Every coefficient reached by the frozen joint replay, then by the
descriptor's own retained replay. -/
@[expose] def Frozen.inventory {parent : Context registry} (replay : Frozen parent) :
    List parent.Value :=
  Transport.Inventory.replay replay.descriptor.raw.head replay.descriptor.raw.lower
      replay.descriptor.raw.upper (replay.descriptor.raw.queries ++ replay.queries)
      replay.signs.evidence ++
    Transport.Inventory.replay replay.descriptor.raw.head replay.descriptor.raw.lower
      replay.descriptor.raw.upper replay.descriptor.raw.queries replay.descriptor.evidence

/-- If `domain` contains `0`, `1` and every natural-number cast, is closed under addition,
subtraction and multiplication, and `read` preserves these constants, casts and operations on
`domain` (`closed`), and every entry of `replay.inventory` belongs to `domain`, has its native sign
under `read` and is read as zero exactly when it is zero (`agreement`), then `read` realizes the
frozen replay: exactly one root in the real closed field `G` of the interpreted head in the
interpreted interval has the descriptor's signs on its interpreted queries followed by the recorded
signs of `replay.queries`. -/
theorem Frozen.realized {parent : Context registry} (replay : Frozen parent)
    {read : parent.Value → G} {domain : parent.Value → Prop}
    (closed : Transport.Closed read domain)
    (agreement : Transport.Inventory.Agreement read domain parent.sign
      (fun x : G => (SignType.sign x : Int)) replay.inventory) :
    replay.Realized read := by
  classical
  obtain ⟨accepted, rows⟩ := replay.signs.check_eq
  have row : (replay.descriptor.raw.signs ++ replay.signs.values.toList, 1) ∈
      (replay.signs.evidence.table accepted).rows.toList := by
    have member := List.mem_singleton_self
      (replay.descriptor.raw.signs ++ replay.signs.values.toList, (1 : Nat))
    rw [← rows] at member
    exact (List.mem_filter.mp member).1
  exact Transport.unique_root read domain closed parent.sign parent.signature _ _ _ _
    replay.signs.evidence
    (Transport.Inventory.replay_data closed _ _ _ _ replay.signs.evidence
      (agreement.mono fun _ inside => List.mem_append_left _ inside)) accepted _
    (SignTable.count_mem _ row)

/-- Obligations reached by an accepted run in one context: values whose native
signs it consulted, and the frozen selected-sign replays it accepted. -/
structure Obligations (parent : Context registry) where
  /-- The values whose native signs the run consulted; empty by default. -/
  guards : List parent.Value := []
  /-- The frozen selected-sign replays the run accepted; empty by default. -/
  replays : List (Frozen parent) := []

/-- The guards followed by every coefficient reached by the replays. -/
@[expose] def Obligations.inventory {parent : Context registry} (obligations : Obligations parent) :
    List parent.Value :=
  obligations.guards ++ obligations.replays.flatMap Frozen.inventory

/-- A reader satisfies the obligations: it agrees with the native signs and
zero tests on their inventory and realizes every replay. -/
@[expose] noncomputable def Obligations.Satisfied {parent : Context registry}
    (obligations : Obligations parent) (read : parent.Value → G) (domain : parent.Value → Prop) :
    Prop :=
  Transport.Inventory.Agreement read domain parent.sign (fun x : G => (SignType.sign x : Int))
      obligations.inventory ∧
    ∀ replay ∈ obligations.replays, replay.Realized read

/-- Agreement on the inventory of closed reader satisfies the obligations. -/
theorem Obligations.satisfied {parent : Context registry} (obligations : Obligations parent)
    {read : parent.Value → G} {domain : parent.Value → Prop}
    (closed : Transport.Closed read domain)
    (agreement : Transport.Inventory.Agreement read domain parent.sign
      (fun x : G => (SignType.sign x : Int)) obligations.inventory) :
    obligations.Satisfied read domain :=
  ⟨agreement, fun replay member => replay.realized closed (agreement.mono fun _ inside =>
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨replay, member, inside⟩))⟩

/-- A checked descriptor's root condition: exactly one real root of the
interpreted head in the interpreted interval has the recorded signs on the
mapped derivative queries. -/
@[expose] noncomputable def DescriptorRealized {parent : Context registry}
    (d : Descriptor parent.Value Signature parent.sign parent.signature)
    (read : parent.Value → G) : Prop :=
  ∃! x, x ∈ Transport.roots read d.raw.head d.raw.lower d.raw.upper d.raw.queries d.raw.signs

/-- Every coefficient reached by a descriptor's retained replay. -/
@[expose] def descriptorInventory {parent : Context registry}
    (d : Descriptor parent.Value Signature parent.sign parent.signature) : List parent.Value :=
  Transport.Inventory.replay d.raw.head d.raw.lower d.raw.upper d.raw.queries d.evidence

/-- If `domain` contains `0`, `1` and every natural-number cast, is closed under addition,
subtraction and multiplication, and `read` preserves these constants, casts and operations on
`domain` (`closed`), and every entry of `descriptorInventory d` belongs to `domain`, has its native
sign under `read` and is read as zero exactly when it is zero (`agreement`), then `read` realizes
the checked descriptor `d`: exactly one root in the real closed field `G` of the interpreted head in
the interpreted interval has the descriptor's signs on its interpreted queries. -/
theorem descriptor_realized {parent : Context registry}
    (d : Descriptor parent.Value Signature parent.sign parent.signature)
    {read : parent.Value → G} {domain : parent.Value → Prop}
    (closed : Transport.Closed read domain)
    (agreement : Transport.Inventory.Agreement read domain parent.sign
      (fun x : G => (SignType.sign x : Int)) (descriptorInventory d)) :
    DescriptorRealized d read := by
  classical
  obtain ⟨-, -, accepted, one⟩ := RawDescriptor.check_iff.mp d.accepted
  exact Transport.unique_root read domain closed parent.sign parent.signature _ _ _ _ d.evidence
    (Transport.Inventory.replay_data closed _ _ _ _ d.evidence agreement) accepted _ one


/-- A packing record at the level adjoining `descriptor`: an original
polynomial, a representative, and a checked joint replay at the descriptor's
root recording the representative's sign and the zero difference between the
original and the representative. The record certifies only these root facts;
`Packing.ofAlgebraic` builds it from a kernel-assembly record, whose
representative is the actual native reduction. A canonical-zero packing has
sign `0`, so its record retains the original equation. -/
structure Packing {source : Context registry}
    (descriptor : Descriptor source.Value Signature source.sign source.signature) where
  /-- The original polynomial. -/
  original : source.Poly
  /-- The representative polynomial standing for `original` at the descriptor's root. -/
  representative : source.Poly
  /-- The recorded sign of the representative at the descriptor's root. -/
  sign : Int
  /-- The checked joint signs of `representative` and `original - representative` at the
descriptor's root. -/
  signs : SelectedSigns descriptor [representative, original - representative]
  /-- The joint signs are `sign` for the representative and `0` for the difference. -/
  observed : signs.values.toList = [sign, 0]

/-- The packing record's joint replay as a frozen replay. -/
@[expose] def Packing.frozen {source : Context registry}
    {descriptor : Descriptor source.Value Signature source.sign source.signature}
    (entry : Packing descriptor) : Frozen source :=
  ⟨descriptor, [entry.representative, entry.original - entry.representative], entry.signs⟩

/-- Every coefficient a packing record's realization reads: its joint and
descriptor replays, and the original and representative coefficients. -/
@[expose] def Packing.inventory {source : Context registry}
    {descriptor : Descriptor source.Value Signature source.sign source.signature}
    (entry : Packing descriptor) : List source.Value :=
  entry.frozen.inventory ++
    (Transport.Inventory.coefficients entry.original ++
      Transport.Inventory.coefficients entry.representative)

open HexPolyTheory.Interpret in
/-- A packing record's equation at a point `x`: reading coefficients with
`read`, the original polynomial evaluates at `x` to the representative, with
the recorded sign. -/
@[expose] noncomputable def Packing.Equation {source : Context registry}
    {descriptor : Descriptor source.Value Signature source.sign source.signature}
    (entry : Packing descriptor) (read : source.Value → G) (x : G) : Prop :=
  (interpret (fun y : G => y) (fun _ => Iff.rfl)
      (Transport.polynomial read entry.original)).eval x =
    (interpret (fun y : G => y) (fun _ => Iff.rfl)
      (Transport.polynomial read entry.representative)).eval x ∧
  (SignType.sign ((interpret (fun y : G => y) (fun _ => Iff.rfl)
      (Transport.polynomial read entry.original)).eval x) : Int) = entry.sign

open HexPolyTheory.Interpret in
/-- At any root of the descriptor's interpreted condition, a closed reader
agreeing on the record's inventory reads the original polynomial as the
representative, with the recorded sign. For a canonical-zero packing the
original polynomial vanishes there. -/
theorem Packing.realized {source : Context registry}
    {descriptor : Descriptor source.Value Signature source.sign source.signature}
    (entry : Packing descriptor) {read : source.Value → G} {domain : source.Value → Prop}
    (closed : Transport.Closed read domain)
    (agreement : Transport.Inventory.Agreement read domain source.sign
      (fun x : G => (SignType.sign x : Int)) entry.inventory)
    {x : G} (root : x ∈ Transport.roots read descriptor.raw.head descriptor.raw.lower
      descriptor.raw.upper descriptor.raw.queries descriptor.raw.signs) :
    (interpret (fun y : G => y) (fun _ => Iff.rfl)
        (Transport.polynomial read entry.original)).eval x =
      (interpret (fun y : G => y) (fun _ => Iff.rfl)
        (Transport.polynomial read entry.representative)).eval x ∧
    (SignType.sign ((interpret (fun y : G => y) (fun _ => Iff.rfl)
        (Transport.polynomial read entry.original)).eval x) : Int) = entry.sign := by
  classical
  have joint := entry.frozen.realized closed
    (agreement.mono fun _ inside => List.mem_append_left _ inside)
  have unique := descriptor_realized descriptor closed
    (agreement.mono fun _ inside => List.mem_append_left _ (List.mem_append_right _ inside))
  obtain ⟨z, member, -⟩ := joint
  change z ∈ Transport.roots read descriptor.raw.head descriptor.raw.lower descriptor.raw.upper
    (descriptor.raw.queries ++ [entry.representative, entry.original - entry.representative])
    (descriptor.raw.signs ++ entry.signs.values.toList) at member
  rw [entry.observed, Transport.mem_roots] at member
  obtain ⟨inside, signs⟩ := member
  simp only [List.map_append, signsAt, List.map_cons, List.map_nil] at signs
  obtain ⟨front, back⟩ := List.append_inj' signs (by simp)
  have same : z = x := by
    apply unique.unique _ root
    rw [Transport.mem_roots]
    exact ⟨inside, by simpa only [signsAt] using front⟩
  subst same
  simp only [List.cons.injEq, and_true] at back
  obtain ⟨representative, difference⟩ := back
  have coefficient : ∀ p : source.Poly, ∀ i, (∀ a ∈ Transport.Inventory.coefficients p,
      domain a) → domain (p.coeff i) := fun p i inside =>
    closed.coefficient read domain p
      (fun j bound => inside _ (Transport.Inventory.coefficient_mem p j bound)) i
  have originalMem : ∀ i, domain (entry.original.coeff i) := fun i =>
    coefficient _ i fun a inside => (agreement a (List.mem_append_right _
      (List.mem_append_left _ inside))).1
  have representativeMem : ∀ i, domain (entry.representative.coeff i) := fun i =>
    coefficient _ i fun a inside => (agreement a (List.mem_append_right _
      (List.mem_append_right _ inside))).1
  have sub := Transport.Ring.polynomial_sub read closed.read_zero entry.original
    entry.representative fun i _ =>
      closed.read_sub _ _ (originalMem i) (representativeMem i)
  rw [sub, interpret_sub (fun y : G => y) (fun _ => Iff.rfl) (fun _ _ => rfl),
    Polynomial.eval_sub] at difference
  have equal := sub_eq_zero.mp ((signCast_eq_zero _).mp difference)
  exact ⟨equal, equal ▸ representative⟩

section
variable {E : Type} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Neg E] [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
variable {sign : E → Int} {clean : E → Bool} {codec : ValueCodec E} {binding : Signature}

/-- Reindex checked joint signs along equality of their descriptors. -/
private def castSigns {d d' : Descriptor E Signature sign binding} (h : d' = d)
    {qs : List (DensePoly E)} (signs : SelectedSigns d' qs) : SelectedSigns d qs := h ▸ signs

omit [Neg E] [Inv E] [Div E] in
private theorem castSigns_values {d d' : Descriptor E Signature sign binding} (h : d' = d)
    {qs : List (DensePoly E)} (signs : SelectedSigns d' qs) :
    (castSigns h signs).values = signs.values := by
  cases h
  rfl

/-- The tower-level packing record of a kernel-assembly packing at the native
level adjoining `descriptor`, including a canonical-zero packing. It retains the
assembly record's original polynomial, representative, cached sign and joint
replay. -/
def Packing.ofAlgebraic (chain : Chain registry E sign clean codec binding)
    (descriptor : Descriptor E Signature sign binding)
    (entry : Algebraic.Packing (Algebraic.Context.adjoin descriptor clean)) :
    Packing (source := .pack chain) descriptor where
  original := entry.original
  representative := entry.representative
  sign := entry.sign
  signs := castSigns (Algebraic.Context.root_adjoin descriptor clean) entry.signs
  observed := (congrArg Vector.toList (castSigns_values _ entry.signs)).trans entry.observed

/-- The converted record retains the assembly record's data literally. -/
theorem Packing.ofAlgebraic_original (chain : Chain registry E sign clean codec binding)
    (descriptor : Descriptor E Signature sign binding)
    (entry : Algebraic.Packing (Algebraic.Context.adjoin descriptor clean)) :
    (Packing.ofAlgebraic chain descriptor entry).original = entry.original ∧
      (Packing.ofAlgebraic chain descriptor entry).representative = entry.representative ∧
      (Packing.ofAlgebraic chain descriptor entry).sign = entry.sign :=
  ⟨rfl, rfl, rfl⟩

end

end Sample
end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Sample.Frozen.realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.Frozen.realized

/-- info: 'Hex.RealClosure.Tower.Sample.descriptor_realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.descriptor_realized

/-- info: 'Hex.RealClosure.Tower.Sample.Packing.realized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Sample.Packing.realized
