/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.TransportDescriptor
public import HexSignDetTheory.SelectedRoot

public section

/-!
# Transporting selected-sign evidence

Selected-sign evidence records the signs of additional query polynomials at the root selected by
a descriptor, checked by a joint replay over the head's derivatives and the additional queries.
`selected_check` shows that this check is still accepted after coefficient interpretation, and
`selected` transports the evidence to the checked target descriptor `checkedDescriptor`, with
`selected_values` and `selected_evidence` identifying its sign vector and replay.
`selected_signs` shows that, in a real closed field, every recorded sign holds at the root of
the target descriptor.

The `Finite` versions assume the reached arithmetic obligations, survival of the leading
coefficient and replay data relating source and target signs. The closed-domain `selected_check`
assumes a `Closed` domain, membership of the head coefficients, survival of the leading
coefficient, joint `ReplayData` and an accepted source check. The closed-domain constructor and
sign theorems take a `DescriptorData`, which holds the descriptor replay data, head membership
and leading-coefficient survival, together with the joint replay data as a separate argument.
-/

namespace Hex.RealClosure.Transport

open Hex.SignDet

variable {E : Type u} {K : Type v} {C : Type w} {D : Type z}
variable [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] [Mul E] [NatCast E]
variable [CommRing K] [DecidableEq K] [DecidableEq C] [DecidableEq D]

namespace Finite

/-- The complete selected-sign check transports the joint derivative and
additional-query replay, preserving the exact singleton row after filtering. -/
theorem selected_check (read : E → K) (zero : read 0 = 0) (unit : read 1 = 1)
    (contextMap : C → D) (sourceSign : E → Int) (targetSign : K → Int) (context : C)
    (raw : RawDescriptor E C) (qs : List (Hex.DensePoly E)) (values : Vector Int qs.length)
    (evidence : Replay E C) (derivatives : DerivativeData read raw.head raw.head.natDegree)
    (head : Leading read raw.head)
    (data : ReplayData read sourceSign targetSign raw.head raw.lower raw.upper
      (raw.queries ++ qs) evidence)
    (accepted : raw.checkSigns sourceSign context qs values evidence = true) :
    (descriptor read contextMap raw).checkSigns targetSign (contextMap context)
      (qs.map (polynomial read))
      ⟨values.toArray, by simpa only [List.length_map] using values.size_toArray⟩
      (replay read contextMap evidence) = true := by
  obtain ⟨shape, binding, checked, row⟩ := RawDescriptor.checkSigns_eq.mp accepted
  apply RawDescriptor.checkSigns_eq.mpr
  refine ⟨(descriptor_wellFormed read zero contextMap raw head).trans shape,
    congrArg contextMap binding, ?_, ?_⟩
  · rw [descriptor_queries read zero contextMap raw derivatives head, ← List.map_append]
    exact replay_check read zero unit contextMap sourceSign targetSign context
      raw.head raw.lower raw.upper (raw.queries ++ qs) evidence data checked
  · rw [descriptor_queries read zero contextMap raw derivatives head, List.length_map, replay_node]
    exact row

/-- Transport checked selected-sign evidence to the actual validated target
descriptor, retaining the original sign vector and complete joint replay. -/
@[expose] def selected (read : E → K) (zero : read 0 = 0) (unit : read 1 = 1)
    (contextMap : C → D) (sourceSign : E → Int) (targetSign : K → Int) (context : C)
    (d : Descriptor E C sourceSign context)
    (descriptorData : DescriptorData read sourceSign targetSign d.raw d.evidence)
    (qs : List (Hex.DensePoly E)) (s : SelectedSigns d qs)
    (data : ReplayData read sourceSign targetSign d.raw.head d.raw.lower d.raw.upper
      (d.raw.queries ++ qs) s.evidence) :
    SelectedSigns (checkedDescriptor read zero unit contextMap sourceSign targetSign context d descriptorData)
      (qs.map (polynomial read)) :=
  { values := ⟨s.values.toArray, by simpa only [List.length_map] using s.values.size_toArray⟩
    evidence := replay read contextMap s.evidence
    accepted := by
      rw [Descriptor.checkSigns, checkedDescriptor_raw]
      exact selected_check read zero unit contextMap sourceSign targetSign context d.raw qs s.values
        s.evidence descriptorData.derivatives descriptorData.head data s.accepted }

/-- The selected-sign vector is retained literally after its length transport. -/
theorem selected_values (read : E → K) (zero : read 0 = 0) (unit : read 1 = 1)
    (contextMap : C → D) (sourceSign : E → Int) (targetSign : K → Int) (context : C)
    (d : Descriptor E C sourceSign context)
    (descriptorData : DescriptorData read sourceSign targetSign d.raw d.evidence)
    (qs : List (Hex.DensePoly E)) (s : SelectedSigns d qs)
    (data : ReplayData read sourceSign targetSign d.raw.head d.raw.lower d.raw.upper
      (d.raw.queries ++ qs) s.evidence) :
    (selected read zero unit contextMap sourceSign targetSign context d descriptorData qs s data).values.toList =
      s.values.toList := rfl

/-- The selected-sign evidence is the full literal mapped joint replay. -/
theorem selected_evidence (read : E → K) (zero : read 0 = 0) (unit : read 1 = 1)
    (contextMap : C → D) (sourceSign : E → Int) (targetSign : K → Int) (context : C)
    (d : Descriptor E C sourceSign context)
    (descriptorData : DescriptorData read sourceSign targetSign d.raw d.evidence)
    (qs : List (Hex.DensePoly E)) (s : SelectedSigns d qs)
    (data : ReplayData read sourceSign targetSign d.raw.head d.raw.lower d.raw.upper
      (d.raw.queries ++ qs) s.evidence) :
    (selected read zero unit contextMap sourceSign targetSign context d descriptorData qs s data).evidence =
      replay read contextMap s.evidence := rfl

end Finite

/-- The complete selected-sign check transports the joint derivative and
additional-query replay, preserving the exact singleton row after filtering. -/
theorem selected_check (read : E → K) (S : E → Prop) (closed : Closed read S)
    (contextMap : C → D) (sourceSign : E → Int) (targetSign : K → Int) (context : C)
    (raw : RawDescriptor E C) (qs : List (Hex.DensePoly E)) (values : Vector Int qs.length)
    (evidence : Replay E C) (members : ∀ i < raw.head.size, S (raw.head.coeff i))
    (head : Leading read raw.head)
    (data : ReplayData read S sourceSign targetSign raw.head raw.lower raw.upper
      (raw.queries ++ qs) evidence)
    (accepted : raw.checkSigns sourceSign context qs values evidence = true) :
    (descriptor read contextMap raw).checkSigns targetSign (contextMap context)
      (qs.map (polynomial read))
      ⟨values.toArray, by simpa only [List.length_map] using values.size_toArray⟩
      (replay read contextMap evidence) = true := by
  exact Finite.selected_check read closed.read_zero closed.read_one contextMap sourceSign targetSign context
    raw qs values evidence (Finite.DerivativeData.of_closed read S closed raw.head raw.head.natDegree members)
    head (Finite.ReplayData.of_closed read S closed sourceSign targetSign raw.head raw.lower raw.upper
      (raw.queries ++ qs) evidence data) accepted

/-- Transport checked selected-sign evidence to the actual validated target
descriptor, retaining the original sign vector and complete joint replay. -/
@[expose] def selected (read : E → K) (S : E → Prop) (closed : Closed read S)
    (contextMap : C → D) (sourceSign : E → Int) (targetSign : K → Int) (context : C)
    (d : Descriptor E C sourceSign context)
    (descriptorData : DescriptorData read S sourceSign targetSign d.raw d.evidence)
    (qs : List (Hex.DensePoly E)) (s : SelectedSigns d qs)
    (data : ReplayData read S sourceSign targetSign d.raw.head d.raw.lower d.raw.upper
      (d.raw.queries ++ qs) s.evidence) :
    SelectedSigns (checkedDescriptor read S closed contextMap sourceSign targetSign context d descriptorData)
      (qs.map (polynomial read)) :=
  Finite.selected read closed.read_zero closed.read_one contextMap sourceSign targetSign context d
    (Finite.DescriptorData.of_closed read S closed sourceSign targetSign d.raw d.evidence descriptorData) qs s
    (Finite.ReplayData.of_closed read S closed sourceSign targetSign d.raw.head d.raw.lower d.raw.upper
      (d.raw.queries ++ qs) s.evidence data)

/-- The selected-sign vector is retained literally after its length transport. -/
theorem selected_values (read : E → K) (S : E → Prop) (closed : Closed read S)
    (contextMap : C → D) (sourceSign : E → Int) (targetSign : K → Int) (context : C)
    (d : Descriptor E C sourceSign context)
    (descriptorData : DescriptorData read S sourceSign targetSign d.raw d.evidence)
    (qs : List (Hex.DensePoly E)) (s : SelectedSigns d qs)
    (data : ReplayData read S sourceSign targetSign d.raw.head d.raw.lower d.raw.upper
      (d.raw.queries ++ qs) s.evidence) :
    (selected read S closed contextMap sourceSign targetSign context d descriptorData qs s data).values.toList =
      s.values.toList := rfl

/-- The selected-sign evidence is the full literal mapped joint replay. -/
theorem selected_evidence (read : E → K) (S : E → Prop) (closed : Closed read S)
    (contextMap : C → D) (sourceSign : E → Int) (targetSign : K → Int) (context : C)
    (d : Descriptor E C sourceSign context)
    (descriptorData : DescriptorData read S sourceSign targetSign d.raw d.evidence)
    (qs : List (Hex.DensePoly E)) (s : SelectedSigns d qs)
    (data : ReplayData read S sourceSign targetSign d.raw.head d.raw.lower d.raw.upper
      (d.raw.queries ++ qs) s.evidence) :
    (selected read S closed contextMap sourceSign targetSign context d descriptorData qs s data).evidence =
      replay read contextMap s.evidence := rfl

end Hex.RealClosure.Transport

namespace Hex.RealClosure.Transport

open Hex.SignDet

variable {E : Type u} {K : Type v} {C : Type w} {D : Type z}
variable [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] [Mul E] [NatCast E]
variable [Field K] [DecidableEq K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
variable [DecidableEq C] [DecidableEq D]

namespace Finite

/-- Every original selected sign holds at the root of the actual checked
target descriptor, whose derivative queries come from its interpreted head. -/
theorem selected_signs (read : E → K) (zero : read 0 = 0) (unit : read 1 = 1)
    (contextMap : C → D) (sourceSign : E → Int) (context : C)
    (d : Descriptor E C sourceSign context)
    (descriptorData : DescriptorData read sourceSign (fun x : K => (SignType.sign x : Int))
      d.raw d.evidence)
    (qs : List (Hex.DensePoly E)) (s : SelectedSigns d qs)
    (data : ReplayData read sourceSign (fun x : K => (SignType.sign x : Int))
      d.raw.head d.raw.lower d.raw.upper (d.raw.queries ++ qs) s.evidence) :
    signsAt (fun x : K => x) (fun _ => Iff.rfl) (qs.map (polynomial read))
      ((checkedDescriptor read zero unit contextMap sourceSign
        (fun x : K => (SignType.sign x : Int)) context d descriptorData).root
        (fun x : K => x) (fun _ => Iff.rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)) = s.values.toList := by
  have signs := (selected read zero unit contextMap sourceSign
    (fun x : K => (SignType.sign x : Int)) context d descriptorData qs s data).values_at_root
      (fun x : K => x) (fun _ => Iff.rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
  exact signs.symm.trans (selected_values read zero unit contextMap sourceSign
    (fun x : K => (SignType.sign x : Int)) context d descriptorData qs s data)

end Finite

/-- Every original selected sign holds at the root of the actual checked
target descriptor, whose derivative queries come from its interpreted head. -/
theorem selected_signs (read : E → K) (S : E → Prop) (closed : Closed read S)
    (contextMap : C → D) (sourceSign : E → Int) (context : C)
    (d : Descriptor E C sourceSign context)
    (descriptorData : DescriptorData read S sourceSign (fun x : K => (SignType.sign x : Int))
      d.raw d.evidence)
    (qs : List (Hex.DensePoly E)) (s : SelectedSigns d qs)
    (data : ReplayData read S sourceSign (fun x : K => (SignType.sign x : Int))
      d.raw.head d.raw.lower d.raw.upper (d.raw.queries ++ qs) s.evidence) :
    signsAt (fun x : K => x) (fun _ => Iff.rfl) (qs.map (polynomial read))
      ((checkedDescriptor read S closed contextMap sourceSign
        (fun x : K => (SignType.sign x : Int)) context d descriptorData).root
        (fun x : K => x) (fun _ => Iff.rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)) = s.values.toList := by
  exact Finite.selected_signs read closed.read_zero closed.read_one contextMap sourceSign context d
    (Finite.DescriptorData.of_closed read S closed sourceSign _ d.raw d.evidence descriptorData) qs s
    (Finite.ReplayData.of_closed read S closed sourceSign _ d.raw.head d.raw.lower d.raw.upper
      (d.raw.queries ++ qs) s.evidence data)

end Hex.RealClosure.Transport

/-- info: 'Hex.RealClosure.Transport.selected_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.selected_check

/-- info: 'Hex.RealClosure.Transport.selected_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.selected_values

/-- info: 'Hex.RealClosure.Transport.selected_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.selected_evidence

/-- info: 'Hex.RealClosure.Transport.selected_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.selected_signs

/-- info: 'Hex.RealClosure.Transport.Finite.selected_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.Finite.selected_check

/-- info: 'Hex.RealClosure.Transport.Finite.selected_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.Finite.selected_values

/-- info: 'Hex.RealClosure.Transport.Finite.selected_evidence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.Finite.selected_evidence

/-- info: 'Hex.RealClosure.Transport.Finite.selected_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.Finite.selected_signs
