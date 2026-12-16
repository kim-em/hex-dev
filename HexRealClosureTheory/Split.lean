/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TowerSplit
public import HexRealClosureTheory.Algebraic
public import HexRealClosureTheory.Presentation
public import HexRealClosureTheory.LiveRequest
public import HexSignDetTheory.ThomReencoding

public section

/-!
Correctness of persisted splitting. For an operand that is nonzero at the
selected root, the complementary factor of the defining polynomial defines a
valid root domain containing the selected root, so `Split.build?` succeeds
whenever the cofactor's degree is also strictly smaller than the defining
polynomial's, that is, whenever the gcd is nonconstant.
Every successful split preserves the interpretation of each transported value,
polynomial and root descriptor, and transported inverses are inverses in the
new context.
-/

namespace Hex.RealClosure.Algebraic.Element

open HexPolyTheory HexPolyTheory.Interpret HexRealRootsTheory

variable {E : Type u} {K : Type v} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Neg E] [Sub E] [Mul E] [Inv E] [Div E] [NatCast E]
variable [Field K] [DecidableEq K]
variable (f : E → K) (hz : ∀ a, f a = 0 ↔ a = 0)
variable (h1 : f 1 = 1) (hs : ∀ a b, f (a - b) = f a - f b)
variable (hm : ∀ a b, f (a * b) = f a * f b)
variable (hi : ∀ a, f a⁻¹ = (f a)⁻¹) (hd : ∀ a b, f (a / b) = f a / f b)

omit [Neg E] [NatCast E] in
include hz h1 hs hm hi hd in
/-- At a root of the defining polynomial where the operand does not vanish,
the complementary factor vanishes and divides the defining polynomial. -/
theorem inverseFactors_spec (head p : DensePoly E) (x : K)
    (root : (interpret f hz head).eval x = 0) (nonzero : (interpret f hz p).eval x ≠ 0) :
    (interpret f hz (inverseFactors head p).2).eval x = 0 ∧
      interpret f hz (inverseFactors head p).2 ∣ interpret f hz head := by
  let P := DensePoly.Interpret.map f hz head
  let q := DensePoly.Interpret.map f hz p
  let g := DensePoly.monicize (DensePoly.gcd P q)
  let h := (DensePoly.divMod P g).1
  have hmap : DensePoly.Interpret.map f hz (inverseFactors head p).2 = h := by
    simp only [inverseFactors]
    have e := congrArg Prod.fst (Scaled.map_divMod f hz h1 hs hm hd head
      (DensePoly.monicize (Scaled.gcd head p)))
    dsimp only at e
    rw [e, DensePoly.Interpret.map_monicize f hz hm hi, Scaled.map_gcd f hz h1 hs hm hd]
  have hq : q ≠ 0 := by
    intro hzero
    apply nonzero
    rw [interpret_map]
    change (toPolynomial q).eval x = 0
    rw [hzero, toPolynomial_zero, Polynomial.eval_zero]
  have hgraw : DensePoly.gcd P q ≠ 0 := DensePoly.gcd_ne_zero_right P q hq
  have hgdvdp : g ∣ P := DensePoly.monicize_dvd_of_dvd hgraw (DensePoly.gcd_dvd_left P q)
  have hgdvdq : g ∣ q := DensePoly.monicize_dvd_of_dvd hgraw (DensePoly.gcd_dvd_right P q)
  have hrem : (DensePoly.divMod P g).2 = 0 := DensePoly.mod_eq_zero_of_dvd P g hgdvdp
  have hfactor : P = h * g := by
    have hc := DensePoly.divMod_spec P g
    simpa only [h, hrem, DensePoly.add_zero_semiring] using hc.symm
  have hpoly : toPolynomial P = toPolynomial h * toPolynomial g := by
    rw [hfactor, toPolynomial_mul]
  have hgval : (toPolynomial g).eval x ≠ 0 := by
    intro hgzero
    obtain ⟨r, hr⟩ := hgdvdq
    apply nonzero
    rw [interpret_map]
    change (toPolynomial q).eval x = 0
    rw [hr, toPolynomial_mul, Polynomial.eval_mul, hgzero, zero_mul]
  have hPzero : (toPolynomial P).eval x = 0 := by
    have e := root
    rw [interpret_map] at e
    exact e
  have hhzero : (toPolynomial h).eval x = 0 := by
    have he := congrArg (fun t : Polynomial K => t.eval x) hpoly
    simp only [Polynomial.eval_mul] at he
    rw [hPzero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hgval
  rw [interpret_map, interpret_map, hmap]
  exact ⟨hhzero, ⟨toPolynomial g, hpoly⟩⟩

end Hex.RealClosure.Algebraic.Element

namespace Hex.RealClosure.Tower

open HexPolyTheory HexPolyTheory.Interpret HexRealRootsTheory

variable {registry : BaseContext.Registry} {K : Type u}
variable [Field K] [LinearOrder K] [DecidableEq K] [IsStrictOrderedRing K] [IsRealClosed K]
variable {parent : Context registry} {first : Suffix parent}
variable {descriptor : SignDet.Descriptor first.context.Value Signature
  first.context.sign first.context.signature}
variable {later : Suffix (first.context.adjoin descriptor).context}

namespace Split

/-- The interpretation of a split's inclusion: the old final context is read
through the original model, the new one through the model of the rebuilt
re-encoded tower. -/
noncomputable def model (base : Model parent K) (split : Split first descriptor later) :
    Inclusion.Model split.inclusion (((base.extend first).adjoin descriptor).extend later) :=
  ⟨(Conversion.Model.refine (base.extend first) split.encoding).rebuild later split.rebuilt⟩

/-- The complementary factor of an operand that is nonzero at the selected
root defines a valid root domain on the descriptor's interval that contains
the selected root. -/
theorem cofactor_domain (m : Model first.context K) (p : DensePoly first.context.Value)
    (nonzero : (interpret m.value m.zero_iff p).eval
      (descriptor.root m.value m.zero_iff m.one m.add m.sub m.mul m.nat m.sign) ≠ 0) :
    HexSturmTheory.Domain m.value m.zero_iff (cofactor (descriptor := descriptor) p)
        descriptor.raw.lower descriptor.raw.upper ∧
      descriptor.root m.value m.zero_iff m.one m.add m.sub m.mul m.nat m.sign ∈
        Tarski.rootsIn (interpret m.value m.zero_iff (cofactor (descriptor := descriptor) p))
          (descriptor.raw.lower.map m.value) (descriptor.raw.upper.map m.value) := by
  have domain : HexSturmTheory.Domain m.value m.zero_iff descriptor.raw.head
      descriptor.raw.lower descriptor.raw.upper := by
    obtain ⟨_, _, hc, _⟩ := SignDet.RawDescriptor.check_eq descriptor.accepted
    exact descriptor.evidence.check_domain m.value m.zero_iff m.one m.add m.sub m.mul m.nat
      first.context.sign m.sign first.context.signature descriptor.raw.head descriptor.raw.lower
      descriptor.raw.upper descriptor.raw.queries hc
  obtain ⟨hne, hsq, hlt, hlower, hupper⟩ := domain
  have member := (descriptor.root_spec m.value m.zero_iff m.one m.add m.sub m.mul m.nat m.sign).1
  rw [Tarski.mem_rootsIn_iff _ hne] at member
  obtain ⟨hroot, hinside⟩ := member
  obtain ⟨hzero, hdvd⟩ := Algebraic.Element.inverseFactors_spec m.value m.zero_iff m.one m.sub m.mul
    m.inv m.div descriptor.raw.head p _ hroot nonzero
  have hcne : interpret m.value m.zero_iff (cofactor (descriptor := descriptor) p) ≠ 0 := by
    intro h0
    apply hne
    have hdvd' : interpret m.value m.zero_iff (cofactor (descriptor := descriptor) p) ∣
        interpret m.value m.zero_iff descriptor.raw.head := hdvd
    rw [h0] at hdvd'
    exact zero_dvd_iff.mp hdvd'
  have avoid : ∀ e : Endpoint first.context.Value,
      HexSturmTheory.Nonvanishing m.value (interpret m.value m.zero_iff descriptor.raw.head) e →
      HexSturmTheory.Nonvanishing m.value
        (interpret m.value m.zero_iff (cofactor (descriptor := descriptor) p)) e := by
    intro e he
    cases e with
    | finite a =>
      intro h0
      apply he
      obtain ⟨r, hr⟩ := hdvd
      rw [hr, Polynomial.eval_mul]
      change (interpret m.value m.zero_iff (cofactor (descriptor := descriptor) p)).eval
        (m.value a) * _ = 0
      rw [h0, zero_mul]
    | _ => trivial
  refine ⟨⟨hcne, hsq.squarefree_of_dvd hdvd, hlt, avoid _ hlower, avoid _ hupper⟩, ?_⟩
  rw [Tarski.mem_rootsIn_iff _ hcne]
  exact ⟨hzero, hinside⟩

/-- A split succeeds for every operand that is nonzero at the selected root and
whose gcd with the defining polynomial is nonconstant: the re-encoding, the
reconstruction of every later level and the frame transport all succeed. -/
theorem build?_success (base : Model parent K) (p : DensePoly first.context.Value)
    (frame : Live.Frame later.context)
    (proper : (cofactor (descriptor := descriptor) p).natDegree < descriptor.raw.head.natDegree)
    (nonzero : (interpret (base.extend first).value (base.extend first).zero_iff p).eval
      (descriptor.root (base.extend first).value (base.extend first).zero_iff
        (base.extend first).one (base.extend first).add (base.extend first).sub
        (base.extend first).mul (base.extend first).nat (base.extend first).sign) ≠ 0) :
    ∃ split, Split.build? first descriptor later p frame = some split := by
  let m := base.extend first
  obtain ⟨hdom, hmem⟩ := cofactor_domain m p nonzero
  obtain ⟨encoding, hencoding, _⟩ := descriptor.buildReencoding_success m.value m.zero_iff
    m.one m.add m.sub m.mul m.nat m.sign m.neg m.inv (cofactor (descriptor := descriptor) p)
    descriptor.raw.lower descriptor.raw.upper hdom hmem
  obtain ⟨rebuilt, hrebuilt⟩ :=
    (Conversion.Model.refine m encoding).rebuild_exists later
  let target : Inclusion.Model (⟨rebuilt.result, rfl⟩ : Inclusion later.context rebuilt.result.context)
      ((m.adjoin descriptor).extend later) :=
    ⟨(Conversion.Model.refine m encoding).rebuild later rebuilt⟩
  obtain ⟨moved, hmoved⟩ := Live.Frame.transport?_success frame ⟨rebuilt.result, rfl⟩ _ target
  refine ⟨⟨_, encoding, rebuilt, moved⟩, ?_⟩
  simp only [Split.build?, proper, ↓reduceIte, hencoding, hrebuilt, hmoved]

/-- A successful split re-encodes the level by the cofactor of strictly smaller
positive degree, and preserves the interpretation of every transported value,
polynomial and root descriptor of the submitted frame. -/
theorem build?_spec (base : Model parent K) {p : DensePoly first.context.Value}
    {frame : Live.Frame later.context} {split : Split first descriptor later}
    (produced : Split.build? first descriptor later p frame = some split) :
    let original := ((base.extend first).adjoin descriptor).extend later
    let target := (split.model base).target
    split.head = cofactor (descriptor := descriptor) p ∧
      0 < split.head.natDegree ∧ split.head.natDegree < descriptor.raw.head.natDegree ∧
    split.frame.values.map target.value = frame.values.map original.value ∧
      split.frame.polynomials.map (interpret target.value target.zero_iff) =
        frame.polynomials.map (interpret original.value original.zero_iff) ∧
      (split.frame.descriptors.map fun d => d.root target.value target.zero_iff target.one
          target.add target.sub target.mul target.nat target.sign) =
        (frame.descriptors.map fun d => d.root original.value original.zero_iff original.one
          original.add original.sub original.mul original.nat original.sign) := by
  dsimp only [Split.build?] at produced
  split at produced
  swap
  · cases produced
  rename_i proper
  split at produced
  · rename_i encoding hencoding
    split at produced
    · cases produced
    · rename_i rebuilt _
      split at produced
      · cases produced
      · rename_i moved hmoved
        cases produced
        let target := Split.model base ⟨_, encoding, rebuilt, moved⟩
        let m := base.extend first
        obtain ⟨hdom, hmem⟩ := (descriptor.buildReencoding_isSome m.value m.zero_iff m.one m.add
          m.sub m.mul m.nat m.sign m.neg m.inv (cofactor (descriptor := descriptor) p)
          descriptor.raw.lower descriptor.raw.upper).mp ⟨encoding, hencoding⟩
        rw [Tarski.mem_rootsIn_iff _ hdom.1] at hmem
        have positive : 0 < (cofactor (descriptor := descriptor) p).natDegree := by
          rw [← natDegree_interpret m.value m.zero_iff]
          exact Polynomial.natDegree_pos_iff_degree_pos.mpr
            (Polynomial.degree_pos_of_root hdom.1 hmem.1)
        exact ⟨rfl, positive, proper, Live.Frame.transport?_value target frame moved hmoved,
          Live.Frame.transport?_polynomial target frame moved hmoved,
          Live.Frame.transport?_root target frame moved hmoved⟩
  · cases produced

/-- Executable inversion commutes with a split: in the new context, the
transported local inverse of an old value, such as the triggering operand
`later.embed (first.context.ofPoly descriptor p)`, equals the inverse of its
transported value. -/
theorem inv_equal (base : Model parent K) (split : Split first descriptor later)
    (a : later.context.Value) :
    split.rebuilt.result.context.equal (split.inclusion.value a⁻¹)
      (split.inclusion.value a)⁻¹ = true := by
  rw [(split.model base).target.equal_spec, decide_eq_true_eq, Model.inv,
    (split.model base).value, (split.model base).value, Model.inv]

/-- Inversion commutes with a split: the transported inverse of an old value
is the inverse of its transported value. -/
theorem value_inv (base : Model parent K) (split : Split first descriptor later)
    (a : later.context.Value) :
    (split.model base).target.value (split.inclusion.value a⁻¹) =
      ((split.model base).target.value (split.inclusion.value a))⁻¹ := by
  rw [(split.model base).value, (split.model base).value, Model.inv]

end Split

end Hex.RealClosure.Tower

/-- info: 'Hex.RealClosure.Tower.Split.build?_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Split.build?_success

/-- info: 'Hex.RealClosure.Tower.Split.build?_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Split.build?_spec

/-- info: 'Hex.RealClosure.Tower.Split.value_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Split.value_inv

/-- info: 'Hex.RealClosure.Tower.Split.inv_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Tower.Split.inv_equal
