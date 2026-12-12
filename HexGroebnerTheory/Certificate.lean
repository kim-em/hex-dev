/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Certificate
public import HexGroebnerTheory.Presentation
public import Mathlib.RingTheory.Ideal.Span

public section

namespace HexGroebnerTheory
open scoped HexMvPolyTheory
namespace Certificate
open Hex.Groebner.Certificate

variable {C : Hex.Groebner.Coefficients} {K : Type*} [Field K] [DecidableEq K]
  (L : Presentation C K) (n : Nat)
  {cmp : Hex.Mono n → Hex.Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
local notation "denote" => L.denote (n := n) (cmp := cmp)
local notation "Canonical" => C.Canonical n

/-- Every computed row is canonical and belongs to the original generated ideal. -/
@[expose] def Valid (generators : Array Polynomial) (a : Polynomial) : Prop :=
  Canonical a ∧ denote a ∈ Ideal.span (Set.range fun i : Fin generators.size => denote generators[i])

private theorem input_valid (generators : Array Polynomial)
    (hg : ∀ a ∈ generators, Canonical a) {i : Nat} {a : Polynomial}
    (ha : generators[i]? = some a) : Valid L n (cmp := cmp) generators a := by
  have hi : i < generators.size := by
    by_contra h
    simp [Array.getElem?_eq_none (by omega : generators.size ≤ i)] at ha
  have heq : generators[i] = a := by simpa [hi] using ha
  subst a
  exact ⟨hg _ (Array.getElem_mem hi), Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩⟩

/-- A local arithmetic identity preserves both canonicality and ideal membership. -/
theorem evaluate_valid (generators values : Array Polynomial)
    (hg : ∀ a ∈ generators, Canonical a)
    (hv : ∀ a ∈ values, Valid L n (cmp := cmp) generators a)
    {node : Node} {a : Polynomial}
    (ha : evaluate C n generators values node = some a) : Valid L n (cmp := cmp) generators a := by
  have lookup {i : Nat} {v : Polynomial} (h : values[i]? = some v) : Valid L n (cmp := cmp) generators v := by
    apply hv v
    exact Array.mem_of_getElem? h
  cases node with
  | zero =>
    simp only [evaluate, Option.some.injEq] at ha
    subst a
    exact ⟨by simp [Hex.Groebner.Coefficients.Canonical, Hex.MvPoly.Kernel.Canonical], by simp⟩
  | generator i => exact input_valid L n (cmp := cmp) generators hg ha
  | add i j =>
    cases hl : values[i]? with
    | none => simp [evaluate, hl] at ha
    | some left =>
      cases hr : values[j]? with
      | none => simp [evaluate, hl, hr] at ha
      | some right =>
        simp [evaluate, hl, hr, bind, Option.bind] at ha
        subst a
        obtain ⟨hcl, hil⟩ := lookup hl
        obtain ⟨hcr, hir⟩ := lookup hr
        exact ⟨L.addPoly_canonical hcl hcr, by
          rw [L.denote_addPoly hcl hcr]
          exact Ideal.add_mem _ hil hir⟩
  | scale c i =>
    by_cases hc : c ≥ C.size
    · simp [evaluate, hc] at ha
    · cases hv : values[i]? with
      | none => simp [evaluate, hc, hv] at ha
      | some v =>
        simp [evaluate, hc, hv, bind, Option.bind] at ha
        subst a
        obtain ⟨hcv, hiv⟩ := lookup hv
        exact ⟨L.smulPoly_canonical (by omega) hcv, by
          rw [L.denote_smulPoly (by omega) hcv]
          exact Ideal.mul_mem_left _ _ hiv⟩
  | multiply factor i =>
    by_cases hf : C.isCanonical n factor = true
    · cases hv : values[i]? with
      | none => simp [evaluate, hf, hv] at ha
      | some v =>
        simp [evaluate, hf, hv, bind, Option.bind] at ha
        subst a
        obtain ⟨hcv, hiv⟩ := lookup hv
        have hcf := (C.isCanonical_iff).mp hf
        exact ⟨L.mulPoly_canonical hcf hcv, by
          rw [L.denote_mulPoly hcf hcv]
          exact Ideal.mul_mem_left _ _ hiv⟩
    · simp [evaluate, hf] at ha

/-- Replay preserves the original ideal across every shared derivation node. -/
theorem replay_valid (generators : Array Polynomial)
    (hg : ∀ a ∈ generators, Canonical a) (nodes : List Node)
    {values result : Array Polynomial}
    (hv : ∀ a ∈ values, Valid L n (cmp := cmp) generators a)
    (hr : replay C n generators nodes values = some result) :
    ∀ a ∈ result, Valid L n (cmp := cmp) generators a := by
  induction nodes generalizing values with
  | nil =>
    simp only [replay, Option.some.injEq] at hr
    subst result
    exact hv
  | cons node nodes ih =>
    cases he : evaluate C n generators values node with
    | none => simp [replay, he, bind, Option.bind] at hr
    | some value =>
      simp [replay, he, bind, Option.bind] at hr
      apply ih _ hr
      intro a ha
      rcases Array.mem_push.mp ha with ha | rfl
      · exact hv a ha
      · exact evaluate_valid L n (cmp := cmp) generators values hg hv he

end Certificate
/-- The existing residue carrier's bounds follow from explicit prime metadata. -/
theorem fieldBounds (field : Hex.Groebner.PrimeField) :
    Hex.ZMod64.Bounds field.modulus.toNat where
  pPos := by have := field.prime.two_le; omega
  pLtR := field.bound

/-- Explicit executable primality evidence satisfies Mathlib's prime criterion. -/
theorem fieldPrime (field : Hex.Groebner.PrimeField) : Nat.Prime field.modulus.toNat :=
  Nat.prime_def.mpr field.prime

/-- Interpret a prime-field certificate polynomial through the residue presentation. -/
@[expose] noncomputable def denote (context : Hex.Groebner.Context)
    (a : Hex.Groebner.Certificate.Polynomial) :
    MvPolynomial (Fin context.variables) (ZMod context.field.modulus.toNat) :=
  letI : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
  (Presentation.prime context.field.modulus.toNat).denote
    (n := context.variables) (cmp := context.order.cmp context.variables) a

namespace Setting
variable {K : Type*} [Field K] [DecidableEq K]

/-- Denotation of a certificate polynomial in a presented field. -/
@[expose] noncomputable def denote (s : Hex.Groebner.Setting) (L : Presentation s.coefficients K)
    (a : Hex.Groebner.Certificate.Polynomial) : MvPolynomial (Fin s.variables) K :=
  L.denote (n := s.variables) (cmp := s.order.cmp s.variables) a

/-- Positive certificate acceptance proves formal polynomial ideal membership in
any field presented by the setting's codes, without any assumption about the
producer or a Gröbner basis. -/
theorem checkDerivation_sound (s : Hex.Groebner.Setting) (L : Presentation s.coefficients K)
    (generators : Array Hex.Groebner.Certificate.Polynomial)
    (target : Hex.Groebner.Certificate.Polynomial)
    (certificate : Hex.Groebner.Certificate.Derivation)
    (h : s.checkDerivation generators target certificate = true) :
    Setting.denote s L target ∈ Ideal.span
      (Set.range fun i : Fin generators.size => Setting.denote s L generators[i]) := by
  simp only [Hex.Groebner.Setting.checkDerivation] at h
  split at h
  · contradiction
  · rename_i hc
    have canon : generators.toList.all (s.coefficients.isCanonical s.variables) = true ∧
        s.coefficients.isCanonical s.variables target = true := by
      simpa using hc
    rw [Hex.Groebner.Certificate.replayList_nil] at h
    cases hr : Hex.Groebner.Certificate.replay s.coefficients s.variables
        generators certificate.nodes #[] with
    | none => simp [hr] at h
    | some values =>
      simp only [hr, Option.map_some, Hex.Groebner.Certificate.fetch_reverse] at h
      cases hv : values[certificate.root]? with
      | none => simp [hv] at h
      | some value =>
        simp only [hv] at h
        have hg : ∀ a ∈ generators, s.coefficients.Canonical s.variables a := by
          intro a ha
          exact (s.coefficients.isCanonical_iff).mp (List.all_eq_true.mp canon.1 a (Array.mem_def.mp ha))
        have valid := Certificate.replay_valid L s.variables
          (cmp := s.order.cmp s.variables) generators hg certificate.nodes (values := #[]) (by simp) hr value (Array.mem_of_getElem? hv)
        have heq := (L.beq_iff (cmp := s.order.cmp s.variables) valid.1
          ((s.coefficients.isCanonical_iff).mp canon.2)).mp h
        simpa only [Setting.denote] using heq ▸ valid.2

end Setting

theorem denote_eq (context : Hex.Groebner.Context) :
    denote context = letI : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
      Setting.denote context.setting (Presentation.prime context.field.modulus.toNat) := rfl

/-- Positive certificate acceptance proves formal polynomial ideal membership,
without any assumption about the producer or a Gröbner basis. -/
theorem checkDerivation_sound (context : Hex.Groebner.Context)
    (generators : Array Hex.Groebner.Certificate.Polynomial)
    (target : Hex.Groebner.Certificate.Polynomial)
    (certificate : Hex.Groebner.Certificate.Derivation)
    (h : Hex.Groebner.checkDerivation context generators target certificate = true) :
    denote context target ∈ Ideal.span
      (Set.range fun i : Fin generators.size => denote context generators[i]) := by
  let : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
  exact Setting.checkDerivation_sound context.setting _ generators target certificate h

end HexGroebnerTheory
