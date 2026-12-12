/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.F4
public import HexGroebnerTheory.Refines.Basic
public import HexGroebnerTheory.Reduced

@[expose] public section

/-! The candidate decoded from a final basis.

`Complete` is the final-basis predicate of the driver: the denotations of the
basis over its monomial table form a reduced Gröbner basis of the input ideal,
with strictly decreasing leading monomials along the array. The candidate whose
polynomials are the interchange decodings of such a basis satisfies the body of
`CandidateSpec` (`spec`). The unit exit, a single basis element denoting `1`
when `1` lies in the input ideal, is a complete basis (`Complete.unit`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Driver
open Hex.Groebner

local instance fact (field : PrimeField) : Fact field.modulus.toNat.Prime := ⟨fieldPrime field⟩

/-- The input ideal: the span of the denoted generators. -/
abbrev ideal (context : Context) (generators : Array RawPolynomial) :
    Ideal (MvPolynomial (Fin context.variables) (ZMod context.field.modulus.toNat)) :=
  Ideal.span {f | f ∈ generators.toList.map (denoteRaw context)}

/-- Denotations of a basis over the arena `T`. -/
abbrev denotes (context : Context) (T : MonomialTable) (basis : Array BasisElement) :
    Set (MvPolynomial (Fin context.variables) (ZMod context.field.modulus.toNat)) :=
  {x | x ∈ basis.toList.map fun g => denotePoly context T g.polynomial}

/-- The final basis over `T` is a reduced Gröbner basis of the input ideal, in
strictly decreasing leading-monomial order. -/
structure Complete (context : Context) (generators : Array RawPolynomial) (T : MonomialTable)
    (basis : Array BasisElement) : Prop where
  groebner : IsGroebnerBasis (order context) (denotes context T basis) (ideal context generators)
  reduced : IsReduced (order context) (denotes context T basis)
  sorted : ∀ i j : Fin basis.size, i < j →
    (order context).toSyn ((order context).degree (denotePoly context T basis[j].polynomial)) <
      (order context).toSyn ((order context).degree (denotePoly context T basis[i].polynomial))

/-- **Unit exit.** A single basis element denoting `1`, with `1` in the input
ideal, is the reduced Gröbner basis `{1}`. -/
theorem Complete.unit {context : Context} {generators : Array RawPolynomial} {T : MonomialTable}
    {g : BasisElement} (hg : denotePoly context T g.polynomial = 1)
    (hmem : (1 : MvPolynomial (Fin context.variables) (ZMod context.field.modulus.toNat)) ∈
      ideal context generators) :
    Complete context generators T #[g] := by
  have hd : denotes context T #[g] = {1} := by ext x; simp [denotes, hg]
  refine ⟨?_, ?_, ?_⟩
  · rw [hd]
    refine ⟨Set.singleton_subset_iff.mpr hmem, fun f _ _ => ⟨1, rfl, one_ne_zero, ?_⟩⟩
    rw [MonomialOrder.degree_one]
    exact zero_le
  · rw [hd]
    rintro x rfl
    refine ⟨one_ne_zero, MonomialOrder.leadingCoeff_one, fun c hc h hh _ => ⟨hh, ?_⟩⟩
    rw [MvPolynomial.support_one, Finset.mem_singleton] at hc
    rw [hc, MonomialOrder.degree_one]
  · intro i j hij
    have hi := i.2
    have hj := j.2
    simp only [List.size_toArray, List.length_cons, List.length_nil] at hi hj
    exact absurd hij (by rw [Fin.lt_def]; omega)

/-- **Candidate from a complete basis.** A candidate whose polynomials decode a
complete final basis satisfies the body of `CandidateSpec`. -/
theorem spec {context : Context} {generators : Array RawPolynomial} {T : MonomialTable}
    {basis : Array BasisElement} (hB : Complete context generators T basis) {c : Candidate}
    (hc : c.polynomials.toList = basis.toList.map fun g => g.polynomial.toRaw context.field T) :
    letI : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
    let m := toMonomialOrder (context.order.cmp context.variables)
    let G := {g | g ∈ c.polynomials.toList.map (denoteRaw context)}
    IsGroebnerBasis m G (Ideal.span {f | f ∈ generators.toList.map (denoteRaw context)}) ∧
      IsReduced m G ∧
      ∀ i j : Fin c.polynomials.size, i < j →
        m.toSyn (m.degree (denoteRaw context c.polynomials[j])) <
          m.toSyn (m.degree (denoteRaw context c.polynomials[i])) := by
  obtain ⟨_, polys, _⟩ := c
  dsimp only at hc ⊢
  obtain rfl : polys = basis.map (·.polynomial.toRaw context.field T) := by
    apply Array.toList_inj.mp; rw [hc, Array.toList_map]
  have hG : {g | g ∈ (basis.map (·.polynomial.toRaw context.field T)).toList.map
      (denoteRaw context)} = denotes context T basis := by
    simp only [Array.toList_map, List.map_map]
    rfl
  refine ⟨hG ▸ hB.groebner, hG ▸ hB.reduced, fun i j hij => ?_⟩
  have := hB.sorted ⟨i, by simpa using i.2⟩ ⟨j, by simpa using j.2⟩ hij
  simpa [Array.getElem_map, denotePoly] using this

/--
info: 'HexGroebnerTheory.Refines.Driver.spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms spec

/--
info: 'HexGroebnerTheory.Refines.Driver.Complete.unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Complete.unit

end HexGroebnerTheory.Refines.Driver
