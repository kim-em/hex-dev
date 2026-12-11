/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.GeneratedExample
public import HexGroebnerTheory.MemberExample
public import Mathlib.Tactic.FinCases

public section

namespace HexGroebnerTheory.PolynomialExample
open MvPolynomial
open scoped HexMvPolyTheory HexModArithTheory.ZMod64

local instance : Hex.ZMod64.Bounds 7 := ⟨by decide, by decide⟩


private theorem exponents (a b : Nat) :
    HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono 2 [a, b]) =
      Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b := by
  ext i
  fin_cases i <;> simp [Hex.MvPoly.Kernel.mono, HexMvPolyTheory.monoEquiv_apply]

private theorem expansion (a b : Nat) (c : ZMod 7) :
    (monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) (c : ZMod 7) :
      MvPolynomial (Fin 2) (ZMod 7)) = C (c : ZMod 7) * X 0^a * X 1^b := by
  rw [monomial_add_single, ← C_mul_X_pow_eq_monomial]

private theorem term (a b c : Nat) :
    @Eq (MvPolynomial (Fin 2) (ZMod 7))
      (denote GeneratedExample.context [([a, b],c)])
      (C (c : ZMod 7) * X (0 : Fin 2)^a * X 1^b) := by
  change HexMvPolyTheory.Kernel.denoteMod 7
    (cmp := Hex.Groebner.TermOrder.grevlex.cmp 2) [([a, b],c)] =
    (C (c : ZMod 7) * X (0 : Fin 2)^a * X 1^b : MvPolynomial (Fin 2) (ZMod 7))
  simp only [HexMvPolyTheory.Kernel.denoteMod_cons,HexMvPolyTheory.Kernel.denoteMod_nil,add_zero,exponents]
  exact expansion a b c

private theorem firstIdentity :
    (monomial (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 0) (1 : ZMod 7) +
      monomial (Finsupp.single 0 0 + Finsupp.single 1 1) 6 :
      MvPolynomial (Fin 2) (ZMod 7)) = X 0^2-X 1 := by
  rw [expansion 2 0 1,expansion 0 1 6]
  rw [show (6 : ZMod 7) = -1 from by decide +kernel]
  simp [sub_eq_add_neg]

private theorem secondIdentity :
    (monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1) (1 : ZMod 7) +
      monomial (Finsupp.single 0 0 + Finsupp.single 1 0) 6 :
      MvPolynomial (Fin 2) (ZMod 7)) = X 0*X 1-1 := by
  rw [expansion 1 1 1,expansion 0 0 6]
  rw [show (6 : ZMod 7) = -1 from by decide +kernel]
  simp [sub_eq_add_neg]

private theorem input0 :
    @Eq (MvPolynomial (Fin 2) (ZMod 7))
      (denote GeneratedExample.context [([2,0],1),([0,1],6)])
      (X (0 : Fin 2)^2-X 1) := by
  change HexMvPolyTheory.Kernel.denoteMod 7
    (cmp := Hex.Groebner.TermOrder.grevlex.cmp 2) [([2,0],1),([0,1],6)] = _
  simp only [HexMvPolyTheory.Kernel.denoteMod_cons,
    HexMvPolyTheory.Kernel.denoteMod_nil,add_zero,exponents]
  exact firstIdentity

private theorem input1 :
    @Eq (MvPolynomial (Fin 2) (ZMod 7))
      (denote GeneratedExample.context [([1,1],1),([0,0],6)])
      (X (0 : Fin 2)*X 1-1) := by
  change HexMvPolyTheory.Kernel.denoteMod 7
    (cmp := Hex.Groebner.TermOrder.grevlex.cmp 2) [([1,1],1),([0,0],6)] = _
  simp only [HexMvPolyTheory.Kernel.denoteMod_cons,
    HexMvPolyTheory.Kernel.denoteMod_nil,add_zero,exponents]
  exact secondIdentity

private theorem generators : (Set.range fun i : Fin GeneratedExample.generators.size =>
    (denote GeneratedExample.context GeneratedExample.generators[i] : MvPolynomial (Fin 2) (ZMod 7))) =
      {X (0 : Fin 2)^2-X 1,X (0 : Fin 2)*X 1-1} := by
  ext f
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact Or.inl input0
    · exact Or.inr input1
  · intro hf
    rcases Set.mem_insert_iff.mp hf with hf | hf
    · exact ⟨⟨0,by decide +kernel⟩,input0.trans hf.symm⟩
    · have hf := Set.mem_singleton_iff.mp hf
      exact ⟨⟨1,by decide +kernel⟩,input1.trans hf.symm⟩

/-- A Mathlib ideal statement proved by replaying the generated complete basis. -/
theorem x_not_mem : X (0 : Fin 2) ∉ Ideal.span
    ({X (0 : Fin 2)^2-X 1,X (0 : Fin 2)*X 1-1} : Set (MvPolynomial (Fin 2) (ZMod 7))) := by
  have checked := GeneratedExample.x_not_mem
  have target : (denote GeneratedExample.context GeneratedExample.target :
      MvPolynomial (Fin 2) (ZMod 7)) = X (0 : Fin 2) := by
    have h := term 1 0 1
    change denote GeneratedExample.context [([1,0],1)] =
      (C (1 : ZMod 7) * X (0 : Fin 2)^1 * X 1^0 : MvPolynomial (Fin 2) (ZMod 7)) at h
    simpa only [GeneratedExample.target,Hex.Groebner.PrimeExample.target,map_one,pow_one,pow_zero,one_mul,mul_one] using h
  rw [target,generators] at checked
  exact checked

/-- info: 'HexGroebnerTheory.PolynomialExample.x_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms x_not_mem

private theorem thirdIdentity :
    (monomial (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 0) (6 : ZMod 7) +
      monomial (Finsupp.single 0 0 + Finsupp.single 1 2) 1 :
      MvPolynomial (Fin 2) (ZMod 7)) = X 1^2-X 0 := by
  rw [expansion 1 0 6,expansion 0 2 1]
  rw [show (6 : ZMod 7) = -1 from by decide +kernel]
  simp only [map_neg,map_one]
  ring

private theorem third :
    @Eq (MvPolynomial (Fin 2) (ZMod 7))
      (denote GeneratedExample.context [([1,0],6),([0,2],1)]) (X 1^2-X 0) := by
  change HexMvPolyTheory.Kernel.denoteMod 7
    (cmp := Hex.Groebner.TermOrder.grevlex.cmp 2) [([1,0],6),([0,2],1)] = _
  simp only [HexMvPolyTheory.Kernel.denoteMod_cons,
    HexMvPolyTheory.Kernel.denoteMod_nil,add_zero,exponents]
  exact thirdIdentity

/-- `y² - x` lies in the ideal, although its leading monomial `y²` is divisible
by neither `x²` nor `xy`. -/
theorem y_sq_sub_x_mem : X (1 : Fin 2)^2-X 0 ∈ Ideal.span
    ({X (0 : Fin 2)^2-X 1,X (0 : Fin 2)*X 1-1} : Set (MvPolynomial (Fin 2) (ZMod 7))) := by
  have checked := checkMember_sound GeneratedExample.context GeneratedExample.generators
    MemberExample.target (.derivation MemberExample.witness) (by decide +kernel)
  have target : (denote GeneratedExample.context MemberExample.target :
      MvPolynomial (Fin 2) (ZMod 7)) = X (1 : Fin 2)^2-X 0 := by
    exact third
  rw [target,generators] at checked
  exact checked

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The two generators are not a Gröbner basis of the ideal they generate in
graded reverse lexicographic order with `x > y`: the member `y² - x` has
leading monomial `y²`, which neither `x²` nor `xy` divides. -/
theorem not_groebner :
    ¬ IsGroebnerBasis (toMonomialOrder (Hex.Groebner.TermOrder.grevlex.cmp 2))
      ({X (0 : Fin 2)^2-X 1,X (0 : Fin 2)*X 1-1} : Set (MvPolynomial (Fin 2) (ZMod 7)))
      (Ideal.span {X (0 : Fin 2)^2-X 1,X (0 : Fin 2)*X 1-1}) := by
  intro groebner
  let m := toMonomialOrder (Hex.Groebner.TermOrder.grevlex.cmp 2)
  have lead (a : Hex.Groebner.Certificate.Polynomial) (t : List Nat × Nat)
      (ca : Hex.MvPoly.Kernel.isCanonicalMod 7 2 a = true)
      (h : Hex.Groebner.Certificate.leading .grevlex a = some t) :
      m.degree (denote GeneratedExample.context a) =
        HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono 2 t.1) :=
    Certificate.leading_degree (p := 7) (n := 2) .grevlex
      (Hex.MvPoly.Kernel.isCanonicalMod_iff.mp ca) h
  have member : m.degree (X 1^2-X 0 : MvPolynomial (Fin 2) (ZMod 7)) =
      Finsupp.single 0 0 + Finsupp.single 1 2 := by
    rw [← third,lead _ ([0,2],1) (by decide +kernel) (by decide +kernel),exponents]
  have first : m.degree (X 0^2-X 1 : MvPolynomial (Fin 2) (ZMod 7)) =
      Finsupp.single 0 2 + Finsupp.single 1 0 := by
    rw [← input0,lead _ ([2,0],1) (by decide +kernel) (by decide +kernel),exponents]
  have second : m.degree (X 0*X 1-1 : MvPolynomial (Fin 2) (ZMod 7)) =
      Finsupp.single 0 1 + Finsupp.single 1 1 := by
    rw [← input1,lead _ ([1,1],1) (by decide +kernel) (by decide +kernel),exponents]
  have nonzero : (X 1^2-X 0 : MvPolynomial (Fin 2) (ZMod 7)) ≠ 0 := by
    intro h
    have degree := member
    rw [h,MonomialOrder.degree_zero] at degree
    have := congrArg (· (1 : Fin 2)) degree
    simp at this
  obtain ⟨g,hg,-,divides⟩ := groebner.2 _ y_sq_sub_x_mem nonzero
  rcases hg with rfl | hg
  · rw [first,member] at divides
    have := Finsupp.le_def.mp divides 0
    simp at this
  · rw [Set.mem_singleton_iff.mp hg,second,member] at divides
    have := Finsupp.le_def.mp divides 0
    simp at this

/-- info: 'HexGroebnerTheory.PolynomialExample.y_sq_sub_x_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms y_sq_sub_x_mem

/-- info: 'HexGroebnerTheory.PolynomialExample.not_groebner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms not_groebner

end HexGroebnerTheory.PolynomialExample
