/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.CertificateBasis
public import HexGroebnerTheory.Member
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Implicitization of the cusp parametrization `t ↦ (t², t³)` over `𝔽₇` by
an elimination order. The variables are `t, x, y`, and the block order compares the `t`
exponent first, then graded reverse lexicographic order on `x, y`. The reduced
basis of the graph ideal `(x - t², y - t³)` contains `x³ - y²`, the generator of the
elimination ideal in `𝔽₇[x, y]`. The literal certificate below is the one
produced by `Hex.Groebner.basisWith`, and replay uses ordinary kernel reduction. -/

namespace HexGroebnerTheory.EliminationExample
open Hex.Groebner
open MvPolynomial
open scoped HexMvPolyTheory

/-- `𝔽₇[t, x, y]` with the block order eliminating `t`. -/
abbrev context : Context :=
  ⟨⟨7, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩, 3, .block [(.grevlex, 1)] .grevlex⟩

/-- The generators `x - t²` and `y - t³`, in descending lex storage. -/
def generators : Array Certificate.Polynomial := #[
  [([2, 0, 0], 6), ([0, 1, 0], 1)], [([3, 0, 0], 6), ([0, 0, 1], 1)]]

/-- The reduced basis `t² - x, tx - y, ty - x², x³ - y²`. Only the last
element is free of `t`. -/
def polynomials : Array Certificate.Polynomial := #[
  [([2, 0, 0], 1), ([0, 1, 0], 6)], [([1, 1, 0], 1), ([0, 0, 1], 6)],
  [([1, 0, 1], 1), ([0, 2, 0], 6)], [([0, 3, 0], 1), ([0, 0, 2], 6)]]

/-- The complete certificate produced by `basisWith`. -/
def certificate : Certificate.Basis := {
  forward := {
    nodes := [
      .generator 0, .generator 1, .scale 6 0, .scale 6 1,
      .multiply [([1, 0, 0], 1)] 2, .multiply [([0, 0, 0], 1)] 3, .scale 6 5, .add 4 6,
      .scale 6 7, .multiply [([1, 0, 0], 1)] 8, .multiply [([0, 1, 0], 1)] 2, .scale 6 10,
      .add 9 11, .scale 6 12, .multiply [([0, 1, 0], 1)] 13, .multiply [([0, 0, 1], 1)] 8,
      .scale 6 15, .add 14 16, .scale 6 17]
    roots := #[2, 8, 13, 18] }
  backward := {
    nodes := [
      .zero, .generator 0, .multiply [([0, 0, 0], 6)] 1, .add 0 2,
      .multiply [([1, 0, 0], 6)] 1, .add 0 4, .generator 1,
      .multiply [([0, 0, 0], 6)] 6, .add 5 7]
    roots := #[3, 8] }
  pairs := [
    .reduce 1 2 [(3, [([0, 0, 0], 1)])], .reduce 1 3 [(2, [([0, 0, 1], 1)])],
    .reduce 0 2 [(1, [([0, 1, 0], 1)])], .reduce 0 1 [(2, [([0, 0, 0], 1)])]] }

/-- The eliminant `x³ - y²`. -/
def target : Certificate.Polynomial := [([0, 3, 0], 1), ([0, 0, 2], 6)]

/-- Membership of the eliminant: division by the basis has quotients
`(0, 0, 0, 1)` and remainder zero, and the forward derivation expresses the
basis in the original generators. -/
def member : Certificate.Member :=
  .combination ⟨polynomials, certificate.forward, ⟨#[[], [], [], [([0, 0, 0], 1)]], []⟩⟩

/-- The block-order basis is the reduced Gröbner basis of the original ideal. -/
theorem basis : IsReducedBasis context generators polynomials :=
  checkBasis_sound context generators polynomials certificate (by decide +kernel)

local instance : Hex.ZMod64.Bounds 7 := ⟨by decide, by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem exponents (a b c : Nat) :
    HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono 3 [a, b, c]) =
      Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c := by
  ext i
  fin_cases i <;> simp [Hex.MvPoly.Kernel.mono, HexMvPolyTheory.monoEquiv_apply]

private theorem expansion (a b c : Nat) (k : ZMod 7) :
    (monomial (Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 c) k :
      MvPolynomial (Fin 3) (ZMod 7)) = C k * X 0^a * X 1^b * X 2^c := by
  rw [monomial_add_single, monomial_add_single, ← C_mul_X_pow_eq_monomial]

private theorem binomial (a₀ a₁ a₂ b₀ b₁ b₂ u v : Nat) :
    @Eq (MvPolynomial (Fin 3) (ZMod 7)) (denote context [([a₀, a₁, a₂], u), ([b₀, b₁, b₂], v)])
      (C (u : ZMod 7) * X 0^a₀ * X 1^a₁ * X 2^a₂ + C (v : ZMod 7) * X 0^b₀ * X 1^b₁ * X 2^b₂) := by
  change (Presentation.prime 7).denote (n := 3)
    (cmp := (TermOrder.block [(.grevlex, 1)] .grevlex).cmp 3)
    [([a₀, a₁, a₂], u), ([b₀, b₁, b₂], v)] = _
  simp only [Presentation.denote_cons, Presentation.denote_nil,
    add_zero, exponents, expansion, Presentation.prime_decode]

private theorem six : (C ((6 : Nat) : ZMod 7) : MvPolynomial (Fin 3) (ZMod 7)) = -1 := by
  rw [show ((6 : Nat) : ZMod 7) = -1 from by decide +kernel, map_neg, map_one]

private theorem generators_eq : (Set.range fun i : Fin generators.size =>
    (denote context generators[i] : MvPolynomial (Fin 3) (ZMod 7))) =
      {X 1 - X 0^2, X 2 - X 0^3} := by
  have g0 : (denote context generators[0] : MvPolynomial (Fin 3) (ZMod 7)) = X 1 - X 0^2 := by
    change denote context [([2, 0, 0], 6), ([0, 1, 0], 1)] = _
    rw [binomial]
    simp only [six]
    simp
    ring
  have g1 : (denote context generators[1] : MvPolynomial (Fin 3) (ZMod 7)) = X 2 - X 0^3 := by
    change denote context [([3, 0, 0], 6), ([0, 0, 1], 1)] = _
    rw [binomial]
    simp only [six]
    simp
    ring
  ext f
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl g0
    · exact Or.inr g1
  · intro hf
    rcases Set.mem_insert_iff.mp hf with hf | hf
    · exact ⟨⟨0, by decide +kernel⟩, g0.trans hf.symm⟩
    · exact ⟨⟨1, by decide +kernel⟩, g1.trans (Set.mem_singleton_iff.mp hf).symm⟩

/-- The implicit equation of the cusp lies in the graph ideal of its
parametrization, stated with Mathlib polynomials over `ZMod 7`. -/
theorem cusp_mem : (X 1^3 - X 2^2 : MvPolynomial (Fin 3) (ZMod 7)) ∈
    Ideal.span {X 1 - X 0^2, X 2 - X 0^3} := by
  have checked := checkMember_sound context generators target member (by decide +kernel)
  have eliminant : (denote context target : MvPolynomial (Fin 3) (ZMod 7)) = X 1^3 - X 2^2 := by
    change denote context [([0, 3, 0], 1), ([0, 0, 2], 6)] = _
    rw [binomial]
    simp only [six]
    simp
    ring
  rw [eliminant, generators_eq] at checked
  exact checked

/-- info: 'HexGroebnerTheory.EliminationExample.basis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms basis

/-- info: 'HexGroebnerTheory.EliminationExample.cusp_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cusp_mem

end HexGroebnerTheory.EliminationExample
