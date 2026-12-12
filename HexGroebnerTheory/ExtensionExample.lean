/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Adapter

@[expose] public section

/-! A literal extension-field certificate checked by kernel reduction.

The field is `𝔽₄ = 𝔽₂[a]/(a² + a + 1)`, the packed field `GF2n 2 3` of
`HexGF2`, whose code of `c₀ + c₁a` is `c₀ + 2c₁`. Over it the generators
`x² + a·y` and `x·y + (a + 1)` (grevlex, `x > y`) have the reduced Gröbner basis
`x² + a·y, x·y + (a + 1), y² + a·x`. The certificate was produced by
`Adapter.basisWith` and trimmed by hand; its sparse quotient rows multiply by
the non-prime-field code `a`, so kernel replay exercises extension arithmetic. -/

namespace HexGroebnerTheory.ExtensionExample

open Hex Hex.Groebner

set_option maxRecDepth 8192

/-- `a² + a + 1` is irreducible over `𝔽₂`, by the checked Rabin test. -/
theorem irreducible : GF2Poly.Irreducible (GF2Poly.ofUInt64Monic 3 2) :=
  GF2Poly.rabinTest_imp_irreducible _ (by decide +kernel)

theorem degree_pos : 0 < 2 := by decide
theorem degree_lt : 2 < 64 := by decide

/-- `𝔽₄` presented by bit patterns. -/
abbrev F4 : Adapter := Adapter.gf2n 2 3 degree_pos degree_lt irreducible

abbrev setting : Setting := F4.setting 2 .grevlex

/-- The field `𝔽₄` itself. -/
abbrev K := GF2n 2 3 degree_pos degree_lt irreducible

/-- Packed elements are equal exactly when their words are. -/
instance : DecidableEq K := fun a b =>
  if h : a.val = b.val then isTrue (by cases a; cases b; simp_all)
  else isFalse fun e => h (e ▸ rfl)

/-- The Mathlib field behind the codes. -/
noncomputable abbrev presentation : Presentation setting.coefficients K :=
  Presentation.gf2n 2 3 degree_pos degree_lt irreducible

def generators : Array Certificate.Polynomial :=
  #[[([2, 0], 1), ([0, 1], 2)], [([1, 1], 1), ([0, 0], 3)]]

def basis : Array Certificate.Polynomial :=
  #[[([2, 0], 1), ([0, 1], 2)], [([1, 1], 1), ([0, 0], 3)], [([1, 0], 2), ([0, 2], 1)]]

/-- `y² + a·x = (a + 1)·(y·g₀ + x·g₁)`; both containments; and two sparse
quotient rows, each multiplying a basis element by the code `a`. -/
def certificate : Certificate.Basis where
  forward := ⟨[.generator 0, .generator 1, .zero, .multiply [([0, 1], 1)] 0, .add 2 3,
    .multiply [([1, 0], 1)] 1, .add 4 5, .scale 3 6], #[0, 1, 7]⟩
  backward := ⟨[.generator 0, .generator 1], #[0, 1]⟩
  pairs := [.reduce 1 2 [(0, [([0, 0], 2)])], .reduce 0 1 [(2, [([0, 0], 2)])]]

theorem accepted : setting.checkBasis generators basis certificate = true := by decide +kernel

/-- The literal basis is the reduced Gröbner basis of the generated ideal over `𝔽₄`. -/
theorem reduced : Setting.IsReducedBasis setting presentation generators basis :=
  Setting.checkBasis_sound setting presentation generators basis certificate accepted

/-- `y² + a·x` lies in the ideal: the forward derivation plus an exact division. -/
def member : Certificate.Member :=
  .combination ⟨basis, certificate.forward, ⟨#[[], [], [([0, 0], 1)]], []⟩⟩

theorem y_sq_mem : Setting.denote setting presentation basis[2] ∈ Ideal.span
    (Set.range fun i : Fin generators.size => Setting.denote setting presentation generators[i]) :=
  Setting.checkMember_sound setting presentation generators basis[2] member (by decide +kernel)

/-- The basis certificate with `x` as its own nonzero normal form. -/
def nonmember : Certificate.Nonmember := ⟨basis, certificate, ⟨#[[], [], []], [([1, 0], 1)]⟩⟩

/-- `x` is not in the ideal over `𝔽₄`: it is its own nonzero normal form with
respect to the certified reduced basis. -/
theorem x_not_mem : Setting.denote setting presentation [([1, 0], 1)] ∉ Ideal.span
    (Set.range fun i : Fin generators.size => Setting.denote setting presentation generators[i]) :=
  Setting.checkNonmember_sound setting presentation generators [([1, 0], 1)] nonmember
    (by decide +kernel)

/-- info: 'HexGroebnerTheory.ExtensionExample.reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reduced
/-- info: 'HexGroebnerTheory.ExtensionExample.y_sq_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms y_sq_mem
/-- info: 'HexGroebnerTheory.ExtensionExample.x_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms x_not_mem

end HexGroebnerTheory.ExtensionExample
