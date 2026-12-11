/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Cell
public import HexCoveringsTheory.Coordinates
public import TauCeti.Geometry.RealAlgebraic.Projection.Delineability

/-!
# Cells of one covering level in Hex coordinate order

One level of a covering certificate lifts a base `S ⊆ ℝⁿ` to `ℝ^(n + 1)`, appending the new
coordinate last. Its family `F : Finset (MvPolynomial (Fin n) A)[X]` consists of the level's
polynomials with the last variable singled out (`MvPolynomial.finSuccEquiv' A (Fin.last n)`, or
for Hex integer polynomials `recursiveMap (toUnivariate (Fin.last n) Mono.lex p)`).

`Cell.toSet` is the semantic definition of a cell over `S` in `ℝ^(n + 1)`. Every theorem here
assumes what the level induction supplies: the base is preconnected and every element of the
Collins projection of `F` is sign-invariant on it. Tau Ceti's
`nonempty_delineation_of_signInvariant_collinsProjection` then provides the common stack. The
remaining premises are checkable at one sample `x₀ ∈ S`: `Cell.Valid`, membership of the
polynomial in `F` for sign-invariance, and coverage of the fibre over `x₀` for coverage:

* `Cell.signInvariant_eval₂` / `Cell.signInvariant_eval`: every polynomial of the level is
  sign-invariant on a valid cell;
* `Cell.isConnected_toSet`: a valid cell is connected, so it can be the base of the next
  level;
* `Cell.cover_toSet`: valid cells covering the fibre over `x₀` cover the cylinder over `S`.
-/

@[expose] public section

open Polynomial Set TauCeti HexMvPolyTheory

namespace HexCoveringsTheory

variable {A : Type*} [CommRing A] {n : ℕ} (φ : A →+* ℝ)
  (F : Finset (MvPolynomial (Fin n) A)[X]) (S : Set (Fin n → ℝ))

/-- The fibres over `S` of the members of `F`, as in Tau Ceti's delineability theorem. -/
noncomputable abbrev fibres : F → S → ℝ[X] := fun p x ↦ p.1.map (MvPolynomial.eval₂Hom φ x.1)

/-- The cylinder over `S` in Hex coordinate order: the new coordinate is appended last. -/
def snocCylinder (z : S × ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc z.1.1 z.2

theorem continuous_snocCylinder : Continuous (snocCylinder S) := by
  unfold snocCylinder
  refine continuous_pi fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp only [Fin.snoc_last]
    exact continuous_snd
  · simp only [Fin.snoc_castSucc]
    exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)

variable {φ F S}

/-- The points of `ℝ^(n + 1)` described by a cell over `S`, with the new coordinate last. -/
def Cell.toSet (c : Cell F) : Set (Fin (n + 1) → ℝ) :=
  snocCylinder S '' c.set (fibres φ F S)

theorem Cell.mem_toSet {c : Cell F} {ρ : Fin (n + 1) → ℝ} :
    ρ ∈ c.toSet (φ := φ) (S := S) ↔
      ∃ h : Fin.init ρ ∈ S, (⟨Fin.init ρ, h⟩, ρ (Fin.last n)) ∈ c.set (fibres φ F S) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [snocCylinder, Fin.init_snoc, Fin.snoc_last]
    exact ⟨z.1.2, hz⟩
  · rintro ⟨h, hρ⟩
    exact ⟨_, hρ, by simp [snocCylinder, Fin.snoc_init_self]⟩

theorem Cell.snoc_mem_toSet {c : Cell F} {x : S} {t : ℝ} :
    Fin.snoc x.1 t ∈ c.toSet (φ := φ) (S := S) ↔ (x, t) ∈ c.set (fibres φ F S) := by
  rw [Cell.mem_toSet]
  simp only [Fin.init_snoc, Fin.snoc_last]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩

section Level

variable (hS : IsPreconnected S)
  (hproj : ∀ q ∈ F.collinsProjection, SignInvariant (fun x ↦ MvPolynomial.eval₂ φ x q) S)
include hS hproj

/-- Every polynomial of the level is sign-invariant on a cell valid at one sample. -/
theorem Cell.signInvariant_eval₂ {x₀ : S} {c : Cell F} (hc : c.Valid (fibres φ F S) x₀)
    {f : MvPolynomial (Fin (n + 1)) A} (hf : MvPolynomial.finSuccEquiv' A (Fin.last n) f ∈ F) :
    SignInvariant (fun ρ ↦ MvPolynomial.eval₂ φ ρ f) (c.toSet (φ := φ) (S := S)) := by
  obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection hS hproj
  rw [Cell.toSet, signInvariant_image]
  have key : (fun ρ ↦ MvPolynomial.eval₂ φ ρ f) ∘ snocCylinder S =
      fun z : S × ℝ ↦ (fibres φ F S ⟨_, hf⟩ z.1).eval z.2 := by
    funext z
    simp only [Function.comp_apply, snocCylinder, fibres, eval_map_finSuccEquiv'_last]
  rw [key]
  exact c.signInvariant D hc _

/-- A cell valid at one sample is connected. -/
theorem Cell.isConnected_toSet {x₀ : S} {c : Cell F} (hc : c.Valid (fibres φ F S) x₀) :
    IsConnected (c.toSet (φ := φ) (S := S)) := by
  obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection hS hproj
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 ⟨⟨_, x₀.2⟩, hS⟩
  exact (c.isConnected D hc).image _ (continuous_snocCylinder S).continuousOn

/-- **Fibre coverage.** Cells valid at a sample `x₀ ∈ S` that cover the fibre over `x₀` cover
the whole cylinder over `S`. -/
theorem Cell.cover_toSet {x₀ : S} {cells : Set (Cell F)}
    (hvalid : ∀ c ∈ cells, c.Valid (fibres φ F S) x₀)
    (hcover : ∀ t, ∃ c ∈ cells, Fin.snoc x₀.1 t ∈ c.toSet (φ := φ) (S := S))
    {ρ : Fin (n + 1) → ℝ} (hρ : Fin.init ρ ∈ S) :
    ∃ c ∈ cells, ρ ∈ c.toSet (φ := φ) (S := S) := by
  obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection hS hproj
  have hcover' (t : ℝ) : ∃ c ∈ cells, (x₀, t) ∈ c.set (fibres φ F S) := by
    obtain ⟨c, hc, ht⟩ := hcover t
    exact ⟨c, hc, Cell.snoc_mem_toSet.1 ht⟩
  obtain ⟨c, hc, hz⟩ := Cell.cover D hvalid hcover' (⟨Fin.init ρ, hρ⟩, ρ (Fin.last n))
  exact ⟨c, hc, Cell.mem_toSet.2 ⟨hρ, hz⟩⟩

end Level

/-- Every Hex integer polynomial of the level is sign-invariant on a cell valid at one
sample. -/
theorem Cell.signInvariant_eval {F : Finset (MvPolynomial (Fin n) ℤ)[X]}
    (hS : IsPreconnected S) (hproj : ∀ q ∈ F.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) S)
    {x₀ : S} {c : Cell F} (hc : c.Valid (fibres (Int.castRingHom ℝ) F S) x₀)
    {p : Hex.RealFormula.Poly (n + 1)}
    (hp : recursiveMap (cmp' := Hex.Mono.lex) (Hex.MvPoly.toUnivariate (Fin.last n) Hex.Mono.lex p)
      ∈ F) :
    SignInvariant (fun ρ ↦ p.eval ρ) (c.toSet (φ := Int.castRingHom ℝ) (S := S)) := by
  rw [recursiveMap_toUnivariate] at hp
  have h := c.signInvariant_eval₂ hS hproj hc hp
  simpa only [Hex.RealFormula.Poly.eval, eval₂_toMvPolynomial] using h

end HexCoveringsTheory
