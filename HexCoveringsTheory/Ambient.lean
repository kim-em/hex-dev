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
* `Cell.signInvariant_cons` / `Cell.signInvariant_eval_rename`: the same for a family in Tau
  Ceti's convention, `F = (P.map (finSuccEquiv ℤ n ∘ toMvPolynomial)).toFinset` with each `p`
  split at coordinate `0` (the form produced by `HexResultantTheory`'s projection
  correspondence), where a Hex formula polynomial `g` enters as
  `MvPoly.rename Mono.lex (Fin.last n).cycleRange g`;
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

/-- The map `(x, t) ↦ Fin.snoc x t` from the cylinder `S × ℝ` to `ℝ^(n + 1)` is continuous, so it
carries connected subsets of the cylinder to connected sets. -/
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
noncomputable def Cell.toSet (c : Cell F) : Set (Fin (n + 1) → ℝ) :=
  snocCylinder S '' c.set (fibres φ F S)

/-- A point `ρ` of `ℝ^(n + 1)` lies in a cell over `S` exactly when its first `n` coordinates
`Fin.init ρ` lie in `S` and the pair of that base point and the last coordinate lies in the
cell's subset of the cylinder `S × ℝ`. -/
theorem Cell.mem_toSet {c : Cell F} {ρ : Fin (n + 1) → ℝ} :
    ρ ∈ c.toSet (φ := φ) (S := S) ↔
      ∃ h : Fin.init ρ ∈ S, (⟨Fin.init ρ, h⟩, ρ (Fin.last n)) ∈ c.set (fibres φ F S) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [snocCylinder, Fin.init_snoc, Fin.snoc_last]
    exact ⟨z.1.2, hz⟩
  · rintro ⟨h, hρ⟩
    exact ⟨_, hρ, by simp [snocCylinder, Fin.snoc_init_self]⟩

/-- The point with base coordinates `x ∈ S` and last coordinate `t` lies in a cell exactly when
`(x, t)` lies in the cell's subset of the cylinder `S × ℝ`. -/
theorem Cell.snoc_mem_toSet {c : Cell F} {x : S} {t : ℝ} :
    Fin.snoc x.1 t ∈ c.toSet (φ := φ) (S := S) ↔ (x, t) ∈ c.set (fibres φ F S) := by
  rw [Cell.mem_toSet]
  simp only [Fin.init_snoc, Fin.snoc_last]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨x.2, h⟩⟩

section Level

variable (hS : IsPreconnected S)
  (hproj : ∀ q ∈ F.collinsProjection, SignInvariant (fun x ↦ MvPolynomial.eval₂ φ x q) S)
include hS hproj

/-- Let `S` be preconnected and let every element of the Collins projection of `F` be
sign-invariant on `S`. If a cell is valid at a sample `x₀ ∈ S` and `f` lies in `F` once its last
variable is singled out by `finSuccEquiv' A (Fin.last n)`, then `ρ ↦ eval₂ φ ρ f` is
sign-invariant on the cell in `ℝ^(n + 1)`. -/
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

/-- Let `S` be preconnected and let every element of the Collins projection of `F` be
sign-invariant on `S`. Then a cell valid at a sample `x₀ ∈ S` is a connected subset of
`ℝ^(n + 1)`. -/
theorem Cell.isConnected_toSet {x₀ : S} {c : Cell F} (hc : c.Valid (fibres φ F S) x₀) :
    IsConnected (c.toSet (φ := φ) (S := S)) := by
  obtain ⟨D⟩ := nonempty_delineation_of_signInvariant_collinsProjection hS hproj
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 ⟨⟨_, x₀.2⟩, hS⟩
  exact (c.isConnected D hc).image _ (continuous_snocCylinder S).continuousOn

/-- **Fibre coverage.** Let `S` be preconnected and let every element of the Collins projection
of `F` be sign-invariant on `S`. If every cell of `cells` is valid at a sample `x₀ ∈ S` and the
cells cover every point `Fin.snoc x₀ t` with `t ∈ ℝ`, then every `ρ ∈ ℝ^(n + 1)` with
`Fin.init ρ ∈ S` lies in some cell of `cells`. -/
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

/-- Let `S` be preconnected and let every element of the Collins projection of `F` be
sign-invariant on `S`. If a cell is valid at a sample `x₀ ∈ S` and the Hex integer polynomial
`p`, viewed as a polynomial in its last variable, lies in `F`, then `p` is sign-invariant on the
cell in `ℝ^(n + 1)`. -/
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

/-- Moving the last coordinate to the front is precomposition with the inverse of
`(Fin.last n).cycleRange`. -/
private theorem cons_last_init (ρ : Fin (n + 1) → ℝ) :
    (Fin.cons (ρ (Fin.last n)) (Fin.init ρ) : Fin (n + 1) → ℝ) =
      ρ ∘ (Fin.last n).cycleRange.symm := by
  funext j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · rw [Fin.cons_zero, Function.comp_apply, Fin.cycleRange_symm_zero]
  · rw [Fin.cons_succ, Function.comp_apply, Fin.cycleRange_symm_succ, Fin.succAbove_last]
    rfl

/-- Let `S` be preconnected and let every element of the Collins projection of `F` be
sign-invariant on `S`, and let the cell be valid at a sample `x₀ ∈ S`. Suppose `p` lies in `F`
with its coordinate `0` singled out by `finSuccEquiv`, the form produced by the projection
correspondence of `HexResultantTheory`. The cell has its new coordinate last, so
`ρ ↦ eval₂ p (Fin.cons (ρ (Fin.last n)) (Fin.init ρ))` is sign-invariant on the cell. -/
theorem Cell.signInvariant_cons {F : Finset (MvPolynomial (Fin n) ℤ)[X]}
    (hS : IsPreconnected S) (hproj : ∀ q ∈ F.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) S)
    {x₀ : S} {c : Cell F} (hc : c.Valid (fibres (Int.castRingHom ℝ) F S) x₀)
    {cmp : Hex.Mono (n + 1) → Hex.Mono (n + 1) → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] {p : Hex.MvPoly (n + 1) Int cmp}
    (hp : MvPolynomial.finSuccEquiv ℤ n (toMvPolynomial p) ∈ F) :
    SignInvariant
      (fun ρ ↦ Hex.MvPoly.eval₂ (Int.castRingHom ℝ) (Fin.cons (ρ (Fin.last n)) (Fin.init ρ)) p)
      (c.toSet (φ := Int.castRingHom ℝ) (S := S)) := by
  have hf : MvPolynomial.finSuccEquiv' ℤ (Fin.last n)
      (MvPolynomial.rename (Fin.last n).cycleRange.symm (toMvPolynomial p)) ∈ F := by
    rwa [finSuccEquiv'_eq, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_rename, Equiv.self_comp_symm, MvPolynomial.rename_id_apply]
  have h := c.signInvariant_eval₂ hS hproj hc hf
  simp only [MvPolynomial.eval₂_rename, eval₂_toMvPolynomial] at h
  simpa only [cons_last_init] using h

/-- Let `S` be preconnected and let every element of the Collins projection of `F` be
sign-invariant on `S`. If a cell is valid at a sample `x₀ ∈ S` and `F` contains the Hex formula
polynomial `g` after the coordinate permutation `(Fin.last n).cycleRange`, which moves the last
coordinate to `0`, with coordinate `0` singled out by `finSuccEquiv`, then `g` is
sign-invariant on the cell in `ℝ^(n + 1)`. -/
theorem Cell.signInvariant_eval_rename {F : Finset (MvPolynomial (Fin n) ℤ)[X]}
    (hS : IsPreconnected S) (hproj : ∀ q ∈ F.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) S)
    {x₀ : S} {c : Cell F} (hc : c.Valid (fibres (Int.castRingHom ℝ) F S) x₀)
    {g : Hex.RealFormula.Poly (n + 1)}
    (hg : MvPolynomial.finSuccEquiv ℤ n
      (toMvPolynomial (Hex.MvPoly.rename Hex.Mono.lex (Fin.last n).cycleRange g)) ∈ F) :
    SignInvariant (fun ρ ↦ g.eval ρ) (c.toSet (φ := Int.castRingHom ℝ) (S := S)) := by
  have h := c.signInvariant_cons hS hproj hc hg
  have key (ρ : Fin (n + 1) → ℝ) : Hex.MvPoly.eval₂ (Int.castRingHom ℝ)
      (Fin.cons (ρ (Fin.last n)) (Fin.init ρ))
      (Hex.MvPoly.rename Hex.Mono.lex (Fin.last n).cycleRange g) = g.eval ρ := by
    change Hex.RealFormula.Poly.eval _ _ = _
    rw [Hex.RealFormula.Poly.rename_correct, cons_last_init, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id]
  simpa only [key] using h

end HexCoveringsTheory
