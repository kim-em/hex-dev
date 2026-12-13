/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Logic.Relation

@[expose] public section

/-! Finiteness of a descending closure (König's lemma).

`out x` is the finite set of successors of `x`. When every successor of `x` is
`x` itself or strictly below `x` in a well-founded relation, the set of
elements reachable from a finite seed is finite (`Hull.reach_finite`).
`Hull.hull out seed` is that set as a `Finset`: it contains the seed, is closed
under `out`, and lies in every set with these two properties. -/

namespace HexGroebnerTheory.Refines.Settle.Hull

variable {α : Type*} (out : α → Finset α)

/-- The elements reachable from `seed` by successor steps. -/
def Reach (seed : Finset α) : Set α :=
  {y | ∃ x ∈ seed, Relation.ReflTransGen (fun a b => b ∈ out a) x y}

/-- **König's lemma.** If every successor is the element itself or strictly
smaller in a well-founded relation, finitely many elements are reachable from a
finite seed. -/
theorem reach_finite {r : α → α → Prop} (hr : WellFounded r)
    (hd : ∀ x, ∀ y ∈ out x, y = x ∨ r y x) (seed : Finset α) : (Reach out seed).Finite := by
  classical
  have point : ∀ x, {y | Relation.ReflTransGen (fun a b => b ∈ out a) x y}.Finite := by
    intro x
    induction x using hr.induction with
    | _ x ih =>
      let S : Set α := insert x (⋃ z ∈ (out x).filter (· ≠ x),
        {y | Relation.ReflTransGen (fun a b => b ∈ out a) z y})
      have hS : S.Finite := by
        refine Set.Finite.insert x (Set.Finite.biUnion (Finset.finite_toSet _) fun z hz => ih z ?_)
        obtain ⟨hz, hne⟩ := Finset.mem_filter.mp hz
        exact (hd x z hz).resolve_left hne
      refine hS.subset fun y hy => ?_
      induction hy with
      | refl => exact Set.mem_insert _ _
      | @tail b c _ hbc hb =>
        rcases hb with rfl | hb
        · by_cases hc : c = b
          · exact hc ▸ Set.mem_insert _ _
          · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hbc, hc⟩)
              (Relation.ReflTransGen.refl : Relation.ReflTransGen _ c c))
        · obtain ⟨z, hz, hzb⟩ := Set.mem_iUnion₂.mp hb
          exact Or.inr (Set.mem_biUnion hz (Relation.ReflTransGen.tail hzb hbc))
  refine (Set.Finite.biUnion (Finset.finite_toSet seed) fun x _ => point x).subset ?_
  rintro y ⟨x, hx, hxy⟩
  exact Set.mem_biUnion hx hxy

open Classical in
/-- The closure of `seed` under `out`, as a `Finset` when it is finite. -/
noncomputable def hull (seed : Finset α) : Finset α :=
  if h : (Reach out seed).Finite then h.toFinset else ∅

variable {out} {r : α → α → Prop}

theorem mem_hull (hr : WellFounded r) (hd : ∀ x, ∀ y ∈ out x, y = x ∨ r y x)
    {seed : Finset α} {y : α} : y ∈ hull out seed ↔ y ∈ Reach out seed := by
  simp only [hull, reach_finite out hr hd seed, ↓reduceDIte, Set.Finite.mem_toFinset]

/-- The hull contains the seed. -/
theorem seed_subset (hr : WellFounded r) (hd : ∀ x, ∀ y ∈ out x, y = x ∨ r y x)
    (seed : Finset α) : seed ⊆ hull out seed := fun x hx =>
  (mem_hull hr hd).mpr ⟨x, hx, .refl⟩

/-- The hull is closed under successors. -/
theorem out_subset (hr : WellFounded r) (hd : ∀ x, ∀ y ∈ out x, y = x ∨ r y x)
    {seed : Finset α} {x : α} (hx : x ∈ hull out seed) : out x ⊆ hull out seed := by
  intro y hy
  obtain ⟨z, hz, hzx⟩ := (mem_hull hr hd).mp hx
  exact (mem_hull hr hd).mpr ⟨z, hz, hzx.tail hy⟩

/-- The hull lies in every set that contains the seed and is closed under
successors. -/
theorem hull_subset {seed : Finset α} {S : Set α} (hseed : ∀ x ∈ seed, x ∈ S)
    (hS : ∀ x ∈ S, ∀ y ∈ out x, y ∈ S) : ∀ y ∈ hull out seed, y ∈ S := by
  classical
  intro y hy
  unfold hull at hy
  split at hy
  · obtain ⟨x, hx, hxy⟩ := (Set.Finite.mem_toFinset _).mp hy
    clear hy
    induction hxy with
    | refl => exact hseed x hx
    | tail _ hbc ih => exact hS _ ih _ hbc
  · simp at hy

end HexGroebnerTheory.Refines.Settle.Hull
