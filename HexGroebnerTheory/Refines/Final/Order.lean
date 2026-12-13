/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Final.Join

@[expose] public section

/-! Reordering the reduced basis by sorted leading identifiers.

`F4.interreduce` maps each leading identifier to its position with a hash map
built by `foldl` over `zipIdx`, then reads the reduced basis through it in the
sorted order of the leading identifiers. When the leading identifiers are
pairwise distinct and the sorted order is a permutation of them, the result
lists every member exactly at its leading identifier (`arrange`). -/

namespace HexGroebnerTheory.Refines.Final
open Hex.Groebner

theorem foldl_other {α : Type} (key : α → Nat)
    (F : Std.HashMap Nat Nat → α × Nat → Std.HashMap Nat Nat)
    (hF : ∀ m x, F m x = m.insert (key x.1) x.2) (l : List (α × Nat)) (m : Std.HashMap Nat Nat)
    {k : Nat} (hk : ∀ x ∈ l, key x.1 ≠ k) : (l.foldl F m)[k]? = m[k]? := by
  induction l generalizing m with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih _ (fun y hy => hk y (List.mem_cons_of_mem _ hy)), hF,
      Std.HashMap.getElem?_insert]
    have := hk x List.mem_cons_self
    simp [this]

theorem foldl_find {α : Type} (key : α → Nat)
    (F : Std.HashMap Nat Nat → α × Nat → Std.HashMap Nat Nat)
    (hF : ∀ m x, F m x = m.insert (key x.1) x.2) (l : List (α × Nat))
    (hl : (l.map fun x => key x.1).Nodup) (m : Std.HashMap Nat Nat) {g : α} {i : Nat}
    (hg : (g, i) ∈ l) : (l.foldl F m)[key g]? = some i := by
  induction l generalizing m with
  | nil => simp at hg
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [foldl_other key F hF l _ (fun y hy he => hl.1 (List.mem_map.mpr ⟨y, hy, he⟩)), hF,
        Std.HashMap.getElem?_insert_self]
    · exact ih hl.2 _ hg

/-- Reading the members through the identifier-to-position map in a permuted
order of their pairwise distinct leading identifiers. -/
theorem arrange {α : Type} [Inhabited α] (key : α → Nat) (xs : Array α) (order : Array Nat)
    (F : Std.HashMap Nat Nat → α × Nat → Std.HashMap Nat Nat)
    (hF : ∀ m x, F m x = m.insert (key x.1) x.2)
    (hnd : (xs.toList.map key).Nodup) (hperm : order.toList.Perm (xs.map key).toList) :
    let out := order.map fun id => xs[(xs.zipIdx.foldl F {})[id]!]!
    out.size = xs.size ∧
      (∀ k (hk : k < out.size), ∃ j, ∃ hj : j < xs.size, out[k] = xs[j] ∧
        order[k]? = some (key xs[j])) ∧
      ∀ j (hj : j < xs.size), ∃ k, ∃ hk : k < out.size, out[k] = xs[j] := by
  intro out
  have hpos : ∀ j (hj : j < xs.size), (xs.zipIdx.foldl F {})[key xs[j]]! = j := by
    intro j hj
    have hnd' : (xs.zipIdx.toList.map fun x => key x.1).Nodup := by
      rw [Array.toList_zipIdx]
      have : (xs.toList.zipIdx.map fun x => key x.1) = xs.toList.map key := by
        have h := congrArg (List.map key) (List.zipIdx_map_fst 0 xs.toList)
        rwa [List.map_map] at h
      rw [this]; exact hnd
    have hmem : (xs[j], j) ∈ xs.zipIdx.toList := by
      rw [Array.toList_zipIdx, List.mem_iff_getElem]
      exact ⟨j, by simpa using hj, by simp⟩
    rw [← Array.foldl_toList, Std.HashMap.getElem!_eq_get!_getElem?,
      foldl_find key F hF _ hnd' _ hmem]
    rfl
  have hsize : out.size = order.size := by simp [out]
  have hlen : order.size = xs.size := by simpa using hperm.length_eq
  refine ⟨hsize.trans hlen, fun k hk => ?_, fun j hj => ?_⟩
  · have hk' : k < order.size := hsize ▸ hk
    have hm : order[k] ∈ (xs.map key).toList := hperm.subset (by simp)
    simp only [Array.toList_map, List.mem_map, Array.mem_toList_iff] at hm
    obtain ⟨y, hy, hyk⟩ := hm
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hy
    refine ⟨j, hj, ?_, by rw [Array.getElem?_eq_getElem hk', hyk]⟩
    simp only [out, Array.getElem_map, ← hyk, hpos j hj, getElem!_pos xs j hj]
  · have hm : key xs[j] ∈ order.toList := hperm.symm.subset (by simpa using ⟨_, Array.getElem_mem hj, rfl⟩)
    obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hm
    have hk' : k < out.size := by rw [hsize]; simpa using hk
    refine ⟨k, hk', ?_⟩
    simp only [Array.getElem_toList] at hke
    simp only [out, Array.getElem_map, hke, hpos j hj, getElem!_pos xs j hj]

end HexGroebnerTheory.Refines.Final
