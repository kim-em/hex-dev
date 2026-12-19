/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRootsTheory.Driver
public import HexRootsTheory.NKDriver
public import HexRootsTheory.SimpleRoot

public section

/-!
# Exact atom enumeration

Successful `Hex.ZPoly.isolateComplexRoots?` calls enumerate the complex roots exactly, for every
atom strategy and including the executable zero and constant branches.

The positive-degree branch has two sources of atoms: the seeded run (floating-point
estimates, or the exact rational root of a linear polynomial), accepted only through the
executable check `Hex.Seed.accepts`, and the exact Cauchy-started driver. Both establish
`Enumerates`: `natDegree` atoms at the driver target with pairwise disjoint discs. Since each
atom selects one root in its disc, such a family selects `natDegree` distinct roots, which are
all of them. The results hold for `Hex.ZPoly.isolateWith?` with every root
estimator, so nothing about the floating-point estimates is used.
-/

open Complex Polynomial Set

namespace HexRootsTheory

noncomputable section

namespace DyadicRootIsolation

/-- The unique complex root selected by an atom certificate. -/
@[expose] noncomputable def root {p : Hex.ZPoly}
    (iso : Hex.DyadicRootIsolation p) : ℂ :=
  (sound iso).choose

/-- The selected value is an interior simple root, unique in the atom's
selected closed region. -/
theorem root_spec {p : Hex.ZPoly} (iso : Hex.DyadicRootIsolation p) :
    (toPolyℂ p).eval (root iso) = 0 ∧
      root iso ∈ openRegion iso ∧
      (toPolyℂ p).derivative.eval (root iso) ≠ 0 ∧
      ∀ w, (toPolyℂ p).eval w = 0 → w ∈ region iso → w = root iso :=
  (sound iso).choose_spec

/-- The selected value is a root. -/
theorem isRoot {p : Hex.ZPoly} (iso : Hex.DyadicRootIsolation p) :
    (toPolyℂ p).IsRoot (root iso) :=
  (root_spec iso).1

/-- The selected root lies in the atom's stored circumscribed disc. -/
theorem root_mem_closedDisc {p : Hex.ZPoly} (iso : Hex.DyadicRootIsolation p) :
    root iso ∈ DyadicSquare.closedDisc iso.square := by
  apply Certified.region_subset_closedDisc (.atom iso)
  exact openRegion_subset_region iso (root_spec iso).2.1

/-- The raw and separation-refined semantic-root interpretations agree. -/
theorem root_refined {p : Hex.ZPoly} (iso : Hex.DyadicRootIsolation p)
    (h : (Hex.mahlerPrec p : Int) ≤ iso.square.prec) :
    root iso = RefinedIsolation.root ⟨iso, h⟩ := rfl

end DyadicRootIsolation

private theorem list_mapM_isSome {α β : Type*} {f : α → Option β}
    {xs : List α} (h : ∀ x ∈ xs, (f x).isSome) :
    (xs.mapM f).isSome := by
  rw [Option.isSome_iff_exists]
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
      have hx := h x (List.mem_cons_self)
      have hxs : ∀ y ∈ xs, (f y).isSome := fun y hy =>
        h y (List.mem_cons_of_mem x hy)
      rw [Option.isSome_iff_exists] at hx
      obtain ⟨y, hy⟩ := hx
      obtain ⟨ys, hys⟩ := ih hxs
      exact ⟨y :: ys, by simp [hy, hys]⟩

/-- An option-valued array map succeeds when its function succeeds on every
input entry.  Public because `HexNumberFieldTheory` uses it to discharge
success of the embedding and refinement `mapM` pipelines. -/
theorem array_mapM_isSome {α β : Type*} {f : α → Option β}
    {xs : Array α} (h : ∀ x ∈ xs.toList, (f x).isSome) :
    (xs.mapM f).isSome := by
  have hlist := list_mapM_isSome h
  cases hmap : xs.mapM f with
  | none =>
      have hnone : xs.toList.mapM f = none := by
        calc
          xs.toList.mapM f = Array.toList <$> xs.mapM f := Array.toList_mapM.symm
          _ = none := by rw [hmap]; rfl
      rw [hnone] at hlist
      simp at hlist
  | some ys => simp

/-- The semantic content of a successful positive-degree isolation: as many
atoms as the degree, each at the driver target, with pairwise disjoint closed
circumscribed discs. -/
@[expose] def Enumerates (p : Hex.ZPoly) (target : Int)
    (atoms : Array (Hex.DyadicRootIsolation p)) : Prop :=
  atoms.size = (toPolyℂ p).natDegree ∧
    (∀ iso ∈ atoms.toList, target ≤ iso.square.prec) ∧
    ∀ {i j : Nat} (hi : i < atoms.size) (hj : j < atoms.size), i ≠ j →
      Disjoint (DyadicSquare.closedDisc atoms[i].square)
        (DyadicSquare.closedDisc atoms[j].square)

/-- The final check on floating-point-seeded atoms establishes the
enumeration contract. -/
theorem Seed.accepts_enumerates {p : Hex.ZPoly} {target : Int}
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (h : Hex.Seed.accepts target atoms = true) : Enumerates p target atoms := by
  simp only [Hex.Seed.accepts, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨hsize, hprec⟩, hdisj⟩ := h
  refine ⟨by rw [hsize, natDegree_toPolyℂ], fun iso hiso => hprec iso (by simpa using hiso), ?_⟩
  intro i j hi hj hij
  have hi' : i < (atoms.map (·.square)).size := by simpa using hi
  have hj' : j < (atoms.map (·.square)).size := by simpa using hj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · simpa using DyadicSquare.closedDisc_disjoint_of_pairwiseDisjoint hdisj hi' hj' hlt
  · simpa using (DyadicSquare.closedDisc_disjoint_of_pairwiseDisjoint hdisj hj' hi' hlt).symm

/-- The exact Cauchy-started branch establishes the enumeration contract. -/
theorem exactAtoms_enumerates {p : Hex.ZPoly} {target : Int}
    {strategy : Hex.AtomStrategy} (hdegree : 0 < p.natDegree)
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (hrun : Hex.exactAtoms? p target strategy hdegree = some atoms) :
    Enumerates p target atoms := by
  classical
  cases hall : Hex.isolateAll? p target #[Hex.Component.cauchy p hdegree] strategy with
  | none => simp [Hex.exactAtoms?, hall] at hrun
  | some rs =>
      have hmap : rs.mapM Hex.Certified.asAtom? = some atoms := by
        simpa only [Hex.exactAtoms?, hall, Option.bind_eq_bind, Option.bind_some]
          using hrun
      obtain ⟨hsize, hget⟩ := array_mapM_some_get hmap
      have hrel : ∀ (i : Nat) (hi : i < rs.size) (hj : i < atoms.size),
          rs[i] = .atom atoms[i] := by
        intro i hi hj
        have hm := hget i hi hj
        cases hri : rs[i] with
        | atom iso =>
            rw [hri] at hm
            have hiso : iso = atoms[i] := Option.some.inj hm
            simp [hiso]
        | cluster cl =>
            rw [hri] at hm
            simp [Hex.Certified.asAtom?] at hm
      have hsound := isolateAll_sound hall
      refine ⟨?_, ?_, ?_⟩
      · calc
          atoms.size = rs.size := hsize.symm
          _ = ∑ _i : Fin rs.size, 1 := by simp
          _ = ∑ i : Fin rs.size, Certified.count rs[i] := by
            apply Finset.sum_congr rfl
            intro i _
            change 1 = Certified.count rs[i.val]
            rw [hrel i.val i.isLt (by omega)]
            rfl
          _ = (toPolyℂ p).natDegree := isolateAll_count p hdegree hall
      · intro iso hiso
        obtain ⟨i, hiList, hir⟩ := List.getElem_of_mem hiso
        have hi : i < atoms.size := by simpa using hiList
        have hi' : i < rs.size := by simpa [hsize] using hi
        have hready := hsound.1 rs[i] (Array.getElem_mem_toList hi')
        rw [hrel i hi' hi] at hready
        rw [← hir]
        exact hready.1
      · intro i j hi hj hij
        have hi' : i < rs.size := by simpa [hsize] using hi
        have hj' : j < rs.size := by simpa [hsize] using hj
        have hdisj := hsound.2 hi' hj' hij
        rw [hrel i hi' hi, hrel j hj' hj] at hdisj
        exact hdisj

namespace Enumerates

variable {p : Hex.ZPoly} {target : Int} {atoms : Array (Hex.DyadicRootIsolation p)}

/-- Distinct indices of an enumeration select distinct semantic roots. -/
theorem roots_ne (he : Enumerates p target atoms)
    {i j : Nat} (hi : i < atoms.size) (hj : j < atoms.size) (hij : i ≠ j) :
    DyadicRootIsolation.root atoms[i] ≠ DyadicRootIsolation.root atoms[j] := by
  intro heq
  have hmemi := DyadicRootIsolation.root_mem_closedDisc atoms[i]
  rw [heq] at hmemi
  exact (Set.disjoint_left.mp (he.2.2 hi hj hij)) hmemi
    (DyadicRootIsolation.root_mem_closedDisc atoms[j])

/-- Every root belongs to an enumeration: its atoms select `natDegree`
distinct roots, and a polynomial has no more distinct roots than that. -/
theorem root_mem (he : Enumerates p target atoms) (hdegree : 0 < p.natDegree)
    {z : ℂ} (hzroot : (toPolyℂ p).IsRoot z) :
    ∃ iso ∈ atoms.toList, DyadicRootIsolation.root iso = z := by
  classical
  have hq : toPolyℂ p ≠ 0 := by
    intro hzero
    have hnat : (toPolyℂ p).natDegree = 0 := by rw [hzero]; simp
    rw [natDegree_toPolyℂ] at hnat
    omega
  let f : Fin atoms.size → ℂ := fun i => DyadicRootIsolation.root atoms[i]
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact he.roots_ne i.isLt j.isLt (fun h => hne (Fin.ext h)) hij
  have hsub : Finset.univ.image f ⊆ (toPolyℂ p).roots.toFinset := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    exact Multiset.mem_toFinset.mpr <|
      (mem_roots hq).mpr (DyadicRootIsolation.isRoot atoms[i])
  have hcard : (toPolyℂ p).roots.toFinset.card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, he.1]
    exact (Multiset.toFinset_card_le _).trans (card_roots' _)
  have hz : z ∈ Finset.univ.image f := by
    rw [Finset.eq_of_subset_of_card_le hsub hcard]
    exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr hzroot)
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hz
  exact ⟨atoms[i], Array.getElem_mem_toList i.isLt, hi⟩

end Enumerates

/-- Successful positive-degree isolation, through either the seeded or the
exact branch and for every root estimator, enumerates at the driver
target. -/
theorem isolateWith?_run (p : Hex.ZPoly) (h : Hex.HasOnlySimpleRoots p)
    (atomPrec : Int) (estimate : Hex.ZPoly → Array Hex.Seed.Approx)
    (strategy : Hex.AtomStrategy) (hdegree : 0 < p.natDegree)
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (hrun : p.isolateWith? h atomPrec estimate strategy = some atoms) :
    Enumerates p (max atomPrec (Hex.separationDepth p : Int)) atoms := by
  rw [Hex.ZPoly.isolateWith?, dite_eq_left hdegree] at hrun
  dsimp only at hrun
  split at hrun
  · split at hrun
    · rename_i hacc
      cases hrun
      exact Seed.accepts_enumerates hacc
    · exact exactAtoms_enumerates hdegree hrun
  · exact exactAtoms_enumerates hdegree hrun

/-- A successful non-positive-degree call is the nonzero constant branch and
returns no atoms, independently of strategy and estimator. -/
theorem isolateWith?_nonpositive (p : Hex.ZPoly)
    (h : Hex.HasOnlySimpleRoots p) (atomPrec : Int)
    (estimate : Hex.ZPoly → Array Hex.Seed.Approx)
    (strategy : Hex.AtomStrategy) (hdegree : ¬0 < p.natDegree)
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (hrun : p.isolateWith? h atomPrec estimate strategy = some atoms) :
    p.size ≠ 0 ∧ atoms = #[] := by
  rw [Hex.ZPoly.isolateWith?, dite_eq_right hdegree] at hrun
  by_cases hp : p.size = 0
  · simp [hp] at hrun
  · have hatoms : atoms = #[] := by
      simpa only [hp, ↓reduceIte, Option.some.injEq] using hrun.symm
    exact ⟨hp, hatoms⟩

/-- Successful isolation with any root estimator enumerates exactly the
distinct complex roots and meets the requested precision. The estimates are
untrusted: they affect only which branch produces the result. -/
theorem isolateWith?_sound (p : Hex.ZPoly) (h : Hex.HasOnlySimpleRoots p)
    (atomPrec : Int) (estimate : Hex.ZPoly → Array Hex.Seed.Approx)
    (strategy : Hex.AtomStrategy)
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (hrun : p.isolateWith? h atomPrec estimate strategy = some atoms) :
    (atoms.toList.map DyadicRootIsolation.root).toFinset =
        (toPolyℂ p).roots.toFinset ∧
      ∀ iso ∈ atoms.toList, atomPrec ≤ iso.square.prec := by
  classical
  by_cases hdegree : 0 < p.natDegree
  · have he := isolateWith?_run p h atomPrec estimate strategy hdegree hrun
    have hq : toPolyℂ p ≠ 0 := by
      intro hzero
      have hnat : (toPolyℂ p).natDegree = 0 := by rw [hzero]; simp
      rw [natDegree_toPolyℂ] at hnat
      omega
    constructor
    · ext z
      constructor
      · intro hz
        rw [List.mem_toFinset] at hz
        obtain ⟨iso, hiso, rfl⟩ := List.mem_map.mp hz
        exact Multiset.mem_toFinset.mpr <|
          (mem_roots hq).mpr (DyadicRootIsolation.isRoot iso)
      · intro hz
        obtain ⟨iso, hiso, hroot⟩ :=
          he.root_mem hdegree ((mem_roots hq).mp (Multiset.mem_toFinset.mp hz))
        rw [List.mem_toFinset]
        exact List.mem_map.mpr ⟨iso, hiso, hroot⟩
    · intro iso hiso
      exact (le_max_left atomPrec (Hex.separationDepth p : Int)).trans (he.2.1 iso hiso)
  · obtain ⟨hp, hatoms⟩ :=
      isolateWith?_nonpositive p h atomPrec estimate strategy hdegree hrun
    have hroots : (toPolyℂ p).roots = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro z hz
      exact not_isRoot_of_degree_not_pos p hp hdegree z <|
        (mem_roots (toPolyℂ_ne_zero p hp)).mp hz
    subst atoms
    simp [hroots]

/-- Successful positive-degree isolation enumerates at the driver target. -/
theorem isolateComplexRoots?_run (p : Hex.ZPoly) (h : Hex.HasOnlySimpleRoots p)
    (atomPrec : Int) (strategy : Hex.AtomStrategy)
    (hdegree : 0 < p.natDegree)
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (hrun : Hex.ZPoly.isolateComplexRoots? p h atomPrec strategy = some atoms) :
    Enumerates p (max atomPrec (Hex.separationDepth p : Int)) atoms :=
  isolateWith?_run p h atomPrec _ strategy hdegree hrun

/-- A successful non-positive-degree call is the nonzero constant branch and
returns no atoms, independently of strategy. -/
theorem isolateComplexRoots?_nonpositive (p : Hex.ZPoly)
    (h : Hex.HasOnlySimpleRoots p) (atomPrec : Int)
    (strategy : Hex.AtomStrategy) (hdegree : ¬0 < p.natDegree)
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (hrun : Hex.ZPoly.isolateComplexRoots? p h atomPrec strategy = some atoms) :
    p.size ≠ 0 ∧ atoms = #[] :=
  isolateWith?_nonpositive p h atomPrec _ strategy hdegree hrun

/-- Every returned atom meets the full driver target, not only the requested
atom precision. -/
theorem isolateComplexRoots?_prec (p : Hex.ZPoly) (h : Hex.HasOnlySimpleRoots p)
    (atomPrec : Int) (strategy : Hex.AtomStrategy)
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (hrun : Hex.ZPoly.isolateComplexRoots? p h atomPrec strategy = some atoms) :
    ∀ iso ∈ atoms.toList,
      max atomPrec (Hex.separationDepth p : Int) ≤ iso.square.prec := by
  by_cases hdegree : 0 < p.natDegree
  · exact (isolateComplexRoots?_run p h atomPrec strategy hdegree hrun).2.1
  · obtain ⟨-, hatoms⟩ :=
      isolateComplexRoots?_nonpositive p h atomPrec strategy hdegree hrun
    subst atoms
    simp

/-- Every successful isolation result can be wrapped as a
`RefinedIsolation`: the driver's separation target dominates `mahlerPrec`. -/
theorem isolateComplexRoots?_refined (p : Hex.ZPoly) (h : Hex.HasOnlySimpleRoots p)
    (atomPrec : Int) (strategy : Hex.AtomStrategy)
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (hrun : Hex.ZPoly.isolateComplexRoots? p h atomPrec strategy = some atoms) :
    ∀ iso ∈ atoms.toList, (Hex.mahlerPrec p : Int) ≤ iso.square.prec := by
  have hsepNat : Hex.mahlerPrec p ≤ Hex.separationDepth p := by
    rw [Hex.separationDepth]
    omega
  have hsep : (Hex.mahlerPrec p : Int) ≤
      (Hex.separationDepth p : Int) := by exact_mod_cast hsepNat
  intro iso hiso
  exact hsep.trans <| (le_max_right atomPrec
    (Hex.separationDepth p : Int)).trans <| isolateComplexRoots?_prec p h atomPrec
      strategy hrun iso hiso

/-- Distinct output atoms have disjoint closed circumscribed discs, for every
strategy. -/
theorem isolateComplexRoots?_disjoint (p : Hex.ZPoly) (h : Hex.HasOnlySimpleRoots p)
    (atomPrec : Int) (strategy : Hex.AtomStrategy)
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (hrun : Hex.ZPoly.isolateComplexRoots? p h atomPrec strategy = some atoms)
    {i j : Nat} (hi : i < atoms.size) (hj : j < atoms.size) (hij : i ≠ j) :
    Disjoint (DyadicSquare.closedDisc atoms[i].square)
      (DyadicSquare.closedDisc atoms[j].square) := by
  by_cases hdegree : 0 < p.natDegree
  · exact (isolateComplexRoots?_run p h atomPrec strategy hdegree hrun).2.2 hi hj hij
  · obtain ⟨-, hatoms⟩ :=
      isolateComplexRoots?_nonpositive p h atomPrec strategy hdegree hrun
    subst atoms
    simp at hi

/-- Distinct output indices select distinct semantic roots. -/
theorem isolateComplexRoots?_roots_ne (p : Hex.ZPoly) (h : Hex.HasOnlySimpleRoots p)
    (atomPrec : Int) (strategy : Hex.AtomStrategy)
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (hrun : Hex.ZPoly.isolateComplexRoots? p h atomPrec strategy = some atoms)
    {i j : Nat} (hi : i < atoms.size) (hj : j < atoms.size) (hij : i ≠ j) :
    DyadicRootIsolation.root atoms[i] ≠
      DyadicRootIsolation.root atoms[j] := by
  intro heq
  have hmemi := DyadicRootIsolation.root_mem_closedDisc atoms[i]
  rw [heq] at hmemi
  exact (Set.disjoint_left.mp
    (isolateComplexRoots?_disjoint p h atomPrec strategy hrun hi hj hij)) hmemi
    (DyadicRootIsolation.root_mem_closedDisc atoms[j])

/-- The number of returned atoms is the polynomial's complex natural degree.
Together with `isolateComplexRoots?_roots_ne`, this records that the exact enumeration has
no duplicate representatives. -/
theorem isolateComplexRoots?_count (p : Hex.ZPoly) (h : Hex.HasOnlySimpleRoots p)
    (atomPrec : Int) (strategy : Hex.AtomStrategy)
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (hrun : Hex.ZPoly.isolateComplexRoots? p h atomPrec strategy = some atoms) :
    atoms.size = (toPolyℂ p).natDegree := by
  by_cases hdegree : 0 < p.natDegree
  · exact (isolateComplexRoots?_run p h atomPrec strategy hdegree hrun).1
  · obtain ⟨-, hatoms⟩ :=
      isolateComplexRoots?_nonpositive p h atomPrec strategy hdegree hrun
    subst atoms
    rw [Array.size_empty, natDegree_toPolyℂ]
    exact Nat.eq_zero_of_not_pos hdegree |>.symm

/-- Every root belongs to one of the atoms returned by successful
positive-degree isolation. -/
theorem isolateComplexRoots?_root_mem_of_pos (p : Hex.ZPoly)
    (h : Hex.HasOnlySimpleRoots p) (atomPrec : Int)
    (strategy : Hex.AtomStrategy) (hdegree : 0 < p.natDegree)
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (hrun : Hex.ZPoly.isolateComplexRoots? p h atomPrec strategy = some atoms)
    {z : ℂ} (hzroot : (toPolyℂ p).IsRoot z) :
    ∃ iso ∈ atoms.toList, DyadicRootIsolation.root iso = z :=
  (isolateComplexRoots?_run p h atomPrec strategy hdegree hrun).root_mem hdegree hzroot

/-- Successful isolation enumerates exactly the distinct complex roots and
meets the requested precision, for every strategy and every executable edge
case. -/
theorem isolateComplexRoots?_sound (p : Hex.ZPoly) (h : Hex.HasOnlySimpleRoots p)
    (atomPrec : Int) (strategy : Hex.AtomStrategy)
    {atoms : Array (Hex.DyadicRootIsolation p)}
    (hrun : Hex.ZPoly.isolateComplexRoots? p h atomPrec strategy = some atoms) :
    (atoms.toList.map DyadicRootIsolation.root).toFinset =
        (toPolyℂ p).roots.toFinset ∧
      ∀ iso ∈ atoms.toList, atomPrec ≤ iso.square.prec :=
  isolateWith?_sound p h atomPrec _ strategy hrun

end

end HexRootsTheory

namespace Hex.DyadicRootIsolation

/-- Field-notation alias for an atom's semantic root. -/
noncomputable abbrev root {p : Hex.ZPoly} (iso : Hex.DyadicRootIsolation p) : ℂ :=
  HexRootsTheory.DyadicRootIsolation.root iso

end Hex.DyadicRootIsolation
