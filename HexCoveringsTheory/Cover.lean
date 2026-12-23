/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.Refute
public import HexCoveringsTheory.Ambient
public import HexResultantTheory.CollinsMv

/-!
# Soundness of refutation certificates

`checkRefutation_sound`: a refutation certificate accepted by
`Hex.Coverings.Cert.checkRefutation n φ` shows that `φ` has no real solution.

The proof is an induction over the covering tree. A path of cells over `ℝᵏ` satisfies
`PathGood` when its set is preconnected and the subfamilies of its levels are sign-invariant on
it. At a covering of coordinate `k` over such a path:

* the checked product identities make the Collins projection of the family sign-invariant on
  the base (`projection_signInvariant`, through `HexResultantTheory`'s
  `signInvariant_collinsProjection_of_scaled`), so the family and each subfamily are delineated
  over the base;
* the chain cells cover the cylinder and each lies in the cell of its assigned child
  (`contains_sound`), and each child cell is valid for its subfamily (`checkSector_valid`), so
  appending it keeps the path good (`PathGood.snoc`);
* at a conflict, every atom with a known sign is a product of path members, hence sign-invariant,
  and the formula is false from those signs (`checkConflict_sound`).
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set

namespace HexCoveringsTheory

/-- The invariant of a path of `k` levels. -/
structure PathGood (path : Cert.Path) (k : ℕ) : Prop where
  /-- The path has one level for each base coordinate. -/
  length : path.length = k
  /-- Every exponent list of every member of every level has at most `k` entries, so members read
  only the first `k` coordinates. -/
  arity : ∀ l ∈ path, ∀ f ∈ l.family, ∀ u ∈ f, u.1.length ≤ k
  /-- The set of the path in `ℝᵏ` is preconnected. -/
  conn : IsPreconnected (pathSet path k)
  /-- Every subfamily member of every level (`IsFactor`) is sign-invariant on the set of the
  path. -/
  sign : ∀ x, IsFactor path x →
    SignInvariant (fun z : Fin k → ℝ ↦ Kernel.evalPoly (List.ofFn z) x.1) (pathSet path k)

/-- A factor of a path, a subfamily member of one of its levels, is a member of the family of
that level. -/
theorem IsFactor.mem {path : Cert.Path} {x : KPoly × ℕ} (h : IsFactor path x) :
    ∃ l ∈ path, x.1 ∈ l.family := by
  obtain ⟨j, l, m, -, hl, -, hm⟩ := h
  exact ⟨l, List.mem_of_getElem? hl, List.mem_of_getElem? hm⟩

/-- A function with a nonzero multiple equal to a product of sign-invariant factors is
sign-invariant. -/
theorem signInvariant_of_identity {k : ℕ} {S : Set (Fin k → ℝ)} {q : KPoly} {c d : ℤ}
    (hc : c ≠ 0) {fs : List (KPoly × ℕ)}
    (hfs : ∀ x ∈ fs, SignInvariant (fun z : Fin k → ℝ ↦ Kernel.evalPoly (List.ofFn z) x.1) S)
    (hid : ∀ z : Fin k → ℝ, (c : ℝ) * Kernel.evalPoly (List.ofFn z) q =
      d * (fs.map fun x ↦ Kernel.evalPoly (List.ofFn z) x.1 ^ x.2).prod) :
    SignInvariant (fun z : Fin k → ℝ ↦ Kernel.evalPoly (List.ofFn z) q) S := by
  rw [signInvariant_def]
  intro z hz w hw
  have hprod := sgn_prod_eq (T := S) (ρ₀ := w) (fs := fs)
    (fun x hx ρ hρ ↦ by simp only [sgn]; rw [signInvariant_def.1 (hfs x hx) ρ hρ w hw]) hz
  simp only [sgn] at hprod
  have hprod' : SignType.sign (fs.map fun x ↦ Kernel.evalPoly (List.ofFn z) x.1 ^ x.2).prod =
      SignType.sign (fs.map fun x ↦ Kernel.evalPoly (List.ofFn w) x.1 ^ x.2).prod := by
    have hinj : ∀ a b : SignType, (a : ℤ) = b → a = b := by decide
    exact hinj _ _ hprod
  have e (z : Fin k → ℝ) : Kernel.evalPoly (List.ofFn z) q =
      ((d : ℝ) / c) * (fs.map fun x ↦ Kernel.evalPoly (List.ofFn z) x.1 ^ x.2).prod := by
    rw [div_mul_eq_mul_div, eq_div_iff (Int.cast_ne_zero.2 hc), mul_comm, hid z]
  simp only [e, sign_mul, hprod']

/-- The projection's determinant is the Laplace determinant. -/
theorem lawfulDet_detSquare {k : ℕ} : DensePoly.Subresultant.LawfulDet (@Poly.detSquare k) :=
  DensePoly.Subresultant.lawfulDet_det

variable {path : Cert.Path} {k : ℕ} {fam : List KPoly}

/-- **Projection.** The checked product identities of a covering make the Collins projection of
its family sign-invariant on the base. -/
theorem projection_signInvariant (hgood : PathGood path k) {proj : List Cert.Prod}
    (h : ((Cert.projection k fam).length == proj.length &&
      ((Cert.projection k fam).zip proj).all fun ((q, pr) : KPoly × Cert.Prod) ↦
        pr.check path k q) = true) :
    ∀ q ∈ (fam.map (member k)).toFinset.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) (pathSet path k) := by
  have key := signInvariant_collinsProjection_of_scaled lawfulDet_detSquare
    (fam.map fun f ↦ MvPoly.rename Mono.lex (Cert.toFront k)
      (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))
    (pathSet path k) ((Cert.projection k fam).map fun l ↦ (MvPoly.Kernel.denote l : RealFormula.Poly k))
    (fun q hq ↦ ?_) (fun q' hq' ↦ ?_)
  · intro q hq
    apply key
    convert hq using 3
    rw [List.map_map]
    rfl
  · rw [List.map_map] at hq
    rcases mem_projection (fam := fam) hq with h0 | hmem
    · exact Or.inl h0
    · refine Or.inr ⟨1, one_ne_zero, List.mem_map.2 ⟨_, hmem, ?_⟩⟩
      rw [MvPoly.Kernel.denote_toList]
      apply HexMvPolyTheory.toMvPolynomial_injective
      simp
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hq'
    obtain ⟨pr, hpr⟩ := exists_prod_of_check h l hl
    obtain ⟨hc, -, fs, hfs, hid⟩ := Prod.check_sound hpr hgood.arity (arity_of_mem_projection hl)
    have := signInvariant_of_identity hc (fun x hx ↦ hgood.sign x (hfs x hx))
      (fun z ↦ hid _ (by simp))
    convert this using 2 with z
    rw [HexMvPolyTheory.eval₂_toMvPolynomial]
    exact (evalPoly_ofFn (arity_of_mem_projection hl) z).symm

/-- If the subfamily `members` contains every member that defines the cell (the member of a
section, or the members of the finite bounds of a sector), the cell has the same set over the
subfamily as over the whole family. -/
private theorem set_subBase_iff {members : List ℕ} {S : Set (Fin k → ℝ)} {cell : Cert.Cell}
    (hbounds : ∀ g ∈ cell.bounds, g ∈ members) {z : S × ℝ} :
    z ∈ cell.toCell.set (subBase fam members S) ↔ z ∈ cell.toCell.set (onBase fam S) := by
  cases cell with
  | root m a =>
    have hm : m ∈ members := hbounds m (by simp [Cert.Cell.bounds])
    simp only [Cert.Cell.toCell, Cell.mem_set_root, subBase, hm, ite_true]
  | sector lo hi =>
    simp only [Cert.Cell.toCell, Cell.mem_set_sector]
    rw [below_subBase fun β h ↦ hbounds _ (by simp [Cert.Cell.bounds, h]),
      above_subBase fun β h ↦ hbounds _ (by simp [Cert.Cell.bounds, h])]

/-- A point of the set of `path ++ [l]` in `ℝ^(k+1)` projects to a point of the set of `path`,
and its last coordinate lies in the cell of `l` over that projection. -/
theorem init_mem_pathSet {l : Cert.Level} (hk : path.length = k) {ρ : Fin (k + 1) → ℝ}
    (h : ρ ∈ pathSet (path ++ [l]) (k + 1)) :
    Fin.init ρ ∈ pathSet path k ∧
      (List.ofFn (Fin.init ρ), ρ (Fin.last k)) ∈ l.cell.toCell.set (famFibre l.family) := by
  have e : List.ofFn ρ = List.ofFn (Fin.init ρ) ++ [ρ (Fin.last k)] := by
    rw [← ofFn_snoc, Fin.snoc_init_self]
  change InPath _ (List.ofFn ρ) at h
  rw [inPath_append, e, hk] at h
  obtain ⟨h1, h2⟩ := h
  have hlen : (List.ofFn (Fin.init ρ)).length = k := List.length_ofFn
  refine ⟨?_, ?_⟩
  · change InPath path _
    rw [← InPath.take (m := k) (by omega)] at h1
    simpa [List.take_left' hlen] using h1
  · simpa [List.take_left' hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right,
      hlen] using h2

/-- A point of the set of `path` with a new coordinate in the cell of `l` over it is a point of
the set of `path ++ [l]`. -/
theorem mem_pathSet_snoc {l : Cert.Level} (hk : path.length = k) {x : Fin k → ℝ} {t : ℝ}
    (hx : x ∈ pathSet path k)
    (ht : (List.ofFn x, t) ∈ l.cell.toCell.set (famFibre l.family)) :
    (Fin.snoc x t : Fin (k + 1) → ℝ) ∈ pathSet (path ++ [l]) (k + 1) := by
  change InPath _ _
  have hlen : (List.ofFn x).length = k := List.length_ofFn
  rw [ofFn_snoc, inPath_append, hk]
  refine ⟨?_, ?_⟩
  · rw [← InPath.take (m := k) (by omega)]
    have hx' : InPath path (List.ofFn x) := hx
    simpa [List.take_left' hlen] using hx'
  · simpa [List.take_left' hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right,
      hlen] using ht

/-- The set of a path extended by a child cell is the image of the cell over the path's set,
appending the new coordinate. -/
theorem pathSet_append_eq_image (hk : path.length = k) {members : List ℕ} {cell : Cert.Cell}
    (hbounds : ∀ g ∈ cell.bounds, g ∈ members) :
    pathSet (path ++ [⟨cell, fam, members⟩]) (k + 1) =
      snocCylinder (pathSet path k) '' cell.toCell.set (subBase fam members (pathSet path k)) := by
  ext ρ
  constructor
  · intro h
    obtain ⟨hx, ht⟩ := init_mem_pathSet hk h
    refine ⟨(⟨Fin.init ρ, hx⟩, ρ (Fin.last k)), ?_, by simp [snocCylinder, Fin.snoc_init_self]⟩
    rw [set_subBase_iff hbounds, mem_set_onBase]
    exact ht
  · rintro ⟨z, hz, rfl⟩
    rw [set_subBase_iff hbounds, mem_set_onBase] at hz
    exact mem_pathSet_snoc hk z.1.2 hz

/-- **Extending a path.** A child cell valid for its subfamily over a good path, with the
subfamily delineated over the path's set, extends it to a good path. -/
theorem PathGood.snoc (hgood : PathGood path k) (hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    {members : List ℕ} {cell : Cert.Cell} (hbounds : ∀ g ∈ cell.bounds, g ∈ members)
    (D : Delineation (subBase fam members (pathSet path k))) {x₀ : pathSet path k}
    (hvalid : cell.toCell.Valid (subBase fam members _) x₀) :
    PathGood (path ++ [⟨cell, fam, members⟩]) (k + 1) := by
  set S := pathSet path k
  have himage := pathSet_append_eq_image (fam := fam) hgood.length hbounds
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 ⟨⟨_, x₀.2⟩, hgood.conn⟩
  refine ⟨by simp [hgood.length], fun l hl f hf u hu ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · rcases List.mem_append.1 hl with hl | hl
    · exact (hgood.arity l hl f hf u hu).trans (Nat.le_succ k)
    · rw [List.mem_singleton] at hl
      subst hl
      exact (hfam f hf u hu).le
  · rw [himage]
    exact ((cell.toCell.isConnected D hvalid).image _
      (continuous_snocCylinder S).continuousOn).isPreconnected
  · obtain ⟨j, l, m, hj, hl, hm, hf⟩ := hx
    rcases Nat.lt_or_ge (j - 1) path.length with hjl | hjl
    · -- a member of an earlier level depends on the base coordinates only
      rw [List.getElem?_append_left hjl] at hl
      have hold := hgood.sign x ⟨j, l, m, hj, hl, hm, hf⟩
      have harity : ∀ u ∈ x.1, u.1.length ≤ k :=
        hgood.arity l (List.mem_of_getElem? hl) x.1 (List.mem_of_getElem? hf)
      rw [signInvariant_def] at hold ⊢
      intro ρ hρ ρ' hρ'
      have e (ρ : Fin (k + 1) → ℝ) :
          Kernel.evalPoly (List.ofFn ρ) x.1 = Kernel.evalPoly (List.ofFn (Fin.init ρ)) x.1 := by
        rw [← evalPoly_take _ harity, ofFn_take ρ (Nat.le_succ k)]
        rfl
      simp only [e]
      exact hold _ (init_mem_pathSet hgood.length hρ).1 _ (init_mem_pathSet hgood.length hρ').1
    · -- a member of the new level
      have hjl' : j - 1 = path.length := by
        by_contra hne
        rw [List.getElem?_eq_none (by simp; omega)] at hl
        contradiction
      rw [hjl', List.getElem?_append_right le_rfl, Nat.sub_self] at hl
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
      subst hl
      have hnew := Cell.signInvariant D hvalid m
      rw [himage, signInvariant_image]
      convert hnew using 2 with z
      have hf' : fam.getD m [] = x.1 := by simp [List.getD_eq_getElem?_getD, hf]
      simp only [Function.comp_apply, snocCylinder, ofFn_snoc, subBase, hm, ite_true, onBase,
        famFibre, hf']
      rw [eval_fibre (by simpa using fun u hu ↦ (hfam _ (List.mem_of_getElem? hf) u hu).le)]

/-- Sign-invariance on a good path, read at points of the ambient space. -/
theorem PathGood.sgn_eq (hgood : PathGood path k) {n : ℕ} (hkn : k ≤ n) {x : KPoly × ℕ}
    (hx : IsFactor path x) {ρ ρ' : Fin n → ℝ} (hρ : InPath path (List.ofFn ρ))
    (hρ' : InPath path (List.ofFn ρ')) :
    sgn (Kernel.evalPoly (List.ofFn ρ) x.1) = sgn (Kernel.evalPoly (List.ofFn ρ') x.1) := by
  obtain ⟨l, hl, hf⟩ := hx.mem
  have harity := hgood.arity l hl x.1 hf
  have hmem (ρ : Fin n → ℝ) (hρ : InPath path (List.ofFn ρ)) :
      (fun i : Fin k ↦ ρ (Fin.castLE hkn i)) ∈ pathSet path k := by
    change InPath path _
    rw [← ofFn_take ρ hkn, InPath.take hgood.length.le]
    exact hρ
  have e (ρ : Fin n → ℝ) : Kernel.evalPoly (List.ofFn ρ) x.1 =
      Kernel.evalPoly (List.ofFn fun i : Fin k ↦ ρ (Fin.castLE hkn i)) x.1 := by
    rw [← ofFn_take ρ hkn, evalPoly_take _ harity]
  rw [e, e, sgn, sgn, signInvariant_def.1 (hgood.sign x hx) _ (hmem ρ hρ) _ (hmem ρ' hρ')]

/-- The point of a checked sample lies in the path. -/
def SampleIn (path : Cert.Path) (s : LiteralSample) : Prop :=
  ∀ I θ, s.interval? = some I → rootsOf s I = {θ} → InPath path (samplePoint s.coords θ)

/-- If the counts of the chain point `p` are computed (`p.counts = some cs`) and the checker's
path test `Cert.memPath cs path` accepts, then the real point of the sample of `p`, at the root
`θ` of its defining polynomial in its isolating interval, lies in the cells of `path`. -/
private theorem sampleIn_of_memPath {path : Cert.Path} {p : Cert.Point} {cs : Cert.Counts}
    (hpc : p.counts = some cs) (h : Cert.memPath cs path = true) : SampleIn path p.sample := by
  intro I' θ' hI' hθ'
  obtain ⟨I, θ, hI, hθ, -, hs⟩ := Point.counts_sound hpc
  obtain rfl : I' = I := Option.some.inj (hI'.symm.trans hI)
  obtain rfl : θ' = θ := Finset.singleton_injective (hθ'.symm.trans hθ)
  exact hs.memPath h

/-- The checks common to every child of a covering, apart from its place in the path. -/
abbrev ChildCore (k : ℕ) (fam : List KPoly) (pts : List (Cert.Boundary × Cert.Counts))
    (cell : Cert.Cell) (members : List ℕ) (point : Cert.Point) (cs : Cert.Counts) : Prop :=
  (point.sample.coords.length == k + 1 && members.all (· < fam.length) &&
    cell.bounds.all members.contains && cell.mem cs (k + 1) fam &&
    Cert.checkSector cs (k + 1) fam pts members cell) = true

/-- The checks common to every child of a covering. -/
private abbrev ChildCheck (path : Cert.Path) (k : ℕ) (fam : List KPoly)
    (pts : List (Cert.Boundary × Cert.Counts)) (cell : Cert.Cell) (members : List ℕ)
    (point : Cert.Point) (cs : Cert.Counts) : Prop :=
  (point.sample.coords.length == k + 1 && members.all (· < fam.length) &&
    cell.bounds.all members.contains && Cert.memPath cs path && cell.mem cs (k + 1) fam &&
    Cert.checkSector cs (k + 1) fam pts members cell) = true

/-- The checks of a child split into the checks that do not mention the path (`ChildCore`) and
membership of its sample in the path: if the counts of `point` are `cs` and `ChildCheck` accepts,
then `ChildCore` holds and the real point of the sample lies in the cells of `path`. -/
private theorem ChildCheck.core {path : Cert.Path} {k : ℕ} {fam : List KPoly}
    {pts : List (Cert.Boundary × Cert.Counts)} {cell : Cert.Cell} {members : List ℕ}
    {point : Cert.Point} {cs : Cert.Counts} (hpc : point.counts = some cs)
    (h : ChildCheck path k fam pts cell members point cs) :
    ChildCore k fam pts cell members point cs ∧ SampleIn path point.sample := by
  simp only [ChildCheck, ChildCore, Bool.and_eq_true] at h ⊢
  exact ⟨by tauto, sampleIn_of_memPath hpc (by tauto)⟩

/-- Under Collins' operator, a sign-invariant projection delineates every subfamily. -/
theorem nonempty_subDelineation (hgood : PathGood path k)
    (hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    (hproj : ∀ q ∈ (fam.map (member k)).toFinset.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) (pathSet path k))
    (members : List ℕ) (hne : Nonempty (pathSet path k)) :
    Nonempty (Delineation (subBase fam members (pathSet path k))) :=
  nonempty_delineation hgood.conn hfam hproj (· ∈ members)

/-- Under Collins' operator, a sign-invariant projection delineates the family. -/
theorem nonempty_famDelineation (hgood : PathGood path k)
    (hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    (hproj : ∀ q ∈ (fam.map (member k)).toFinset.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) (pathSet path k))
    (hne : Nonempty (pathSet path k)) :
    Nonempty (Delineation (onBase fam (pathSet path k))) := by
  simpa using nonempty_delineation hgood.conn hfam hproj fun _ ↦ True

/-- **A checked child cell.** The checks common to every child of a covering over a path of
`k` levels make its cell valid for its subfamily at the child's point, and place the child's
point in the extended path. -/
theorem child_valid (hk : path.length = k) {members : List ℕ}
    (D : RootStack (onBase fam (pathSet path k))) {pts : List (Cert.Boundary × Cert.Counts)}
    (hpts : ∀ p ∈ pts, ∃ i, IdxOK D p i) {cell : Cert.Cell}
    {point : Cert.Point} {cs : Cert.Counts} (hpc : point.counts = some cs)
    (h : ChildCore k fam pts cell members point cs) (hin : SampleIn path point.sample) :
    (∀ g ∈ cell.bounds, g ∈ members) ∧
      (∃ x₀ : pathSet path k, cell.toCell.Valid (subBase fam members _) x₀) ∧
      ∃ I θ, point.sample.interval? = some I ∧ rootsOf point.sample I = {θ} ∧
        (∀ c ∈ point.sample.coords, 0 < c.2) ∧ point.sample.coords.length = k + 1 ∧
        InPath (path ++ [⟨cell, fam, members⟩]) (samplePoint point.sample.coords θ) := by
  simp only [ChildCore, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hlen, -⟩, hbounds⟩, hcm⟩, hsec⟩ := h
  obtain ⟨I, θ, hI, hθ, hcs, hs⟩ := Point.counts_sound hpc
  set y := samplePoint point.sample.coords θ
  have hylen : y.length = k + 1 := by simp [y, samplePoint, hlen]
  have hpath : InPath path y := hin I θ hI hθ
  have hx := bx_mem hk (by omega) hpath
  refine ⟨hbounds, ⟨⟨_, hx⟩, checkSector_valid D hpts hs hylen hx hbounds hcm hsec⟩, I, θ, hI,
    hθ, hcs, hlen, ?_⟩
  rw [inPath_append, hk]
  exact ⟨hpath, by simpa using hs.mem hcm⟩

/-- **A child.** The checks common to every child of a covering over a good path make the
extended path good and place the child's point in it. -/
theorem child_good (hgood : PathGood path k) (hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    {members : List ℕ}
    (hsub : Nonempty (pathSet path k) →
      Nonempty (Delineation (subBase fam members (pathSet path k))))
    (D : RootStack (onBase fam (pathSet path k))) {pts : List (Cert.Boundary × Cert.Counts)}
    (hpts : ∀ p ∈ pts, ∃ i, IdxOK D p i) {cell : Cert.Cell}
    {point : Cert.Point} {cs : Cert.Counts} (hpc : point.counts = some cs)
    (h : ChildCore k fam pts cell members point cs) (hin : SampleIn path point.sample) :
    PathGood (path ++ [⟨cell, fam, members⟩]) (k + 1) ∧
      ∃ I θ, point.sample.interval? = some I ∧ rootsOf point.sample I = {θ} ∧
        (∀ c ∈ point.sample.coords, 0 < c.2) ∧ point.sample.coords.length = k + 1 ∧
        InPath (path ++ [⟨cell, fam, members⟩]) (samplePoint point.sample.coords θ) := by
  obtain ⟨hbounds, ⟨x₀, hvalid⟩, hpt⟩ := child_valid hgood.length D hpts hpc h hin
  obtain ⟨Dsub⟩ := hsub ⟨x₀⟩
  exact ⟨hgood.snoc hfam hbounds Dsub hvalid, hpt⟩

/-- **Nonempty children.** A checked child cell over a path of `k` levels, whose subfamily has a
stack over the path's set, meets the fibre over every point of the path's set. -/
theorem child_nonempty (hk : path.length = k) {members : List ℕ}
    (hsub : Nonempty (pathSet path k) →
      Nonempty (RootStack (subBase fam members (pathSet path k))))
    (D : RootStack (onBase fam (pathSet path k))) {pts : List (Cert.Boundary × Cert.Counts)}
    (hpts : ∀ p ∈ pts, ∃ i, IdxOK D p i) {cell : Cert.Cell}
    {point : Cert.Point} {cs : Cert.Counts} (hpc : point.counts = some cs)
    (h : ChildCore k fam pts cell members point cs) (hin : SampleIn path point.sample)
    {z : List ℝ} (hz : z.length = k) (hzp : InPath path z) :
    ∃ t, InPath (path ++ [⟨cell, fam, members⟩]) (z ++ [t]) := by
  obtain ⟨hbounds, ⟨x₀, hvalid⟩, -⟩ := child_valid hk D hpts hpc h hin
  obtain ⟨Dsub⟩ := hsub ⟨x₀⟩
  have hxz := bx_mem hk hz.ge hzp
  obtain ⟨t, ht⟩ := (Dsub.isStackCell hvalid).exists_mem Dsub.D ⟨bx k z, hxz⟩
  refine ⟨t, ?_⟩
  rw [set_subBase_iff hbounds, mem_set_onBase, ofFn_bx hz.ge] at ht
  rw [inPath_append, hk]
  constructor
  · rw [← InPath.take (m := k) hk.le]
    simpa [List.take_left' hz] using hzp
  · simpa [List.take_left' hz, List.getD_eq_getElem?_getD, List.getElem?_append_right, hz,
      List.take_of_length_le hz.le] using ht

section Induction

variable {n : ℕ} {φ : Kernel.Body}

/-- Soundness of coverings checked with fuel `fuel`. -/
def CoverOK (n : ℕ) (φ : Kernel.Body) (fuel : ℕ) : Prop :=
  ∀ path k cover, PathGood path k → k + 1 ≤ n → Cert.checkCover n φ fuel path k cover = true →
    ∀ ρ : Fin n → ℝ, InPath path (List.ofFn ρ) → ¬ φ.toProp ρ

/-- Soundness of children checked with fuel `fuel`. -/
def NodeOK (n : ℕ) (φ : Kernel.Body) (fuel : ℕ) : Prop :=
  ∀ (path : Cert.Path) (k : ℕ) (fam : List KPoly) (pts : List (Cert.Boundary × Cert.Counts))
    (node : Cert.Node), PathGood path k → k + 1 ≤ n →
    (∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) →
    (∀ q ∈ (fam.map (member k)).toFinset.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) (pathSet path k)) →
    ∀ D : RootStack (onBase fam (pathSet path k)), (∀ p ∈ pts, ∃ i, IdxOK D p i) →
    Cert.checkNode n φ fuel path k fam pts node = true →
    ∀ ρ : Fin n → ℝ, InPath (path ++ [⟨node.head.1, fam, node.head.2.1⟩]) (List.ofFn ρ) →
      ¬ φ.toProp ρ

/-- A list `y` of length `m ≤ n`, read as a point of `ℝⁿ` padded by zeros and truncated to `m`
coordinates, is `y` again. -/
theorem take_ofFn_getD {y : List ℝ} {m : ℕ} (hmn : m ≤ n) (hy : y.length = m) :
    (List.ofFn fun i : Fin n ↦ y.getD i 0).take m = y := by
  rw [ofFn_take _ hmn]
  have : List.ofFn (fun i : Fin m ↦ y.getD (Fin.castLE hmn i) 0) = y.take m := ofFn_getD hy.ge
  rw [List.take_of_length_le hy.le] at this
  exact this

/-- The induction step for children: soundness of coverings checked with fuel `fuel` gives
soundness of children checked with fuel `fuel + 1`. -/
private theorem node_sound (hφ : φ.Valid n) {fuel : ℕ} (ih : CoverOK n φ fuel) :
    NodeOK n φ (fuel + 1) := by
  intro path k fam pts node hgood hkn hfam hproj D hpts h ρ hρ
  cases node with
  | conflict cell members point atoms =>
    simp only [Cert.checkNode, Cert.Node.head] at h ⊢
    split at h
    · contradiction
    · rename_i cs hpc
      rw [Bool.and_eq_true] at h
      obtain ⟨hc, hconf⟩ := h
      rw [Cert.checkSectorWalk_eq (Point.counts_coherent hpc)
        (fun p hp ↦ (hpts p hp).elim fun _ h ↦ h.coherent D)] at hc
      replace hc := ChildCheck.core hpc hc
      obtain ⟨hgood', I, θ, hI, hθ, hcs, hlen, hy⟩ := child_good hgood hfam
        (nonempty_subDelineation hgood hfam hproj members) D hpts hpc hc.1 hc.2
      set y := samplePoint point.sample.coords θ
      have hylen : y.length = k + 1 := by simp [y, samplePoint, hlen]
      have hpt := take_ofFn_getD hkn hylen
      have hρ₀ : InPath (path ++ [⟨cell, fam, members⟩])
          (List.ofFn fun i : Fin n ↦ y.getD i 0) := by
        rw [← InPath.take (m := k + 1) (by simp [hgood.length]), hpt]
        exact hy
      exact checkConflict_sound hφ hI hθ hcs hlen hkn
        (fun l hl f hf u hu ↦ (hgood'.arity l hl f hf u hu).trans hkn)
        (T := {ρ | InPath (path ++ [(⟨cell, fam, members⟩ : Cert.Level)]) (List.ofFn ρ)}) hpt
        (fun x hx ρ hρ ↦ hgood'.sgn_eq hkn hx hρ hρ₀) hconf ρ hρ
  | split cell members point cover =>
    simp only [Cert.checkNode, Cert.Node.head] at h ⊢
    split at h
    · contradiction
    · rename_i cs hpc
      rw [Bool.and_eq_true] at h
      obtain ⟨hc, hsplit⟩ := h
      rw [Cert.checkSectorWalk_eq (Point.counts_coherent hpc)
        (fun p hp ↦ (hpts p hp).elim fun _ h ↦ h.coherent D)] at hc
      replace hc := ChildCheck.core hpc hc
      obtain ⟨hgood', -⟩ := child_good hgood hfam
        (nonempty_subDelineation hgood hfam hproj members) D hpts hpc hc.1 hc.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsplit
      exact ih _ _ cover hgood' (by omega) hsplit.2 ρ hρ

/-- If every element `a` of `l` has some `b` with `R a b`, then `l` is related by
`List.Forall₂ R` to some list. -/
theorem exists_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, R a b) → ∃ l', List.Forall₂ R l l'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨l', hl'⟩ := exists_forall₂ fun a' ha' ↦ h a' (List.mem_cons_of_mem _ ha')
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

/-- A chain point: a root of the family, in the path. -/
def ChainOK (path : Cert.Path) (k : ℕ) (fam : List KPoly) (p : Cert.Boundary × Cert.Counts) :
    Prop :=
  p.1.point.sample.coords.length = k + 1 ∧ SampleIn path p.1.point.sample ∧ p.1.aliases ≠ [] ∧
    ∀ β ∈ p.1.aliases, Cert.isRootOf p.2 (k + 1) fam β.1 β.2 = true

/-- If reading the counts of every bound of `chain` gives `pts`, and the checker accepts every
point of `pts` (sample of length `k + 1`, sample in the path, a nonempty alias list, and
`isRootOf` certifying for each alias `(m, a)` that the last sample coordinate is the root of
index `a` of member `m`), then every point of `pts` satisfies `ChainOK`. -/
private theorem chainOK_of_check {path : Cert.Path} {k : ℕ} {fam : List KPoly}
    {chain : List Cert.Boundary} {pts : List (Cert.Boundary × Cert.Counts)}
    (hmapM : chain.mapM (fun b ↦ b.point.counts.map (b, ·)) = some pts)
    (hptsc : pts.all (fun (b, cs) ↦ b.point.sample.coords.length == k + 1 &&
      Cert.memPath cs path && !b.aliases.isEmpty &&
      b.aliases.all fun (m, a) ↦ Cert.isRootOf cs (k + 1) fam m a) = true) :
    ∀ p ∈ pts, ChainOK path k fam p := by
  intro p hp
  obtain ⟨b, -, hbp⟩ := mem_of_mapM hmapM p hp
  simp only [Option.map_eq_some_iff] at hbp
  obtain ⟨cs, hcs, rfl⟩ := hbp
  have hc := List.all_eq_true.1 hptsc _ hp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at hc
  obtain ⟨⟨⟨hlen, hmp⟩, hne⟩, hal⟩ := hc
  exact ⟨hlen, sampleIn_of_memPath hcs hmp, hne, fun β hβ ↦ hal β hβ⟩

/-- Every checked chain point lies at a stack position of any delineation of the family. -/
theorem idxOK_of_check {path : Cert.Path} {k : ℕ} {fam : List KPoly} (hk : path.length = k)
    (D : RootStack (onBase fam (pathSet path k)))
    {chain : List Cert.Boundary} {pts : List (Cert.Boundary × Cert.Counts)}
    (hmapM : chain.mapM (fun b ↦ b.point.counts.map (b, ·)) = some pts)
    (hok : ∀ p ∈ pts, ChainOK path k fam p) :
    ∀ p ∈ pts, ∃ i, IdxOK D p i := by
  intro p hp
  obtain ⟨b, -, hbp⟩ := mem_of_mapM hmapM p hp
  simp only [Option.map_eq_some_iff] at hbp
  obtain ⟨cs, hcs, rfl⟩ := hbp
  obtain ⟨I, θ, hI, hθ, -, hs⟩ := Point.counts_sound hcs
  obtain ⟨hlen, hin, hne, hal⟩ := hok _ hp
  exact exists_idxOK hk D
    ⟨hs, by simp [samplePoint, hlen], hin I θ hI hθ, fun β hβ ↦ hal β hβ⟩ hne

/-- **Coverage.** A checked chain over a good path, with every chain cell assigned to a cell
containing it, covers the cylinder: every point over the path lies in an assigned cell. -/
theorem exists_assigned {path : Cert.Path} {k : ℕ} {fam : List KPoly} (hk : path.length = k)
    (hD : Nonempty (pathSet path k) → Nonempty (RootStack (onBase fam (pathSet path k))))
    {chain : List Cert.Boundary} {pts : List (Cert.Boundary × Cert.Counts)}
    (hmapM : chain.mapM (fun b ↦ b.point.counts.map (b, ·)) = some pts)
    (hok : ∀ p ∈ pts, ChainOK path k fam p)
    (hpairs : (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) ↦ match b.aliases.head? with
      | some bd => Cert.aboveLo cs' (k + 1) fam (some bd)
      | none => false) = true)
    {α : Type*} (cellOf : α → Cert.Cell) {children : List α} {assign : List ℕ}
    (hassignlen : assign.length = 2 * pts.length + 1)
    (hassign : ∀ c i, (c, i) ∈ assign.zipIdx →
      ∃ child, children[c]? = some child ∧ Cert.contains (k + 1) fam pts i (cellOf child) = true)
    {y : List ℝ} (hy : k < y.length) (hρ : InPath path y) :
    ∃ child ∈ children, ∀ members, InPath (path ++ [⟨cellOf child, fam, members⟩]) y := by
  set x : Fin k → ℝ := bx k y
  have hx : x ∈ pathSet path k := bx_mem hk hy.le hρ
  obtain ⟨D⟩ := hD ⟨⟨x, hx⟩⟩
  have hidx := idxOK_of_check hk D hmapM hok
  obtain ⟨ιs, hrel⟩ := exists_forall₂ hidx
  have hlenι := hrel.length_eq
  -- the boundaries are strictly increasing stack roots
  have hchain : ιs.IsChain (· < ·) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i + 1 < pts.length := by omega
    obtain ⟨ι, hι, hok⟩ := forall₂_getElem? hrel (List.getElem?_eq_getElem (by omega : i < pts.length))
    obtain ⟨ι', hι', hok'⟩ := forall₂_getElem? hrel (List.getElem?_eq_getElem hi')
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hι hι'
    rw [hι, hι']
    have hmem : (pts[i], pts[i + 1]) ∈ pts.zip (pts.drop 1) := by
      rw [List.mem_iff_getElem?]
      exact ⟨i, by simp [List.getElem?_zip_eq_some, List.getElem?_eq_getElem (by omega : i < pts.length),
        List.getElem?_eq_getElem hi']⟩
    have hp := List.all_eq_true.1 hpairs _ hmem
    simp only at hp
    split at hp
    · rename_i bd hbd
      have hbd' : bd ∈ pts[i].1.aliases := List.mem_of_mem_head? hbd
      have hb := hok'.aboveLo D hp ⟨x, hx⟩
      rw [((below_iff_of_alias D (hok.alias D hbd')).1)] at hb
      exact (D.root_lt_root_iff _).1 hb
    · contradiction
  have hrs : (ιs.map (D.root · ⟨x, hx⟩)).IsChain (· < ·) :=
    List.isChain_map_of_isChain _ (fun a b h ↦ (D.root_lt_root_iff _).2 h) hchain
  -- the chain cell of the point and its assigned cell
  obtain ⟨ci, hci, hcell⟩ := exists_chainCell hrs (y.getD k 0)
  rw [List.length_map, ← hlenι] at hci
  have hci' : ci < assign.length := by omega
  obtain ⟨child, hchild, ha⟩ := hassign assign[ci] ci (by
    rw [List.mem_iff_getElem?]
    exact ⟨ci, by simp [List.getElem?_eq_getElem hci']⟩)
  have hin := contains_sound D hrel hcell ha
  refine ⟨child, List.mem_of_getElem? hchild, fun members ↦ ?_⟩
  rw [inPath_append, hk]
  refine ⟨hρ, ?_⟩
  rw [mem_set_onBase, ofFn_bx hy.le] at hin
  exact hin

/-- The induction step for coverings: soundness of children checked with fuel `fuel` gives
soundness of coverings checked with fuel `fuel + 1`. -/
private theorem cover_sound {fuel : ℕ} (ih : NodeOK n φ fuel) : CoverOK n φ (fuel + 1) := by
  intro path k cover hgood hkn h ρ hρ
  obtain ⟨fam, proj, chain, children, assign⟩ := cover
  simp only [Cert.checkCover, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨-, hfamb⟩, hprojc⟩, hm⟩ := h
  have hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1 := by
    simpa [List.all_eq_true] using hfamb
  have hproj : ∀ q ∈ (fam.map (member k)).toFinset.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) (pathSet path k) := by
    rcases Bool.or_eq_true_iff.1 hprojc with h0 | hp
    · obtain rfl : k = 0 := by simpa using h0
      exact fun _ _ ↦ Set.subsingleton_of_subsingleton.signInvariant
    · exact projection_signInvariant hgood (by simpa using hp)
  split at hm
  · contradiction
  rename_i pts hmapM
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨hptsc, hpairs⟩, hchildren⟩, hassignlen⟩, hassign⟩ := hm
  have hk : k < (List.ofFn ρ).length := by simp; omega
  have hok := chainOK_of_check hmapM hptsc
  obtain ⟨child, hmem, hin⟩ := exists_assigned hgood.length
    (fun hne ↦ (nonempty_famDelineation hgood hfam hproj hne).map Delineation.rootStack) hmapM hok
    hpairs
    (fun c : Cert.Node ↦ c.head.1) hassignlen (fun c i hci ↦ by
      have := List.all_eq_true.1 hassign _ hci
      simp only at this
      split at this
      · exact ⟨_, ‹_›, this⟩
      · contradiction) hk hρ
  obtain ⟨D⟩ := nonempty_famDelineation hgood hfam hproj ⟨⟨_, bx_mem hgood.length hk.le hρ⟩⟩
  exact ih path k fam pts child hgood hkn hfam hproj (Delineation.rootStack D)
    (idxOK_of_check hgood.length (Delineation.rootStack D) hmapM hok)
    (List.all_eq_true.1 hchildren child hmem) ρ (hin _)

/-- For a valid kernel formula `φ` and every fuel: a covering accepted under the hypotheses of
`CoverOK` (a good path of `k` levels with `k + 1 ≤ n`) leaves no solution of `φ` among the points
of `ℝⁿ` in the path, and a child accepted under the hypotheses of `NodeOK` leaves none among the
points in the path extended by its cell. -/
theorem checkCover_sound (hφ : φ.Valid n) : ∀ fuel, NodeOK n φ fuel ∧ CoverOK n φ fuel
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ _ _ h ↦ by simp [Cert.checkNode] at h,
      fun _ _ _ _ _ h ↦ by simp [Cert.checkCover] at h⟩
  | fuel + 1 =>
    have ih := checkCover_sound hφ fuel
    ⟨node_sound hφ ih.2, cover_sound ih.1⟩

end Induction

/-- At the empty coordinate list a term list evaluates to the sum of its coefficients: folding
coefficient addition from `acc` gives `acc` plus that value. -/
theorem evalPoly_nil (f : KPoly) (acc : ℤ) :
    ((f.foldl (fun acc t ↦ acc + t.2) acc : ℤ) : ℝ) = acc + Kernel.evalPoly [] f := by
  induction f generalizing acc with
  | nil => simp [Kernel.evalPoly]
  | cons u f ih =>
    simp only [List.foldl_cons, ih, Kernel.evalPoly, MvPoly.Kernel.evalMono, Int.cast_add]
    ring

/-- **Refutation soundness.** A refutation certificate accepted by `checkRefutation n φ` shows
that the kernel formula `φ` has no real solution. -/
theorem checkRefutation_sound {n : ℕ} {φ : Kernel.Body} {cert : Cert.RefutationCert}
    (h : Cert.checkRefutation n φ cert = true) : ¬ ∃ ρ : Fin n → ℝ, φ.toProp ρ := by
  rintro ⟨ρ, hρ⟩
  simp only [Cert.checkRefutation, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hφ, h⟩ := h
  split at h
  · rename_i hn
    obtain rfl : n = 0 := by simpa using hn
    have hos : List.Forall₂ (SignOK ρ) ((Kernel.atomPolys φ).map fun f ↦
        some (Int.sign (f.foldl (fun acc t ↦ acc + t.2) 0))) (Kernel.atomPolys φ) := by
      rw [List.forall₂_map_left_iff]
      refine List.forall₂_same.2 fun f _ s hs ↦ ?_
      simp only [Option.some.injEq] at hs
      have e : List.ofFn ρ = [] := List.ofFn_zero
      have := evalPoly_nil f 0
      rw [Int.cast_zero, zero_add] at this
      rw [← hs, e, sgn, ← this, sign_intCast, Int.sign_eq_sign]
    have hk := (kleene_spec ρ φ _ [] hos).2 false (by simpa using h)
    simpa using hk.1 hρ
  · rename_i hn
    have hn : n ≠ 0 := by simpa using hn
    have hgood : PathGood [] 0 := ⟨rfl, by simp, by
      have : pathSet [] 0 = Set.univ := Set.eq_univ_of_forall fun x ↦ fun j hj ↦ by simp at hj
      rw [this]
      exact isPreconnected_univ, fun x hx ↦ by obtain ⟨j, l, m, -, hl, -⟩ := hx; simp at hl⟩
    exact (checkCover_sound hφ _).2 [] 0 cert hgood (by omega) h ρ (fun j hj ↦ by simp at hj) hρ

/-- **Refutation soundness for shared formulas.** If `Cert.checkRefutation` accepts the
refutation certificate `cert : Cert.RefutationCert` for the kernel encoding
`(QF.not φ).kernelBody` of `¬ φ`, then the quantifier-free formula `φ` holds at every point
`ρ : Fin n → ℝ`. -/
theorem checkRefutation_sound_not {n : ℕ} {φ : QF n} {cert : Cert.RefutationCert}
    (h : Cert.checkRefutation n (QF.not φ).kernelBody cert = true) (ρ : Fin n → ℝ) :
    φ.toProp ρ := by
  by_contra hρ
  exact checkRefutation_sound h ⟨ρ, (QF.kernel_correct (.not φ) ρ).2 hρ⟩

end HexCoveringsTheory
