/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCAD.Cert
public import HexCoveringsTheory.Cover

/-!
# Soundness of quantifier-elimination certificates

`checkQE_sound`: a certificate accepted by `Hex.CAD.Cert.checkQE S` shows that the quantified
matrix `Q y. φ (x, y)` and the answer `ψ x` agree at every point `x` of the free coordinates.

The proof is the induction of refutation soundness (`HexCoveringsTheory.checkCover_sound`) with
values in place of conflicts. Over a good path of `k` levels:

* a checked child cell is a stack cell over the whole base (`child_good`), so it meets the
  fibre over every base point (`child_nonempty`);
* the assigned children cover the cylinder (`exists_assigned`);
* a leaf's Kleene value holds on its whole cell (`evalAt_sound`), and so does the quantified
  matrix, which does not depend on the coordinates beyond the leaf (`holds_of_const`);
* a bound covering's fold is the quantified value on its base: a witnessing child decides it,
  since it is nonempty over every base point, and otherwise coverage does;
* at the last free coordinate the answer's value at the point is its value on the cell, which
  equals the node's value.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set HexCoveringsTheory

namespace HexCADTheory

/-- The quantified matrix of arity `N` at a point `x` of its first `x.length` coordinates, with
the quantifiers `qs` binding the coordinates `x.length, …`. -/
def Holds (N : ℕ) (φ : Kernel.Body) : List Quantifier → List ℝ → Prop
  | [], x => φ.toProp (bx N x)
  | .existsReal :: qs, x => ∃ t, Holds N φ qs (x ++ [t])
  | .forallReal :: qs, x => ∀ t, Holds N φ qs (x ++ [t])

/-! ## Per-level lemmas -/

section Level

variable {path : Cert.Path} {k : ℕ} {fam : List KPoly}

/-- Every checked chain point lies at a stack position of any delineation of the family. -/
theorem idxOK_of_check (hgood : PathGood path k) (D : Delineation (onBase fam (pathSet path k)))
    {chain : List Cert.Boundary} {pts : List (Cert.Boundary × Cert.Counts)}
    (hmapM : chain.mapM (fun b ↦ b.point.counts.map (b, ·)) = some pts)
    (hptsc : pts.all (fun (b, cs) ↦ b.point.sample.coords.length == k + 1 &&
      Cert.memPath cs path && !b.aliases.isEmpty &&
      b.aliases.all fun (m, a) ↦ Cert.isRootOf cs (k + 1) fam m a) = true) :
    ∀ p ∈ pts, ∃ i, IdxOK D p i := by
  intro p hp
  obtain ⟨b, -, hbp⟩ := mem_of_mapM hmapM p hp
  simp only [Option.map_eq_some_iff] at hbp
  obtain ⟨cs, hcs, rfl⟩ := hbp
  obtain ⟨I, θ, -, -, -, hs⟩ := Point.counts_sound hcs
  have hc := List.all_eq_true.1 hptsc _ hp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true] at hc
  obtain ⟨⟨⟨hlen, hmp⟩, hne⟩, hal⟩ := hc
  exact exists_idxOK hgood.length D
    ⟨hs, by simp [samplePoint, hlen], hs.memPath hmp, fun β hβ ↦ hal β hβ⟩ hne

/-- **Coverage.** A checked chain over a good path, with every chain cell assigned to a cell
containing it, covers the cylinder: every point over the path lies in an assigned cell. -/
theorem exists_assigned (hgood : PathGood path k)
    (hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    (hproj : ∀ q ∈ (fam.map (member k)).toFinset.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) (pathSet path k))
    {chain : List Cert.Boundary} {pts : List (Cert.Boundary × Cert.Counts)}
    (hmapM : chain.mapM (fun b ↦ b.point.counts.map (b, ·)) = some pts)
    (hptsc : pts.all (fun (b, cs) ↦ b.point.sample.coords.length == k + 1 &&
      Cert.memPath cs path && !b.aliases.isEmpty &&
      b.aliases.all fun (m, a) ↦ Cert.isRootOf cs (k + 1) fam m a) = true)
    (hpairs : (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) ↦ match b.aliases.head? with
      | some bd => Cert.aboveLo cs' (k + 1) fam (some bd)
      | none => false) = true)
    {cells : List Cert.Cell} {assign : List ℕ} (hassignlen : assign.length = 2 * pts.length + 1)
    (hassign : assign.zipIdx.all (fun (c, i) ↦ match cells[c]? with
      | some cell => Cert.contains (k + 1) fam pts i cell
      | none => false) = true)
    {y : List ℝ} (hy : k < y.length) (hρ : InPath path y) :
    ∃ (c : ℕ) (cell : Cert.Cell), cells[c]? = some cell ∧ ∀ members, InPath (path ++ [⟨cell, fam, members⟩]) y := by
  set x : Fin k → ℝ := bx k y
  have hx : x ∈ pathSet path k := bx_mem hgood.length hy.le hρ
  have : Nonempty (pathSet path k) := ⟨⟨x, hx⟩⟩
  obtain ⟨D⟩ : Nonempty (Delineation (onBase fam (pathSet path k))) := by
    have := nonempty_delineation hgood.conn hfam hproj fun _ ↦ True
    simpa using this
  have hidx := idxOK_of_check hgood D hmapM hptsc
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
  have ha := List.all_eq_true.1 hassign (assign[ci], ci) (by
    rw [List.mem_iff_getElem?]
    exact ⟨ci, by simp [List.getElem?_eq_getElem hci']⟩)
  simp only at ha
  split at ha
  · rename_i cell hcellc
    have hin := contains_sound D hrel hcell ha
    refine ⟨_, cell, hcellc, fun members ↦ ?_⟩
    rw [inPath_append, hgood.length]
    refine ⟨hρ, ?_⟩
    rw [mem_set_onBase, ofFn_bx hy.le] at hin
    exact hin
  · contradiction

/-- **Nonempty children.** A checked child cell over a good path meets the fibre over every
point of the path's set. -/
theorem child_nonempty (hgood : PathGood path k) (hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    (hproj : ∀ q ∈ (fam.map (member k)).toFinset.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) (pathSet path k))
    (D : Delineation (onBase fam (pathSet path k))) {pts : List (Cert.Boundary × Cert.Counts)}
    (hpts : ∀ p ∈ pts, ∃ i, IdxOK D p i) {cell : Cert.Cell} {members : List ℕ}
    {point : Cert.Point} {cs : Cert.Counts} (hpc : point.counts = some cs)
    (h : (point.sample.coords.length == k + 1 && members.all (· < fam.length) &&
      cell.bounds.all members.contains && Cert.memPath cs path && cell.mem cs (k + 1) fam &&
      Cert.checkSector cs (k + 1) fam pts members cell) = true)
    {z : List ℝ} (hz : z.length = k) (hzp : InPath path z) :
    ∃ t, InPath (path ++ [⟨cell, fam, members⟩]) (z ++ [t]) := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨hlen, -⟩, hbounds⟩, hmp⟩, hcm⟩, hsec⟩ := h
  obtain ⟨I, θ, hI, hθ, hcs, hs⟩ := Point.counts_sound hpc
  set y := samplePoint point.sample.coords θ
  have hylen : y.length = k + 1 := by simp [y, samplePoint, hlen]
  have hpath := hs.memPath hmp
  have hx := bx_mem hgood.length (by omega) hpath
  have : Nonempty (pathSet path k) := ⟨⟨_, hx⟩⟩
  obtain ⟨Dsub⟩ : Nonempty (Delineation (subBase fam members (pathSet path k))) :=
    nonempty_delineation hgood.conn hfam hproj (· ∈ members)
  have hvalid := checkSector_valid D hpts hs hylen hx hbounds hcm hsec
  have hxz := bx_mem hgood.length hz.ge hzp
  obtain ⟨t, ht⟩ := (cell.toCell.isStackCell Dsub hvalid).exists_mem Dsub ⟨bx k z, hxz⟩
  refine ⟨t, ?_⟩
  rw [set_subBase_iff hbounds, mem_set_onBase, ofFn_bx hz.ge] at ht
  rw [inPath_append, hgood.length]
  constructor
  · rw [← InPath.take (m := k) hgood.length.le]
    simpa [List.take_left' hz] using hzp
  · simpa [List.take_left' hz, List.getD_eq_getElem?_getD, List.getElem?_append_right, hz,
      List.take_of_length_le hz.le] using ht

end Level

/-! ## Values of formulas on cells -/

/-- **Values.** A formula evaluated from checked, path-factored atom signs at a sample has that
value on every set containing the sample on which the path's factors keep their signs. -/
theorem evalAt_sound {v : ℕ} {φ : Kernel.Body} (hφ : φ.Valid v) {path : Cert.Path}
    {l : ℕ} {s : LiteralSample} {atoms : List (Option Cert.Known)} {I : DyadicInterval}
    (hI : s.interval? = some I) {θ : ℝ} (hθ : rootsOf s I = {θ}) (hcs : ∀ c ∈ s.coords, 0 < c.2)
    (hl : s.coords.length = l) (hlv : l ≤ v)
    (hpath : ∀ L ∈ path, ∀ f ∈ L.family, ∀ t ∈ f, t.1.length ≤ v)
    {T : Set (Fin v → ℝ)} {ρ₀ : Fin v → ℝ}
    (hpt : (List.ofFn ρ₀).take l = samplePoint s.coords θ)
    (hinv : ∀ x, IsFactor path x → ∀ ρ ∈ T,
      sgn (Kernel.evalPoly (List.ofFn ρ) x.1) = sgn (Kernel.evalPoly (List.ofFn ρ₀) x.1))
    {b : Bool} (h : Hex.CAD.Cert.evalAt v φ path l s atoms = some b) :
    ∀ ρ ∈ T, (φ.toProp ρ ↔ b = true) := by
  intro ρ hρ
  cases b with
  | false =>
    have hc : Cert.checkConflict v φ path l s atoms = true := by
      simp only [Hex.CAD.Cert.evalAt] at h
      split at h
      · rename_i hcond
        simp only [Cert.checkConflict, Bool.and_eq_true]
        exact ⟨Bool.and_eq_true _ _ ▸ hcond, by simp [h]⟩
      · contradiction
    simpa using checkConflict_sound hφ hI hθ hcs hl hlv hpath hpt hinv hc ρ hρ
  | true =>
    have hc : Cert.checkConflict v (.not φ) path l s atoms = true := by
      simp only [Hex.CAD.Cert.evalAt] at h
      split at h
      · rename_i hcond
        simp only [Cert.checkConflict, Bool.and_eq_true]
        exact ⟨Bool.and_eq_true _ _ ▸ hcond, by simp [Cert.kleene, h]⟩
      · contradiction
    have := checkConflict_sound (φ := .not φ) hφ hI hθ hcs hl hlv hpath hpt hinv hc ρ hρ
    simpa [Kernel.Body.toProp] using this

/-- The quantified matrix is constant on the cylinder over a path on which the matrix is. -/
theorem holds_of_const {N : ℕ} {φ : Kernel.Body} {path : Cert.Path} {b : Bool}
    (h : ∀ ρ : Fin N → ℝ, InPath path (List.ofFn ρ) → (φ.toProp ρ ↔ b = true)) :
    ∀ (qs : List Quantifier) (x : List ℝ), path.length ≤ x.length →
      x.length + qs.length = N → InPath path x → (Holds N φ qs x ↔ b = true)
  | [], x, _, hN, hx => by
    simp only [List.length_nil, Nat.add_zero] at hN
    refine h (bx N x) ?_
    rw [ofFn_bx hN.ge, List.take_of_length_le hN.le]
    exact hx
  | q :: qs, x, hl, hN, hx => by
    have ih : ∀ t, Holds N φ qs (x ++ [t]) ↔ b = true := fun t ↦
      holds_of_const h qs (x ++ [t]) (by simp; omega) (by simp at hN ⊢; omega) (by
        rw [← InPath.take (m := x.length) hl]
        simpa using hx)
    cases q <;> simp only [Holds, ih, exists_const, forall_const]

/-! ## The induction -/

section Induction

open Hex.CAD.Cert in
/-- The quantified matrix of `S` at a point of at least `S.n` coordinates, quantifying the
remaining ones. -/
def Value (S : Statement) (x : List ℝ) : Prop :=
  Holds S.arity S.φ (S.qs.drop (x.length - S.n)) x

open Hex.CAD.Cert in
/-- The quantified matrix and the answer of `S` agree at a point of the free coordinates. -/
def Agrees (S : Statement) (x : List ℝ) : Prop :=
  (Holds S.arity S.φ S.qs x ↔ S.ψ.toProp (bx S.n x))

variable {S : Hex.CAD.Cert.Statement}

/-- Soundness of coverings checked with fuel `fuel`. -/
def CoverOK (S : Hex.CAD.Cert.Statement) (fuel : ℕ) : Prop :=
  ∀ path k cover v, PathGood path k → k + 1 ≤ S.arity →
    Hex.CAD.Cert.checkCover S fuel path k cover = some v →
    (S.n ≤ k → ∀ x, x.length = k → InPath path x → (Value S x ↔ v = true)) ∧
    (k < S.n → ∀ x, x.length = S.n → InPath path x → Agrees S x)

/-- Soundness of children checked with fuel `fuel`. -/
def NodeOK (S : Hex.CAD.Cert.Statement) (fuel : ℕ) : Prop :=
  ∀ (path : Cert.Path) (k : ℕ) (fam : List KPoly) (pts : List (Cert.Boundary × Cert.Counts))
    (node : Hex.CAD.Cert.Node) (v : Bool), PathGood path k → k + 1 ≤ S.arity →
    (∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) →
    (∀ q ∈ (fam.map (member k)).toFinset.collinsProjection,
      SignInvariant (fun x ↦ MvPolynomial.eval₂ (Int.castRingHom ℝ) x q) (pathSet path k)) →
    ∀ D : Delineation (onBase fam (pathSet path k)), (∀ p ∈ pts, ∃ i, IdxOK D p i) →
    Hex.CAD.Cert.checkNode S fuel path k fam pts node = some v →
    (S.n ≤ k + 1 → ∀ x, x.length = k + 1 →
      InPath (path ++ [⟨node.head.1, fam, node.head.2.1⟩]) x → (Value S x ↔ v = true)) ∧
    (k + 1 ≤ S.n → ∀ x, x.length = S.n →
      InPath (path ++ [⟨node.head.1, fam, node.head.2.1⟩]) x → Agrees S x) ∧
    (∀ z : List ℝ, z.length = k → InPath path z →
      ∃ t, InPath (path ++ [⟨node.head.1, fam, node.head.2.1⟩]) (z ++ [t]))

/-- The checks common to every child put its point in its cell, and give its value on the cell
as the answer's at the last free coordinate. -/
theorem agrees_of_answer (hψ : S.ψ.Valid S.n) {path : Cert.Path} {k : ℕ}
    (hgood : PathGood path (k + 1)) (hkn : k + 1 = S.n) {s : LiteralSample} {I : DyadicInterval}
    (hI : s.interval? = some I) {θ : ℝ} (hθ : rootsOf s I = {θ}) (hcs : ∀ c ∈ s.coords, 0 < c.2)
    (hlen : s.coords.length = k + 1) (hy : InPath path (samplePoint s.coords θ))
    {answer : List Cert.Known} {value : Bool}
    (h : Hex.CAD.Cert.evalAt S.n S.ψ path S.n s (answer.map some) = some value)
    (hval : ∀ x, x.length = k + 1 → InPath path x → (Value S x ↔ value = true)) :
    ∀ x, x.length = S.n → InPath path x → Agrees S x := by
  set y := samplePoint s.coords θ
  have hylen : y.length = S.n := by simp [y, samplePoint, hlen, hkn]
  have hpt : (List.ofFn (bx S.n y)).take S.n = y := by
    simp [ofFn_bx hylen.ge, List.take_of_length_le hylen.le]
  have hρ₀ : InPath path (List.ofFn (bx S.n y)) := by
    rw [ofFn_bx hylen.ge, List.take_of_length_le hylen.le]
    exact hy
  have hval' := evalAt_sound hψ hI hθ hcs (hlen.trans hkn) le_rfl
    (fun L hL f hf t ht ↦ (hgood.arity L hL f hf t ht).trans hkn.le)
    (T := {ρ | InPath path (List.ofFn ρ)}) hpt
    (fun x hx ρ hρ ↦ hgood.sgn_eq hkn.le hx hρ hρ₀) h
  intro x hx hxp
  have hψx : S.ψ.toProp (bx S.n x) ↔ value = true := by
    refine hval' _ ?_
    change InPath path _
    rw [ofFn_bx hx.ge, List.take_of_length_le hx.le]
    exact hxp
  have hv := hval x (hx.trans hkn.symm) hxp
  simp only [Value, hx, Nat.sub_self, List.drop_zero] at hv
  exact hv.trans hψx.symm

/-- Guard elimination by application, which unifies the decidability instances of the checker's
guards up to unfolding (`Option.guard_eq_some'` does not fire on them under `simp`). -/
theorem of_guard {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  unfold guard at h
  split at h
  · assumption
  · contradiction

/-- The answer check of a node of the last free coordinate. -/
theorem answer_check {k : ℕ} {e : Option Bool} {value v : Bool}
    (h : (if (k + 1 == S.n) = true then (do guard ((e == some value) = true); pure value)
      else pure value : Option Bool) = some v) :
    v = value ∧ (k + 1 = S.n → e = some value) := by
  split at h
  · simp only [bind, pure, Option.bind_eq_some_iff, Option.guard_eq_some', exists_const,
      Option.some.injEq, beq_iff_eq] at h
    exact ⟨h.2.symm, fun _ ↦ h.1⟩
  · rename_i hk
    simp only [pure, Option.some.injEq, beq_iff_eq] at h hk
    exact ⟨h.symm, fun h ↦ absurd h hk⟩

theorem node_sound (hφ : S.φ.Valid S.arity) (hψ : S.ψ.Valid S.n) {fuel : ℕ}
    (ih : CoverOK S fuel) : NodeOK S (fuel + 1) := by
  intro path k fam pts node v hgood hkn hfam hproj D hpts h
  have hN : S.arity = S.n + S.qs.length := rfl
  cases node with
  | leaf cell members point atoms value answer =>
    dsimp only [Hex.CAD.Cert.checkNode, Hex.CAD.Cert.Node.head, Hex.CAD.Cert.Node.answer] at h ⊢
    simp only [bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨cs, hpc, u₁, hc, u₂, hleaf, hans⟩ := h
    replace hc := of_guard hc
    replace hleaf := of_guard hleaf
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hleaf
    obtain ⟨hnk, heval⟩ := hleaf
    obtain ⟨hgood', I, θ, hI, hθ, hcs, hlen, hy⟩ := child_good hgood hfam hproj D hpts hpc hc
    set y := samplePoint point.sample.coords θ
    have hylen : y.length = k + 1 := by simp [y, samplePoint, hlen]
    have hpt := take_ofFn_getD hkn hylen
    have hρ₀ : InPath (path ++ [⟨cell, fam, members⟩]) (List.ofFn (bx S.arity y)) := by
      rw [← InPath.take (m := k + 1) (by simp [hgood.length])]
      change InPath _ ((List.ofFn fun i : Fin S.arity ↦ y.getD i 0).take (k + 1))
      rw [hpt]
      exact hy
    have hconst := evalAt_sound hφ hI hθ hcs hlen hkn
      (fun L hL f hf t ht ↦ (hgood'.arity L hL f hf t ht).trans hkn)
      (T := {ρ | InPath (path ++ [(⟨cell, fam, members⟩ : Cert.Level)]) (List.ofFn ρ)}) hpt
      (fun x hx ρ hρ ↦ hgood'.sgn_eq hkn hx hρ hρ₀) heval
    have hval : ∀ x : List ℝ, x.length = k + 1 →
        InPath (path ++ [⟨cell, fam, members⟩]) x → (Value S x ↔ value = true) := by
      intro x hx hxp
      rw [Value, hx]
      exact holds_of_const hconst _ x (by simp [hgood.length, hx]) (by simp [hx]; omega) hxp
    obtain ⟨_, he, hans⟩ := hans
    cases he
    obtain ⟨rfl, hans⟩ := answer_check hans
    refine ⟨fun _ ↦ hval, fun hkn' ↦ ?_,
      fun z hz hzp ↦ child_nonempty hgood hfam hproj D hpts hpc hc hz hzp⟩
    have hkn' : k + 1 = S.n := by omega
    exact agrees_of_answer hψ hgood' hkn' hI hθ hcs hlen hy (hans hkn') hval
  | split cell members point cover answer =>
    dsimp only [Hex.CAD.Cert.checkNode, Hex.CAD.Cert.Node.head, Hex.CAD.Cert.Node.answer] at h ⊢
    simp only [bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨cs, hpc, u₁, hc, u₂, hk2, value, hcov, hans⟩ := h
    replace hc := of_guard hc
    replace hk2 := of_guard hk2
    obtain ⟨hgood', I, θ, hI, hθ, hcs, hlen, hy⟩ := child_good hgood hfam hproj D hpts hpc hc
    have ih' := ih _ (k + 1) cover value hgood' hk2 hcov
    obtain ⟨rfl, hans⟩ := answer_check hans
    refine ⟨ih'.1, fun hkn' ↦ ?_,
      fun z hz hzp ↦ child_nonempty hgood hfam hproj D hpts hpc hc hz hzp⟩
    rcases Nat.lt_or_ge (k + 1) S.n with hlt | hge
    · exact ih'.2 hlt
    · have hkn' : k + 1 = S.n := by omega
      exact agrees_of_answer hψ hgood' hkn' hI hθ hcs hlen hy (hans hkn') (ih'.1 hge)

theorem exists_of_mapM {α β : Type*} {g : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM g = some l' → ∀ a ∈ l, ∃ b ∈ l', g a = some b
  | [], _, _ => by simp
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    cases hb₀ : g a with
    | none => simp [hb₀] at h
    | some b₀ =>
    cases hl₀ : l.mapM g with
    | none => simp [hb₀, hl₀] at h
    | some l₀ =>
    have h' : b₀ :: l₀ = l' := by simpa [hb₀, hl₀] using h
    subst h'
    intro a' ha'
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact ⟨b₀, List.mem_cons_self .., hb₀⟩
    · obtain ⟨b, hb, h'⟩ := exists_of_mapM hl₀ a' ha'
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-- One quantifier of the prefix: the quantified matrix at a point of a bound level is the
quantifier applied over the next coordinate. -/
theorem value_cons {k : ℕ} {q : Quantifier} (hk : S.n ≤ k) (hq : S.qs[k - S.n]? = some q)
    {x : List ℝ} (hx : x.length = k) :
    Value S x ↔ match q with
      | .existsReal => ∃ t, Value S (x ++ [t])
      | .forallReal => ∀ t, Value S (x ++ [t]) := by
  obtain ⟨hlt, hq'⟩ := List.getElem?_eq_some_iff.1 hq
  have e₁ : S.qs.drop (k - S.n) = q :: S.qs.drop (k - S.n + 1) := by
    rw [List.drop_eq_getElem_cons hlt, hq']
  have e₂ : k + 1 - S.n = k - S.n + 1 := by omega
  simp only [Value, hx, List.length_append, List.length_singleton, e₁, e₂]
  cases q <;> rfl

theorem cover_sound {fuel : ℕ} (ih : NodeOK S fuel) : CoverOK S (fuel + 1) := by
  intro path k cover v hgood hkn h
  obtain ⟨fam, proj, chain, children, assign⟩ := cover
  dsimp only [Hex.CAD.Cert.checkCover] at h
  simp only [bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨u₁, hA, pts, hmapM, u₂, hB, vs, hvs, hm⟩ := h
  replace hA := of_guard hA
  replace hB := of_guard hB
  simp only [Bool.and_eq_true, beq_iff_eq] at hA hB
  obtain ⟨⟨-, hfamb⟩, hprojc⟩ := hA
  obtain ⟨hptsc, hpairs⟩ := hB
  have hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1 := by
    simpa [List.all_eq_true] using hfamb
  have hproj := projection_signInvariant hgood (by simpa using hprojc)
  -- the children's invariants, over a nonempty base
  have key : ∀ y : List ℝ, k ≤ y.length → InPath path y → ∀ child ∈ children, ∀ vc,
      Hex.CAD.Cert.checkNode S fuel path k fam pts child = some vc →
      (S.n ≤ k + 1 → ∀ x, x.length = k + 1 →
        InPath (path ++ [⟨child.head.1, fam, child.head.2.1⟩]) x → (Value S x ↔ vc = true)) ∧
      (k + 1 ≤ S.n → ∀ x, x.length = S.n →
        InPath (path ++ [⟨child.head.1, fam, child.head.2.1⟩]) x → Agrees S x) ∧
      (∀ z : List ℝ, z.length = k → InPath path z →
        ∃ t, InPath (path ++ [⟨child.head.1, fam, child.head.2.1⟩]) (z ++ [t])) := by
    intro y hy hyp child _ vc hvc
    have : Nonempty (pathSet path k) := ⟨⟨bx k y, bx_mem hgood.length hy hyp⟩⟩
    obtain ⟨D⟩ : Nonempty (Delineation (onBase fam (pathSet path k))) := by
      have := nonempty_delineation hgood.conn hfam hproj fun _ ↦ True
      simpa using this
    exact ih path k fam pts child vc hgood hkn hfam hproj D (idxOK_of_check hgood D hmapM hptsc)
      hvc
  -- coverage by the assigned children
  have cover : (assign.length == 2 * pts.length + 1 &&
      assign.zipIdx.all fun (c, i) ↦ match children[c]? with
        | some child => Cert.contains (k + 1) fam pts i child.head.1
        | none => false) = true →
      ∀ y : List ℝ, k < y.length → InPath path y → ∃ child ∈ children, ∃ vc,
        Hex.CAD.Cert.checkNode S fuel path k fam pts child = some vc ∧
        InPath (path ++ [⟨child.head.1, fam, child.head.2.1⟩]) y := by
    intro hcov y hy hyp
    simp only [Bool.and_eq_true, beq_iff_eq] at hcov
    obtain ⟨hlen, hassign⟩ := hcov
    have hassign' : assign.zipIdx.all (fun (c, i) ↦
        match (children.map (·.head.1))[c]? with
        | some cell => Cert.contains (k + 1) fam pts i cell
        | none => false) = true := by
      rw [List.all_eq_true] at hassign ⊢
      intro ⟨c, i⟩ hp
      have := hassign _ hp
      simp only [List.getElem?_map] at this ⊢
      revert this
      cases children[c]? <;> simp
    obtain ⟨c, cell, hcell, hin⟩ :=
      exists_assigned hgood hfam hproj hmapM hptsc hpairs hlen hassign' hy hyp
    rw [List.getElem?_map, Option.map_eq_some_iff] at hcell
    obtain ⟨child, hchild, rfl⟩ := hcell
    have hmem := List.mem_of_getElem? hchild
    obtain ⟨vc, -, hvc⟩ := exists_of_mapM hvs child hmem
    exact ⟨child, hmem, vc, hvc, hin _⟩
  split at hm
  · -- a free coordinate
    rename_i hlt
    simp only [Option.bind_eq_some_iff] at hm
    obtain ⟨u₃, hcov, -⟩ := hm
    replace hcov := of_guard hcov
    refine ⟨fun hk ↦ absurd hk (by omega), fun _ x hx hxp ↦ ?_⟩
    obtain ⟨child, hmem, vc, hvc, hin⟩ := cover hcov x (by omega) hxp
    exact (key x (by omega) hxp child hmem vc hvc).2.1 (by omega) x hx hin
  · -- a bound coordinate
    rename_i hge
    refine ⟨fun _ x hx hxp ↦ ?_, fun hk ↦ absurd hk hge⟩
    have hk : S.n ≤ k := by omega
    have hxt (t : ℝ) : InPath path (x ++ [t]) := by
      rw [← InPath.take (m := k) hgood.length.le]
      simpa [List.take_left' hx] using hxp
    have hxt' (t : ℝ) : (x ++ [t]).length = k + 1 := by simp [hx]
    -- a child of value `b`, which is nonempty over `x`
    have witness : ∀ b, b ∈ vs → ∃ t, (Value S (x ++ [t]) ↔ b = true) := by
      intro b hb
      obtain ⟨child, hmem, hvc⟩ := mem_of_mapM hvs b hb
      have hc := key x (by omega) hxp child hmem b hvc
      obtain ⟨t, ht⟩ := hc.2.2 x hx hxp
      exact ⟨t, hc.1 (by omega) _ (hxt' t) ht⟩
    -- with coverage, every point over `x` lies in a child, of value `b` there
    have assigned : (assign.length == 2 * pts.length + 1 &&
        assign.zipIdx.all fun (c, i) ↦ match children[c]? with
          | some child => Cert.contains (k + 1) fam pts i child.head.1
          | none => false) = true →
        ∀ t, ∃ b ∈ vs, (Value S (x ++ [t]) ↔ b = true) := by
      intro hcov t
      obtain ⟨child, hmem, vc, hvc, hin⟩ := cover hcov (x ++ [t]) (by simp [hx]) (hxt t)
      obtain ⟨b, hb, hvb⟩ := exists_of_mapM hvs child hmem
      obtain rfl : b = vc := Option.some.inj (hvb.symm.trans hvc)
      exact ⟨b, hb, (key x (by omega) hxp child hmem b hvb).1 (by omega) _ (hxt' t) hin⟩
    split at hm
    · rename_i hq
      rw [value_cons hk hq hx]
      split at hm
      · rename_i hany
        obtain rfl : v = true := (Option.some.inj hm).symm
        obtain ⟨b, hb, hbt⟩ := List.any_eq_true.1 hany
        obtain ⟨t, ht⟩ := witness b hb
        subst hbt
        simp only [iff_true]
        exact ⟨t, ht.2 rfl⟩
      · rename_i hany
        simp only [Option.bind_eq_some_iff] at hm
        obtain ⟨u₃, hcov, hm⟩ := hm
        replace hcov := of_guard hcov
        obtain rfl : v = false := (Option.some.inj hm).symm
        simp only [Bool.false_eq_true, iff_false, not_exists]
        intro t ht
        obtain ⟨b, hb, hvb⟩ := assigned hcov t
        have : b = true := hvb.1 ht
        subst this
        exact hany (List.any_eq_true.2 ⟨true, hb, rfl⟩)
    · rename_i hq
      rw [value_cons hk hq hx]
      split at hm
      · rename_i hall
        simp only [Option.bind_eq_some_iff] at hm
        obtain ⟨u₃, hcov, hm⟩ := hm
        replace hcov := of_guard hcov
        obtain rfl : v = true := (Option.some.inj hm).symm
        simp only [iff_true]
        intro t
        obtain ⟨b, hb, hvb⟩ := assigned hcov t
        have : b = true := by simpa using List.all_eq_true.1 hall b hb
        exact hvb.2 this
      · rename_i hall
        obtain rfl : v = false := (Option.some.inj hm).symm
        simp only [Bool.false_eq_true, iff_false, not_forall]
        obtain ⟨b, hb, hbf⟩ : ∃ b ∈ vs, b = false := by
          simpa using hall
        obtain ⟨t, ht⟩ := witness b hb
        subst hbf
        exact ⟨t, fun h ↦ by simpa using ht.1 h⟩
    · contradiction

theorem checkCover_sound (hφ : S.φ.Valid S.arity) (hψ : S.ψ.Valid S.n) :
    ∀ fuel, NodeOK S fuel ∧ CoverOK S fuel
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ h ↦ by simp [Hex.CAD.Cert.checkNode] at h,
      fun _ _ _ _ _ _ h ↦ by simp [Hex.CAD.Cert.checkCover] at h⟩
  | fuel + 1 =>
    have ih := checkCover_sound hφ hψ fuel
    ⟨node_sound hφ hψ ih.2, cover_sound ih.1⟩

end Induction

/-- A formula whose atoms are constants has its `closedValue` at the point of `ℝ⁰`. -/
theorem closedValue_sound {φ : Kernel.Body} {b : Bool}
    (h : Hex.CAD.Cert.closedValue φ = some b) {m : ℕ} (hm : m = 0) (ρ : Fin m → ℝ) :
    φ.toProp ρ ↔ b = true := by
  subst hm
  have hos : List.Forall₂ (SignOK ρ) ((Kernel.atomPolys φ).map fun f ↦
      some (Int.sign (f.foldl (fun acc t ↦ acc + t.2) 0))) (Kernel.atomPolys φ) := by
    rw [List.forall₂_map_left_iff]
    refine List.forall₂_same.2 fun f _ s hs ↦ ?_
    simp only [Option.some.injEq] at hs
    have e : List.ofFn ρ = [] := List.ofFn_zero
    have := evalPoly_nil f 0
    rw [Int.cast_zero, zero_add] at this
    rw [← hs, e, sgn, ← this, sign_intCast, Int.sign_eq_sign]
  exact (kleene_spec ρ φ _ [] hos).2 b (by simpa [Hex.CAD.Cert.closedValue] using h)

open Hex.CAD.Cert in
/-- **Quantifier-elimination soundness.** A certificate accepted by `checkQE S` shows that the
quantified matrix of `S` and its answer agree at every point of the free coordinates. -/
theorem checkQE_sound {S : Statement} {cert : QECert} (h : checkQE S cert = true)
    (x : Fin S.n → ℝ) : Holds S.arity S.φ S.qs (List.ofFn x) ↔ S.ψ.toProp x := by
  simp only [checkQE, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hφ, hψ⟩, h⟩ := h
  have hN : S.arity = S.n + S.qs.length := rfl
  have hbx : bx S.n (List.ofFn x) = x := by
    funext i
    simp [bx, List.getD_eq_getElem?_getD]
  split at h
  · rename_i h0
    have h0 : S.arity = 0 := by simpa using h0
    have hn : S.n = 0 := by omega
    have hqs : S.qs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at h
    obtain ⟨he, b, hb⟩ := h
    have hψb : closedValue S.ψ = some b := he ▸ hb
    rw [hqs, Holds, closedValue_sound hb h0, closedValue_sound hψb hn]
  · rename_i h0
    have h0 : S.arity ≠ 0 := by simpa using h0
    split at h
    · rename_i v hv
      have hgood : PathGood [] 0 := ⟨rfl, by simp, by
        have : pathSet [] 0 = Set.univ := Set.eq_univ_of_forall fun x ↦ fun j hj ↦ by simp at hj
        rw [this]
        exact isPreconnected_univ, fun x hx ↦ by obtain ⟨j, l, m, -, hl, -⟩ := hx; simp at hl⟩
      have hc := (checkCover_sound hφ hψ _).2 [] 0 cert v hgood (by omega) hv
      rcases Nat.eq_zero_or_pos S.n with hn | hn
      · have hx : List.ofFn x = [] := List.eq_nil_of_length_eq_zero (by simp [hn])
        have hval := hc.1 (by omega) [] rfl (fun j hj ↦ by simp at hj)
        simp only [Value, List.length_nil, Nat.zero_sub, List.drop_zero] at hval
        simp only [hn, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h
        rw [hx, hval, closedValue_sound h hn x]
      · have := hc.2 hn (List.ofFn x) (by simp) (fun j hj ↦ by simp at hj)
        rwa [Agrees, hbx] at this
    · contradiction


/-! ## Prenex formulas -/

theorem kernelBody_heq {a b : ℕ} (h : a = b) {p : QF a} {q : QF b} (hpq : HEq p q) :
    p.kernelBody = q.kernelBody := by
  subst h
  cases hpq
  rfl

theorem matrix_cons_heq {n : ℕ} (q : Quantifier) (v : Prenex.View (n + 1)) :
    HEq (v.cons q).matrix v.matrix := by
  unfold Prenex.View.cons
  exact cast_heq _ _

theorem ofFn_append {n : ℕ} (ρ : Fin n → ℝ) (t : ℝ) :
    List.ofFn (append ρ t) = List.ofFn ρ ++ [t] := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_ofFn, append, List.getElem_append]
  split <;> simp_all

/-- A prenex formula is its quantified matrix, read through its prefix view. -/
theorem toProp_iff_holds {n : ℕ} (φ : Prenex n) (ρ : Fin n → ℝ) :
    φ.toProp ρ ↔ Holds (n + φ.toView.prefix.length) φ.toView.matrix.kernelBody φ.toView.prefix
      (List.ofFn ρ) := by
  induction φ with
  | @matrix m p =>
    have hbx : bx m (List.ofFn ρ) = ρ := by
      funext i
      simp [bx, List.getD_eq_getElem?_getD]
    show p.toProp ρ ↔ Kernel.Body.toProp (n := m) p.kernelBody (bx m (List.ofFn ρ))
    rw [hbx]
    exact (QF.kernel_correct p ρ).symm
  | quant q p ih =>
    show _ ↔ Holds (_ + (q :: p.toView.prefix).length) (p.toView.cons q).matrix.kernelBody
      (q :: p.toView.prefix) (List.ofFn ρ)
    rw [kernelBody_heq (by simp only [Prenex.View.cons, List.length_cons]; omega) (matrix_cons_heq q p.toView),
      show ∀ m, m + (q :: p.toView.prefix).length = m + 1 + p.toView.prefix.length from
        fun m ↦ by simp; omega]
    cases q <;> simp only [Prenex.toProp, Holds, ih, ofFn_append]

open Hex.CAD.Cert in
/-- **Quantifier elimination for prenex formulas.** A certificate accepted for the prefix view
of `φ` and the answer `ψ` proves `φ ↔ ψ`. -/
theorem checkQE_sound_prenex {n : ℕ} {φ : Prenex n} {ψ : QF n} {cert : QECert}
    (h : checkQE ⟨n, φ.toView.prefix, φ.toView.matrix.kernelBody, ψ.kernelBody⟩ cert = true)
    (ρ : Fin n → ℝ) : φ.toProp ρ ↔ ψ.toProp ρ :=
  (toProp_iff_holds φ ρ).trans ((checkQE_sound h ρ).trans (QF.kernel_correct ψ ρ))

end HexCADTheory
