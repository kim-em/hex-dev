/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCAD.Cert
public import HexCADTheory.Link
public import HexCoveringsTheory.Resultant
public import HexCoveringsTheory.ResCerts

/-!
# Soundness of quantifier-elimination certificates

`checkQE_sound_of`: under a sound projection operator (`LevelSound`), a certificate accepted
by `Hex.CAD.Cert.checkQE S` shows that the quantified matrix `Q y. φ (x, y)` and the answer
`ψ x` agree at every point `x` of the free coordinates. Collins' operator is sound with the
invariant `PathGood` (`levelSound_collins`); McCallum's and Lazard's are sound with stronger
invariants (`HexCADTheory.levelSound_mcCallum`, `HexCADTheory.levelSound_lazard`), which gives
`HexCADTheory.checkQE_sound` (in `Lazard.lean`) for every operator.

The proof is the induction of refutation soundness (`HexCoveringsTheory.checkCover_sound`) with
values in place of conflicts, over paths satisfying the operator's invariant. A cover's checker
path records each level's family, whose members are the path factors; its semantic path has the
same cells read for the family whose root counts the cover checks, with Lazard evaluations in
place of nullified members (`SemGood`). Over good paths of `k` levels:

* the roots of every admissible subfamily form a stack over the base (`RootStack`), and each
  valid child cell keeps the paths good (`LevelSound.step`);

* a checked child cell is valid for its subfamily at the base point of the child's sample
  (`child_valid`), and the subfamily's `RootStack` makes it a stack cell over the whole base, so it meets the fibre over
  every base point (`child_nonempty`); its point, linked to the parent's, lies in the
  path (`sampleIn_of_linked`);
* when coverage is checked, the assigned children cover the cylinder (`exists_assigned`);
* a leaf's checked Kleene value is the matrix's value throughout its cylinder (`evalAt_sound`),
  so quantifying the remaining coordinates keeps it (`holds_of_const`);
* a bound covering's fold is the quantified value on its base: a witnessing child decides it,
  since it is nonempty over every base point, and otherwise coverage does;
* at the last free coordinate the answer's value at the point is its value on the cell, which
  equals the node's value.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set HexCoveringsTheory

namespace HexCADTheory

/-- The quantified matrix of arity `N` at the point `x`: each quantifier of `qs`, outermost first,
binds one more coordinate appended to `x`, and once `qs` is exhausted `φ` is evaluated at the
first `N` coordinates of the point, padded with zeros (`bx`). -/
def Holds (N : ℕ) (φ : Kernel.Body) : List Quantifier → List ℝ → Prop
  | [], x => φ.toProp (bx N x)
  | .existsReal :: qs, x => ∃ t, Holds N φ qs (x ++ [t])
  | .forallReal :: qs, x => ∀ t, Holds N φ qs (x ++ [t])

/-! ## Resultant certificates -/

/-- The chain certificates of a cover do not change its projection check: each resultant is the
one computed without a certificate (`Hex.Coverings.Chain.resultant_none`). -/
theorem projOK_certs (op : Hex.CAD.Operator) (path : Cert.Path) (k : ℕ) (fam : List KPoly)
    (proj : List Cert.Prod) (rc : Hex.CAD.Cert.ResCerts) :
    Hex.CAD.Cert.projOK op path k fam proj rc = Hex.CAD.Cert.projOK op path k fam proj := by
  cases op <;>
    simp only [Hex.CAD.Cert.projOK, Hex.CAD.Cert.mcProjection, Hex.CAD.Cert.lzProjection,
      Hex.CAD.Cert.basisOK, Hex.CAD.Cert.primIn, nonzeroRes_none, anyNonzero_none]

/-! ## Values of formulas on cells -/

/-- **Values.** If `evalAt` returns `some b` at the sample, `φ` has truth value `b` at every
assignment in `T` at which the path factors have the signs they have at the reference assignment
`ρ₀` extending the sample point. -/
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
/-- The quantified matrix of `S` with the coordinates of `x` fixed: the first `x.length - S.n`
quantifiers of the prefix are dropped and the rest are interpreted by `Holds`. -/
def Value (S : Statement) (x : List ℝ) : Prop :=
  Holds S.arity S.φ (S.qs.drop (x.length - S.n)) x

open Hex.CAD.Cert in
/-- The quantified matrix and the answer of `S` agree at a point of the free coordinates. -/
def Agrees (S : Statement) (x : List ℝ) : Prop :=
  (Holds S.arity S.φ S.qs x ↔ S.ψ.toProp (bx S.n x))

variable {S : Hex.CAD.Cert.Statement}

/-- **The conditions shared by the operator invariants.** Both paths have `k` levels, the checker
path's factors are polynomials in at most `k` coordinates, and they are sign-invariant on the
preconnected base `pathSet σ k`. In the induction the semantic path `σ` records the families whose
root counts the covers check (`fibreFamily`). -/
structure SemGood (path σ : Cert.Path) (k : ℕ) : Prop where
/-- The checker path has `k` levels. -/
  length : path.length = k
/-- The semantic path has `k` levels. -/
  semLength : σ.length = k
/-- Every path factor is a polynomial in at most `k` coordinates. -/
  arity : ∀ l ∈ path, ∀ f ∈ l.family, ∀ u ∈ f, u.1.length ≤ k
/-- The base is preconnected. -/
  conn : IsPreconnected (pathSet σ k)
/-- Every path factor is sign-invariant on the base. -/
  sign : ∀ x, IsFactor path x →
    SignInvariant (fun z : Fin k → ℝ ↦ Kernel.evalPoly (List.ofFn z) x.1) (pathSet σ k)

/-- A good path of refutation soundness is a good checker path that is its own semantic path. -/
theorem _root_.HexCoveringsTheory.PathGood.semGood {path : Cert.Path} {k : ℕ} (h : PathGood path k) :
    SemGood path path k :=
  ⟨h.length, h.length, h.arity, h.conn, h.sign⟩

/-- The path factors have the same sign at any two points whose first `k` coordinates lie in the
base. -/
theorem SemGood.sgn_eq {path σ : Cert.Path} {k : ℕ} (hgood : SemGood path σ k) {n : ℕ}
    (hkn : k ≤ n) {x : KPoly × ℕ} (hx : IsFactor path x) {ρ ρ' : Fin n → ℝ}
    (hρ : InPath σ (List.ofFn ρ)) (hρ' : InPath σ (List.ofFn ρ')) :
    sgn (Kernel.evalPoly (List.ofFn ρ) x.1) = sgn (Kernel.evalPoly (List.ofFn ρ') x.1) := by
  obtain ⟨l, hl, hf⟩ := hx.mem
  have harity := hgood.arity l hl x.1 hf
  have hmem (ρ : Fin n → ℝ) (hρ : InPath σ (List.ofFn ρ)) :
      (fun i : Fin k ↦ ρ (Fin.castLE hkn i)) ∈ pathSet σ k := by
    change InPath σ _
    rw [← ofFn_take ρ hkn, InPath.take hgood.semLength.le]
    exact hρ
  have e (ρ : Fin n → ℝ) : Kernel.evalPoly (List.ofFn ρ) x.1 =
      Kernel.evalPoly (List.ofFn fun i : Fin k ↦ ρ (Fin.castLE hkn i)) x.1 := by
    rw [← ofFn_take ρ hkn, evalPoly_take _ harity]
  rw [e, e, sgn, sgn, signInvariant_def.1 (hgood.sign x hx) _ (hmem ρ hρ) _ (hmem ρ' hρ')]

/-- **A sound projection operator.** `op` is level-sound for the invariant `Good` of a checker path
and its semantic path if `Good` implies `SemGood` and holds on the empty paths, and if, for a
family of arity `k + 1` with a checked projection under `op`, a valid parent and a checked fibre
family `famL`, over a nonempty base every subfamily the operator admits has a `RootStack`, and
every cell valid for that subfamily whose bounds are its members preserves `Good` when the
checker path is extended with `fam` and the semantic path with `famL`. -/
structure LevelSound (op : Hex.CAD.Operator) (Good : Cert.Path → Cert.Path → ℕ → Prop) :
    Prop where
/-- The invariant implies `SemGood`. -/
  semGood {path σ : Cert.Path} {k : ℕ} : Good path σ k → SemGood path σ k
/-- The invariant holds on the empty paths. -/
  nil : Good [] [] 0
/-- A checked projection and fibre family carry the invariant to the children: over a nonempty
base every admitted subfamily has a stack, and each valid cell of it extends the paths. -/
  step {path σ : Cert.Path} {k : ℕ} {fam famL : List KPoly} {proj : List Cert.Prod}
    {parent : Option LiteralSample} {fs : List Hex.CAD.Cert.Fibre} : Good path σ k →
    (∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) →
    Hex.CAD.Cert.projOK op path k fam proj = true → ParentOK σ k parent →
    Hex.CAD.Cert.fibreFamily op parent k fam fs = some famL → ∀ members : List ℕ,
    (op == .collins || members == List.range fam.length) = true →
    Nonempty (pathSet σ k) →
    Nonempty (RootStack (subBase famL members (pathSet σ k))) ∧
    ∀ {cell : Cert.Cell} {x₀ : pathSet σ k}, (∀ g ∈ cell.bounds, g ∈ members) →
      cell.toCell.Valid (subBase famL members (pathSet σ k)) x₀ →
      Good (path ++ [⟨cell, fam, members⟩]) (σ ++ [⟨cell, famL, members⟩]) (k + 1)

/-- The subfamily of all members is the family. -/
theorem subBase_range {k : ℕ} (fam : List KPoly) (T : Set (Fin k → ℝ)) :
    subBase fam (List.range fam.length) T = onBase fam T := by
  funext g x
  by_cases hg : g < fam.length
  · simp [subBase, hg]
  · simp [subBase, hg, onBase, famFibre, List.getD_eq_getElem?_getD, fibre]

/-- A successful `mapM` preserves length. -/
private theorem length_of_mapM {α β : Type*} {g : α → Option β} :
    ∀ {l : List α} {l' : List β}, l.mapM g = some l' → l'.length = l.length
  | [], _, h => by simp at h; subst h; rfl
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
    simp [length_of_mapM hl₀]

/-- The family a cover's points count roots of has one member per member of its family. -/
theorem length_fibreFamily {op : Hex.CAD.Operator} {parent : Option LiteralSample} {k : ℕ}
    {fam famL : List KPoly} {fs : List Hex.CAD.Cert.Fibre}
    (h : Hex.CAD.Cert.fibreFamily op parent k fam fs = some famL) : famL.length = fam.length := by
  unfold Hex.CAD.Cert.fibreFamily at h
  split at h
  · split at h
    · rw [← Option.some.inj h]
    · contradiction
  · split at h
    · rw [length_of_mapM h, List.length_zip]
      rename_i hl
      simp only [beq_iff_eq] at hl
      omega
    · contradiction
  · split at h
    · rw [← Option.some.inj h]
    · contradiction

/-- A sound operator gives a stack of the whole family over a nonempty base. -/
theorem LevelSound.nonempty_rootStack {op : Hex.CAD.Operator}
    {Good : Cert.Path → Cert.Path → ℕ → Prop} (L : LevelSound op Good) {path σ : Cert.Path}
    {k : ℕ} {fam famL : List KPoly} {proj : List Cert.Prod} {parent : Option LiteralSample}
    {fs : List Hex.CAD.Cert.Fibre} (hgood : Good path σ k)
    (hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
    (hproj : Hex.CAD.Cert.projOK op path k fam proj = true) (hP : ParentOK σ k parent)
    (hfib : Hex.CAD.Cert.fibreFamily op parent k fam fs = some famL)
    (hne : Nonempty (pathSet σ k)) :
    Nonempty (RootStack (onBase famL (pathSet σ k))) := by
  rw [← subBase_range, length_fibreFamily hfib]
  exact (L.step hgood hfam hproj hP hfib (List.range fam.length) (by simp) hne).1

variable {Good : Cert.Path → Cert.Path → ℕ → Prop}

/-- Soundness of coverings checked with fuel `fuel`. -/
def CoverOK (S : Hex.CAD.Cert.Statement) (Good : Cert.Path → Cert.Path → ℕ → Prop) (fuel : ℕ) :
    Prop :=
  ∀ path σ k parent cover v, Good path σ k → k + 1 ≤ S.arity → ParentOK σ k parent →
    Hex.CAD.Cert.checkCover S fuel path k parent cover = some v →
    (S.n ≤ k → ∀ x, x.length = k → InPath σ x → (Value S x ↔ v = true)) ∧
    (k < S.n → ∀ x, x.length = S.n → InPath σ x → Agrees S x)

/-- Soundness of children checked with fuel `fuel`. -/
def NodeOK (S : Hex.CAD.Cert.Statement) (Good : Cert.Path → Cert.Path → ℕ → Prop) (fuel : ℕ) :
    Prop :=
  ∀ (path σ : Cert.Path) (k : ℕ) (fam famL : List KPoly) (proj : List Cert.Prod)
    (pts : List (Cert.Boundary × Cert.Counts))
    (parent : Option LiteralSample) (fs : List Hex.CAD.Cert.Fibre)
    (link : Option Hex.CAD.Cert.Link) (node : Hex.CAD.Cert.Node)
    (v : Bool), Good path σ k → k + 1 ≤ S.arity → ParentOK σ k parent →
    (∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) →
    Hex.CAD.Cert.projOK S.operator path k fam proj = true →
    Hex.CAD.Cert.fibreFamily S.operator parent k fam fs = some famL →
    ∀ D : RootStack (onBase famL (pathSet σ k)), (∀ p ∈ pts, ∃ i, IdxOK D p i) →
    Hex.CAD.Cert.checkNode S fuel path k fam famL pts parent link node = some v →
    (S.n ≤ k + 1 → ∀ x, x.length = k + 1 →
      InPath (σ ++ [⟨node.head.1, famL, node.head.2.1⟩]) x → (Value S x ↔ v = true)) ∧
    (k + 1 ≤ S.n → ∀ x, x.length = S.n →
      InPath (σ ++ [⟨node.head.1, famL, node.head.2.1⟩]) x → Agrees S x) ∧
    (∀ z : List ℝ, z.length = k → InPath σ z →
      ∃ t, InPath (σ ++ [⟨node.head.1, famL, node.head.2.1⟩]) (z ++ [t]))

/-- At the last free coordinate, if the answer checked at a sample in the semantic path has the
value the quantified matrix has throughout the path, the answer and the quantified matrix agree
at every point of the path. -/
theorem agrees_of_answer (hψ : S.ψ.Valid S.n) {path σ : Cert.Path} {k : ℕ}
    (hgood : SemGood path σ (k + 1)) (hkn : k + 1 = S.n) {s : LiteralSample}
    {I : DyadicInterval} (hI : s.interval? = some I) {θ : ℝ} (hθ : rootsOf s I = {θ})
    (hcs : ∀ c ∈ s.coords, 0 < c.2)
    (hlen : s.coords.length = k + 1) (hy : InPath σ (samplePoint s.coords θ))
    {answer : List Cert.Known} {value : Bool}
    (h : Hex.CAD.Cert.evalAt S.n S.ψ path S.n s (answer.map some) = some value)
    (hval : ∀ x, x.length = k + 1 → InPath σ x → (Value S x ↔ value = true)) :
    ∀ x, x.length = S.n → InPath σ x → Agrees S x := by
  set y := samplePoint s.coords θ
  have hylen : y.length = S.n := by simp [y, samplePoint, hlen, hkn]
  have hpt : (List.ofFn (bx S.n y)).take S.n = y := by
    simp [ofFn_bx hylen.ge, List.take_of_length_le hylen.le]
  have hρ₀ : InPath σ (List.ofFn (bx S.n y)) := by
    rw [ofFn_bx hylen.ge, List.take_of_length_le hylen.le]
    exact hy
  have hval' := evalAt_sound hψ hI hθ hcs (hlen.trans hkn) le_rfl
    (fun L hL f hf t ht ↦ (hgood.arity L hL f hf t ht).trans hkn.le)
    (T := {ρ | InPath σ (List.ofFn ρ)}) hpt
    (fun x hx ρ hρ ↦ hgood.sgn_eq hkn.le hx hρ hρ₀) h
  intro x hx hxp
  have hψx : S.ψ.toProp (bx S.n x) ↔ value = true := by
    refine hval' _ ?_
    change InPath σ _
    rw [ofFn_bx hx.ge, List.take_of_length_le hx.le]
    exact hxp
  have hv := hval x (hx.trans hkn.symm) hxp
  simp only [Value, hx, Nat.sub_self, List.drop_zero] at hv
  exact hv.trans hψx.symm

/-- Guard elimination by application, which unifies the decidability instances of the checker's
guards up to unfolding (`Option.guard_eq_some'` does not fire on them under `simp`). -/
private theorem of_guard {p : Prop} [Decidable p] {u : Unit}
    (h : (guard p : Option Unit) = some u) : p := by
  unfold guard at h
  split at h
  · assumption
  · contradiction

/-- A successful answer check returns the supplied `value`; at the last free coordinate it also
forces the evaluated answer to be `some value`. -/
private theorem answer_check {k : ℕ} {e : Option Bool} {value v : Bool}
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

/-- A successful child guard gives `ChildCore`, the link to the parent, and the extra Boolean
check. -/
private theorem childCore_of_guard {k : ℕ} {fam famL : List KPoly}
    {pts : List (Cert.Boundary × Cert.Counts)} (hlen : famL.length = fam.length)
    {cell : Cert.Cell} {members : List ℕ} {point : Cert.Point} {cs : Cert.Counts}
    {parent : Option LiteralSample} {link : Option Hex.CAD.Cert.Link} {extra : Bool}
    (h : (point.sample.coords.length == k + 1 && members.all (· < fam.length) &&
      cell.bounds.all members.contains && Hex.CAD.Cert.linked parent point.sample link &&
      cell.mem cs (k + 1) famL && Cert.checkSector cs (k + 1) famL pts members cell &&
      extra) = true) :
    ChildCore k famL pts cell members point cs ∧
      Hex.CAD.Cert.linked parent point.sample link = true ∧ extra = true := by
  rw [← hlen] at h
  simp only [ChildCore, Bool.and_eq_true] at h ⊢
  exact ⟨by tauto, by tauto, by tauto⟩

/-- **One child.** Sound coverings at fuel `fuel` make the children checked at fuel `fuel + 1`
sound. -/
private theorem node_sound (L : LevelSound S.operator Good) (hφ : S.φ.Valid S.arity)
    (hψ : S.ψ.Valid S.n) {fuel : ℕ} (ih : CoverOK S Good fuel) : NodeOK S Good (fuel + 1) := by
  intro path σ k fam famL proj pts parent fs link node v hG hkn hP hfam hproj hfib D hpts h
  have hstep := L.step hG hfam hproj hP hfib
  have hlenL := length_fibreFamily hfib
  have hgood := L.semGood hG
  have hN : S.arity = S.n + S.qs.length := rfl
  cases node with
  | leaf cell members point atoms value answer =>
    dsimp only [Hex.CAD.Cert.checkNode, Hex.CAD.Cert.Node.head, Hex.CAD.Cert.Node.answer] at h ⊢
    simp only [bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨cs, hpc, u₁, hc, u₂, hleaf, hans⟩ := h
    obtain ⟨hcore, hl, hex⟩ := childCore_of_guard hlenL (of_guard hc)
    have hsub := fun hne ↦ (hstep members hex hne).1
    have hin := sampleIn_of_linked hgood.semLength hP hpc hl
    replace hleaf := of_guard hleaf
    rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hleaf
    obtain ⟨hnk, heval⟩ := hleaf
    obtain ⟨hbounds, ⟨x₀, hvalid⟩, I, θ, hI, hθ, hcs, hlen, hy⟩ :=
      child_valid hgood.semLength D hpts hpc hcore hin
    have hG' := (hstep members hex ⟨x₀⟩).2 hbounds hvalid
    have hgood' := L.semGood hG'
    set y := samplePoint point.sample.coords θ
    have hylen : y.length = k + 1 := by simp [y, samplePoint, hlen]
    have hpt := take_ofFn_getD hkn hylen
    have hρ₀ : InPath (σ ++ [⟨cell, famL, members⟩]) (List.ofFn (bx S.arity y)) := by
      rw [← InPath.take (m := k + 1) (by simp [hgood.semLength])]
      change InPath _ ((List.ofFn fun i : Fin S.arity ↦ y.getD i 0).take (k + 1))
      rw [hpt]
      exact hy
    have hconst := evalAt_sound hφ hI hθ hcs hlen hkn
      (fun L hL f hf t ht ↦ (hgood'.arity L hL f hf t ht).trans hkn)
      (T := {ρ | InPath (σ ++ [(⟨cell, famL, members⟩ : Cert.Level)]) (List.ofFn ρ)}) hpt
      (fun x hx ρ hρ ↦ hgood'.sgn_eq hkn hx hρ hρ₀) heval
    have hval : ∀ x : List ℝ, x.length = k + 1 →
        InPath (σ ++ [⟨cell, famL, members⟩]) x → (Value S x ↔ value = true) := by
      intro x hx hxp
      rw [Value, hx]
      exact holds_of_const hconst _ x (by simp [hgood.semLength, hx]) (by simp [hx]; omega) hxp
    obtain ⟨_, he, hans⟩ := hans
    cases he
    obtain ⟨rfl, hans⟩ := answer_check hans
    refine ⟨fun _ ↦ hval, fun hkn' ↦ ?_,
      fun z hz hzp ↦ child_nonempty hgood.semLength hsub D hpts hpc hcore hin hz hzp⟩
    have hkn' : k + 1 = S.n := by omega
    exact agrees_of_answer hψ hgood' hkn' hI hθ hcs hlen hy (hans hkn') hval
  | split cell members point cover answer =>
    dsimp only [Hex.CAD.Cert.checkNode, Hex.CAD.Cert.Node.head, Hex.CAD.Cert.Node.answer] at h ⊢
    simp only [bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨cs, hpc, u₁, hc, u₂, hk2, value, hcov, hans⟩ := h
    obtain ⟨hcore, hl, hex⟩ := childCore_of_guard hlenL (of_guard hc)
    have hsub := fun hne ↦ (hstep members hex hne).1
    have hin := sampleIn_of_linked hgood.semLength hP hpc hl
    replace hk2 := of_guard hk2
    obtain ⟨hbounds, ⟨x₀, hvalid⟩, I, θ, hI, hθ, hcs, hlen, hy⟩ :=
      child_valid hgood.semLength D hpts hpc hcore hin
    have hG' := (hstep members hex ⟨x₀⟩).2 hbounds hvalid
    have hgood' := L.semGood hG'
    have ih' := ih _ _ (k + 1) (some point.sample) cover value hG' hk2
      ⟨hlen, hcs, I, θ, hI, hθ, hy⟩ hcov
    obtain ⟨rfl, hans⟩ := answer_check hans
    refine ⟨ih'.1, fun hkn' ↦ ?_,
      fun z hz hzp ↦ child_nonempty hgood.semLength hsub D hpts hpc hcore hin hz hzp⟩
    rcases Nat.lt_or_ge (k + 1) S.n with hlt | hge
    · exact ih'.2 hlt
    · have hkn' : k + 1 = S.n := by omega
      exact agrees_of_answer hψ hgood' hkn' hI hθ hcs hlen hy (hans hkn') (ih'.1 hge)

/-- Every member of a list is the first component of a pair in its zip with a list of the same
length. -/
theorem exists_mem_zip {α β : Type*} {l : List α} {l' : List β} (h : l'.length = l.length)
    {a : α} (ha : a ∈ l) : ∃ b, (a, b) ∈ l.zip l' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  exact ⟨l'[i], List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩⟩

/-- If `linksFor parent n ls` succeeds, it returns `n` optional links, one per point. -/
private theorem linksFor_length {parent : Option LiteralSample} {n : ℕ}
    {ls : List Hex.CAD.Cert.Link}
    {r : List (Option Hex.CAD.Cert.Link)} (h : Hex.CAD.Cert.linksFor parent n ls = some r) :
    r.length = n := by
  unfold Hex.CAD.Cert.linksFor at h
  split at h
  · split at h
    · cases h; simp
    · cases h
  · split at h
    · rename_i hn
      cases h
      simpa using hn
    · cases h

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

/-- Away from Lazard's operator a cover reads root counts for its own family. -/
theorem fibreFamily_eq {op : Hex.CAD.Operator} (hop : op ≠ .lazard)
    {parent : Option LiteralSample} {k : ℕ} {fam famL : List KPoly}
    {fs : List Hex.CAD.Cert.Fibre}
    (h : Hex.CAD.Cert.fibreFamily op parent k fam fs = some famL) : famL = fam := by
  unfold Hex.CAD.Cert.fibreFamily at h
  split at h
  · split at h
    · exact (Option.some.inj h).symm
    · contradiction
  · exact absurd rfl hop
  · split at h
    · exact (Option.some.inj h).symm
    · contradiction

/-- **One covering.** Sound children at fuel `fuel` make the coverings checked at fuel `fuel + 1`
sound. -/
theorem cover_sound (L : LevelSound S.operator Good) {fuel : ℕ}
    (ih : NodeOK S Good fuel) : CoverOK S Good (fuel + 1) := by
  intro path σ k parent cover v hG hkn hP h
  have hgood := L.semGood hG
  obtain ⟨fam, proj, chain, chainLinks, children, childLinks, assign, nus, rc⟩ := cover
  dsimp only [Hex.CAD.Cert.checkCover] at h
  simp only [bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨cl, hcl, nl, hnl, u₁, hA, famL, hfamL, pts, hmapM, u₂, hB, vs, hvs, hm⟩ := h
  replace hA := of_guard hA
  replace hB := of_guard hB
  simp only [Bool.and_eq_true, beq_iff_eq] at hA hB
  obtain ⟨⟨-, hfamb⟩, hprojc⟩ := hA
  rw [projOK_certs] at hprojc
  obtain ⟨hptsc, hpairs⟩ := hB
  have hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1 := by
    simpa [List.all_eq_true] using hfamb
  -- the chain points are linked to the parent, so lie in the path
  have hok : ∀ p ∈ pts, ChainOK σ k famL p := by
    intro p hp
    obtain ⟨l, hpl⟩ := exists_mem_zip (by rw [linksFor_length hcl, length_of_mapM hmapM]) hp
    obtain ⟨b, -, hbp⟩ := mem_of_mapM hmapM p hp
    simp only [Option.map_eq_some_iff] at hbp
    obtain ⟨cs, hcs, rfl⟩ := hbp
    have hc := List.all_eq_true.1 hptsc _ hpl
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at hc
    obtain ⟨⟨⟨hlen, hlk⟩, hne⟩, hal⟩ := hc
    exact ⟨hlen, sampleIn_of_linked hgood.semLength hP hcs hlk, hne, fun β hβ ↦ hal β hβ⟩
  -- the children's invariants, over a nonempty base
  have key : ∀ y : List ℝ, k ≤ y.length → InPath σ y → ∀ child l vc,
      Hex.CAD.Cert.checkNode S fuel path k fam famL pts parent l child = some vc →
      (S.n ≤ k + 1 → ∀ x, x.length = k + 1 →
        InPath (σ ++ [⟨child.head.1, famL, child.head.2.1⟩]) x → (Value S x ↔ vc = true)) ∧
      (k + 1 ≤ S.n → ∀ x, x.length = S.n →
        InPath (σ ++ [⟨child.head.1, famL, child.head.2.1⟩]) x → Agrees S x) ∧
      (∀ z : List ℝ, z.length = k → InPath σ z →
        ∃ t, InPath (σ ++ [⟨child.head.1, famL, child.head.2.1⟩]) (z ++ [t])) := by
    intro y hy hyp child l vc hvc
    obtain ⟨D⟩ := L.nonempty_rootStack hG hfam hprojc hP hfamL
      ⟨⟨bx k y, bx_mem hgood.semLength hy hyp⟩⟩
    exact ih path σ k fam famL proj pts parent nus l child vc hG hkn hP hfam hprojc hfamL D
      (idxOK_of_check hgood.semLength D hmapM hok) hvc
  -- coverage by the assigned children
  have cover : (assign.length == 2 * pts.length + 1 &&
      assign.zipIdx.all fun (c, i) ↦ match children[c]? with
        | some child => Cert.contains (k + 1) famL pts i child.head.1
        | none => false) = true →
      ∀ y : List ℝ, k < y.length → InPath σ y → ∃ child l, ∃ vc ∈ vs,
        Hex.CAD.Cert.checkNode S fuel path k fam famL pts parent l child = some vc ∧
        InPath (σ ++ [⟨child.head.1, famL, child.head.2.1⟩]) y := by
    intro hcov y hy hyp
    simp only [Bool.and_eq_true, beq_iff_eq] at hcov
    obtain ⟨hlen, hassign⟩ := hcov
    obtain ⟨child, hmem, hin⟩ := exists_assigned hgood.semLength
      (L.nonempty_rootStack hG hfam hprojc hP hfamL) hmapM hok hpairs
      (fun c : Hex.CAD.Cert.Node ↦ c.head.1) hlen (fun c i hci ↦ by
        have := List.all_eq_true.1 hassign _ hci
        simp only at this
        split at this
        · exact ⟨_, ‹_›, this⟩
        · contradiction) hy hyp
    obtain ⟨l, hcl'⟩ := exists_mem_zip (by rw [linksFor_length hnl]) hmem
    obtain ⟨vc, hvc', hvc⟩ := exists_of_mapM hvs _ hcl'
    exact ⟨child, l, vc, hvc', hvc, hin _⟩
  split at hm
  · -- a free coordinate
    rename_i hlt
    simp only [Option.bind_eq_some_iff] at hm
    obtain ⟨u₃, hcov, -⟩ := hm
    replace hcov := of_guard hcov
    refine ⟨fun hk ↦ absurd hk (by omega), fun _ x hx hxp ↦ ?_⟩
    obtain ⟨child, l, vc, -, hvc, hin⟩ := cover hcov x (by omega) hxp
    exact (key x (by omega) hxp child l vc hvc).2.1 (by omega) x hx hin
  · -- a bound coordinate
    rename_i hge
    refine ⟨fun _ x hx hxp ↦ ?_, fun hk ↦ absurd hk hge⟩
    have hk : S.n ≤ k := by omega
    have hxt (t : ℝ) : InPath σ (x ++ [t]) := by
      rw [← InPath.take (m := k) hgood.semLength.le]
      simpa [List.take_left' hx] using hxp
    have hxt' (t : ℝ) : (x ++ [t]).length = k + 1 := by simp [hx]
    -- a child of value `b`, which is nonempty over `x`
    have witness : ∀ b, b ∈ vs → ∃ t, (Value S (x ++ [t]) ↔ b = true) := by
      intro b hb
      obtain ⟨⟨child, l⟩, -, hvc⟩ := mem_of_mapM hvs b hb
      have hc := key x (by omega) hxp child l b hvc
      obtain ⟨t, ht⟩ := hc.2.2 x hx hxp
      exact ⟨t, hc.1 (by omega) _ (hxt' t) ht⟩
    -- with coverage, every point over `x` lies in a child, of value `b` there
    have assigned : (assign.length == 2 * pts.length + 1 &&
        assign.zipIdx.all fun (c, i) ↦ match children[c]? with
          | some child => Cert.contains (k + 1) famL pts i child.head.1
          | none => false) = true →
        ∀ t, ∃ b ∈ vs, (Value S (x ++ [t]) ↔ b = true) := by
      intro hcov t
      obtain ⟨child, l, vc, hvc', hvc, hin⟩ := cover hcov (x ++ [t]) (by simp [hx]) (hxt t)
      exact ⟨vc, hvc', (key x (by omega) hxp child l vc hvc).1 (by omega) _ (hxt' t) hin⟩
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

/-- **Covering soundness.** Under a sound operator, the children and the coverings checked at every
fuel are sound. -/
theorem checkCover_sound (L : LevelSound S.operator Good)
    (hφ : S.φ.Valid S.arity) (hψ : S.ψ.Valid S.n) : ∀ fuel, NodeOK S Good fuel ∧ CoverOK S Good fuel
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ↦ by simp [Hex.CAD.Cert.checkNode] at h,
      fun _ _ _ _ _ _ _ _ _ h ↦ by simp [Hex.CAD.Cert.checkCover] at h⟩
  | fuel + 1 =>
    have ih := checkCover_sound L hφ hψ fuel
    ⟨node_sound L hφ hψ ih.2, cover_sound L ih.1⟩

/-- **Collins' operator is sound**, with coincident checker and semantic paths satisfying
`PathGood`: the projection is sign-invariant on the base, by the projection check
(`projection_signInvariant`) or, at the root, because `ℝ⁰` is a point; this delineates every
subfamily. -/
theorem levelSound_collins : LevelSound .collins fun path σ k ↦ σ = path ∧ PathGood path k where
  semGood h := h.1 ▸ h.2.semGood
  nil := ⟨rfl, rfl, by simp, by
    have : pathSet [] 0 = Set.univ := Set.eq_univ_of_forall fun x ↦ fun j hj ↦ by simp at hj
    rw [this]
    exact isPreconnected_univ, fun x hx ↦ by obtain ⟨j, l, m, -, hl, -⟩ := hx; simp at hl⟩
  step {path σ k fam _ _ _ _} hG hfam hproj _ hfib members _ hne := by
    obtain ⟨rfl, hgood⟩ := hG
    obtain rfl := fibreFamily_eq (by decide) hfib
    -- Over `ℝ⁰` the projection is not checked: every polynomial is sign-invariant there.
    obtain ⟨D⟩ := nonempty_subDelineation hgood hfam (by
      simp only [Hex.CAD.Cert.projOK] at hproj
      rcases Bool.or_eq_true_iff.1 hproj with h0 | hp
      · obtain rfl : k = 0 := by simpa using h0
        exact fun _ _ ↦ Set.subsingleton_of_subsingleton.signInvariant
      · exact projection_signInvariant hgood (by simpa using hp)) members hne
    exact ⟨⟨Delineation.rootStack D⟩, fun hbounds hvalid ↦ ⟨rfl, hgood.snoc hfam hbounds D hvalid⟩⟩

end Induction

/-- If `closedValue φ = some b`, then `φ` has truth value `b` at the unique assignment of `ℝ⁰`. -/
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
/-- **Quantifier-elimination soundness** under a sound operator: a certificate accepted by
`checkQE S` shows that the quantified matrix of `S` and its answer agree at every point of the
free coordinates. -/
theorem checkQE_sound_of {S : Statement} {Good : Cert.Path → Cert.Path → ℕ → Prop}
    (L : LevelSound S.operator Good) {cert : QECert} (h : checkQE S cert = true) (x : Fin S.n → ℝ) :
    Holds S.arity S.φ S.qs (List.ofFn x) ↔ S.ψ.toProp x := by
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
      have hc := (checkCover_sound L hφ hψ _).2 [] [] 0 none cert v L.nil (by omega) rfl hv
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

/-- `QF.kernelBody` is invariant under a cast of the arity. -/
private theorem kernelBody_heq {a b : ℕ} (h : a = b) {p : QF a} {q : QF b} (hpq : HEq p q) :
    p.kernelBody = q.kernelBody := by
  subst h
  cases hpq
  rfl

/-- Prepending a quantifier to a prefix view leaves its matrix unchanged up to the cast of its
arity. -/
private theorem matrix_cons_heq {n : ℕ} (q : Quantifier) (v : Prenex.View (n + 1)) :
    HEq (v.cons q).matrix v.matrix := by
  unfold Prenex.View.cons
  exact cast_heq _ _

/-- `List.ofFn` of an assignment extended by one value appends that value. -/
private theorem ofFn_append {n : ℕ} (ρ : Fin n → ℝ) (t : ℝ) :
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

/-- An equivalence under a hypothesis, from the equivalence of the two implications. The `cad`
tactic proves `H → (P ↔ R)` this way, eliminating `H → P` with the answer `H → R`. -/
theorem iff_of_imp_iff {H P R : Prop} (h : (H → P) ↔ (H → R)) (hH : H) : P ↔ R :=
  ⟨fun p ↦ h.1 (fun _ ↦ p) hH, fun r ↦ h.2 (fun _ ↦ r) hH⟩

end HexCADTheory
