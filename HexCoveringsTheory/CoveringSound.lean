/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.CoveringCell
public import HexCoveringsTheory.ResCerts

/-!
Soundness of covering-characterization certificates.

`Covering.checkRefutation` is sound (`Covering.checkRefutation_sound`). Over a good path, the
checked identities make the Collins projection of every required family sign-invariant on the base,
so each required singleton and pair is delineated there (`PairOK`, `FamsOK`). The defining
polynomial of each chain point then gives a continuous bound function, the chain points are ordered
over the whole base, and the counts of every child member at the chain points bounding its cell show
that the member is sign-invariant on the cell. So each child extends the path to a good path, and
the chain cells, each contained in an assigned child, cover the cylinder.

The induction over coverings is generic in the projection operator and the path invariant
(`Lifting`, `checkRefutationWith_sound`); `lifting_collins` instantiates it with Collins'
projection and good paths.
-/

@[expose] public section

open Polynomial Hex Hex.Coverings Hex.RealFormula TauCeti Set

namespace HexCoveringsTheory

namespace Covering

open Hex.Coverings.Covering

section Required

variable {k : ℕ} {fam : List KPoly} {pts : List (Covering.Bound × Cert.Counts)}
  {children : List Node}

/-- If reading the counts of every bound of `chain` succeeds, with result `pts` pairing each
bound with its counts, then the bounds of `pts` are `chain`, in the same order. -/
private theorem map_fst_of_mapM {chain : List Covering.Bound} :
    ∀ {pts : List (Covering.Bound × Cert.Counts)},
      chain.mapM (fun b ↦ b.point.counts.map (b, ·)) = some pts → pts.map Prod.fst = chain := by
  induction chain with
  | nil => intro pts h; simp at h; subst h; rfl
  | cons b chain ih =>
    intro pts h
    rw [List.mapM_cons] at h
    cases hb : b.point.counts with
    | none => simp [hb] at h
    | some cs =>
    cases hl : chain.mapM (fun b ↦ b.point.counts.map (b, ·)) with
    | none => simp [hb, hl] at h
    | some l =>
    have h' : (b, cs) :: l = pts := by simpa [hb, hl] using h
    subst h'
    simp [ih hl]

/-- Every member index of a child's subfamily is required as a singleton family. -/
theorem mem_required_member {c : Node} (hc : c ∈ children) {q : ℕ} (hq : q ∈ c.head.2.1) :
    [q] ∈ required k fam pts children := by
  simp only [required]
  refine List.mem_append_left _ (List.mem_map.2 ⟨q, List.mem_eraseDups.2 ?_, rfl⟩)
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hc, hq⟩)

/-- The member index of the defining polynomial of every chain point is required as a singleton
family. -/
theorem mem_required_def {i : ℕ} (hi : i < pts.length) :
    [pts[i].1.member] ∈ required k fam pts children := by
  simp only [required]
  refine List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_eraseDups.2 ?_, rfl⟩)
  exact List.mem_append_right _ (List.mem_map.2 ⟨pts[i], List.getElem_mem hi, rfl⟩)

/-- The family of indices `{a, b}`, in order. -/
def pairOf (a b : ℕ) : List ℕ := if a ≤ b then [a, b] else [b, a]

/-- A child member index `q` and the member index of a chain point bounding the child's cell form a
required pair (`pairOf`) when they differ and the count of `q` at that chain point admits a root at
or below it when it is the lower end of a sector, at or above it when it is the upper end, and at or
below or at or above it for a section. A missing count admits a root. -/
theorem mem_required_within {c : Node} (hc : c ∈ children) {cell : Covering.Cell}
    {members : List ℕ} {point : Cert.Point} (hhead : c.head = (cell, members, point)) {q : ℕ}
    (hq : q ∈ members) {f : KPoly} (hf : fam[q]? = some f) {i : ℕ}
    {p : Covering.Bound × Cert.Counts} (hp : pts[i]? = some p)
    (hi : (cell = .section i ∧ (rootAtOrBelow (Cert.lookup p.2 (k + 1) f) ||
          rootAtOrAbove (Cert.lookup p.2 (k + 1) f)) = true) ∨
      (∃ hi, cell = .sector (some i) hi ∧ rootAtOrBelow (Cert.lookup p.2 (k + 1) f) = true) ∨
      (∃ lo, cell = .sector lo (some i) ∧ rootAtOrAbove (Cert.lookup p.2 (k + 1) f) = true))
    (hne : p.1.member ≠ q) :
    pairOf q p.1.member ∈ required k fam pts children := by
  simp only [required]
  refine List.mem_append_right _ (List.mem_eraseDups.2 (List.mem_append_left _ ?_))
  refine List.mem_flatMap.2 ⟨c, hc, ?_⟩
  rw [hhead]
  refine List.mem_flatMap.2 ⟨q, hq, List.mem_filterMap.2 ⟨i, ?_, ?_⟩⟩
  · rcases hi with ⟨rfl, h⟩ | ⟨_, rfl, h⟩ | ⟨_, rfl, h⟩ <;> simp [hp, hf, h]
  · simp [hp, hne, pairOf]

/-- Consecutive chain points with distinct member indices contribute the pair of those indices
(`pairOf`) to the required families. -/
private theorem mem_required_chained {i : ℕ} (hi : i + 1 < pts.length)
    (hne : pts[i].1.member ≠ pts[i + 1].1.member) :
    pairOf pts[i].1.member pts[i + 1].1.member ∈ required k fam pts children := by
  simp only [required]
  refine List.mem_append_right _ (List.mem_eraseDups.2 (List.mem_append_right _ ?_))
  refine List.mem_filterMap.2 ⟨(pts[i].1.member, pts[i + 1].1.member), ?_, by simp [hne, pairOf]⟩
  rw [List.mem_iff_getElem?]
  exact ⟨i, by simp [List.getElem?_zip_eq_some, List.getElem?_eq_getElem (by omega : i < pts.length),
    List.getElem?_eq_getElem hi]⟩

end Required

section Pairs

variable {path : Cert.Path} {k : ℕ} {fam : List KPoly} {fams : List (List ℕ)}

/-- The checked identities of a covering: none over `ℝ⁰`, where every polynomial is
sign-invariant, and one for every member of the required projection above it. -/
private def ReqOK (path : Cert.Path) (k : ℕ) (fam : List KPoly) (fams : List (List ℕ))
    (req : List Cert.Prod) : Prop :=
  k = 0 ∨ ((requiredProjection k fam fams).length == req.length &&
    ((requiredProjection k fam fams).zip req).all fun ((q, pr) : KPoly × Cert.Prod) ↦
      pr.check path k q) = true

/-- Every required singleton and pair of `fams` is delineated over the base `S`. -/
structure FamsOK (k : ℕ) (fam : List KPoly) (S : Set (Fin k → ℝ)) (fams : List (List ℕ)) :
    Prop where
  /-- Every required singleton `[q]` with `q` an index of the family is delineated over the base. -/
  single {q : ℕ} {f : KPoly} : [q] ∈ fams → fam[q]? = some f → PairOK k fam S q q
  /-- Every required pair `pairOf q d`, with `q` and `d` indices of the family and both singletons
  required, is delineated over the base. -/
  pair {q d : ℕ} {f g : KPoly} : Covering.pairOf q d ∈ fams → [q] ∈ fams → [d] ∈ fams →
    fam[q]? = some f → fam[d]? = some g → PairOK k fam S q d

variable [Nonempty (pathSet path k)] (hgood : PathGood path k)
  (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1)
include hgood harity

/-- Over a nonempty base of a good path, with every family member of arity `k + 1`, the checked
identities delineate every required singleton whose index is in the family. -/
private theorem pairOK_self {req : List Cert.Prod} (hreq : ReqOK path k fam fams req) {q : ℕ}
    {f : KPoly} (hq : [q] ∈ fams) (hf : fam[q]? = some f) : PairOK k fam (pathSet path k) q q := by
  refine .of_signInvariant hgood.conn harity fun p hp ↦ ?_
  rcases hreq with rfl | hreq
  · exact Set.subsingleton_of_subsingleton.signInvariant
  rw [subMembers_pair hf hf] at hp
  have e : ([f, f].map (member k)).toFinset = ([f].map (member k)).toFinset := by simp
  rw [e] at hp
  exact requiredProjection_signInvariant_single hgood hreq hq hf p hp

/-- Over a nonempty base of a good path, with every family member of arity `k + 1`, the checked
identities delineate every required pair of family indices whose singletons are required. -/
private theorem pairOK_pair {req : List Cert.Prod} (hreq : ReqOK path k fam fams req) {q d : ℕ}
    {f g : KPoly} (hF : Covering.pairOf q d ∈ fams) (hq : [q] ∈ fams) (hd : [d] ∈ fams)
    (hf : fam[q]? = some f) (hg : fam[d]? = some g) : PairOK k fam (pathSet path k) q d := by
  unfold Covering.pairOf at hF
  split at hF
  · refine .of_signInvariant hgood.conn harity fun p hp ↦ ?_
    rcases hreq with rfl | hreq
    · exact Set.subsingleton_of_subsingleton.signInvariant
    rw [subMembers_pair hf hg] at hp
    exact requiredProjection_signInvariant_pair hgood hreq hF hq hd hf hg p hp
  · refine PairOK.symm (.of_signInvariant hgood.conn harity fun p hp ↦ ?_)
    rcases hreq with rfl | hreq
    · exact Set.subsingleton_of_subsingleton.signInvariant
    rw [subMembers_pair hg hf] at hp
    exact requiredProjection_signInvariant_pair hgood hreq hF hd hq hg hf p hp

/-- Over a nonempty base of a good path, with every family member of arity `k + 1`, the checked
identities of a covering establish `FamsOK`. -/
private theorem famsOK_of_req {req : List Cert.Prod} (hreq : ReqOK path k fam fams req) :
    FamsOK k fam (pathSet path k) fams :=
  ⟨pairOK_self hgood harity hreq, pairOK_pair hgood harity hreq⟩

end Pairs

section Chain

variable {path : Cert.Path} {k : ℕ} {fam : List KPoly}

/-- A point of a covering of coordinate `k`: its counts are correct at `y ∈ ℝ^(k+1)`, which lies
over the path. -/
def PtOK (path : Cert.Path) (k : ℕ) (cs : Cert.Counts) (y : List ℝ) : Prop :=
  Sees cs y ∧ y.length = k + 1 ∧ InPath path y

/-- A point `y` over a path of length `k` has its first `k` coordinates `bx k y` in the base of the
path. -/
theorem PtOK.mem (hk : path.length = k) {cs : Cert.Counts} {y : List ℝ} (h : PtOK path k cs y) :
    bx k y ∈ pathSet path k :=
  bx_mem hk (by have := h.2.1; omega) h.2.2

/-- At a point `y` over the path, a count of member `q` read from the point's counts is correct for
the fibre of `q` over the base point, relative to the last coordinate of `y`. -/
theorem PtOK.count (hk : path.length = k) {cs : Cert.Counts} {y : List ℝ} (h : PtOK path k cs y)
    {q : ℕ} {f : KPoly} (hf : fam[q]? = some f) {c : Count} (hc : Cert.lookup cs (k + 1) f = some c) :
    CountOK c (onBase fam (pathSet path k) q ⟨bx k y, h.mem hk⟩) (y.getD k 0) := by
  have := h.1.countOf (j := k + 1) (fam := fam) (k := q) (c := c) (by simp [Cert.countOf, hf, hc])
  simp only [Nat.add_sub_cancel] at this
  rwa [famFibre_take (by have := h.2.1; omega) (h.mem hk)] at this

/-- At a point `y` over the path, a passing `isRootOf` check for member `d` and index `a` makes the
last coordinate of `y` the root of index `a` of the fibre of `d` over the base point. -/
theorem PtOK.isRootOf (hk : path.length = k) {cs : Cert.Counts} {y : List ℝ}
    (h : PtOK path k cs y) {d a : ℕ} (hc : Cert.isRootOf cs (k + 1) fam d a = true) :
    IsIndexedRoot (onBase fam (pathSet path k) d ⟨bx k y, h.mem hk⟩) a (y.getD k 0) := by
  have := h.1.isRootOf hc
  simp only [Nat.add_sub_cancel] at this
  rwa [famFibre_take (by have := h.2.1; omega) (h.mem hk)] at this

/-- If the counts of the point `p` are computed (`p.counts = some cs`), its sample has `k + 1`
coordinates, and the path test `Cert.memPath cs path` accepts, then the real point `y` of the
sample satisfies `PtOK`: the counts `cs` are correct at `y`, and `y` lies over the path. -/
private theorem ptOK_of_counts {p : Cert.Point} {cs : Cert.Counts} (hpc : p.counts = some cs)
    (hlen : p.sample.coords.length = k + 1) (hmp : Cert.memPath cs path = true) :
    ∃ y, PtOK path k cs y := by
  obtain ⟨I, θ, -, -, -, hs⟩ := Point.counts_sound hpc
  exact ⟨_, hs, by simp [samplePoint, hlen], hs.memPath hmp⟩

/-- The chain points of a checked covering lie over the path at roots of their defining
polynomials. -/
private theorem boundOK_of_check {chain : List Covering.Bound}
    {pts : List (Covering.Bound × Cert.Counts)}
    (hmapM : chain.mapM (fun b ↦ b.point.counts.map (b, ·)) = some pts)
    (hptsc : pts.all (fun (b, cs) ↦ b.point.sample.coords.length == k + 1 &&
      Cert.memPath cs path && Cert.isRootOf cs (k + 1) fam b.member b.index) = true) :
    ∀ p ∈ pts, ∃ y, PtOK path k p.2 y ∧ Cert.isRootOf p.2 (k + 1) fam p.1.member p.1.index = true := by
  intro p hp
  obtain ⟨b, -, hbp⟩ := mem_of_mapM hmapM p hp
  simp only [Option.map_eq_some_iff] at hbp
  obtain ⟨cs, hcs, rfl⟩ := hbp
  have hc := List.all_eq_true.1 hptsc _ hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hlen, hmp⟩, hroot⟩ := hc
  obtain ⟨y, hy⟩ := ptOK_of_counts hcs hlen hmp
  exact ⟨y, hy, hroot⟩

end Chain

/-- A passing `isRootOf` check names a member index present in the family. -/
theorem exists_of_isRootOf {cs : Cert.Counts} {j : ℕ} {d a : ℕ}
    (h : Cert.isRootOf cs j fam d a = true) : ∃ f, fam[d]? = some f := by
  simp only [Cert.isRootOf, Cert.countOf] at h
  cases hd : fam[d]? with
  | none => simp [hd] at h
  | some f => exact ⟨f, rfl⟩

section Order

variable {path : Cert.Path} {k : ℕ} {fam : List KPoly} (hgood : PathGood path k)
  {pts : List (Covering.Bound × Cert.Counts)} {children : List Node}
  (hfams : FamsOK k fam (pathSet path k) (required k fam pts children))
  (hpts : ∀ p ∈ pts, ∃ y, PtOK path k p.2 y ∧
    Cert.isRootOf p.2 (k + 1) fam p.1.member p.1.index = true)
include hgood hfams hpts

/-- The defining polynomial of a chain point gives a continuous bound function over the base. -/
theorem chain_bound {i : ℕ} (hi : i < pts.length) :
    Continuous (bound fam (pathSet path k) pts[i].1.member pts[i].1.index) ∧
      ∀ x, IsIndexedRoot (onBase fam (pathSet path k) pts[i].1.member x) pts[i].1.index
        (bound fam (pathSet path k) pts[i].1.member pts[i].1.index x) := by
  obtain ⟨y, hy, hroot⟩ := hpts _ (List.getElem_mem hi)
  obtain ⟨f, hf⟩ := exists_of_isRootOf hroot
  have hP := hfams.single (mem_required_def hi) hf
  obtain ⟨hc, hr, -⟩ := hP.bound_spec (hy.isRootOf hgood.length hroot)
  exact ⟨hc, hr⟩

/-- Consecutive chain points are ordered over the whole base. -/
private theorem chain_lt_succ {i : ℕ} (hi : i + 1 < pts.length)
    (hlo : (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) ↦
      Cert.aboveLo cs' (k + 1) fam (some (b.member, b.index))) = true) (x : pathSet path k) :
    bound fam (pathSet path k) pts[i].1.member pts[i].1.index x <
      bound fam (pathSet path k) pts[i + 1].1.member pts[i + 1].1.index x := by
  have hi' : i < pts.length := by omega
  obtain ⟨y, hy, hroot⟩ := hpts _ (List.getElem_mem hi')
  obtain ⟨y', hy', hroot'⟩ := hpts _ (List.getElem_mem hi)
  obtain ⟨f, hf⟩ := exists_of_isRootOf hroot
  obtain ⟨g, hg⟩ := exists_of_isRootOf hroot'
  have hmem : (pts[i], pts[i + 1]) ∈ pts.zip (pts.drop 1) := by
    rw [List.mem_iff_getElem?]
    exact ⟨i, by simp [List.getElem?_zip_eq_some, List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hi]⟩
  have hab := List.all_eq_true.1 hlo _ hmem
  simp only at hab
  obtain ⟨s, hs, hlt⟩ := hy'.1.aboveLo (j := k + 1) (fam := fam) hab
  simp only [Nat.add_sub_cancel] at hs hlt
  rw [famFibre_take (by have := hy'.2.1; omega) (hy'.mem hgood.length)] at hs
  have hr := hy.isRootOf hgood.length hroot
  have hr' := hy'.isRootOf hgood.length hroot'
  have hP : PairOK k fam (pathSet path k) pts[i].1.member pts[i + 1].1.member := by
    by_cases he : pts[i].1.member = pts[i + 1].1.member
    · rw [← he]
      exact hfams.single (mem_required_def hi') hf
    · exact hfams.pair (mem_required_chained hi he) (mem_required_def hi')
        (mem_required_def hi) hf hg
  refine hP.bound_lt hr hr' (x' := ⟨bx k y', hy'.mem hgood.length⟩) ?_ x
  rw [bound_eq hs, bound_eq hr']
  exact hlt

/-- The chain points are ordered over the whole base. -/
theorem chain_lt
    (hlo : (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) ↦
      Cert.aboveLo cs' (k + 1) fam (some (b.member, b.index))) = true)
    {i j : ℕ} (hij : i < j) (hj : j < pts.length) (x : pathSet path k) :
    bound fam (pathSet path k) (pts[i]'(by omega)).1.member (pts[i]'(by omega)).1.index x <
      bound fam (pathSet path k) pts[j].1.member pts[j].1.index x := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hs := chain_lt_succ hgood hfams hpts hj hlo x
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
    · exact (ih h (by omega)).trans hs
    · exact hs

end Order

section Resolve

variable {pts : List (Covering.Bound × Cert.Counts)} {chain : List Covering.Bound}

/-- The boundary of chain point `i`, as a defining polynomial and root index. -/
def boundAt (pts : List (Covering.Bound × Cert.Counts)) (i : ℕ) : Option (ℕ × ℕ) :=
  pts[i]?.map fun p ↦ (p.1.member, p.1.index)

/-- Resolving a section cell `i` against the chain succeeds only for `i` within the chain, and gives
the root cell of the defining polynomial and root index of chain point `i`. -/
theorem resolve_section (hch : pts.map Prod.fst = chain) {i : ℕ} {rc : Cert.Cell}
    (h : Covering.Cell.resolve chain (.section i) = some rc) :
    ∃ hi : i < pts.length, rc = .root pts[i].1.member pts[i].1.index := by
  subst hch
  simp only [Covering.Cell.resolve, List.getElem?_map, Option.map_map, Option.map_eq_some_iff,
    Function.comp_apply] at h
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  exact ⟨hi, rfl⟩

/-- Resolving a sector cell against the chain succeeds only when its chain indices lie within the
chain, with `lo < hi` when both are present; the ends of the resolved sector are the member and root
indices of those chain points (`boundAt`). -/
theorem resolve_sector (hch : pts.map Prod.fst = chain) {lo hi : Option ℕ} {rc : Cert.Cell}
    (h : Covering.Cell.resolve chain (.sector lo hi) = some rc) :
    (∀ l ∈ lo, l < pts.length) ∧ (∀ j ∈ hi, j < pts.length) ∧ (∀ l ∈ lo, ∀ j ∈ hi, l < j) ∧
      ∃ LO HI, lo.mapM (boundAt pts) = some LO ∧ hi.mapM (boundAt pts) = some HI ∧
        rc = .sector LO HI := by
  subst hch
  have e : (fun i ↦ (pts.map Prod.fst)[i]?.map fun b ↦ (b.member, b.index)) = boundAt pts := by
    funext i
    simp [boundAt, List.getElem?_map, Option.map_map, Function.comp_def]
  have hb {l : ℕ} {x : ℕ × ℕ} (hx : boundAt pts l = some x) : l < pts.length := by
    simp only [boundAt, Option.map_eq_some_iff] at hx
    obtain ⟨p, hp, -⟩ := hx
    exact (List.getElem?_eq_some_iff.1 hp).1
  rcases lo with _ | l <;> rcases hi with _ | j <;>
    simp only [Covering.Cell.resolve, e, Option.mapM_none, Option.mapM_some] at h
  · simp at h
    exact ⟨by simp, by simp, by simp, none, none, rfl, rfl, h.symm⟩
  · cases hj : boundAt pts j with
    | none => simp [hj] at h
    | some y =>
      simp only [hj] at h
      simp at h
      exact ⟨by simp, by simpa using hb hj, by simp, none, some y, rfl, by simp [hj], h.symm⟩
  · cases hl : boundAt pts l with
    | none => simp [hl] at h
    | some x =>
      simp only [hl] at h
      simp at h
      exact ⟨by simpa using hb hl, by simp, by simp, some x, none, by simp [hl], rfl, h.symm⟩
  · by_cases hjl : j ≤ l
    · simp [hjl] at h
    · simp only [hjl, ite_false] at h
      cases hl : boundAt pts l with
      | none => simp [hl] at h
      | some x =>
      cases hj : boundAt pts j with
      | none => simp [hl, hj] at h
      | some y =>
        simp only [hl, hj] at h
        simp at h
        exact ⟨by simpa using hb hl, by simpa using hb hj, by simp; omega, some x, some y,
          by simp [hl], by simp [hj], h.symm⟩

end Resolve

/-- The bound function of chain point `i`. For an index past the chain the value is the zero
function, a fallback that is unreachable by pipeline invariant: `resolve_section` and
`resolve_sector` supply the index bounds `i < pts.length` under which the cell bounds read it,
and there `chainBound_eq` gives `bound` of that chain point. -/
noncomputable def chainBound (fam : List KPoly) (S : Set (Fin k → ℝ))
    (pts : List (Covering.Bound × Cert.Counts)) (i : ℕ) : S → ℝ :=
  match boundAt pts i with
  | some (d, a) => bound fam S d a
  | none => fun _ ↦ 0

/-- Within the chain, `chainBound` is the bound function of the defining polynomial and root index
of the chain point. -/
theorem chainBound_eq {fam : List KPoly} {S : Set (Fin k → ℝ)}
    {pts : List (Covering.Bound × Cert.Counts)} {i : ℕ} (hi : i < pts.length) :
    chainBound fam S pts i = bound fam S pts[i].1.member pts[i].1.index := by
  simp [chainBound, boundAt, List.getElem?_eq_getElem hi]

section Region

variable {path : Cert.Path} {k : ℕ} {fam : List KPoly} (hgood : PathGood path k)
  {pts : List (Covering.Bound × Cert.Counts)} {children : List Node}
  (hfams : FamsOK k fam (pathSet path k) (required k fam pts children))
  (hpts : ∀ p ∈ pts, ∃ y, PtOK path k p.2 y ∧
    Cert.isRootOf p.2 (k + 1) fam p.1.member p.1.index = true)
include hgood hfams hpts

/-- For the resolved lower end of a sector at chain index `l`, lying above it at `x` means that `t`
exceeds the value at `x` of `chainBound` for chain point `l`; with no lower end there is no
condition. -/
private theorem below_boundAt {lo : Option ℕ} {LO : Option (ℕ × ℕ)}
    (hLO : lo.mapM (boundAt pts) = some LO) (x : pathSet path k) (t : ℝ) :
    Below (onBase fam (pathSet path k)) LO x t ↔
      ∀ l ∈ lo, chainBound fam (pathSet path k) pts l x < t := by
  rcases lo with _ | l
  · simp only [Option.mapM_none, Option.pure_def, Option.some.injEq] at hLO
    subst hLO
    simp [Below]
  · have hl : l < pts.length := by
      cases hp : pts[l]? with
      | none => simp [boundAt, hp] at hLO
      | some p => exact (List.getElem?_eq_some_iff.1 hp).1
    have e : LO = some (pts[l].1.member, pts[l].1.index) := by
      simpa [boundAt, List.getElem?_eq_getElem hl] using hLO.symm
    subst e
    have hr := (chain_bound hgood hfams hpts hl).2
    simp only [Below, Option.mem_def, Option.some.injEq, forall_eq', chainBound_eq hl]
    exact ⟨fun ⟨s, hs, hst⟩ ↦ bound_eq hs ▸ hst, fun h ↦ ⟨_, hr x, h⟩⟩

/-- For the resolved upper end of a sector at chain index `j`, lying below it at `x` means that `t`
is less than the value at `x` of `chainBound` for chain point `j`; with no upper end there is no
condition. -/
private theorem above_boundAt {hi : Option ℕ} {HI : Option (ℕ × ℕ)}
    (hHI : hi.mapM (boundAt pts) = some HI) (x : pathSet path k) (t : ℝ) :
    Above (onBase fam (pathSet path k)) HI x t ↔
      ∀ j ∈ hi, t < chainBound fam (pathSet path k) pts j x := by
  rcases hi with _ | j
  · simp only [Option.mapM_none, Option.pure_def, Option.some.injEq] at hHI
    subst hHI
    simp [Above]
  · have hj : j < pts.length := by
      cases hp : pts[j]? with
      | none => simp [boundAt, hp] at hHI
      | some p => exact (List.getElem?_eq_some_iff.1 hp).1
    have e : HI = some (pts[j].1.member, pts[j].1.index) := by
      simpa [boundAt, List.getElem?_eq_getElem hj] using hHI.symm
    subst e
    have hr := (chain_bound hgood hfams hpts hj).2
    simp only [Above, Option.mem_def, Option.some.injEq, forall_eq', chainBound_eq hj]
    exact ⟨fun ⟨s, hs, hst⟩ ↦ bound_eq hs ▸ hst, fun h ↦ ⟨_, hr x, h⟩⟩

end Region

/-- A continuous function on a preconnected set that vanishes everywhere or nowhere there is
sign-invariant. -/
private theorem signInvariant_of_forall {X : Type*} [TopologicalSpace X] {E : Set X} {g : X → ℝ}
    (hE : IsPreconnected E) (hg : Continuous g) (h : (∀ z ∈ E, g z = 0) ∨ ∀ z ∈ E, g z ≠ 0) :
    SignInvariant g E := by
  rcases h with h | h
  · rw [signInvariant_def]
    intro z hz z' hz'
    rw [h z hz, h z' hz']
  · exact hE.signInvariant hg.continuousOn h

/-- A nonzero polynomial vanishes at `b` exactly when more of its distinct roots lie at or below
`b` than strictly below it. -/
theorem isRoot_iff_card_lt {Q : ℝ[X]} (hQ : Q ≠ 0) (b : ℝ) :
    Q.IsRoot b ↔ (Q.roots.toFinset.filter (· < b)).card < (Q.roots.toFinset.filter (· ≤ b)).card := by
  have : b ∈ Q.roots.toFinset ↔ Q.IsRoot b := by simp [mem_roots hQ]
  rw [card_filter_le]
  split_ifs with h
  · exact iff_of_true (this.1 h) (by omega)
  · exact iff_of_false (fun hb ↦ h (this.2 hb)) (by omega)

/-- A nonzero real polynomial with no distinct real roots vanishes nowhere. -/
theorem eq_zero_of_card_roots {Q : ℝ[X]} (hQ : Q ≠ 0) (h : Q.roots.toFinset.card = 0) (t : ℝ) :
    ¬Q.IsRoot t := fun ht ↦
  Finset.card_ne_zero_of_mem (by simpa [mem_roots hQ] using ht) h

section Child

variable {path : Cert.Path} {k : ℕ} {fam : List KPoly} (hgood : PathGood path k)
  (harity : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) {pts : List (Covering.Bound × Cert.Counts)}
  {children : List Node}
  (hfams : FamsOK k fam (pathSet path k) (required k fam pts children))
  (hpts : ∀ p ∈ pts, ∃ y, PtOK path k p.2 y ∧
    Cert.isRootOf p.2 (k + 1) fam p.1.member p.1.index = true)
include hgood harity hfams hpts

omit hgood harity in
/-- A child member and the defining polynomial of a bound of the child's cell at which the
member's pair is not omitted form a delineated pair. -/
private theorem pairOK_of_within {c : Node} (hc : c ∈ children) {cell : Covering.Cell}
    {members : List ℕ} {point : Cert.Point} (hhead : c.head = (cell, members, point)) {q : ℕ}
    (hq : q ∈ members) {f : KPoly} (hf : fam[q]? = some f) {i : ℕ} (hi : i < pts.length)
    (hcond : (cell = .section i ∧ (rootAtOrBelow (Cert.lookup pts[i].2 (k + 1) f) ||
          rootAtOrAbove (Cert.lookup pts[i].2 (k + 1) f)) = true) ∨
      (∃ hi, cell = .sector (some i) hi ∧ rootAtOrBelow (Cert.lookup pts[i].2 (k + 1) f) = true) ∨
      (∃ lo, cell = .sector lo (some i) ∧ rootAtOrAbove (Cert.lookup pts[i].2 (k + 1) f) = true)) :
    PairOK k fam (pathSet path k) q pts[i].1.member := by
  have hq1 : [q] ∈ required k fam pts children :=
    mem_required_member hc (by rw [hhead]; exact hq)
  by_cases hd : pts[i].1.member = q
  · rw [hd]
    exact hfams.single hq1 hf
  · obtain ⟨y, -, hroot⟩ := hpts _ (List.getElem_mem hi)
    obtain ⟨g, hg⟩ := exists_of_isRootOf hroot
    exact hfams.pair
      (mem_required_within hc hhead hq hf (List.getElem?_eq_getElem hi) hcond hd) hq1
      (mem_required_def hi) hf hg

omit harity hfams hpts in
/-- The counts of a member at a chain point, as counts at the chain point's bound. -/
theorem count_chain {i : ℕ} (hi : i < pts.length) {y : List ℝ} (hy : PtOK path k pts[i].2 y)
    (hroot : Cert.isRootOf pts[i].2 (k + 1) fam pts[i].1.member pts[i].1.index = true)
    {q : ℕ} {f : KPoly} (hf : fam[q]? = some f) {c : Count}
    (hc : Cert.lookup pts[i].2 (k + 1) f = some c) :
    CountOK c (onBase fam (pathSet path k) q ⟨bx k y, hy.mem hgood.length⟩)
      (chainBound fam (pathSet path k) pts i ⟨bx k y, hy.mem hgood.length⟩) := by
  rw [chainBound_eq hi, bound_eq (hy.isRootOf hgood.length hroot)]
  exact hy.count hgood.length hf hc

omit harity in
/-- A resolved sector is the region between the bound functions of its chain points. -/
theorem sector_set {lo hi : Option ℕ} {LO HI : Option (ℕ × ℕ)}
    (hLO : lo.mapM (boundAt pts) = some LO) (hHI : hi.mapM (boundAt pts) = some HI) :
    (Cert.Cell.sector LO HI).toCell.set (onBase fam (pathSet path k)) =
      {z | (∀ r ∈ lo.map (chainBound fam (pathSet path k) pts), r z.1 < z.2) ∧
        ∀ r ∈ hi.map (chainBound fam (pathSet path k) pts), z.2 < r z.1} := by
  ext z
  simp only [Cert.Cell.toCell, Cell.mem_set_sector, mem_ofPred_eq, Option.forall_mem_map]
  rw [below_boundAt hgood hfams hpts hLO, above_boundAt hgood hfams hpts hHI]

omit harity in
/-- A resolved section is the graph of the bound function of its chain point. -/
theorem section_set {i : ℕ} (hi : i < pts.length) :
    (Cert.Cell.root pts[i].1.member pts[i].1.index).toCell.set (onBase fam (pathSet path k)) =
      range fun x ↦ (x, chainBound fam (pathSet path k) pts i x) := by
  have hr := (chain_bound hgood hfams hpts hi).2
  ext z
  simp only [Cert.Cell.toCell, Cell.mem_set_root, mem_range, chainBound_eq hi]
  constructor
  · intro h
    exact ⟨z.1, Prod.ext rfl (bound_eq h)⟩
  · rintro ⟨x, rfl⟩
    exact hr x

omit harity in
/-- **Connected children.** A resolved child cell is preconnected. -/
theorem child_conn {chain : List Covering.Bound} (hch : pts.map Prod.fst = chain)
    (hlo : (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) ↦
      Cert.aboveLo cs' (k + 1) fam (some (b.member, b.index))) = true)
    {cell : Covering.Cell} {rc : Cert.Cell} (hres : cell.resolve chain = some rc) :
    IsPreconnected (rc.toCell.set (onBase fam (pathSet path k))) := by
  have := isPreconnected_iff_preconnectedSpace.1 hgood.conn
  rcases cell with i | ⟨lo, hi⟩
  · obtain ⟨hi, rfl⟩ := resolve_section hch hres
    rw [section_set hgood hfams hpts hi, chainBound_eq hi]
    exact isPreconnected_range (by
      have := (chain_bound hgood hfams hpts hi).1
      fun_prop)
  · obtain ⟨hlo', hhi', hord, LO, HI, hLO, hHI, rfl⟩ := resolve_sector hch hres
    rw [sector_set hgood hfams hpts hLO hHI]
    refine isPreconnected_sector ?_ ?_ ?_
    · simp only [Option.forall_mem_map]
      intro l hl
      rw [chainBound_eq (hlo' l hl)]
      exact (chain_bound hgood hfams hpts _).1
    · simp only [Option.forall_mem_map]
      intro j hj
      rw [chainBound_eq (hhi' j hj)]
      exact (chain_bound hgood hfams hpts _).1
    · simp only [Option.forall_mem_map]
      intro l hl j hj x
      rw [chainBound_eq (hlo' l hl), chainBound_eq (hhi' j hj)]
      exact chain_lt hgood hfams hpts hlo (hord l hl j hj) (hhi' j hj) x

/-- **Sections.** A member of a child section is sign-invariant on it. -/
theorem child_sign_section {c : Node} (hc : c ∈ children) {i : ℕ} {members : List ℕ}
    {point : Cert.Point} (hhead : c.head = (.section i, members, point)) (hi : i < pts.length)
    {m : ℕ} (hm : m ∈ members) (hml : m < fam.length) :
    SignInvariant (fun z : pathSet path k × ℝ ↦ (onBase fam (pathSet path k) m z.1).eval z.2)
      (range fun x ↦ (x, chainBound fam (pathSet path k) pts i x)) := by
  have := isPreconnected_iff_preconnectedSpace.1 hgood.conn
  rw [chainBound_eq hi]
  have hf : fam[m]? = some fam[m] := List.getElem?_eq_getElem hml
  have hP := hfams.single (mem_required_member hc (by rw [hhead]; exact hm)) hf
  obtain ⟨hrc, hroots⟩ := chain_bound hgood hfams hpts hi
  refine signInvariant_of_forall (isPreconnected_range (by fun_prop))
    (continuous_onBase harity m) ?_
  suffices h : (∀ x, (onBase fam (pathSet path k) m x).IsRoot
      (bound fam (pathSet path k) pts[i].1.member pts[i].1.index x)) ∨
      ∀ x, ¬(onBase fam (pathSet path k) m x).IsRoot
        (bound fam (pathSet path k) pts[i].1.member pts[i].1.index x) by
    rcases h with h | h
    · exact .inl fun _ ⟨x, hx⟩ ↦ hx ▸ h x
    · exact .inr fun _ ⟨x, hx⟩ ↦ hx ▸ h x
  by_cases hz : ∃ x, onBase fam (pathSet path k) m x = 0
  · obtain ⟨x₀, hx₀⟩ := hz
    refine .inl fun x ↦ ?_
    rw [hP.eq_zero hx₀ x]
    simp
  simp only [not_exists] at hz
  by_cases hd : pts[i].1.member = m
  · refine .inl fun x ↦ ?_
    rw [show onBase fam (pathSet path k) m x = onBase fam (pathSet path k) pts[i].1.member x by
      rw [hd]]
    exact (hroots x).2.1
  obtain ⟨y, hy, hroot⟩ := hpts _ (List.getElem_mem hi)
  have hx₀ := hy.mem hgood.length
  by_cases hcond : (rootAtOrBelow (Cert.lookup pts[i].2 (k + 1) fam[m]) ||
      rootAtOrAbove (Cert.lookup pts[i].2 (k + 1) fam[m])) = true
  · have hPd := pairOK_of_within hfams hpts hc hhead hm hf hi (.inl ⟨rfl, hcond⟩)
    obtain ⟨-, -, hlt, hle⟩ := hPd.bound_spec (hy.isRootOf hgood.length hroot)
    have key (x : pathSet path k) : (onBase fam (pathSet path k) m x).IsRoot
        (bound fam (pathSet path k) pts[i].1.member pts[i].1.index x) ↔
        (onBase fam (pathSet path k) m ⟨bx k y, hx₀⟩).IsRoot
          (bound fam (pathSet path k) pts[i].1.member pts[i].1.index ⟨bx k y, hx₀⟩) := by
      rw [isRoot_iff_card_lt (hz x), isRoot_iff_card_lt (hz _), hlt x ⟨bx k y, hx₀⟩,
        hle x ⟨bx k y, hx₀⟩]
    by_cases h0 : (onBase fam (pathSet path k) m ⟨bx k y, hx₀⟩).IsRoot
        (bound fam (pathSet path k) pts[i].1.member pts[i].1.index ⟨bx k y, hx₀⟩)
    · exact .inl fun x ↦ (key x).2 h0
    · exact .inr fun x hx ↦ h0 ((key x).1 hx)
  · cases hl : Cert.lookup pts[i].2 (k + 1) fam[m] with
    | none => simp [hl, rootAtOrBelow] at hcond
    | some cnt =>
      have hcnt := count_chain hgood hi hy hroot hf hl
      have hzero : cnt.zero = false := by
        cases h : cnt.zero
        · rfl
        · exact absurd (hcnt.1.1 h) (hz _)
      obtain ⟨htot, hbelow, -⟩ := hcnt.2 (hz _)
      simp only [hl, rootAtOrBelow, rootAtOrAbove, hzero, Bool.not_false, Bool.true_and,
        Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hcond
      have h0 : (onBase fam (pathSet path k) m ⟨bx k y, hx₀⟩).roots.toFinset.card = 0 := by omega
      refine .inr fun x ↦ eq_zero_of_card_roots (hz x) ?_ _
      rw [hP.card_roots x ⟨bx k y, hx₀⟩]
      exact h0

omit harity hfams hpts in
/-- The counts of a member at a chain point it does not vanish at. -/
private theorem chain_cards {i : ℕ} (hi : i < pts.length) {y : List ℝ} (hy : PtOK path k pts[i].2 y)
    (hroot : Cert.isRootOf pts[i].2 (k + 1) fam pts[i].1.member pts[i].1.index = true)
    {q : ℕ} {f : KPoly} (hf : fam[q]? = some f) {c : Count}
    (hc : Cert.lookup pts[i].2 (k + 1) f = some c)
    (hz : onBase fam (pathSet path k) q ⟨bx k y, hy.mem hgood.length⟩ ≠ 0) :
    let Q := onBase fam (pathSet path k) q
    let r := chainBound fam (pathSet path k) pts i
    let x₀ : pathSet path k := ⟨bx k y, hy.mem hgood.length⟩
    c.zero = false ∧ cardLo (some r) Q x₀ = c.below + (if c.isRoot then 1 else 0) ∧
      cardHi (some r) Q x₀ = c.below ∧ (Q x₀).roots.toFinset.card = c.total := by
  intro Q r x₀
  have hcnt := count_chain hgood hi hy hroot hf hc
  have hzero : c.zero = false := by
    cases h : c.zero
    · rfl
    · exact absurd (hcnt.1.1 h) hz
  obtain ⟨htot, hbelow, -⟩ := hcnt.2 hz
  exact ⟨hzero, hcnt.card_le hzero, hbelow.symm, htot.symm⟩

omit harity in
/-- At the lower chain point `l` of a child sector, either the number of distinct roots of a child
member at or below the bound of `l` is constant on the base, or the member's count at `l` reports
the zero polynomial or no root at or below the chain point. -/
private theorem lo_const_or {c : Node} (hc : c ∈ children) {l : ℕ} {hi : Option ℕ}
    {members : List ℕ}
    {point : Cert.Point} (hhead : c.head = (.sector (some l) hi, members, point)) {m : ℕ}
    (hm : m ∈ members) {f : KPoly} (hf : fam[m]? = some f) (hl : l < pts.length) {cnt : Count}
    (hcnt : Cert.lookup pts[l].2 (k + 1) f = some cnt) :
    (∀ x x', cardLo (some (chainBound fam (pathSet path k) pts l)) (onBase fam (pathSet path k) m) x =
      cardLo (some (chainBound fam (pathSet path k) pts l)) (onBase fam (pathSet path k) m) x') ∨
      cnt.zero = true ∨ cnt.below + (if cnt.isRoot then 1 else 0) = 0 := by
  by_cases hcond : rootAtOrBelow (Cert.lookup pts[l].2 (k + 1) f) = true
  · have hP := pairOK_of_within hfams hpts hc hhead hm hf hl (.inr (.inl ⟨hi, rfl, hcond⟩))
    obtain ⟨y, hy, hroot⟩ := hpts _ (List.getElem_mem hl)
    obtain ⟨-, -, -, hle⟩ := hP.bound_spec (hy.isRootOf hgood.length hroot)
    refine .inl fun x x' ↦ ?_
    simp only [cardLo, chainBound_eq hl]
    exact hle x x'
  · right
    simp only [hcnt, rootAtOrBelow, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      not_and, not_lt, Nat.le_zero] at hcond
    by_cases hz : cnt.zero = true
    · exact .inl hz
    · exact .inr (hcond (by simpa using hz))

omit harity in
/-- At the upper chain point `h` of a child sector, either the number of distinct roots of a child
member strictly below the bound of `h` is constant on the base, or the member's count at `h` reports
the zero polynomial or a total no larger than the number below, so no root at or above the chain
point. -/
private theorem hi_const_or {c : Node} (hc : c ∈ children) {lo : Option ℕ} {h : ℕ}
    {members : List ℕ}
    {point : Cert.Point} (hhead : c.head = (.sector lo (some h), members, point)) {m : ℕ}
    (hm : m ∈ members) {f : KPoly} (hf : fam[m]? = some f) (hh : h < pts.length) {cnt : Count}
    (hcnt : Cert.lookup pts[h].2 (k + 1) f = some cnt) :
    (∀ x x', cardHi (some (chainBound fam (pathSet path k) pts h)) (onBase fam (pathSet path k) m) x =
      cardHi (some (chainBound fam (pathSet path k) pts h)) (onBase fam (pathSet path k) m) x') ∨
      cnt.zero = true ∨ cnt.total ≤ cnt.below := by
  by_cases hcond : rootAtOrAbove (Cert.lookup pts[h].2 (k + 1) f) = true
  · have hP := pairOK_of_within hfams hpts hc hhead hm hf hh (.inr (.inr ⟨lo, rfl, hcond⟩))
    obtain ⟨y, hy, hroot⟩ := hpts _ (List.getElem_mem hh)
    obtain ⟨-, -, hlt, -⟩ := hP.bound_spec (hy.isRootOf hgood.length hroot)
    refine .inl fun x x' ↦ ?_
    simp only [cardHi, chainBound_eq hh]
    exact hlt x x'
  · right
    simp only [hcnt, rootAtOrAbove, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      not_and, not_lt] at hcond
    by_cases hz : cnt.zero = true
    · exact .inl hz
    · exact .inr (hcond (by simpa using hz))

omit harity in
/-- The sector between optional chain points is preconnected. -/
private theorem chainSector_conn
    (hlo : (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) ↦
      Cert.aboveLo cs' (k + 1) fam (some (b.member, b.index))) = true)
    {lo hi : Option ℕ} (hlo' : ∀ l ∈ lo, l < pts.length) (hhi' : ∀ j ∈ hi, j < pts.length)
    (hord : ∀ l ∈ lo, ∀ j ∈ hi, l < j) :
    IsPreconnected {z : pathSet path k × ℝ |
      (∀ r ∈ lo.map (chainBound fam (pathSet path k) pts), r z.1 < z.2) ∧
        ∀ r ∈ hi.map (chainBound fam (pathSet path k) pts), z.2 < r z.1} := by
  have := isPreconnected_iff_preconnectedSpace.1 hgood.conn
  refine isPreconnected_sector ?_ ?_ ?_
  · simp only [Option.forall_mem_map]
    intro l hl
    rw [chainBound_eq (hlo' l hl)]
    exact (chain_bound hgood hfams hpts _).1
  · simp only [Option.forall_mem_map]
    intro j hj
    rw [chainBound_eq (hhi' j hj)]
    exact (chain_bound hgood hfams hpts _).1
  · simp only [Option.forall_mem_map]
    intro l hl j hj x
    rw [chainBound_eq (hlo' l hl), chainBound_eq (hhi' j hj)]
    exact chain_lt hgood hfams hpts hlo (hord l hl j hj) (hhi' j hj) x

omit harity in
/-- **No root inside a sector.** By its counts at the chain points bounding a child sector, or
at the child's point when both ends are infinite, a member of the child that is nonzero over
every point of the base has no root inside the sector. -/
theorem child_sector_not_isRoot
    (hlo : (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) ↦
      Cert.aboveLo cs' (k + 1) fam (some (b.member, b.index))) = true)
    {c : Node} (hc : c ∈ children) {lo hi : Option ℕ} {members : List ℕ}
    {point : Cert.Point} (hhead : c.head = (.sector lo hi, members, point))
    (hlo' : ∀ l ∈ lo, l < pts.length) (hhi' : ∀ j ∈ hi, j < pts.length)
    (hord : ∀ l ∈ lo, ∀ j ∈ hi, l < j) {cs : Cert.Counts} {y : List ℝ} (hy : PtOK path k cs y)
    (hsec : checkSector cs (k + 1) fam pts members (.sector lo hi) = true)
    {m : ℕ} (hm : m ∈ members) (hml : m < fam.length)
    (hz : ∀ x, onBase fam (pathSet path k) m x ≠ 0) :
    ∀ z : pathSet path k × ℝ,
      ((∀ r ∈ lo.map (chainBound fam (pathSet path k) pts), r z.1 < z.2) ∧
        ∀ r ∈ hi.map (chainBound fam (pathSet path k) pts), z.2 < r z.1) →
      ¬(onBase fam (pathSet path k) m z.1).IsRoot z.2 := by
  have hf : fam[m]? = some fam[m] := List.getElem?_eq_getElem hml
  have hP := hfams.single (mem_required_member hc (by rw [hhead]; exact hm)) hf
  have hlt : ∀ r ∈ lo.map (chainBound fam (pathSet path k) pts),
      ∀ r' ∈ hi.map (chainBound fam (pathSet path k) pts), ∀ x, r x < r' x := by
    simp only [Option.forall_mem_map]
    intro l hl j hj x
    rw [chainBound_eq (hlo' l hl), chainBound_eq (hhi' j hj)]
    exact chain_lt hgood hfams hpts hlo (hord l hl j hj) (hhi' j hj) x
  suffices hcount : ∀ x, cardLo (lo.map (chainBound fam (pathSet path k) pts))
      (onBase fam (pathSet path k) m) x =
      cardHi (hi.map (chainBound fam (pathSet path k) pts)) (onBase fam (pathSet path k) m) x by
    exact fun z hz' ↦ not_isRoot_of_cardLo_eq (hcount z.1) (hz z.1) hz'.1 hz'.2
  have hs := List.all_eq_true.1 hsec m hm
  simp only [hf] at hs
  have hTc := hP.card_roots
  have hle := cardLo_le_cardHi hlt (onBase fam (pathSet path k) m)
  have hT := cardHi_le (hi.map (chainBound fam (pathSet path k) pts)) (onBase fam (pathSet path k) m)
  rcases lo with _ | l <;> rcases hi with _ | h <;>
    simp only [Option.map_none, Option.map_some] at hs
  · -- both ends infinite: the member has no root at the child's point
    cases hl : Cert.lookup cs (k + 1) fam[m] with
    | none => simp [hl] at hs
    | some cnt =>
      simp only [hl, Bool.or_eq_true, beq_iff_eq] at hs
      have hcnt := hy.count hgood.length hf hl
      have hzero : cnt.zero = false := by
        cases h : cnt.zero
        · rfl
        · exact absurd (hcnt.1.1 h) (hz _)
      obtain ⟨htot, -, -⟩ := hcnt.2 (hz _)
      simp only [hzero, Bool.false_eq_true, false_or] at hs
      intro x
      simp only [Option.map_none, cardLo, cardHi]
      rw [hTc x ⟨bx k y, hy.mem hgood.length⟩]
      omega
  · -- only an upper end
    have hh : h < pts.length := hhi' h rfl
    obtain ⟨yh, hyh, hrooth⟩ := hpts _ (List.getElem_mem hh)
    cases hl : Cert.lookup pts[h].2 (k + 1) fam[m] with
    | none => simp [List.getElem?_eq_getElem hh, hl] at hs
    | some cnt =>
      obtain ⟨hzero, -, hhi0, htot⟩ := chain_cards hgood hh hyh hrooth hf hl (hz _)
      simp [List.getElem?_eq_getElem hh, hl, hzero] at hs
      rcases hi_const_or hgood hfams hpts hc hhead hm hf hh hl with hconst | hzr | hzr
      · intro x
        simp only [Option.map_none, Option.map_some, cardLo] at hhi0 ⊢
        rw [hconst x ⟨bx k yh, hyh.mem hgood.length⟩]
        omega
      · simp [hzero] at hzr
      · intro x
        have := hT x
        have h2 := hTc x ⟨bx k yh, hyh.mem hgood.length⟩
        simp only [Option.map_none, Option.map_some, cardLo] at this ⊢
        omega
  · -- only a lower end
    have hl' : l < pts.length := hlo' l rfl
    obtain ⟨yl, hyl, hrootl⟩ := hpts _ (List.getElem_mem hl')
    cases hl : Cert.lookup pts[l].2 (k + 1) fam[m] with
    | none => simp [List.getElem?_eq_getElem hl', hl] at hs
    | some cnt =>
      obtain ⟨hzero, hlo0, -, htot⟩ := chain_cards hgood hl' hyl hrootl hf hl (hz _)
      simp [List.getElem?_eq_getElem hl', hl, hzero] at hs
      rcases lo_const_or hgood hfams hpts hc hhead hm hf hl' hl with hconst | hzr | hzr
      · intro x
        simp only [Option.map_none, Option.map_some, cardHi] at hlo0 ⊢
        rw [hconst x ⟨bx k yl, hyl.mem hgood.length⟩, hTc x ⟨bx k yl, hyl.mem hgood.length⟩]
        omega
      · simp [hzero] at hzr
      · intro x
        have := hle x
        have h1 := hT x
        have h2 := hTc x ⟨bx k yl, hyl.mem hgood.length⟩
        simp only [Option.map_none, Option.map_some, cardHi] at this h1 ⊢
        omega
  · -- both ends finite
    have hl' : l < pts.length := hlo' l rfl
    have hh : h < pts.length := hhi' h rfl
    obtain ⟨yl, hyl, hrootl⟩ := hpts _ (List.getElem_mem hl')
    obtain ⟨yh, hyh, hrooth⟩ := hpts _ (List.getElem_mem hh)
    cases hl : Cert.lookup pts[l].2 (k + 1) fam[m] with
    | none => simp [List.getElem?_eq_getElem hl', hl] at hs
    | some cl =>
    cases hhc : Cert.lookup pts[h].2 (k + 1) fam[m] with
    | none => simp [List.getElem?_eq_getElem hl', List.getElem?_eq_getElem hh, hl, hhc] at hs
    | some ch =>
      obtain ⟨hzl, hlo0, -, -⟩ := chain_cards hgood hl' hyl hrootl hf hl (hz _)
      obtain ⟨hzh, -, hhi0, htoth⟩ := chain_cards hgood hh hyh hrooth hf hhc (hz _)
      simp [List.getElem?_eq_getElem hl', List.getElem?_eq_getElem hh, hl, hhc, hzl, hzh] at hs
      have hlc := lo_const_or hgood hfams hpts hc hhead hm hf hl' hl
      have hhc' := hi_const_or hgood hfams hpts hc hhead hm hf hh hhc
      simp only [Option.map_some] at hle hT ⊢
      refine eq_of_counts hle hT hTc (plo := ∀ x x', _ = _) (phi := ∀ x x', _ = _) id id
        (xl := ⟨bx k yl, hyl.mem hgood.length⟩) (xh := ⟨bx k yh, hyh.mem hgood.length⟩)
        (by omega) (fun hn ↦ ?_) (fun hn ↦ ?_)
      · rcases hlc with h' | h' | h'
        · exact absurd h' hn
        · simp [hzl] at h'
        · omega
      · rcases hhc' with h' | h' | h'
        · exact absurd h' hn
        · simp [hzh] at h'
        · have := hT ⟨bx k yh, hyh.mem hgood.length⟩
          omega


/-- **Sectors.** By its counts at the chain points bounding a child sector, or at the child's
point when both ends are infinite, a member of the child has no root inside the sector, so it
is sign-invariant there. -/
theorem child_sign_sector
    (hlo : (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) ↦
      Cert.aboveLo cs' (k + 1) fam (some (b.member, b.index))) = true)
    {c : Node} (hc : c ∈ children) {lo hi : Option ℕ} {members : List ℕ}
    {point : Cert.Point} (hhead : c.head = (.sector lo hi, members, point))
    (hlo' : ∀ l ∈ lo, l < pts.length) (hhi' : ∀ j ∈ hi, j < pts.length)
    (hord : ∀ l ∈ lo, ∀ j ∈ hi, l < j) {cs : Cert.Counts} {y : List ℝ} (hy : PtOK path k cs y)
    (hsec : checkSector cs (k + 1) fam pts members (.sector lo hi) = true)
    {m : ℕ} (hm : m ∈ members) (hml : m < fam.length) :
    SignInvariant (fun z : pathSet path k × ℝ ↦ (onBase fam (pathSet path k) m z.1).eval z.2)
      {z : pathSet path k × ℝ |
        (∀ r ∈ lo.map (chainBound fam (pathSet path k) pts), r z.1 < z.2) ∧
          ∀ r ∈ hi.map (chainBound fam (pathSet path k) pts), z.2 < r z.1} := by
  have hf : fam[m]? = some fam[m] := List.getElem?_eq_getElem hml
  have hP := hfams.single (mem_required_member hc (by rw [hhead]; exact hm)) hf
  refine signInvariant_of_forall (chainSector_conn hgood hfams hpts hlo hlo' hhi' hord)
    (continuous_onBase harity m) ?_
  by_cases hz : ∃ x, onBase fam (pathSet path k) m x = 0
  · obtain ⟨x₀, hx₀⟩ := hz
    refine .inl fun z _ ↦ ?_
    rw [hP.eq_zero hx₀ z.1]
    simp
  simp only [not_exists] at hz
  exact .inr (child_sector_not_isRoot hgood hfams hpts hlo hc hhead hlo' hhi' hord hy hsec hm
    hml hz)

/-- **A child.** A checked child of a covering over a good path extends it to a good path. -/
theorem child_good {chain : List Covering.Bound} (hch : pts.map Prod.fst = chain)
    (hlo : (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) ↦
      Cert.aboveLo cs' (k + 1) fam (some (b.member, b.index))) = true)
    {c : Node} (hc : c ∈ children) {cell : Covering.Cell} {members : List ℕ}
    {point : Cert.Point} (hhead : c.head = (cell, members, point)) {rc : Cert.Cell}
    (hres : cell.resolve chain = some rc) (hml : ∀ m ∈ members, m < fam.length)
    {cs : Cert.Counts} {y : List ℝ} (hy : PtOK path k cs y)
    (hsec : checkSector cs (k + 1) fam pts members cell = true) :
    PathGood (path ++ [⟨rc, fam, members⟩]) (k + 1) := by
  refine hgood.snoc_of harity (child_conn hgood hfams hpts hch hlo hres) fun m hm ↦ ?_
  rcases cell with i | ⟨lo, hi⟩
  · obtain ⟨hi, rfl⟩ := resolve_section hch hres
    rw [section_set hgood hfams hpts hi]
    exact child_sign_section hgood harity hfams hpts hc hhead hi hm (hml m hm)
  · obtain ⟨hlo', hhi', hord, LO, HI, hLO, hHI, rfl⟩ := resolve_sector hch hres
    rw [sector_set hgood hfams hpts hLO hHI]
    exact child_sign_sector hgood harity hfams hpts hlo hc hhead hlo' hhi' hord hy hsec hm
      (hml m hm)

omit harity in
/-- On a good path whose chain points are correct (`hpts`) and whose required families are
delineated (`hfams`), suppose the checker accepts `aboveLo` for every pair of consecutive chain
points. Then the chain bound functions are weakly increasing in the index: for `i ≤ j` within the
chain, the bound function of chain point `i` is at most that of chain point `j` at every base
point `x`. -/
private theorem chainBound_le
    (hlo : (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) ↦
      Cert.aboveLo cs' (k + 1) fam (some (b.member, b.index))) = true)
    {i j : ℕ} (hij : i ≤ j) (hj : j < pts.length) (x : pathSet path k) :
    chainBound fam (pathSet path k) pts i x ≤ chainBound fam (pathSet path k) pts j x := by
  rcases hij.lt_or_eq with h | rfl
  · rw [chainBound_eq (by omega), chainBound_eq hj]
    exact (chain_lt hgood hfams hpts hlo h hj x).le
  · exact le_rfl

omit harity in
/-- **Coverage.** Over a checked chain, every point of the cylinder lies in the resolved cell of
a child assigned to its chain cell. -/
theorem exists_assigned {chain : List Covering.Bound} (hch : pts.map Prod.fst = chain)
    (hlo : (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) ↦
      Cert.aboveLo cs' (k + 1) fam (some (b.member, b.index))) = true)
    {assign : List ℕ} (hassignlen : assign.length = 2 * pts.length + 1)
    (hassign : ∀ c i, (c, i) ∈ assign.zipIdx →
      ∃ child, children[c]? = some child ∧ child.head.1.contains i = true)
    (hres : ∀ child ∈ children, ∃ rc, child.head.1.resolve chain = some rc)
    (x : pathSet path k) (t : ℝ) :
    ∃ child ∈ children, ∃ rc, child.head.1.resolve chain = some rc ∧
      (x, t) ∈ rc.toCell.set (onBase fam (pathSet path k)) := by
  set rs := (List.range pts.length).map fun i ↦ chainBound fam (pathSet path k) pts i x
  have hrs {i : ℕ} (hi : i < pts.length) :
      rs[i]? = some (chainBound fam (pathSet path k) pts i x) := by
    simp [rs, hi]
  have hrs' {i : ℕ} (hi : ¬i < pts.length) : rs[i]? = none := by
    simp [rs, hi]
  have hchain : rs.IsChain (· < ·) := by
    rw [List.isChain_iff_getElem]
    intro i hi
    have hi' : i + 1 < pts.length := by simpa [rs] using hi
    simp only [rs, List.getElem_map, List.getElem_range]
    rw [chainBound_eq (by omega), chainBound_eq hi']
    exact chain_lt_succ hgood hfams hpts hi' hlo x
  obtain ⟨ci, hci, hcell⟩ := exists_chainCell hchain t
  have hlen : rs.length = pts.length := by simp [rs]
  rw [hlen] at hci
  obtain ⟨child, hchild, hcont⟩ := hassign assign[ci] ci (by
    rw [List.mem_iff_getElem?]
    exact ⟨ci, by simp [List.getElem?_eq_getElem (by omega : ci < assign.length)]⟩)
  have hmem := List.mem_of_getElem? hchild
  obtain ⟨rc, hrc⟩ := hres child hmem
  refine ⟨child, hmem, rc, hrc, ?_⟩
  generalize child.head.1 = cell at hcont hrc
  rcases cell with j | ⟨lo, hi⟩
  · obtain ⟨hj, rfl⟩ := resolve_section hch hrc
    simp only [Covering.Cell.contains, beq_iff_eq] at hcont
    subst hcont
    rw [section_set hgood hfams hpts hj]
    rcases hcell with ⟨-, h⟩ | ⟨h, -⟩
    · have : (2 * j + 1) / 2 = j := by omega
      rw [this, hrs hj, Option.some.injEq] at h
      exact ⟨x, congrArg (Prod.mk x) h⟩
    · omega
  · obtain ⟨hlo', hhi', hord, LO, HI, hLO, hHI, rfl⟩ := resolve_sector hch hrc
    rw [sector_set hgood hfams hpts hLO hHI]
    simp only [Covering.Cell.contains, Bool.and_eq_true] at hcont
    have hcl : ∀ l ∈ lo, 2 * l + 1 < ci := by
      intro l hl
      subst hl
      simpa using hcont.1
    have hch' : ∀ h ∈ hi, ci < 2 * h + 1 := by
      intro h hh
      subst hh
      simpa using hcont.2
    simp only [mem_ofPred_eq, Option.forall_mem_map]
    rcases hcell with ⟨hodd, h⟩ | ⟨heven, hbelow, habove⟩
    · have hp : ci / 2 < pts.length := by
        by_contra hn
        rw [hrs' hn] at h
        contradiction
      rw [hrs hp, Option.some.injEq] at h
      subst h
      constructor
      · intro l hl
        have := hcl l hl
        rw [chainBound_eq (hlo' l hl), chainBound_eq hp]
        exact chain_lt hgood hfams hpts hlo (by omega) hp x
      · intro h hh
        have := hch' h hh
        rw [chainBound_eq (hhi' h hh), chainBound_eq hp]
        exact chain_lt hgood hfams hpts hlo (by omega) (hhi' h hh) x
    · constructor
      · intro l hl
        have := hcl l hl
        have hp : ci / 2 - 1 < pts.length := by have := hlo' l hl; omega
        have h1 := hbelow _ (by omega) (hrs hp)
        exact (chainBound_le hgood hfams hpts hlo (by omega) hp x).trans_lt h1
      · intro h hh
        have := hch' h hh
        have hp : ci / 2 < pts.length := by have := hhi' h hh; omega
        have h1 := habove _ (hrs hp)
        exact h1.trans_le (chainBound_le hgood hfams hpts hlo (by omega) (hhi' h hh) x)

end Child

section Induction

variable {n : ℕ} {φ : Kernel.Body} {op : Operator} {Inv : Cert.Path → ℕ → Prop}

/-- The chain points of a covering are ordered. -/
abbrev Ordered (k : ℕ) (fam : List KPoly) (pts : List (Covering.Bound × Cert.Counts)) : Prop :=
  (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) ↦
    Cert.aboveLo cs' (k + 1) fam (some (b.member, b.index))) = true

/-- The empty path over `ℝ⁰` is good. -/
theorem pathGood_nil : PathGood [] 0 := ⟨rfl, by simp, by
  have : pathSet [] 0 = Set.univ := Set.eq_univ_of_forall fun x ↦ fun j hj ↦ by simp at hj
  rw [this]
  exact isPreconnected_univ, fun x hx ↦ by obtain ⟨j, l, m, -, hl, -⟩ := hx; simp at hl⟩

/-! # Chain certificates -/

/-- The McCallum projections of the required families do not depend on the supplied resultant
certificates: they are the projections `mcProjectionOf` of each family. -/
theorem mcProjections_eq (k : ℕ) (fam : List KPoly) :
    ∀ (fams : List (List ℕ)) (certs : List Hex.CAD.Cert.ResCerts),
      mcProjections k fam fams certs = fams.mapM (mcProjectionOf k fam ·)
  | [], _ => rfl
  | F :: fams, certs => by
    have : mcProjectionOf k fam F (certs.headD {}) = mcProjectionOf k fam F := by
      unfold mcProjectionOf
      split <;> (try split) <;> simp only [HexCoveringsTheory.mcProjection_certs]
    simp only [mcProjections, this, mcProjections_eq k fam fams, List.mapM_cons]

/-- The chain certificates of a covering do not change its projection check: each resultant is
the Laplace determinant whatever certificate is supplied (`HexCoveringsTheory.mcProjection_certs`). -/
theorem projOK_certs (op : Operator) (path : Cert.Path) (k : ℕ) (fam : List KPoly)
    (fams : List (List ℕ)) (req : List Cert.Prod) (certs : List Hex.CAD.Cert.ResCerts) :
    projOK op path k fam fams req certs = projOK op path k fam fams req := by
  cases op <;> simp only [projOK, requiredMcProjection, mcProjections_eq]

/-- A path invariant `Inv` that lifts through the coverings checked with operator `op`: it
makes the path good, holds over `ℝ⁰`, makes the checked projection delineate the required
families over the base, and extends to every checked child, given the checked projection of
the covering. -/
structure Lifting (op : Operator) (Inv : Cert.Path → ℕ → Prop) : Prop where
  /-- A path satisfying the invariant is good: it has length `k`, factors of arity at most `k`, a
  preconnected base, and every factor sign-invariant on the base. -/
  pathGood {path : Cert.Path} {k : ℕ} : Inv path k → PathGood path k
  /-- The invariant holds for the empty path over `ℝ⁰`. -/
  nil : Inv [] 0
  /-- On a nonempty base of a path satisfying the invariant, with every family member of arity
  `k + 1`, a passing projection check establishes `FamsOK` for the required families. -/
  fams {path : Cert.Path} {k : ℕ} {fam : List KPoly} {fams : List (List ℕ)}
    {req : List Cert.Prod} : Inv path k → (∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) →
    Nonempty (pathSet path k) → projOK op path k fam fams req = true →
    FamsOK k fam (pathSet path k) fams
  /-- Appending a resolved child cell with its subfamily to a path satisfying the invariant gives a
  path satisfying it, given family members of arity `k + 1`, a passing projection check, `FamsOK`
  for the required families, checked points that project to `chain` and each satisfy `PtOK` and the
  root test, an ordered chain, the child among the covering's children with member indices in the
  family, counts `cs` that are correct at a point `y` over the path (`PtOK`), and passing sector and
  child checks on `cs`. -/
  child {path : Cert.Path} {k : ℕ} {fam : List KPoly}
    {pts : List (Covering.Bound × Cert.Counts)} {children : List Node}
    {chain : List Covering.Bound} {c : Node} {cell : Covering.Cell} {members : List ℕ}
    {point : Cert.Point} {rc : Cert.Cell} {cs : Cert.Counts} {y : List ℝ} {req : List Cert.Prod} :
    Inv path k → (∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) →
    projOK op path k fam (required k fam pts children) req = true →
    FamsOK k fam (pathSet path k) (required k fam pts children) →
    (∀ p ∈ pts, ∃ y, PtOK path k p.2 y ∧
      Cert.isRootOf p.2 (k + 1) fam p.1.member p.1.index = true) →
    pts.map Prod.fst = chain → Ordered k fam pts → c ∈ children →
    c.head = (cell, members, point) → cell.resolve chain = some rc →
    (∀ m ∈ members, m < fam.length) → PtOK path k cs y →
    checkSector cs (k + 1) fam pts members cell = true →
    childOK op fam members cs (k + 1) = true →
    Inv (path ++ [⟨rc, fam, members⟩]) (k + 1)

/-- Soundness of coverings checked with operator `op` and fuel `fuel`, over paths
satisfying `Inv`. -/
def CoverOK (op : Operator) (Inv : Cert.Path → ℕ → Prop) (n : ℕ) (φ : Kernel.Body)
    (fuel : ℕ) : Prop :=
  ∀ path k cover, Inv path k → k + 1 ≤ n → checkCover n φ op fuel path k cover = true →
    ∀ ρ : Fin n → ℝ, InPath path (List.ofFn ρ) → ¬ φ.toProp ρ

/-- Soundness of children checked with operator `op` and fuel `fuel`, over paths
satisfying `Inv`. -/
def NodeOK (op : Operator) (Inv : Cert.Path → ℕ → Prop) (n : ℕ) (φ : Kernel.Body)
    (fuel : ℕ) : Prop :=
  ∀ (path : Cert.Path) (k : ℕ) (fam : List KPoly) (chain : List Covering.Bound)
    (pts : List (Covering.Bound × Cert.Counts)) (children : List Node) (node : Node)
    (req : List Cert.Prod),
    Inv path k → k + 1 ≤ n →
    (∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1) →
    projOK op path k fam (required k fam pts children) req = true →
    FamsOK k fam (pathSet path k) (required k fam pts children) →
    (∀ p ∈ pts, ∃ y, PtOK path k p.2 y ∧
      Cert.isRootOf p.2 (k + 1) fam p.1.member p.1.index = true) →
    pts.map Prod.fst = chain → Ordered k fam pts → node ∈ children →
    checkNode n φ op fuel path k fam chain pts node = true →
    ∀ rc, node.head.1.resolve chain = some rc →
    ∀ ρ : Fin n → ℝ, InPath (path ++ [⟨rc, fam, node.head.2.1⟩]) (List.ofFn ρ) → ¬ φ.toProp ρ

/-- If `checkNode` accepts a node, the cell of the node resolves against the chain: its chain
indices name chain points, giving a certificate cell `rc`. -/
private theorem resolve_of_checkNode {fuel : ℕ} {path : Cert.Path} {k : ℕ} {fam : List KPoly}
    {chain : List Covering.Bound} {pts : List (Covering.Bound × Cert.Counts)} {node : Node}
    (h : checkNode n φ op fuel path k fam chain pts node = true) :
    ∃ rc, node.head.1.resolve chain = some rc := by
  cases fuel with
  | zero => simp [checkNode] at h
  | succ fuel =>
    simp only [checkNode] at h
    split at h
    · exact ⟨_, ‹_›⟩
    · contradiction

/-- Induction step for children: for a valid formula and a lifting invariant, `CoverOK` at fuel
`fuel` gives `NodeOK` at fuel `fuel + 1`, so under the full hypotheses of `NodeOK` a checked child
falsifies the formula on its resolved cell over the path. -/
private theorem node_sound (hL : Lifting op Inv) (hφ : φ.Valid n) {fuel : ℕ}
    (ih : CoverOK op Inv n φ fuel) : NodeOK op Inv n φ (fuel + 1) := by
  intro path k fam chain pts children node req hinv hkn hfam hproj hfams hpts hch hlo hnode h
    rc hrc ρ hρ
  have hgood := hL.pathGood hinv
  have hhead : node.head = (node.head.1, node.head.2.1, node.head.2.2) := rfl
  simp only [checkNode] at h
  split at h
  · rename_i rc' cs hres hpc
    rw [hrc, Option.some.injEq] at hres
    subst hres
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hlen, hml⟩, hmp⟩, hcm⟩, hsec⟩, hop⟩, hrest⟩ := h
    rw [Hex.Coverings.Covering.checkSectorWalk_eq (Point.counts_coherent hpc)
      (fun p hp ↦ (hpts p hp).elim fun _ h ↦ h.1.1.coherent)] at hsec
    obtain ⟨I, θ, hI, hθ, hcs, hs⟩ := Point.counts_sound hpc
    set y := samplePoint node.head.2.2.sample.coords θ
    have hylen : y.length = k + 1 := by simp [y, samplePoint, hlen]
    have hy : PtOK path k cs y := ⟨hs, hylen, hs.memPath hmp⟩
    have hinv' := hL.child hinv hfam hproj hfams hpts hch hlo hnode hhead hrc hml hy hsec hop
    have hgood' := hL.pathGood hinv'
    cases node with
    | conflict cell members point atoms =>
      simp only [Node.head] at hrest hρ hgood' hy hylen hlen hI hθ hcs
      have hyp : InPath (path ++ [⟨rc, fam, members⟩]) y := by
        rw [inPath_append, hgood.length]
        exact ⟨hy.2.2, by simpa using hs.mem hcm⟩
      have hpt := take_ofFn_getD hkn hylen
      have hρ₀ : InPath (path ++ [⟨rc, fam, members⟩])
          (List.ofFn fun i : Fin n ↦ y.getD i 0) := by
        rw [← InPath.take (m := k + 1) (by simp [hgood.length]), hpt]
        exact hyp
      exact checkConflict_sound hφ hI hθ hcs hlen hkn
        (fun l hl f hf u hu ↦ (hgood'.arity l hl f hf u hu).trans hkn)
        (T := {ρ | InPath (path ++ [(⟨rc, fam, members⟩ : Cert.Level)]) (List.ofFn ρ)}) hpt
        (fun x hx ρ hρ ↦ hgood'.sgn_eq hkn hx hρ hρ₀) hrest ρ hρ
    | split cell members point cover =>
      simp only [Node.head, Bool.and_eq_true, decide_eq_true_eq] at hrest hρ hinv'
      exact ih _ _ cover hinv' (by omega) hrest.2 ρ hρ
  · contradiction

/-- Induction step for coverings: for a lifting invariant, `NodeOK` at fuel `fuel` gives `CoverOK`
at fuel `fuel + 1`, so for a path satisfying the invariant with `k + 1 ≤ n`, a checked covering
falsifies the formula on the whole cylinder over the path, which the cells of its children cover. -/
private theorem cover_sound (hL : Lifting op Inv) {fuel : ℕ} (ih : NodeOK op Inv n φ fuel) :
    CoverOK op Inv n φ (fuel + 1) := by
  intro path k cover hinv hkn h ρ hρ
  have hgood := hL.pathGood hinv
  obtain ⟨fam, req, chain, children, assign, certs⟩ := cover
  simp only [checkCover, projOK_certs, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨-, hfamb⟩, hm⟩ := h
  have hfam : ∀ f ∈ fam, ∀ u ∈ f, u.1.length = k + 1 := by
    simpa [List.all_eq_true] using hfamb
  split at hm
  · contradiction
  rename_i pts hmapM
  simp only [Bool.and_eq_true, beq_iff_eq] at hm
  obtain ⟨⟨⟨⟨⟨hptsc, hlo⟩, hproj⟩, hchildren⟩, hassignlen⟩, hassign⟩ := hm
  have hpts := boundOK_of_check hmapM hptsc
  have hch := map_fst_of_mapM hmapM
  have hk : k < (List.ofFn ρ).length := by simp; omega
  have hx := bx_mem hgood.length hk.le hρ
  have hfams := hL.fams hinv hfam ⟨⟨_, hx⟩⟩ hproj
  have hres : ∀ child ∈ children, ∃ rc, child.head.1.resolve chain = some rc :=
    fun child hc ↦ resolve_of_checkNode (List.all_eq_true.1 hchildren child hc)
  obtain ⟨child, hmem, rc, hrc, hin⟩ := exists_assigned hgood hfams hpts hch hlo hassignlen
    (fun c i hci ↦ by
      have := List.all_eq_true.1 hassign _ hci
      simp only at this
      split at this
      · exact ⟨_, ‹_›, this⟩
      · contradiction) hres ⟨_, hx⟩ ((List.ofFn ρ).getD k 0)
  refine ih path k fam chain pts children child req hinv hkn hfam hproj hfams hpts hch hlo hmem
    (List.all_eq_true.1 hchildren child hmem) rc hrc ρ ?_
  rw [inPath_append, hgood.length]
  refine ⟨hρ, ?_⟩
  rw [mem_set_onBase, ofFn_bx hk.le] at hin
  exact hin

/-- For a valid formula and a lifting invariant, `NodeOK` and `CoverOK` hold at every fuel: under
their full hypotheses, a checked child falsifies the formula on its resolved cell over the path and
a checked covering on the whole cylinder over the path. -/
theorem checkCover_sound (hL : Lifting op Inv) (hφ : φ.Valid n) :
    ∀ fuel, NodeOK op Inv n φ fuel ∧ CoverOK op Inv n φ fuel
  | 0 => ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h ↦ by simp [checkNode] at h,
      fun _ _ _ _ _ h ↦ by simp [checkCover] at h⟩
  | fuel + 1 =>
    have ih := checkCover_sound hL hφ fuel
    ⟨node_sound hL hφ ih.2, cover_sound hL ih.1⟩

/-- Good paths lift through the coverings checked with Collins' projection. -/
theorem lifting_collins : Lifting .collins PathGood where
  pathGood h := h
  nil := pathGood_nil
  fams {path k fam fams req} hgood harity hne h := by
    have hreq : ReqOK path k fam fams req := by
      simp only [projOK] at h
      rcases Bool.or_eq_true_iff.1 h with h0 | hp
      · exact .inl (by simpa using h0)
      · exact .inr hp
    exact famsOK_of_req hgood harity hreq
  child hgood harity _ hfams hpts hch hlo hc hhead hres hml hy hsec _ :=
    child_good hgood harity hfams hpts hch hlo hc hhead hres hml hy hsec

/-- **Refutation soundness for an operator.** A covering-characterization refutation accepted
by `Covering.checkRefutationWith op n φ` shows that the kernel formula `φ` has no real
solution, given a path invariant that lifts through the coverings checked with `op`. -/
theorem checkRefutationWith_sound (hL : Lifting op Inv) {cert : RefutationCert}
    (h : checkRefutationWith op n φ cert = true) : ¬ ∃ ρ : Fin n → ℝ, φ.toProp ρ := by
  rintro ⟨ρ, hρ⟩
  simp only [checkRefutationWith, Bool.and_eq_true, decide_eq_true_eq] at h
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
    exact (checkCover_sound hL hφ _).2 [] 0 cert hL.nil (by omega) h ρ
      (fun j hj ↦ by simp at hj) hρ

end Induction

/-- **Refutation soundness.** A covering-characterization refutation accepted by
`Covering.checkRefutation n φ` shows that the kernel formula `φ` has no real solution. -/
theorem checkRefutation_sound {n : ℕ} {φ : Kernel.Body} {cert : RefutationCert}
    (h : checkRefutation n φ cert = true) : ¬ ∃ ρ : Fin n → ℝ, φ.toProp ρ :=
  checkRefutationWith_sound lifting_collins h

/-- **Refutation soundness for shared formulas.** If `Covering.checkRefutation` accepts the
covering-characterization certificate `cert : Covering.RefutationCert` for the kernel encoding
`(QF.not φ).kernelBody` of `¬ φ`, then the quantifier-free formula `φ` holds at every point
`ρ : Fin n → ℝ`. -/
theorem checkRefutation_sound_not {n : ℕ} {φ : QF n} {cert : RefutationCert}
    (h : checkRefutation n (QF.not φ).kernelBody cert = true) (ρ : Fin n → ℝ) :
    φ.toProp ρ := by
  by_contra hρ
  exact checkRefutation_sound h ⟨ρ, (QF.kernel_correct (.not φ) ρ).2 hρ⟩

end Covering

end HexCoveringsTheory
