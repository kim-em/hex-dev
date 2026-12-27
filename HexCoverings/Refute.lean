/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Model
public import HexCoverings.RationalCount
public import HexMvPoly.Structural

@[expose] public section

/-!
Refutation certificates: covering trees with root-index cells.

A `Cover` of level `k + 1` covers the coordinate `x_k` over a base cell
`S ⊆ ℝᵏ`, given as the path of its ancestor cells. It stores

* its `family` `F` of members in `k + 1` variables (main variable last);
* a product identity for every nonzero member of the Collins projection of
  `F`, computed by `HexResultant`'s `collinsProjectionWith` after moving the
  main variable to coordinate `0` (`toFront`), whose factors are members of
  the ancestor families;
* a `chain` of boundary values `b₁ < … < b_r`, each the root of index `a` of
  family members (its `aliases`), at a boundary `Point` whose base lies in
  `S`;
* its children: cells `Cell.root k a` or `Cell.sector lo hi` over root indices
  of family members, each with a subfamily (`members`) and a point in the
  cell. A child is a conflict, which falsifies the formula from atom signs at
  its point, or carries a `Cover` of the next coordinate;
* an assignment of every chain cell (`(-∞, b₁)`, `b₁`, `(b₁, b₂)`, …) to a
  child containing it.

Every point is a literal sample of length `k + 1` with root-count `Fact`s at
its prefixes; it must lie in every ancestor cell, so no two presentations of
the same real point are ever compared. A child sector is valid when its
subfamily has no root strictly between its bounds: the counts at the two
bounding chain points agree. Comparisons between boundaries also read counts
at chain points.

The soundness theorem (`checkRefutation_sound` in `HexCoveringsTheory.Cover`) is
`checkRefutation n φ cert = true → ¬ ∃ ρ : Fin n → ℝ, φ.toProp ρ`.
-/

namespace Hex.Coverings.Cert

open Hex Hex.RealFormula

/-- A cell of the next coordinate over root indices of family members. -/
inductive Cell where
  /-- The root of index `a` (counting distinct real roots from below) of
  member `k`. -/
  | root (k a : Nat)
  /-- Strictly between two boundaries; `none` is an infinite end. -/
  | sector (lo hi : Option (Nat × Nat))
  deriving BEq, Repr, Inhabited

/-- A literal sample with root-count facts `(level, member, fact)` at its
prefixes. -/
structure Point where
  /-- The literal sample: the point's coordinates. -/
  sample : LiteralSample
  /-- Root-count facts `(j, f, fact)` for member `f` of level `j`, checked against the sample
  by `Point.counts`. -/
  facts : List (Nat × KPoly × Fact)

/-- `c · q = d · ∏ fᵢ^{eᵢ}` with factors `(level, index, exponent)` into the
ancestor families. -/
structure Prod where
  /-- The scalar `c` multiplying `q`; `Prod.check` requires it nonzero. -/
  c : Int
  /-- The scalar `d` multiplying the product; `Prod.check` requires it nonzero. -/
  d : Int
  /-- The factors `(j, k, e)`: member `k` of the level-`j` family on the supplied path, raised
  to the power `e`; `k` must be in that level's subfamily. -/
  factors : List (Nat × Nat × Nat)

/-- A boundary value of a chain. -/
structure Boundary where
  /-- `(member, index)` pairs whose root is this value. -/
  aliases : List (Nat × Nat)
  /-- A point whose last coordinate is this value, over a base point in the base cell. -/
  point : Point

/-- Sign evidence for an atom at a conflict point, with the atom's
factorization. -/
structure Known where
  /-- A witness for the sign of the atom's polynomial at the point. -/
  sign : SignWitness
  /-- A product identity expressing the atom's polynomial by members of the path's
  subfamilies, including the current cell's; not read when the atom's term list is empty. -/
  factors : Prod

mutual
/-- A child cell of a covering. -/
inductive Node where
  /-- A cell, with the indices `members` of its subfamily and its sample `point`, on which
  the formula is false: `atoms` holds, per atom in left-to-right order, an optional sign
  witness at `point`. A supplied witness must be for a polynomial in the sampled coordinates
  only, and one with a nonempty term list needs a product identity over the path including this
  cell. Kleene evaluation of these signs must give false. -/
  | conflict (cell : Cell) (members : List Nat) (point : Point) (atoms : List (Option Known))
  /-- A cell, with the indices `members` of its subfamily and its sample `point`, and a
  covering `cover` of the next coordinate over it. -/
  | split (cell : Cell) (members : List Nat) (point : Point) (cover : Cover)

/-- A covering of one coordinate. -/
inductive Cover where
  /-- A covering with the coordinate's `family`, the ordered boundary `chain`, the child cells
  `children`, and the index in `children` of a child containing each chain cell (`assign`,
  alternating sectors and chain points from the leftmost sector). Above the first coordinate,
  `proj` holds one product identity over the path for each polynomial of `projection`, in
  order. -/
  | mk (family : List KPoly) (proj : List Prod) (chain : List Boundary)
      (children : List Node) (assign : List Nat)
end

/-- Checked counts of a point. -/
abbrev Counts := List (Nat × KPoly × Count)

/-- The point's sample is well formed and every fact checks (`Fact.checkAt`): over `ℤ` when the
stored numerators it reads are constant and the integer check accepts, and otherwise at the
literal sample. -/
def Point.counts (p : Point) : Option Counts :=
  if p.sample.check then
    p.facts.mapM fun (j, f, fa) => (fa.checkAt p.sample j f).map fun c => (j, f, c)
  else none

/-- The count of member `f` of level `j`. -/
def lookup (cs : Counts) (j : Nat) (f : KPoly) : Option Count :=
  (cs.find? fun (j', f', _) => j' == j && f' == f).map (·.2.2)

/-- One fact into a `countTable`: a fact of level `j` is added unless its member is present. -/
def countStep (j : Nat) (t : Std.HashMap KPoly Count) (e : Nat × KPoly × Count) :
    Std.HashMap KPoly Count :=
  if e.1 == j then t.insertIfNew e.2.1 e.2.2 else t

/-- The counts of level `j` in `cs` by member, the first fact of a member winning as in
`lookup`: a hash-map replacement for `lookup` when many members are looked up at one point. -/
def countTable (cs : Counts) (j : Nat) : Std.HashMap KPoly Count :=
  cs.foldl (countStep j) {}

/-- Folding `countStep j` over `cs` from a table `t` gives, at each member `f`, the entry of
`t` if present and otherwise `lookup cs j f`. -/
theorem foldl_countStep (cs : Counts) (j : Nat) (t : Std.HashMap KPoly Count) (f : KPoly) :
    (cs.foldl (countStep j) t)[f]? = (t[f]?).or (lookup cs j f) := by
  induction cs generalizing t with
  | nil => simp [lookup]
  | cons e cs ih =>
    rw [List.foldl_cons, ih]
    obtain ⟨j', g, c⟩ := e
    simp only [countStep, lookup, List.find?_cons]
    cases hj : j' == j <;> cases hg : g == f <;>
      simp only [Bool.and_true, Bool.and_false, ite_true, ite_false, Bool.false_eq_true]
    · rw [Std.HashMap.getElem?_insertIfNew, hg]
      simp
    · rw [Std.HashMap.getElem?_insertIfNew, hg]
      have := beq_iff_eq.mp hg
      subst this
      cases h : t[g]? <;> simp [Std.HashMap.mem_iff_isSome_getElem?, h]

/-- `countTable cs j` agrees with `lookup cs j` at every member. -/
theorem countTable_getElem? (cs : Counts) (j : Nat) (f : KPoly) :
    (countTable cs j)[f]? = lookup cs j f := by
  simp [countTable, foldl_countStep]

/-- An ancestor cell with the family its indices refer to and its
subfamily. -/
structure Level where
  /-- The cell of this level's coordinate, over root indices of `family`. -/
  cell : Cell
  /-- The family of the covering containing the cell, in as many variables as the level. -/
  family : List KPoly
  /-- The cell's subfamily: indices into `family` of the members it is checked against. -/
  members : List Nat

/-- The ancestor path: the cells of levels `1, …, k`. -/
abbrev Path := List Level

/-- The count of family member `k` at level `j`. -/
def countOf (cs : Counts) (j : Nat) (fam : List KPoly) (k : Nat) : Option Count :=
  fam[k]? >>= lookup cs j

/-- Strictly above the lower bound. -/
def aboveLo (cs : Counts) (j : Nat) (fam : List KPoly) : Option (Nat × Nat) → Bool
  | none => true
  | some (k, a) => match countOf cs j fam k with
    | some c => !c.zero && decide (a < c.below)
    | none => false

/-- At or above the lower bound. -/
def atLeastLo (cs : Counts) (j : Nat) (fam : List KPoly) : Option (Nat × Nat) → Bool
  | none => true
  | some (k, a) => match countOf cs j fam k with
    | some c => !c.zero && decide (a < c.below + (if c.isRoot then 1 else 0))
    | none => false

/-- Strictly below the upper bound, which exists. -/
def belowHi (cs : Counts) (j : Nat) (fam : List KPoly) : Option (Nat × Nat) → Bool
  | none => true
  | some (k, a) => match countOf cs j fam k with
    | some c => !c.zero && decide (a < c.total) &&
        decide (c.below + (if c.isRoot then 1 else 0) ≤ a)
    | none => false

/-- At or below the upper bound, which exists. -/
def atMostHi (cs : Counts) (j : Nat) (fam : List KPoly) : Option (Nat × Nat) → Bool
  | none => true
  | some (k, a) => match countOf cs j fam k with
    | some c => !c.zero && decide (a < c.total) && decide (c.below ≤ a)
    | none => false

/-- The root of index `a` of member `k`. -/
def isRootOf (cs : Counts) (j : Nat) (fam : List KPoly) (k a : Nat) : Bool :=
  match countOf cs j fam k with
  | some c => !c.zero && c.isRoot && c.below == a
  | none => false

/-- The point's coordinate `j - 1` lies in the cell over its prefix. -/
def Cell.mem (cs : Counts) (j : Nat) (fam : List KPoly) : Cell → Bool
  | .root k a => isRootOf cs j fam k a
  | .sector lo hi => aboveLo cs j fam lo && belowHi cs j fam hi

/-- The point lies in every cell of the path. -/
def memPath (cs : Counts) (path : Path) : Bool :=
  (path.zipIdx 1).all fun (l, j) => l.cell.mem cs j l.family

/-- Bound members of a cell. -/
def Cell.bounds : Cell → List Nat
  | .root k _ => [k]
  | .sector lo hi => (lo.map (·.1)).toList ++ (hi.map (·.1)).toList

/-- Pad exponent lists to `v` variables. -/
def pad (v : Nat) (f : KPoly) : KPoly := f.map fun (e, c) => (e ++ List.replicate (v - e.length) 0, c)

/-- `f^e` in the kernel list arithmetic, by repeated squaring. -/
def powK (v : Nat) (f : KPoly) (e : Nat) : KPoly :=
  go e.log2 e
where
  /-- `go fuel e` is `f^e` by repeated squaring, when `e.log2 ≤ fuel`. -/
  go : Nat → Nat → KPoly
    | 0, e => if e == 0 then MvPoly.Kernel.one v else f
    | fuel + 1, e =>
      if e == 0 then MvPoly.Kernel.one v else
      let h := go fuel (e / 2)
      let h2 := MvPoly.Kernel.mul h h
      if e % 2 == 1 then MvPoly.Kernel.mul h2 f else h2

/-- Check `c · q = d · ∏ fᵢ^{eᵢ}` in `v` variables. Factor `(j, k, e)` is
member `k` of the level-`j` cell's family, which must be in its subfamily. -/
def Prod.check (path : Path) (v : Nat) (q : KPoly) (pr : Prod) : Bool :=
  pr.c != 0 && pr.d != 0 &&
  match pr.factors.mapM (fun (j, k, e) => do
      if j == 0 then none
      let l ← path[j - 1]?
      if !l.members.contains k then none
      let f ← l.family[k]?
      return powK v (pad v f) e) with
  | some fs =>
    MvPoly.Kernel.beqImpl (MvPoly.Kernel.smul pr.c q)
      (MvPoly.Kernel.smul pr.d (fs.foldl MvPoly.Kernel.mul (MvPoly.Kernel.one v)))
  | none => false

/-- Move the last of `k + 1` coordinates to the front. -/
def toFront (k : Nat) (i : Fin (k + 1)) : Fin (k + 1) :=
  if h : i.val = k then ⟨0, Nat.succ_pos k⟩ else ⟨i.val + 1, by have := i.isLt; omega⟩

/-- Distinct nonzero members of the Collins projection of a family in `k + 1`
variables, with the main variable moved to coordinate `0`, as kernel lists in
`k` variables. -/
noncomputable def projection (k : Nat) (family : List KPoly) : List KPoly :=
  let views := family.map fun f =>
    MvPoly.toUnivariate 0 Mono.lex
      (MvPoly.rename Mono.lex (toFront k) (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))
  let qs := (DensePoly.collinsProjectionWith Poly.detSquare views).map MvPoly.Kernel.toList
  (qs.filter fun q => !q.isEmpty).eraseDups

/-- `projection` with the principal subresultant coefficients of each pair of distinct reducta
and of each reductum with its derivative read off one Brown subresultant run
(`collinsProjectionM`; a reductum paired with itself, and a pair with a zero reductum, are in
closed form), `O((m + 1) (n + 1))` coefficient operations for a pair of degrees `m` and `n`, in
place of a Laplace expansion of every coefficient, deduplicating with a hash set
(`eraseDupsOn`). The compiled `projection` (`projection_eq_impl`). -/
def projectionImpl (k : Nat) (family : List KPoly) : List KPoly :=
  let views := family.map fun f =>
    MvPoly.toUnivariate 0 Mono.lex
      (MvPoly.rename Mono.lex (toFront k) (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))
  let qs := (Id.run (collinsProjectionM (pure ()) views)).map MvPoly.Kernel.toList
  eraseDupsOn id (qs.filter fun q => !q.isEmpty)

/-- The compiled implementation of `projection`: `projection` equals `projectionImpl`. -/
@[csimp] theorem projection_eq_impl : @projection = @projectionImpl := by
  funext k family
  simp only [projection, projectionImpl, collinsProjectionM_id,
    eraseDupsOn_eq id (fun _ _ => rfl)]

/-- Kleene evaluation from optional atom signs in left-to-right order. -/
def kleene : Kernel.Body → List (Option Int) → Option Bool × List (Option Int)
  | .atom _ c, s :: rest => (s.map c.holds, rest)
  | .atom _ _, [] => (none, [])
  | .tt, rest => (some true, rest)
  | .ff, rest => (some false, rest)
  | .not p, rest => let (b, r) := kleene p rest; (b.map (!·), r)
  | .and p q, rest =>
    let (a, r) := kleene p rest
    let (b, r) := kleene q r
    (match a, b with
      | some false, _ | _, some false => some false
      | some true, some true => some true
      | _, _ => none, r)
  | .or p q, rest =>
    let (a, r) := kleene p rest
    let (b, r) := kleene q r
    (match a, b with
      | some true, _ | _, some true => some true
      | some false, some false => some false
      | _, _ => none, r)
  | .iff p q, rest =>
    let (a, r) := kleene p rest
    let (b, r) := kleene q r
    (match a, b with
      | some a, some b => some ((!a || b) && (!b || a))
      | _, _ => none, r)

/-- All exponents beyond the first `v` are zero. -/
def levelLE (v : Nat) (f : KPoly) : Bool := f.all fun t => (t.1.drop v).all (· == 0)

/-- A conflict at level `v`: the formula is false at the point from the known
atoms, each of level at most `v` and factored over the path. -/
def checkConflict (n : Nat) (φ : Kernel.Body) (path : Path) (v : Nat) (s : LiteralSample)
    (atoms : List (Option Known)) : Bool :=
  let polys := Kernel.atomPolys φ
  polys.length == atoms.length &&
  (polys.zip atoms).all (fun (f, a) => match a with
    | none => true
    | some w => levelLE v f && s.checkSign f w.sign && (f.isEmpty || w.factors.check path n f)) &&
  (kleene φ (atoms.map (·.map (·.sign.sign)))).1 == some false

/-- The chain point carrying a bound as an alias. -/
def boundPoint (pts : List (Boundary × Counts)) (b : Nat × Nat) : Option Counts :=
  (pts.find? fun (p, _) => p.aliases.contains b).map (·.2)

/-- A sector has no root of a nonzero subfamily member strictly between its
bounds, by counts at the bounding chain points (or at the cell's point when
both ends are infinite). -/
def checkSector (cs : Counts) (j : Nat) (fam : List KPoly) (pts : List (Boundary × Counts))
    (members : List Nat) : Cell → Bool
  | .root _ _ => true
  | .sector lo hi =>
    members.all fun g => match fam[g]? with
    | none => false
    | some f =>
      let at? (b : Option (Nat × Nat)) : Option (Option Count) :=
        b.map fun b => boundPoint pts b >>= (lookup · j f)
      match at? lo, at? hi with
      | none, none => match lookup cs j f with
        | some c => c.zero || c.total == 0
        | none => false
      | none, some (some h) => h.zero || h.below == 0
      | some (some l), none => l.zero || l.total == l.below + (if l.isRoot then 1 else 0)
      | some (some l), some (some h) =>
        l.zero || h.zero || h.below == l.below + (if l.isRoot then 1 else 0)
      | _, _ => false

/-! # The sector check by one walk along the family

The exporter lists the members of a child in increasing order and the facts of each level of a
point in family order. `checkSectorWalk` then reads each member's polynomial and its counts at
the three points of a sector by one walk along the family and those facts, falling back to
`lookup` for a fact out of place and to `checkSector` for members out of order. Two checked
facts of one member at one point agree on every field the sector check reads (`Count.Agree`),
so the walk accepts exactly when `checkSector` does (`checkSectorWalk_eq`, for coherent counts:
`HexCoveringsTheory.Point.counts_coherent`). -/

/-- Two counts of one polynomial agree on whether it is zero and, when it is not, on its roots. -/
def _root_.Hex.Coverings.Count.Agree (c c' : Count) : Prop :=
  c.zero = c'.zero ∧
    (c.zero = false → c.total = c'.total ∧ c.below = c'.below ∧ c.isRoot = c'.isRoot)

/-- Any two facts of one member of one level at a point agree. -/
def Coherent (cs : Counts) : Prop :=
  ∀ j f c c', (j, f, c) ∈ cs → (j, f, c') ∈ cs → c.Agree c'

/-- Two optional counts are both absent or agree. -/
def OptAgree : Option Count → Option Count → Prop
  | none, none => True
  | some c, some c' => c.Agree c'
  | _, _ => False

/-- If `lookup cs j f = some c`, then `(j, f, c)` is a fact of `cs`. -/
theorem lookup_some {cs : Counts} {j : Nat} {f : KPoly} {c : Count} (h : lookup cs j f = some c) :
    (j, f, c) ∈ cs := by
  simp only [lookup, Option.map_eq_some_iff] at h
  obtain ⟨⟨j', f', c'⟩, hf, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some hf
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨rfl, rfl⟩ := hp
  exact hm

/-- If `lookup cs j f = none`, then `cs` has no fact `(j, f, c)`. -/
theorem lookup_none {cs : Counts} {j : Nat} {f : KPoly} {c : Count} (h : lookup cs j f = none) :
    (j, f, c) ∉ cs := by
  intro hm
  simp only [lookup, Option.map_eq_none_iff, List.find?_eq_none] at h
  simpa using h _ hm

/-- For coherent counts `hc : Coherent cs`, every fact `(j, f, c)` of `cs` agrees with
`lookup cs j f`. -/
theorem lookup_agree {cs : Counts} (hc : Coherent cs) {j : Nat} {f : KPoly} {c : Count}
    (h : (j, f, c) ∈ cs) : OptAgree (some c) (lookup cs j f) := by
  cases hl : lookup cs j f with
  | none => exact absurd h (lookup_none hl)
  | some c' => exact hc j f c c' h (lookup_some hl)

/-- Every optional count agrees with itself. -/
theorem OptAgree.refl (o : Option Count) : OptAgree o o := by
  rcases o with _ | c
  · trivial
  · exact ⟨rfl, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- The count of `f` at level `j` of a point with counts `cs`, from the head of `s`, the facts of
`cs` still ahead of a walk, when it is a fact of `f` at level `j`, and otherwise by `lookup`. -/
def readAt (j : Nat) (cs s : Counts) (f : KPoly) : Option Count :=
  match s with
  | (j', f', c) :: _ => if j' == j && f' == f then some c else lookup cs j f
  | [] => lookup cs j f

/-- For coherent counts `hc : Coherent cs` and a walk `s` of facts of `cs` (`hs`), `readAt j cs s f`
agrees with `lookup cs j f`. -/
theorem readAt_agree {cs s : Counts} (hc : Coherent cs) (hs : ∀ e ∈ s, e ∈ cs) (j : Nat)
    (f : KPoly) : OptAgree (readAt j cs s f) (lookup cs j f) := by
  match s with
  | [] => exact OptAgree.refl _
  | (j', f', c) :: _ =>
    simp only [readAt]
    split
    · next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact lookup_agree hc (hs _ (List.mem_cons_self ..))
    · exact OptAgree.refl _

/-- The sector condition of `checkSector` for one member, from its count at the cell's point
(`c`) and at the bounding chain points (`lo`, `hi`; `none` for an infinite end, `some none` for
a missing count). -/
def sectorOf (c : Option Count) (lo hi : Option (Option Count)) : Bool :=
  match lo, hi with
  | none, none => match c with
    | some c => c.zero || c.total == 0
    | none => false
  | none, some (some h) => h.zero || h.below == 0
  | some (some l), none => l.zero || l.total == l.below + (if l.isRoot then 1 else 0)
  | some (some l), some (some h) =>
    l.zero || h.zero || h.below == l.below + (if l.isRoot then 1 else 0)
  | _, _ => false

/-- Optional bound counts that are both infinite ends or agree. -/
def BoundAgree : Option (Option Count) → Option (Option Count) → Prop
  | none, none => True
  | some o, some o' => OptAgree o o'
  | _, _ => False

/-- If `h : c.Agree c'` and `b = b'` whenever `c` is not zero, then `c.zero || b` equals
`c'.zero || b'`. -/
theorem _root_.Hex.Coverings.Count.Agree.or_eq {c c' : Count} (h : c.Agree c') {b b' : Bool}
    (hb : c.zero = false → b = b') : (c.zero || b) = (c'.zero || b') := by
  rw [← h.1]
  cases hz : c.zero
  · simp [hb hz]
  · rfl

/-- `sectorOf` gives the same result on agreeing counts at the cell's point (`hc`) and agreeing
bound counts (`hlo`, `hhi`). -/
theorem sectorOf_congr {c c' : Option Count} {lo lo' hi hi' : Option (Option Count)}
    (hc : OptAgree c c') (hlo : BoundAgree lo lo') (hhi : BoundAgree hi hi') :
    sectorOf c lo hi = sectorOf c' lo' hi' := by
  rcases lo with _ | _ | l <;> rcases lo' with _ | _ | l' <;> simp only [BoundAgree, OptAgree] at hlo <;>
    rcases hi with _ | _ | h <;> rcases hi' with _ | _ | h' <;> simp only [BoundAgree, OptAgree] at hhi <;>
    simp only [sectorOf]
  · rcases c with _ | c <;> rcases c' with _ | c' <;> simp only [OptAgree] at hc
    · rfl
    · exact Count.Agree.or_eq hc fun hz ↦ by rw [(hc.2 hz).1]
  · exact Count.Agree.or_eq hhi fun hz ↦ by rw [(hhi.2 hz).2.1]
  · exact Count.Agree.or_eq hlo fun hz ↦ by rw [(hlo.2 hz).1, (hlo.2 hz).2.1, (hlo.2 hz).2.2]
  · rw [Bool.or_assoc, Bool.or_assoc]
    exact Count.Agree.or_eq hlo fun hz ↦ Count.Agree.or_eq hhi fun hz' ↦ by
      rw [(hhi.2 hz').2.1, (hlo.2 hz).2.1, (hlo.2 hz).2.2]

/-- The members of `ms` (indices from `i` on, into `fs`, the family from index `i` on) pass
the sector condition, with the counts read from the heads of the walks `sc`, `sl`, `sh` along
the facts of the cell's point `cs` and of the bounding chain points `lo` and `hi`, which advance
with the family (`readAt`). `none` when the walk cannot decide: an index of `ms` comes before
one already passed. Structural in `fs`. -/
def sectorWalk (j : Nat) (cs : Counts) (lo hi : Option (Option Counts)) :
    List Nat → Nat → List KPoly → Counts → Counts → Counts → Option Bool
  | [], _, _, _, _, _ => some true
  | g :: _, i, [], _, _, _ => if i ≤ g then some false else none
  | g :: gs, i, f :: fs, sc, sl, sh =>
    if g == i then
      if sectorOf (readAt j cs sc f) (lo.map (·.bind fun p => readAt j p sl f))
          (hi.map (·.bind fun p => readAt j p sh f)) then
        sectorWalk j cs lo hi gs (i + 1) fs sc.tail sl.tail sh.tail
      else some false
    else if i < g then sectorWalk j cs lo hi (g :: gs) (i + 1) fs sc.tail sl.tail sh.tail
    else none

/-- The facts of level `j` onward: a walk along the family starts here. -/
def levelFacts (j : Nat) (cs : Counts) : Counts := cs.dropWhile (·.1 != j)

/-- The facts ahead of a walk along a bound's point, if it has counts. -/
def boundFacts (j : Nat) : Option (Option Counts) → Counts
  | some (some p) => levelFacts j p
  | _ => []

/-- The sector condition of a member at the cell's point and the bounding points, by `lookup`. -/
abbrev sectorBy (j : Nat) (cs : Counts) (lo hi : Option (Option Counts)) (f : KPoly) : Bool :=
  sectorOf (lookup cs j f) (lo.map (·.bind (lookup · j f))) (hi.map (·.bind (lookup · j f)))

/-- Facts ahead of a walk along an optional bound's point are facts of that point. -/
def Ahead (P : Option (Option Counts)) (s : Counts) : Prop :=
  ∀ p, P = some (some p) → ∀ e ∈ s, e ∈ p

/-- Facts ahead of a walk stay ahead after one step. -/
theorem Ahead.tail {P : Option (Option Counts)} {s : Counts} (h : Ahead P s) : Ahead P s.tail :=
  fun p hp e he ↦ h p hp e (List.mem_of_mem_tail he)

/-- If the bound's point has coherent counts (`hP`) and `s` is ahead of it (`hs`), reading the
bound's count of `f` from the walk `s` agrees with reading it by `lookup`. -/
theorem bound_agree {P : Option (Option Counts)} (hP : ∀ p, P = some (some p) → Coherent p)
    {s : Counts} (hs : Ahead P s) (j : Nat) (f : KPoly) :
    BoundAgree (P.map (·.bind fun p => readAt j p s f)) (P.map (·.bind (lookup · j f))) := by
  rcases P with _ | _ | p
  · trivial
  · trivial
  · exact readAt_agree (hP p rfl) (hs p rfl) j f

/-- For coherent counts at the cell's point and the bounding points, and walks `sc`, `sl`, `sh`
of facts of those points, a decided `sectorWalk` from index `pre.length` along `fs` returns
whether every index in `ms` resolves in the family `pre ++ fs` to a member passing `sectorBy`. -/
theorem sectorWalk_eq {j : Nat} {cs : Counts} {lo hi : Option (Option Counts)} (hc : Coherent cs)
    (hlo : ∀ p, lo = some (some p) → Coherent p) (hhi : ∀ p, hi = some (some p) → Coherent p) :
    ∀ (fs pre : List KPoly) (ms : List Nat) (sc sl sh : Counts) (b : Bool),
      (∀ e ∈ sc, e ∈ cs) → Ahead lo sl → Ahead hi sh →
      sectorWalk j cs lo hi ms pre.length fs sc sl sh = some b →
      b = ms.all fun g => match (pre ++ fs)[g]? with
        | none => false
        | some f => sectorBy j cs lo hi f
  | _, _, [], _, _, _, b, _, _, _, h => by simp [sectorWalk] at h; simp [h]
  | [], pre, g :: gs, _, _, _, b, _, _, _, h => by
    simp only [sectorWalk] at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      have : pre[g]? = none := List.getElem?_eq_none (by omega)
      simp [List.all_cons, this]
    · simp at h
  | f :: fs, pre, g :: gs, sc, sl, sh, b, hsc, hsl, hsh, h => by
    have hp : sectorOf (readAt j cs sc f) (lo.map (·.bind fun p => readAt j p sl f))
        (hi.map (·.bind fun p => readAt j p sh f)) = sectorBy j cs lo hi f :=
      sectorOf_congr (readAt_agree hc hsc j f) (bound_agree hlo hsl j f) (bound_agree hhi hsh j f)
    have hsc' : ∀ e ∈ sc.tail, e ∈ cs := fun e he ↦ hsc e (List.mem_of_mem_tail he)
    simp only [sectorWalk, hp] at h
    by_cases hg : g = pre.length
    · subst hg
      simp only [beq_self_eq_true, ite_true] at h
      cases hq : sectorBy j cs lo hi f
      · simp only [hq, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        simp [hq]
      · simp only [hq, ite_true] at h
        have := sectorWalk_eq hc hlo hhi fs (pre ++ [f]) gs _ _ _ b hsc' hsl.tail hsh.tail
          (by simpa using h)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at this
        simp [List.all_cons, hq, this]
    · have hne : (g == pre.length) = false := by simpa using hg
      simp only [hne, Bool.false_eq_true, ite_false] at h
      split at h
      · have := sectorWalk_eq hc hlo hhi fs (pre ++ [f]) (g :: gs) _ _ _ b hsc' hsl.tail hsh.tail
          (by simpa using h)
        simpa using this
      · simp at h

/-- The facts of `levelFacts j cs` are facts of `cs`. -/
theorem levelFacts_mem {j : Nat} {cs : Counts} : ∀ e ∈ levelFacts j cs, e ∈ cs :=
  fun _ he ↦ (List.dropWhile_suffix _).subset he

/-- The facts of `boundFacts j P` are ahead of a walk along `P`'s point. -/
theorem boundFacts_ahead (j : Nat) (P : Option (Option Counts)) : Ahead P (boundFacts j P) := by
  rintro p rfl e he
  exact levelFacts_mem e he

/-- `checkSector` with the members' polynomials and counts read by one walk along the family
and the facts of each point (`sectorWalk`), when the members are increasing, as exported. After
the bounding chain points are found and the facts before the level are skipped, a walk over `m`
members of an `F`-member family takes `O(F)` list steps and polynomial comparisons when each
point's facts of the level list every family member in family order, one per index from `0`, as
exported. `checkSector` takes `O(m (F + c))` for `c` facts at each point, besides finding the
bounding chain points for each member. A fact out of place costs one `lookup`, as in
`checkSector`. Equal to `checkSector` for coherent
counts (`checkSectorWalk_eq`). -/
def checkSectorWalk (cs : Counts) (j : Nat) (fam : List KPoly) (pts : List (Boundary × Counts))
    (members : List Nat) : Cell → Bool
  | .root _ _ => true
  | .sector lo hi =>
    let L := lo.map (boundPoint pts)
    let H := hi.map (boundPoint pts)
    match sectorWalk j cs L H members 0 fam (levelFacts j cs) (boundFacts j L) (boundFacts j H) with
    | some b => b
    | none => checkSector cs j fam pts members (.sector lo hi)

/-- `checkSector` on a sector holds exactly when every index in `members` resolves in `fam` to
a member passing `sectorBy` with the cell's counts `cs` and the counts of the bounding chain
points found by `boundPoint`; for each member, a finite bound without such counts fails. -/
theorem checkSector_eq_sectorBy (cs : Counts) (j : Nat) (fam : List KPoly)
    (pts : List (Boundary × Counts)) (members : List Nat) (lo hi : Option (Nat × Nat)) :
    checkSector cs j fam pts members (.sector lo hi) = members.all fun g => match fam[g]? with
      | none => false
      | some f => sectorBy j cs (lo.map (boundPoint pts)) (hi.map (boundPoint pts)) f := by
  simp only [checkSector]
  congr 1
  funext g
  cases fam[g]? with
  | none => rfl
  | some f => cases lo <;> cases hi <;> rfl

/-- For coherent counts at the cell's point (`hc`) and at every chain point (`hpts`),
`checkSectorWalk` equals `checkSector`. -/
theorem checkSectorWalk_eq {cs : Counts} {pts : List (Boundary × Counts)} (hc : Coherent cs)
    (hpts : ∀ p ∈ pts, Coherent p.2) (j : Nat) (fam : List KPoly) (members : List Nat)
    (cell : Cell) :
    checkSectorWalk cs j fam pts members cell = checkSector cs j fam pts members cell := by
  cases cell with
  | root => rfl
  | sector lo hi =>
    have hb : ∀ (b : Option (Nat × Nat)) p, b.map (boundPoint pts) = some (some p) →
        Coherent p := by
      rintro (_ | b) p h
      · simp at h
      · simp only [Option.map_some, Option.some.injEq, boundPoint,
          Option.map_eq_some_iff] at h
        obtain ⟨q, hq, rfl⟩ := h
        exact hpts q (List.mem_of_find?_eq_some hq)
    simp only [checkSectorWalk]
    split
    · next b h =>
      rw [checkSector_eq_sectorBy]
      exact sectorWalk_eq hc (hb lo) (hb hi) fam [] members _ _ _ b levelFacts_mem
        (boundFacts_ahead j _) (boundFacts_ahead j _) h
    · rfl

/-- Chain cell `i` (sector at even `i`, boundary at odd `i`) lies in the cell. -/
def contains (j : Nat) (fam : List KPoly) (pts : List (Boundary × Counts)) (i : Nat) :
    Cell → Bool
  | .root k a => i % 2 == 1 && match pts[i / 2]? with
    | some (_, cs) => isRootOf cs j fam k a
    | none => false
  | .sector lo hi =>
    if i % 2 == 1 then match pts[i / 2]? with
      | some (_, cs) => aboveLo cs j fam lo && belowHi cs j fam hi
      | none => false
    else
      (match lo, (if i == 0 then none else pts[i / 2 - 1]?) with
        | none, _ => true
        | some _, none => false
        | some b, some (_, cs) => atLeastLo cs j fam (some b)) &&
      (match hi, pts[i / 2]? with
        | none, _ => true
        | some _, none => false
        | some b, some (_, cs) => atMostHi cs j fam (some b))

/-- The cell, subfamily and point of a child. -/
def Node.head : Node → Cell × List Nat × Point
  | .conflict c m p _ | .split c m p _ => (c, m, p)

mutual
/-- Check a child of a covering of level `k + 1` with family `fam` and checked
chain points `pts`. -/
def checkNode (n : Nat) (φ : Kernel.Body) : Nat → Path → Nat → List KPoly →
    List (Boundary × Counts) → Node → Bool
  | 0, _, _, _, _, _ => false
  | fuel + 1, path, k, fam, pts, node =>
    let (cell, members, point) := node.head
    match point.counts with
    | none => false
    | some cs =>
      let path' := path ++ [{ cell, family := fam, members }]
      let len := fam.length
      point.sample.coords.length == k + 1 &&
      members.all (· < len) && cell.bounds.all members.contains &&
      memPath cs path && cell.mem cs (k + 1) fam &&
      checkSectorWalk cs (k + 1) fam pts members cell &&
      match node with
      | .conflict _ _ _ atoms => checkConflict n φ path' (k + 1) point.sample atoms
      | .split _ _ _ cover => decide (k + 2 ≤ n) && checkCover n φ fuel path' (k + 1) cover

/-- Check a covering of level `k + 1` over a path of length `k`. The projection
of the family is checked above level 0 only: over the single point of `ℝ⁰`
every polynomial is sign-invariant. -/
def checkCover (n : Nat) (φ : Kernel.Body) : Nat → Path → Nat → Cover → Bool
  | 0, _, _, _ => false
  | fuel + 1, path, k, .mk fam proj chain children assign =>
    path.length == k &&
    fam.all (fun f => f.all fun t => t.1.length == k + 1) &&
    (k == 0 || (let qs := projection k fam
      qs.length == proj.length && (qs.zip proj).all fun (q, pr) => pr.check path k q)) &&
    match chain.mapM (fun b => b.point.counts.map (b, ·)) with
    | none => false
    | some pts =>
      pts.all (fun (b, cs) => b.point.sample.coords.length == k + 1 && memPath cs path &&
        !b.aliases.isEmpty && b.aliases.all fun (m, a) => isRootOf cs (k + 1) fam m a) &&
      (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) => match b.aliases.head? with
        | some bd => aboveLo cs' (k + 1) fam (some bd)
        | none => false) &&
      children.all (checkNode n φ fuel path k fam pts) &&
      assign.length == 2 * pts.length + 1 &&
      assign.zipIdx.all fun (c, i) => match children[c]? with
        | some child => contains (k + 1) fam pts i child.head.1
        | none => false
end

/-- A refutation certificate: a covering of `x₀` over `ℝ⁰`. -/
abbrev RefutationCert := Cover

/-- Check a refutation of a kernel formula of arity `n`. A closed formula
(`n = 0`) is evaluated from its constant atoms and the certificate is
ignored. -/
def checkRefutation (n : Nat) (φ : Kernel.Body) (cert : RefutationCert) : Bool :=
  decide (φ.Valid n) &&
  if n == 0 then
    (kleene φ ((Kernel.atomPolys φ).map fun f =>
      some (Int.sign (f.foldl (fun acc t => acc + t.2) 0)))).1 == some false
  else checkCover n φ (2 * n + 2) [] 0 cert

end Hex.Coverings.Cert
