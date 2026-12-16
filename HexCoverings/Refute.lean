/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Model
public import HexCoverings.RootCount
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
  sample : LiteralSample
  facts : List (Nat × KPoly × Fact)

/-- `c · q = d · ∏ fᵢ^{eᵢ}` with factors `(level, index, exponent)` into the
ancestor families. -/
structure Prod where
  c : Int
  d : Int
  factors : List (Nat × Nat × Nat)

/-- A boundary value of a chain. -/
structure Boundary where
  /-- `(member, index)` pairs whose root is this value. -/
  aliases : List (Nat × Nat)
  point : Point

/-- Sign evidence for an atom at a conflict point, with the atom's
factorization. -/
structure Known where
  sign : SignWitness
  factors : Prod

mutual
/-- A child cell of a covering. -/
inductive Node where
  | conflict (cell : Cell) (members : List Nat) (point : Point) (atoms : List (Option Known))
  | split (cell : Cell) (members : List Nat) (point : Point) (cover : Cover)

/-- A covering of one coordinate. -/
inductive Cover where
  | mk (family : List KPoly) (proj : List Prod) (chain : List Boundary)
      (children : List Node) (assign : List Nat)
end

/-- Checked counts of a point. -/
abbrev Counts := List (Nat × KPoly × Count)

/-- The point's sample is well formed and every fact checks. -/
def Point.counts (p : Point) : Option Counts :=
  if p.sample.check then
    p.facts.mapM fun (j, f, fa) => (fa.check p.sample j f).map fun c => (j, f, c)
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

theorem countTable_getElem? (cs : Counts) (j : Nat) (f : KPoly) :
    (countTable cs j)[f]? = lookup cs j f := by
  simp [countTable, foldl_countStep]

/-- An ancestor cell with the family its indices refer to and its
subfamily. -/
structure Level where
  cell : Cell
  family : List KPoly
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
def projection (k : Nat) (family : List KPoly) : List KPoly :=
  let views := family.map fun f =>
    MvPoly.toUnivariate 0 Mono.lex
      (MvPoly.rename Mono.lex (toFront k) (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))
  let qs := (DensePoly.collinsProjectionWith Poly.detSquare views).map MvPoly.Kernel.toList
  (qs.filter fun q => !q.isEmpty).eraseDups

/-- `projection` with the principal subresultant coefficients of each pair read off one Brown
subresultant run (`collinsProjectionM`), `O((m + 1) (n + 1))` coefficient operations for a pair
of degrees `m` and `n`, in place of a Laplace expansion of every coefficient. The compiled
`projection` (`projection_eq_impl`). -/
def projectionImpl (k : Nat) (family : List KPoly) : List KPoly :=
  let views := family.map fun f =>
    MvPoly.toUnivariate 0 Mono.lex
      (MvPoly.rename Mono.lex (toFront k) (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))
  let qs := (Id.run (collinsProjectionM (pure ()) views)).map MvPoly.Kernel.toList
  (qs.filter fun q => !q.isEmpty).eraseDups

@[csimp] theorem projection_eq_impl : @projection = @projectionImpl := by
  funext k family
  simp only [projection, projectionImpl, collinsProjectionM_id]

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
      point.sample.coords.length == k + 1 &&
      members.all (· < fam.length) && cell.bounds.all members.contains &&
      memPath cs path && cell.mem cs (k + 1) fam &&
      checkSector cs (k + 1) fam pts members cell &&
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
