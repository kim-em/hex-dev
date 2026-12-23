/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Refute
public import HexCoverings.McCallum

@[expose] public section

/-!
Refutation certificates over the covering characterization of Ábrahám,
Davenport, England and Kremer.

A `Cover` of level `k + 1` covers the coordinate `x_k` over a base cell
`S ⊆ ℝᵏ`, given as the path of its ancestor cells, like `Cert.Cover`. It differs
in how the covering is characterized:

* its `chain` of boundary values `b₀ < … < b_{r-1}` gives each `bᵢ` one
  *defining polynomial*: a family member with its root index, at a boundary
  `Point` whose base lies in `S`;
* every child cell is a section `bᵢ` or a sector `(b_lo, b_hi)` over *chain
  indices*, and its subfamily (`members`) need not contain the defining
  polynomials of its bounds;
* `req` holds a product identity, over the path, for every nonzero member of
  the projections of the *required families* (`required`), rather than of the
  Collins projection of the whole family.

The required families are the singletons `{q}` of every child member and every
defining polynomial, and the pairs:

* `{q, d}` for a member `q` of a child and the defining polynomial `d` of a
  finite bound of the child's cell, `q ≠ d`. At the lower bound `b` it is
  omitted when `q` has no root at or below `b`, at the upper bound when `q`
  has no root at or above `b`, and at a section when `q` has no root. These
  are decided from the counts of `q` at the bound's chain point, where a zero
  specialization has no roots.
* `{dᵢ, dᵢ₊₁}` for consecutive chain points with distinct defining
  polynomials.

The projection of a singleton is its full Collins projection; that of a pair
`{q, d}` with `q` before `d` in the family adds the principal subresultant
coefficients of every reductum of `q` with every reductum of `d` (`cross`).
Together they make up the Collins projection of the pair. Lower-level polynomials need no
separate requirement: the identities factor over the subfamilies of the
ancestor cells.

The certificate is checked against one projection operator throughout
(`Operator`). Under McCallum's, the projection of each required family is
`Hex.CAD.Cert.mcProjection` of `[f]` or `[f, g]`, which must accept it at every
level (`requiredMcProjection`), and every member of a child must have a nonzero
specialization at the child's point (`childOK`). Its resultants are computed with
the subresultant-chain certificates the covering carries (the `certs` argument of `Cover.mk`), which
do not change what is checked.

`HexCoveringsTheory.Covering.checkRefutation_sound` proves the checker sound, and
`HexCoveringsTheory.Covering.checkRefutationMc_sound` its McCallum variant;
`solve` and `nra` certify refutations in this format.
-/

namespace Hex.Coverings.Covering

open Hex Hex.RealFormula
open Cert (Point Prod Known Counts lookup Level Path memPath isRootOf aboveLo atLeastLo
  atMostHi checkConflict toFront kleene)

/-- The projection operator a covering certificate is checked against. -/
inductive Operator where
  /-- Collins' projection, over sign-invariant bases. -/
  | collins
  /-- McCallum's projection, over analytic bases with order-invariant factors. -/
  | mcCallum
  deriving DecidableEq, Repr, Inhabited

/-- A child cell over chain indices. -/
inductive Cell where
  /-- The chain point of index `i`. -/
  | section (i : Nat)
  /-- Strictly between two chain points; `none` is an infinite end. -/
  | sector (lo hi : Option Nat)
  deriving BEq, Repr, Inhabited

/-- A chain point: the root of index `index` of family member `member`. -/
structure Bound where
  /-- The index in the covering's family of the defining polynomial. -/
  member : Nat
  /-- The root index, counting from zero in increasing order, among the real roots of the
  defining polynomial over the point's base. -/
  index : Nat
  /-- The chain point, a sample with its counts, at which the defining polynomial must have
  that root. -/
  point : Point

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

/-- A covering of one coordinate. `certs[i]` holds the subresultant-chain certificates
for McCallum's projection of the `i`-th required family (`requiredMcProjection`); Collins'
projection reads none. -/
inductive Cover where
  /-- A covering with the coordinate's `family`, the ordered boundary `chain`, the child cells
  `children`, and the index in `children` of a child containing each chain cell (`assign`,
  alternating sectors and chain points from the leftmost sector). Above the first coordinate,
  `req` holds one product identity over the path for each polynomial of the required
  projection, in its order after duplicates are removed. Under McCallum's operator, `certs[i]`,
  if supplied, holds the subresultant-chain certificates of the `i`-th required family, at
  every level. -/
  | mk (family : List KPoly) (req : List Prod) (chain : List Bound) (children : List Node)
      (assign : List Nat) (certs : List Hex.CAD.Cert.ResCerts := [])
end

/-- The cell, subfamily and point of a child. -/
def Node.head : Node → Cell × List Nat × Point
  | .conflict c m p _ | .split c m p _ => (c, m, p)

/-- The cell over root indices of defining polynomials, when its chain indices
are in range and a sector's lower index is below its upper one. -/
def Cell.resolve (chain : List Bound) : Cell → Option Cert.Cell
  | .section i => chain[i]?.map fun b => .root b.member b.index
  | .sector lo hi => do
    if let (some l, some h) := (lo, hi) then if h ≤ l then none
    let at? (i : Nat) := chain[i]?.map fun b => (b.member, b.index)
    return .sector (← lo.mapM at?) (← hi.mapM at?)

/-- Chain cell `i` (sector at even `i`, chain point `i / 2` at odd `i`) lies in
the cell. -/
def Cell.contains (i : Nat) : Cell → Bool
  | .section j => i == 2 * j + 1
  | .sector lo hi => lo.all (2 * · + 1 < i) && hi.all (i < 2 * · + 1)

/-- No root of a nonzero subfamily member lies strictly inside a sector, by its
counts at the bounding chain points (or at the cell's point when both ends are
infinite). -/
def checkSector (cs : Counts) (j : Nat) (fam : List KPoly) (pts : List (Bound × Counts))
    (members : List Nat) : Cell → Bool
  | .section _ => true
  | .sector lo hi =>
    members.all fun g => match fam[g]? with
    | none => false
    | some f =>
      let at? (b : Option Nat) : Option (Option Count) :=
        b.map fun i => pts[i]? >>= fun (_, cs) => lookup cs j f
      match at? lo, at? hi with
      | none, none => match lookup cs j f with
        | some c => c.zero || c.total == 0
        | none => false
      | none, some (some h) => h.zero || h.below == 0
      | some (some l), none => l.zero || l.total == l.below + (if l.isRoot then 1 else 0)
      | some (some l), some (some h) =>
        l.zero || h.zero || h.below == l.below + (if l.isRoot then 1 else 0)
      | _, _ => false

/-- `checkSector` by one walk along the family and the facts of each point
(`Cert.sectorWalk`), as `Cert.checkSectorWalk`. Equal to `checkSector` for coherent counts
(`checkSectorWalk_eq`). -/
def checkSectorWalk (cs : Counts) (j : Nat) (fam : List KPoly) (pts : List (Bound × Counts))
    (members : List Nat) : Cell → Bool
  | .section _ => true
  | .sector lo hi =>
    let point (i : Nat) : Option Counts := pts[i]?.map (·.2)
    let L := lo.map point
    let H := hi.map point
    match Cert.sectorWalk j cs L H members 0 fam (Cert.levelFacts j cs) (Cert.boundFacts j L)
        (Cert.boundFacts j H) with
    | some b => b
    | none => checkSector cs j fam pts members (.sector lo hi)

/-- If the counts `cs` and those of every chain point in `pts` are coherent (`Cert.Coherent`),
then `checkSectorWalk` agrees with `checkSector`. -/
theorem checkSectorWalk_eq {cs : Counts} {pts : List (Bound × Counts)} (hc : Cert.Coherent cs)
    (hpts : ∀ p ∈ pts, Cert.Coherent p.2) (j : Nat) (fam : List KPoly) (members : List Nat)
    (cell : Cell) :
    checkSectorWalk cs j fam pts members cell = checkSector cs j fam pts members cell := by
  cases cell with
  | «section» => rfl
  | sector lo hi =>
    have hb : ∀ (b : Option Nat) p, b.map (fun i => pts[i]?.map (·.2)) = some (some p) →
        Cert.Coherent p := by
      rintro (_ | i) p h
      · simp at h
      · simp only [Option.map_some, Option.some.injEq, Option.map_eq_some_iff] at h
        obtain ⟨q, hq, rfl⟩ := h
        exact hpts q (List.mem_of_getElem? hq)
    simp only [checkSectorWalk]
    split
    · next b h =>
      have := Cert.sectorWalk_eq hc (hb lo) (hb hi) fam [] members _ _ _ b Cert.levelFacts_mem
        (Cert.boundFacts_ahead j _) (Cert.boundFacts_ahead j _) h
      rw [this, List.nil_append, checkSector]
      congr 1
      funext g
      cases fam[g]? with
      | none => rfl
      | some f =>
        simp only [Cert.sectorBy]
        rcases lo with _ | l <;> rcases hi with _ | u <;>
          simp only [Option.map_none, Option.map_some] <;>
          (try cases pts[l]?) <;> (try cases pts[u]?) <;> rfl
    · rfl

/-- A count with a root at or below the coordinate. A zero specialization has
none: the member's singleton projection makes it zero over the whole base
cell. An unknown count counts as having one, which only adds requirements. -/
def rootAtOrBelow : Option Count → Bool
  | some c => !c.zero && 0 < c.below + (if c.isRoot then 1 else 0)
  | none => true

/-- A count with a root at or above the coordinate, as in `rootAtOrBelow`. -/
def rootAtOrAbove : Option Count → Bool
  | some c => !c.zero && c.below < c.total
  | none => true

/-- The required families of a covering of level `k + 1`, as member indices:
singletons `[q]` and pairs `[q, d]` with `q < d`. -/
def required (k : Nat) (fam : List KPoly) (pts : List (Bound × Counts))
    (children : List Node) : List (List Nat) :=
  let defs := pts.map (·.1.member)
  let count (q i : Nat) : Option Count :=
    pts[i]? >>= fun (_, cs) => fam[q]? >>= lookup cs (k + 1)
  let mk (a b : Nat) : List Nat := if a ≤ b then [a, b] else [b, a]
  let singles := ((children.flatMap fun c => c.head.2.1) ++ defs).eraseDups.map ([·])
  let within := children.flatMap fun c =>
    let (cell, members, _) := c.head
    members.flatMap fun q =>
      let bounds : List Nat := match cell with
        | .section i => if rootAtOrBelow (count q i) || rootAtOrAbove (count q i) then [i] else []
        | .sector lo hi =>
          (lo.filter fun i => rootAtOrBelow (count q i)).toList ++
            (hi.filter fun i => rootAtOrAbove (count q i)).toList
      bounds.filterMap fun i => defs[i]?.bind fun d => if d == q then none else some (mk q d)
  let chained := (defs.zip defs.tail).filterMap fun (a, b) => if a == b then none else some (mk a b)
  singles ++ (within ++ chained).eraseDups

/-- `required` with the count of member `q` at chain point `i` given by `count`, and
hash-set deduplication (`eraseDupsOn`). -/
def requiredWith (count : Nat → Nat → Option Count) (defAt : Nat → Option Nat)
    (pts : List (Bound × Counts)) (children : List Node) : List (List Nat) :=
  let defs := pts.map (·.1.member)
  let mk (a b : Nat) : List Nat := if a ≤ b then [a, b] else [b, a]
  let singles := (eraseDupsOn id ((children.flatMap fun c => c.head.2.1) ++ defs)).map ([·])
  let within := children.flatMap fun c =>
    let (cell, members, _) := c.head
    members.flatMap fun q =>
      let bounds : List Nat := match cell with
        | .section i => if rootAtOrBelow (count q i) || rootAtOrAbove (count q i) then [i] else []
        | .sector lo hi =>
          (lo.filter fun i => rootAtOrBelow (count q i)).toList ++
            (hi.filter fun i => rootAtOrAbove (count q i)).toList
      bounds.filterMap fun i => (defAt i).bind fun d => if d == q then none else some (mk q d)
  let chained := (defs.zip defs.tail).filterMap fun (a, b) => if a == b then none else some (mk a b)
  singles ++ eraseDupsOn id (within ++ chained)

/-- `required` with the family and the defining members of the `L` chain points as arrays, the
counts at each chain point in a hash map (`Cert.countTable`), and hash-set deduplication. With
`r` count reads, `F` family members, `c` facts in all at the chain points and `s` listed
singletons and pairs with `D` distinct, `required` costs `O(r (F + c + L))` list steps and
polynomial comparisons and `O(s D)` comparisons to deduplicate; this costs `O(F + c + L + r + s)`
expected hash operations. Counts are unit cost: hashing or comparing a polynomial costs its
size. Both versions also visit every child. -/
def requiredImpl (k : Nat) (fam : List KPoly) (pts : List (Bound × Counts))
    (children : List Node) : List (List Nat) :=
  let arr := fam.toArray
  let tables := (pts.map fun e => Cert.countTable e.2 (k + 1)).toArray
  let defs := (pts.map (·.1.member)).toArray
  requiredWith (fun q i => tables[i]? >>= fun t => arr[q]? >>= fun f => t[f]?) (fun i => defs[i]?) pts
    children

/-- `required` is `requiredImpl`; used to compile `required`. -/
@[csimp] theorem required_eq_impl : @required = @requiredImpl := by
  funext k fam pts children
  have h : required k fam pts children = requiredWith
      (fun q i => pts[i]? >>= fun e => fam[q]? >>= lookup e.2 (k + 1))
      (fun i => (pts.map (·.1.member))[i]?) pts children := by
    simp only [requiredWith, eraseDupsOn_eq id (fun _ _ => rfl)]
    rfl
  rw [h, requiredImpl]
  have hd : (fun i : Nat => (pts.map (·.1.member)).toArray[i]?) =
      fun i : Nat => (pts.map (·.1.member))[i]? := by
    funext i; simp
  simp only [hd]
  congr 1
  funext q i
  simp only [List.getElem?_toArray, List.getElem?_map]
  cases pts[i]? <;> cases fam[q]? <;> simp [Cert.countTable_getElem?]

/-- A family member in `k + 1` variables as a polynomial in its main variable
over `k` variables. -/
def view (k : Nat) (f : KPoly) : DensePoly (RealFormula.Poly k) :=
  MvPoly.toUnivariate 0 Mono.lex
    (MvPoly.rename Mono.lex (toFront k) (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))

/-- The principal subresultant coefficients of every reductum of `f` with every
reductum of `g`, in that order. Distinct nonzero members, as kernel lists in `k`
variables. With the Collins projections of `{f}` and `{g}` they contain that of
`{f, g}` up to sign; a reductum common to `f` and `g` may be paired twice. -/
noncomputable def cross (k : Nat) (f g : KPoly) : List KPoly :=
  let tf := (DensePoly.reducta (view k f)).eraseDups
  let tg := (DensePoly.reducta (view k g)).eraseDups
  let qs := tf.flatMap fun r => tg.flatMap fun s => DensePoly.Subresultant.pscsWith Poly.detSquare r s
  ((qs.map MvPoly.Kernel.toList).filter fun q => !q.isEmpty).eraseDups

/-- `cross` with the principal subresultant coefficients of each pair read off one Brown
subresultant run (`pscsM`; a pair with a zero reductum is in closed form), `O((m + 1) (n + 1))`
coefficient operations for a pair of degrees `m` and `n`, in place of a Laplace expansion of
every coefficient, deduplicating with a hash set (`eraseDupsOn`). The compiled `cross`
(`cross_eq_impl`). -/
def crossImpl (k : Nat) (f g : KPoly) : List KPoly :=
  let tf := eraseDupsOn viewKey (DensePoly.reducta (view k f))
  let tg := eraseDupsOn viewKey (DensePoly.reducta (view k g))
  let qs := tf.flatMap fun r => tg.flatMap fun s => Id.run (pscsM (pure ()) r s)
  eraseDupsOn id ((qs.map MvPoly.Kernel.toList).filter fun q => !q.isEmpty)

/-- `cross` is `crossImpl`; used to compile `cross`. -/
@[csimp] theorem cross_eq_impl : @cross = @crossImpl := by
  funext k f g
  simp only [cross, crossImpl, pscsM_id, eraseDupsOn_eq _ beq_viewKey,
    eraseDupsOn_eq id (fun _ _ => rfl)]

/-- The distinct nonzero members of the projections of the required families,
as kernel lists in `k` variables. -/
def requiredProjection (k : Nat) (fam : List KPoly) (fams : List (List Nat)) : List KPoly :=
  (fams.flatMap fun
    | [q] => (fam[q]?).toList.flatMap fun f => Cert.projection k [f]
    | [q, d] => match fam[q]?, fam[d]? with
      | some f, some g => cross k f g
      | _, _ => []
    | _ => []).eraseDups

/-- `requiredProjection` deduplicating with a hash set (`eraseDupsOn`). The compiled
`requiredProjection` (`requiredProjection_eq_impl`). -/
def requiredProjectionImpl (k : Nat) (fam : List KPoly) (fams : List (List Nat)) : List KPoly :=
  eraseDupsOn id (fams.flatMap fun
    | [q] => (fam[q]?).toList.flatMap fun f => Cert.projection k [f]
    | [q, d] => match fam[q]?, fam[d]? with
      | some f, some g => cross k f g
      | _, _ => []
    | _ => [])

/-- `requiredProjection` is `requiredProjectionImpl`; used to compile `requiredProjection`. -/
@[csimp] theorem requiredProjection_eq_impl : @requiredProjection = @requiredProjectionImpl := by
  funext k fam fams
  simp only [requiredProjection, requiredProjectionImpl, eraseDupsOn_eq id (fun _ _ => rfl)]

/-- McCallum's projection of a required family `[q]` or `[q, d]` of a covering of level
`k + 1` (`Hex.CAD.Cert.mcProjection`), with the chain certificates `rc`, as kernel lists in `k`
variables, or `none` when it is refused. A family with an index outside `fam` has no members.
The family is a list or an array. -/
def mcProjectionOf {C : Type} {valid : C → Nat → Prop} [GetElem? C Nat KPoly valid] (k : Nat)
    (fam : C) (F : List Nat) (rc : Hex.CAD.Cert.ResCerts := {}) : Option (List KPoly) :=
  match F with
  | [q] => match fam[q]? with
    | some f => Hex.CAD.Cert.mcProjection k [f] rc
    | none => some []
  | [q, d] => match fam[q]?, fam[d]? with
    | some f, some g => Hex.CAD.Cert.mcProjection k [f, g] rc
    | _, _ => some []
  | _ => some []

/-- McCallum's projections of the required families `fams`, the `i`-th with the chain
certificates `certs[i]` (`mcProjectionOf`), or `none` when one is refused. -/
def mcProjections (k : Nat) (fam : List KPoly) :
    List (List Nat) → List Hex.CAD.Cert.ResCerts → Option (List (List KPoly))
  | [], _ => some []
  | F :: fams, certs => do
    let qs ← mcProjectionOf k fam F (certs.headD {})
    return qs :: (← mcProjections k fam fams certs.tail)

/-- McCallum's projections of the required families `fams` of a covering of level `k + 1`:
their distinct members, as kernel lists in `k` variables, or `none` when the projection of some
required family is refused (`mcProjections`). The chain certificates `certs` only choose how the
resultants are computed. -/
def requiredMcProjection (k : Nat) (fam : List KPoly) (fams : List (List Nat))
    (certs : List Hex.CAD.Cert.ResCerts := []) : Option (List KPoly) :=
  (mcProjections k fam fams certs).map fun qss => qss.flatten.eraseDups

/-- `mcProjectionOf` reads the same members from `fam.toArray` as from the list `fam`. -/
theorem mcProjectionOf_toArray (k : Nat) (fam : List KPoly) (F : List Nat)
    (rc : Hex.CAD.Cert.ResCerts) :
    mcProjectionOf k fam.toArray F rc = mcProjectionOf k fam F rc := by
  match F with
  | [] => rfl
  | [q] => simp [mcProjectionOf]
  | [q, d] => simp [mcProjectionOf]
  | _ :: _ :: _ :: _ => rfl

/-- `mcProjections` with the family as an array. -/
def mcProjectionsArr (k : Nat) (fam : Array KPoly) :
    List (List Nat) → List Hex.CAD.Cert.ResCerts → Option (List (List KPoly))
  | [], _ => some []
  | F :: fams, certs => do
    let qs ← mcProjectionOf k fam F (certs.headD {})
    return qs :: (← mcProjectionsArr k fam fams certs.tail)

/-- `mcProjectionsArr` on `fam.toArray` is `mcProjections` on `fam`. -/
theorem mcProjectionsArr_toArray (k : Nat) (fam : List KPoly) :
    ∀ (fams : List (List Nat)) (certs : List Hex.CAD.Cert.ResCerts),
      mcProjectionsArr k fam.toArray fams certs = mcProjections k fam fams certs
  | [], _ => rfl
  | F :: fams, certs => by
    simp only [mcProjectionsArr, mcProjections, mcProjectionOf_toArray,
      mcProjectionsArr_toArray k fam fams certs.tail]

/-- `requiredMcProjection` with the family as an array (`mcProjectionsArr`), so that `n`
required families read their members in `O(n)` steps rather than `O(n F)` list steps for an
`F`-member family after an `O(F)` conversion, deduplicating with a hash set (`eraseDupsOn`):
`O(P)` expected hash operations for `P` projected entries, against `O(P D)` comparisons for `List.eraseDups` with
`D` distinct entries. The projections themselves are computed as before. -/
def requiredMcProjectionImpl (k : Nat) (fam : List KPoly) (fams : List (List Nat))
    (certs : List Hex.CAD.Cert.ResCerts := []) : Option (List KPoly) :=
  (mcProjectionsArr k fam.toArray fams certs).map fun qss => eraseDupsOn id qss.flatten

/-- `requiredMcProjection` is `requiredMcProjectionImpl`; used to compile
`requiredMcProjection`. -/
@[csimp] theorem requiredMcProjection_eq_impl : @requiredMcProjection = @requiredMcProjectionImpl := by
  funext k fam fams certs
  simp [requiredMcProjection, requiredMcProjectionImpl, eraseDupsOn_eq id (fun _ _ => rfl),
    mcProjectionsArr_toArray]

/-- The witness `Chain.certify` would choose for `Res(f, g)`: `some none` when an input is
linear (`Chain.linearRes`, no witness needed), `some (some w)` for a chain certificate accepted
at an integer point or packed, and `none` when neither is accepted, where `Chain.certify` would
compute the resultant without a certificate (`laplaceM`). Unlike `Chain.certify`, it never
computes that fallback resultant. Runs `tick` through Brown's sequence of the certificate
(`Chain.produceM`) and before and through each check (`Chain.checkForM`). -/
def witnessM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) {k : Nat} (f g : DensePoly (Poly k)) :
    m (Option (Option Chain.Witness)) := do
  let cf := Chain.coeffLists f
  let cg := Chain.coeffLists g
  match Chain.linearRes k cf cg with
  | some _ => return some none
  | none =>
    let ordered := g.size ≤ f.size
    let cert ← if ordered then Chain.produceM tick f g else Chain.produceM tick g f
    let packed : Chain.Witness := ⟨cf, cg, cert, none⟩
    let (a, b) := if ordered then (cf, cg) else (cg, cf)
    let pt := Chain.Kron.pointFor k a b cert
    let viaPacked := fun (_ : Unit) => do
      tick
      return (← Chain.checkForM tick k packed cf cg).map fun _ => some packed
    if Chain.preferPoint pt (Chain.squares a b cert) then
      tick
      let w : Chain.Witness := { packed with point := some pt }
      match ← Chain.checkForM tick k w cf cg with
      | some _ => return some (some w)
      | none => viaPacked ()
    else viaPacked ()

/-- Chain certificates for McCallum's projection of `family` (as `Hex.CAD.Cert.resCerts`), or
`none` when a resultant whose Sylvester matrix is larger than `Hex.CAD.Cert.replayDetSize` has
no accepted chain certificate, so that neither export nor the replay of an exported
certificate expands a large Laplace determinant. The checker itself does not bound the
Laplace fallback for a certificate with missing or rejected witnesses. Runs `tick` before each
resultant's witness, through its Brown's sequence and checks (`witnessM`) and through the
primitivity certificates (`Hex.CAD.Cert.primCertsM`). -/
def mcCertsM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (family : List KPoly) :
    m (Option Hex.CAD.Cert.ResCerts) := do
  let cs := Hex.CAD.Cert.members k family
  let mut args : Array (Option Chain.Witness) := #[]
  for (f, g) in Hex.CAD.Cert.mcArgs cs do
    tick
    let F := Chain.Fp (k := k) f
    let G := Chain.Fp (k := k) g
    match ← witnessM tick F G with
    | some w => args := args.push w
    | none =>
      if F.natDegree + G.natDegree ≤ Hex.CAD.Cert.replayDetSize then args := args.push none
      else return none
  let prim ← cs.mapM fun c =>
    (List.range k).mapM fun j => Hex.CAD.Cert.primCertsM tick k j (c.filter (!·.isEmpty))
  return some { args := args.toList, prim }

/-- Chain certificates for McCallum's projection of a required family `[q]` or `[q, d]`
(`mcCertsM`), as `mcProjectionOf` reads them, or `none` when a large resultant has none. -/
def famCertsM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (fam : List KPoly) :
    List Nat → m (Option Hex.CAD.Cert.ResCerts)
  | [q] => match fam[q]? with
    | some f => mcCertsM tick k [f]
    | none => pure (some {})
  | [q, d] => match fam[q]?, fam[d]? with
    | some f, some g => mcCertsM tick k [f, g]
    | _, _ => pure (some {})
  | _ => pure (some {})

/-- The checked products cover the projection of the required families `fams` of a
covering of level `k + 1` over `path`. The products are checked above level 0 only: over the
single point of `ℝ⁰` every polynomial is sign-invariant and has constant order. McCallum's
projection must accept every required family, at every level (`requiredMcProjection`), with
the chain certificates `certs`. -/
def projOK (op : Operator) (path : Path) (k : Nat) (fam : List KPoly) (fams : List (List Nat))
    (req : List Prod) (certs : List Hex.CAD.Cert.ResCerts := []) : Bool :=
  match op with
  | .collins => k == 0 || (let qs := requiredProjection k fam fams
      qs.length == req.length && (qs.zip req).all fun (q, pr) => pr.check path k q)
  | .mcCallum => match requiredMcProjection k fam fams certs with
    | some qs => k == 0 ||
      (qs.length == req.length && (qs.zip req).all fun (q, pr) => pr.check path k q)
    | none => false

/-- The operator's condition on a child with subfamily `members` of `fam` and counts
`cs` at level `k` (arguments in that order). Collins' projection imposes none. McCallum's
requires every member to have a nonzero specialization at the child's point: its counts are
known there and not those of the zero polynomial. -/
def childOK : Operator → List KPoly → List Nat → Counts → Nat → Bool
  | .collins, _, _, _, _ => true
  | .mcCallum, fam, members, cs, k => members.all fun m => match fam[m]? with
    | some f => match lookup cs k f with
      | some c => !c.zero
      | none => false
    | none => false

/-- `childOK` with the family as an array and the counts in a hash map (`Cert.countTable`), so
that a child with many members reads each in constant expected time. For `m` members, a family
of `F` polynomials and `c` facts at the child's point, McCallum's `childOK` costs `O(m (F + c))`
list steps and polynomial comparisons; this costs `O(F + c + m)` expected hash operations, each
polynomial hash or comparison costing its size. -/
def childOKImpl : Operator → List KPoly → List Nat → Counts → Nat → Bool
  | .collins, _, _, _, _ => true
  | .mcCallum, fam, members, cs, k =>
    let arr := fam.toArray
    let t := Cert.countTable cs k
    members.all fun m => match arr[m]? with
      | some f => match t[f]? with
        | some c => !c.zero
        | none => false
      | none => false

/-- `childOK` is `childOKImpl`; used to compile `childOK`. -/
@[csimp] theorem childOK_eq_impl : @childOK = @childOKImpl := by
  funext op fam members cs k
  cases op <;> simp [childOK, childOKImpl, Cert.countTable_getElem?]

mutual
/-- Check a child of a covering of level `k + 1` with family `fam`, chain
`chain` and checked chain points `pts`. -/
def checkNode (n : Nat) (φ : Kernel.Body) (op : Operator) : Nat → Path → Nat → List KPoly →
    List Bound → List (Bound × Counts) → Node → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, path, k, fam, chain, pts, node =>
    let (cell, members, point) := node.head
    match cell.resolve chain, point.counts with
    | some rc, some cs =>
      let path' := path ++ [{ cell := rc, family := fam, members }]
      let len := fam.length
      point.sample.coords.length == k + 1 &&
      members.all (· < len) &&
      memPath cs path && rc.mem cs (k + 1) fam &&
      checkSectorWalk cs (k + 1) fam pts members cell &&
      childOK op fam members cs (k + 1) &&
      match node with
      | .conflict _ _ _ atoms => checkConflict n φ path' (k + 1) point.sample atoms
      | .split _ _ _ cover => decide (k + 2 ≤ n) && checkCover n φ op fuel path' (k + 1) cover
    | _, _ => false

/-- Check a covering of level `k + 1` over a path of length `k`, with the projection
of `op` (`projOK`). -/
def checkCover (n : Nat) (φ : Kernel.Body) (op : Operator) : Nat → Path → Nat → Cover → Bool
  | 0, _, _, _ => false
  | fuel + 1, path, k, .mk fam req chain children assign certs =>
    path.length == k &&
    fam.all (fun f => f.all fun t => t.1.length == k + 1) &&
    match chain.mapM (fun b => b.point.counts.map (b, ·)) with
    | none => false
    | some pts =>
      pts.all (fun (b, cs) => b.point.sample.coords.length == k + 1 && memPath cs path &&
        isRootOf cs (k + 1) fam b.member b.index) &&
      (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) =>
        aboveLo cs' (k + 1) fam (some (b.member, b.index))) &&
      projOK op path k fam (required k fam pts children) req certs &&
      children.all (checkNode n φ op fuel path k fam chain pts) &&
      assign.length == 2 * pts.length + 1 &&
      assign.zipIdx.all fun (c, i) => match children[c]? with
        | some child => child.head.1.contains i
        | none => false
end

/-- A refutation certificate: a covering of `x₀` over `ℝ⁰`. -/
abbrev RefutationCert := Cover

/-- Check a refutation of a kernel formula of arity `n` with the projection of `op`.
A closed formula (`n = 0`) is evaluated from its constant atoms and the
certificate is ignored. -/
def checkRefutationWith (op : Operator) (n : Nat) (φ : Kernel.Body) (cert : RefutationCert) :
    Bool :=
  decide (φ.Valid n) &&
  if n == 0 then
    (kleene φ ((Kernel.atomPolys φ).map fun f =>
      some (Int.sign (f.foldl (fun acc t => acc + t.2) 0)))).1 == some false
  else checkCover n φ op (2 * n + 2) [] 0 cert

/-- Check a refutation of a kernel formula of arity `n` with Collins' projection. -/
def checkRefutation (n : Nat) (φ : Kernel.Body) (cert : RefutationCert) : Bool :=
  checkRefutationWith .collins n φ cert

end Hex.Coverings.Covering
