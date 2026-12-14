/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCAD.QE
public import HexCoverings.RefuteExport

@[expose] public section

/-!
Quantifier-elimination certificates: decomposition trees over root-index
cells, checked against the answer.

A certificate for `Q y. φ (x, y) ↔ ψ x`, with `n` free coordinates and the
quantifiers `qs` of coordinates `n, …, N - 1`, is a tree of coverings in the
format of `HexCoverings`' refutation certificates (`Hex.Coverings.Cert`):
each `Cover` of coordinate `x_k` stores the level's family, a product
identity for every member of the Collins projection of the family, a chain
of boundary points with root-count facts, and children over root-index
cells, assigned to the cells of the chain. Two things change.

* A leaf carries a truth value. Its atoms' signs at its point, each of level
  at most the leaf's and factored over the path, must fix the matrix to that
  value by Kleene evaluation. A full sample is a leaf of level `N`; in
  partial mode a leaf of lower level is a truncated cell.
* A cover of a bound coordinate folds its children's values: `∃` is true
  when some child is, `∀` when all are. A child cell is valid at its point,
  hence nonempty over every point of the base, so a witnessing child (a true
  child under `∃`, a false one under `∀`) fixes the value without the other
  cells; otherwise, and always at free coordinates, the children must cover
  every cell of the chain.

Every node of level `n` (a cell of the last free coordinate) also carries
sign evidence for the atoms of `ψ`, factored over the path, which must
evaluate `ψ` to the node's value. `HexCADTheory.checkQE_sound` proves that
an accepted certificate gives `∀ x, (Q y. φ (x, y)) ↔ ψ x`.

Under McCallum's operator (`Statement.operator`) each cover checks
McCallum's projection of its family instead (`mcProjection`): the family must
be a squarefree basis whose members each have a nonzero integer constant
coefficient in the main variable, and every child is a cell of the whole
family's stack. The `cad` tactic uses Collins' operator only.

`exportCert` produces a certificate from a `qe` run under Collins' or
McCallum's operator.
-/

namespace Hex.CAD.Cert

open Hex Hex.RealFormula Hex.Coverings.Cert

abbrev KPoly := Hex.Coverings.KPoly
abbrev Cell := Hex.Coverings.Cert.Cell

open Hex.Coverings in
/-- Evidence that the first coordinates of a child sample `C` are the coordinates of the parent
sample `P`: `θ_P = r(θ_C) / e`, because `r(θ_C) / e` is a root of `m_P` in `P`'s isolating
interval, and each parent coordinate `a(θ_P) / d` equals the child's. Each identity is a sign
witness at `C`. -/
structure Link where
  r : ZPoly
  e : Int
  /-- `m_P(r / e)`, cleared by `e ^ deg m_P`, vanishes at `θ_C`. -/
  root : SignWitness
  /-- `r(θ_C) / e` is above `P.lo` and below `P.hi`. -/
  loSide : SignWitness
  hiSide : SignWitness
  /-- One vanishing identity per parent coordinate. -/
  coords : List SignWitness

open Hex.Coverings in
/-- `e ^ deg p · p(r / e)`. -/
def homEval (p r : ZPoly) (e : Int) : ZPoly :=
  (List.range p.size).foldl (fun acc j =>
    acc + LiteralSample.constZ (p.coeff j * e ^ (p.size - 1 - j)) * LiteralSample.powZ r j) 0

open Hex.Coverings in
/-- Check a link from the parent sample `P` to the child sample `C`. -/
def Link.check (P C : LiteralSample) (l : Link) : Bool :=
  decide (0 < l.e) && C.coords.length == P.coords.length + 1 &&
  C.checkValue (homEval P.m l.r l.e) l.root && l.root.sign == 0 &&
  (let (la, ld) := dyadicFrac P.lo
   let (ha, hd) := dyadicFrac P.hi
   let E := LiteralSample.constZ l.e
   C.checkValue (ld * l.r - la * E) l.loSide && l.loSide.sign == 1 &&
   C.checkValue (ha * E - hd * l.r) l.hiSide && l.hiSide.sign == 1) &&
  l.coords.length == P.coords.length &&
  ((P.coords.zip C.coords).zip l.coords).all fun (((ap, dp), (ac, dc)), w) =>
    C.checkValue (LiteralSample.constZ ((dp : Int) * l.e ^ (ap.size - 1)) * ac -
      LiteralSample.constZ dc * homEval ap l.r l.e) w && w.sign == 0

/-- The links of `n` points of a cover: none at the root, one per point below it. -/
def linksFor (parent : Option Hex.Coverings.LiteralSample) (n : Nat) (ls : List Link) :
    Option (List (Option Link)) :=
  if parent.isNone then (if ls.isEmpty then some (List.replicate n none) else none)
  else if ls.length == n then some (ls.map some) else none

/-- The point's sample is linked to the parent's; at the root there is no parent. -/
def linked (parent : Option Hex.Coverings.LiteralSample) (s : Hex.Coverings.LiteralSample) :
    Option Link → Bool
  | none => parent.isNone
  | some l => match parent with
    | some P => l.check P s
    | none => false

mutual
/-- A child cell of a covering. `answer` is sign evidence for the atoms of
`ψ`, used at nodes of the last free coordinate and empty elsewhere. -/
inductive Node where
  | leaf (cell : Cell) (members : List Nat) (point : Point) (atoms : List (Option Known))
      (value : Bool) (answer : List Known)
  | split (cell : Cell) (members : List Nat) (point : Point) (cover : Cover)
      (answer : List Known)

/-- A covering of one coordinate. Below the root, `chainLinks` and
`childLinks` link the chain's and the children's points to the parent's. -/
inductive Cover where
  | mk (family : List KPoly) (proj : List Prod) (chain : List Boundary)
      (chainLinks : List Link) (children : List Node) (childLinks : List Link)
      (assign : List Nat)
end

/-- The cell, subfamily and point of a child. -/
def Node.head : Node → Cell × List Nat × Point
  | .leaf c m p _ _ _ | .split c m p _ _ => (c, m, p)

/-- The sign evidence for the answer's atoms. -/
def Node.answer : Node → List Known
  | .leaf _ _ _ _ _ a | .split _ _ _ _ a => a

/-- Kleene value of a formula of arity `v` at a sample from optional atom
signs, each of level at most `l`, checked at the sample and factored over
the path; `none` if any evidence fails. -/
def evalAt (v : Nat) (φ : Kernel.Body) (path : Path) (l : Nat) (s : Hex.Coverings.LiteralSample)
    (atoms : List (Option Known)) : Option Bool :=
  let polys := Hex.Coverings.Kernel.atomPolys φ
  if polys.length == atoms.length &&
      (polys.zip atoms).all (fun (f, a) => match a with
        | none => true
        | some w => levelLE l f && s.checkSign f w.sign && (f.isEmpty || w.factors.check path v f))
  then (kleene φ (atoms.map (·.map (·.sign.sign)))).1
  else none

/-- The value of a formula whose atoms are constants. -/
def closedValue (φ : Kernel.Body) : Option Bool :=
  (kleene φ ((Hex.Coverings.Kernel.atomPolys φ).map fun f =>
    some (Int.sign (f.foldl (fun acc t => acc + t.2) 0)))).1

/-- The problem a certificate is checked against: `n` free coordinates,
quantifiers `qs` of the coordinates `n, …`, matrix `φ` and answer `ψ`. -/
structure Statement where
  n : Nat
  qs : List Quantifier
  φ : Kernel.Body
  ψ : Kernel.Body
  /-- The projection operator of the certificate's covers. -/
  operator : Operator := .collins

/-- Largest determinant replayed by the checker. A level's projection is computed with the
Laplace determinant of Sylvester matrices of size at most twice the family's degree in the main
variable, so a family above this bound is refused before any determinant is expanded. The
default `Budget.detSize` of the exporter is the same bound. -/
def replayDetSize : Nat := 8

/-- Degree of a kernel polynomial in coordinate `k`. -/
def degIn (k : Nat) (f : KPoly) : Nat := f.foldl (fun d t => max d (t.1.getD k 0)) 0

/-- The family's Sylvester matrices fit the replay bound. -/
def detBounded (k : Nat) (fam : List KPoly) : Bool :=
  fam.all fun f => 2 * degIn k f ≤ replayDetSize

/-- The options of a run whose decomposition is exported: Collins' or McCallum's operator, with
projection levels refused above the replay bound before their determinants are expanded, and
McCallum levels refused unless `mcProjection` accepts them. -/
def certOptions (opts : Options := {}) : Options :=
  { opts with
    operator := (if opts.operator = .mcCallum then .mcCallum else .collins)
    maxDegree := some (replayDetSize / 2)
    certified := true }

/-- Dense views of a family in `k + 1` variables, with the main variable moved to coordinate
`0`, as in `projection`. -/
def views (k : Nat) (family : List KPoly) : List (DensePoly (Poly k)) :=
  family.map fun f =>
    MvPoly.toUnivariate 0 Mono.lex
      (MvPoly.rename Mono.lex (Hex.Coverings.Cert.toFront k)
        (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))

/-- A nonzero integer constant, as a kernel list. -/
def isUnitK : KPoly → Bool
  | [(e, _)] => e.all (· == 0)
  | _ => false

/-- The resultant arguments of McCallum's projection of the views `vs`: `(f, f′)` for each
member of degree at least two, and each pair `(f, g)` in list order. -/
def mcArgs {k : Nat} (vs : List (DensePoly (Poly k))) :
    List (DensePoly (Poly k) × DensePoly (Poly k)) :=
  vs.filterMap (fun v => if 2 ≤ v.natDegree then some (v, v.derivative) else none) ++
    vs.zipIdx.flatMap fun (v, i) => (vs.drop (i + 1)).map (v, ·)

/-- McCallum's projection of a family in `k + 1` variables, as kernel lists in `k` variables, or
`none` unless the family is a basis that a McCallum certificate accepts. Every member must have
positive degree in the main variable and a nonzero integer constant coefficient, which makes it
primitive and never nullified; every resultant `Res(f, f′)` of a member of degree at least two,
and `Res(f, g)` of every pair of members, must be nonzero. The members are the nonzero
coefficients of each member and these resultants, each computed once. The checks apply at every
level, including over `ℝ⁰` (`k = 0`), where the members are integer constants. -/
def mcProjection (k : Nat) (family : List KPoly) : Option (List KPoly) :=
  let vs := views k family
  let cs := vs.map fun v =>
    (List.range (v.natDegree + 1)).map fun j => MvPoly.Kernel.toList (v.coeff j)
  if !(vs.zip cs).all (fun (v, c) => 0 < v.natDegree && c.any isUnitK) then none else
  let res (f g : DensePoly (Poly k)) : KPoly := MvPoly.Kernel.toList
    (DensePoly.Subresultant.pscWith Hex.Coverings.Poly.detSquare f.natDegree g.natDegree 0 f g)
  -- Stop at the first vanishing resultant.
  let nonzero (fg : DensePoly (Poly k) × DensePoly (Poly k)) : Option KPoly :=
    let r := res fg.1 fg.2
    if r.isEmpty then none else some r
  ((mcArgs vs).mapM nonzero).map fun rs => ((cs.flatten.filter (!·.isEmpty)) ++ rs).eraseDups

/-- The projection of a cover's family under `op`, each member a product of path factors. -/
def projOK (op : Operator) (path : Path) (k : Nat) (fam : List KPoly) (proj : List Prod) : Bool :=
  match op with
  | .collins =>
    let qs := projection k fam
    qs.length == proj.length && (qs.zip proj).all fun (q, pr) => pr.check path k q
  | .mcCallum => match mcProjection k fam with
    | some qs => qs.length == proj.length && (qs.zip proj).all fun (q, pr) => pr.check path k q
    | none => false
  | .lazard => false

/-- Number of coordinates of the matrix. -/
def Statement.arity (S : Statement) : Nat := S.n + S.qs.length

mutual
/-- Check a child of a covering of level `k + 1` with family `fam` and
checked chain points `pts`, returning its value. -/
def checkNode (S : Statement) : Nat → Path → Nat → List KPoly →
    List (Boundary × Counts) → Option Hex.Coverings.LiteralSample → Option Link → Node →
    Option Bool
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, path, k, fam, pts, parent, link, node => do
    let (cell, members, point) := node.head
    let cs ← point.counts
    let path' := path ++ [{ cell, family := fam, members }]
    guard (point.sample.coords.length == k + 1 && members.all (· < fam.length) &&
      cell.bounds.all members.contains && linked parent point.sample link &&
      cell.mem cs (k + 1) fam &&
      checkSector cs (k + 1) fam pts members cell &&
      (S.operator != .mcCallum || members == List.range fam.length))
    let value ← match node with
      | .leaf _ _ _ atoms value _ => do
        guard (k + 1 ≥ S.n && evalAt S.arity S.φ path' (k + 1) point.sample atoms == some value)
        pure value
      | .split _ _ _ cover _ => do
        guard (k + 2 ≤ S.arity)
        checkCover S fuel path' (k + 1) (some point.sample) cover
    if k + 1 == S.n then
      guard (evalAt S.n S.ψ path' S.n point.sample (node.answer.map some) == some value)
    return value

/-- Check a covering of level `k + 1` over a path of length `k`, returning
the fold of its children's values (`true` at free coordinates). Points are
linked to `parent`, not checked against `path`: the result is meaningful only
when `parent` is `none` at the root and otherwise a sample whose point lies
in `path` (`HexCADTheory.ParentOK`), as `checkQE` and `checkNode` ensure. -/
def checkCover (S : Statement) : Nat → Path → Nat → Option Hex.Coverings.LiteralSample →
    Cover → Option Bool
  | 0, _, _, _, _ => none
  | fuel + 1, path, k, parent, .mk fam proj chain chainLinks children childLinks assign => do
    let cl ← linksFor parent chain.length chainLinks
    let nl ← linksFor parent children.length childLinks
    guard (path.length == k && detBounded k fam &&
      fam.all (fun f => f.all fun t => t.1.length == k + 1) &&
      projOK S.operator path k fam proj)
    let pts ← chain.mapM fun b => b.point.counts.map (b, ·)
    guard ((pts.zip cl).all (fun ((b, cs), l) => b.point.sample.coords.length == k + 1 &&
        linked parent b.point.sample l &&
        !b.aliases.isEmpty && b.aliases.all fun (m, a) => isRootOf cs (k + 1) fam m a) &&
      (pts.zip (pts.drop 1)).all fun ((b, _), (_, cs')) => match b.aliases.head? with
        | some bd => aboveLo cs' (k + 1) fam (some bd)
        | none => false)
    let vs ← (children.zip nl).mapM fun (c, l) => checkNode S fuel path k fam pts parent l c
    let covered := assign.length == 2 * pts.length + 1 &&
      assign.zipIdx.all fun (c, i) => match children[c]? with
        | some child => contains (k + 1) fam pts i child.head.1
        | none => false
    if k < S.n then
      guard covered
      return true
    match S.qs[k - S.n]? with
    | some .existsReal =>
      if vs.any id then return true
      else do guard covered; return false
    | some .forallReal =>
      if vs.all id then do guard covered; return true
      else return false
    | none => none
end

/-- A quantifier-elimination certificate: a covering of `x₀` over `ℝ⁰`. -/
abbrev QECert := Cover

/-- Check a certificate for `Q y. φ (x, y) ↔ ψ x`. A closed matrix is
evaluated from its constant atoms and the certificate is ignored. -/
def checkQE (S : Statement) (cert : QECert) : Bool :=
  decide (S.φ.Valid S.arity) && decide (S.ψ.Valid S.n) && S.operator != .lazard &&
  if S.arity == 0 then
    closedValue S.φ == closedValue S.ψ && (closedValue S.φ).isSome
  else match checkCover S (2 * S.arity + 2) [] 0 none cert with
    | some v => S.n != 0 || closedValue S.ψ == some v
    | none => false

/-! # Export -/

open Hex.Coverings in
/-- The primitive generator of an exported sample; `none` for a rational sample, whose
literal sample is `θ = 0` (`exportSample`). -/
def generatorOf (s : Array RAN) : Option AlgebraicNumber :=
  match s.mapM RealAlgebraicNumber.toRat? with
  | some _ => none
  | none => some (presentation (s.map RealAlgebraicNumber.toAlgebraic)).generator

open Hex.Coverings in
/-- A link from the exported sample `P` of `s` to the exported sample `C` of `t`, which
extends `s`. -/
def linkOf (s t : Array RAN) (P C : LiteralSample) : Option Link := do
  let (r, e) ← match generatorOf s, generatorOf t with
    | none, _ => pure ((0 : ZPoly), (1 : Int))
    | some γp, some γc => do
      let q ← QAdjoin.ofAlgebraic? γc γp
      let (r, d) := clearRat (show PolyQuot γc.p γc.x from q).coeffs
      pure (r, (d : Int))
    | some _, none => none
  let w0 (F : ZPoly) : Option SignWitness := do
    let w ← valueWitness C F
    if w.sign == 0 then some w else none
  let w1 (F : ZPoly) : Option SignWitness := do
    let w ← valueWitness C F
    if w.sign == 1 then some w else none
  let (la, ld) := dyadicFrac P.lo
  let (ha, hd) := dyadicFrac P.hi
  let E := LiteralSample.constZ e
  let root ← w0 (homEval P.m r e)
  let loSide ← w1 (ld * r - la * E)
  let hiSide ← w1 (ha * E - hd * r)
  let coords ← (P.coords.zip C.coords).mapM fun ((ap, dp), (ac, dc)) =>
    w0 (LiteralSample.constZ ((dp : Int) * e ^ (ap.size - 1)) * ac -
      LiteralSample.constZ dc * homEval ap r e)
  return { r, e, root, loSide, hiSide, coords }

open Hex.Coverings in
/-- Export the covering of the stack over `s`, whose children in the
decomposition are `ts`. A partial-mode stack that stopped at a deciding cell
exports only that cell, with the chain points that bound it and no
assignment. -/
def exportCover {N n : Nat} (P : Problem N) (ψ : QF n) (budget : Coverings.Budget) :
    Nat → Array RAN → Option LiteralSample → List (LevelInfo N) → Array Tree → Option Cover
  | 0, _, _, _, _ => none
  | fuel + 1, s, parent, path, ts => do
    let k := s.size
    let fam := P.projection.level k
    -- Replay recomputes this projection with the Laplace determinant.
    guard (budget.detSizeOk k fam)
    let famK := fam.map (toK (k + 1))
    guard (detBounded k famK)
    let members := List.range fam.length
    let roots := fam.map fun p => ((rootsOver s p).toList.mergeSort fun a b => decide (a ≤ b)).toArray
    let aliasesAt (b : RAN) : List (Nat × Nat) :=
      (roots.zipIdx).filterMap fun (rs, i) => (rs.findIdx? (· == b)).map (i, ·)
    let es := (stackOf s fam.toArray).roots
    let full := ts.size = 2 * es.size + 1
    let ts := if full then ts else ts.extract (ts.size - 1) ts.size
    -- Chain positions of the roots that the exported cells need.
    let used : List Nat := if full then List.range es.size else
      (ts.toList.flatMap fun t => let i := t.index
        if i % 2 = 1 then [i / 2] else (if i = 0 then [] else [i / 2 - 1]) ++
          (if i / 2 < es.size then [i / 2] else []))
    -- Points below the root are linked to the parent's, so only this level needs facts.
    let reqs : List (Nat × Poly N) := fam.map (k + 1, ·)
    let link (t : Array RAN) (C : LiteralSample) : Option (List Link) :=
      match parent with
      | none => some []
      | some Ps => (linkOf s t Ps C).map ([·])
    let chainPts ← used.mapM fun i => do
      let b := es[i]!
      let point ← pointOf (s.push b) reqs budget
      return ({ aliases := aliasesAt b, point : Boundary }, ← link (s.push b) point.sample)
    let chain := chainPts.map (·.1)
    let chainLinks := chainPts.flatMap (·.2)
    let qs ← if P.projection.operator = .mcCallum then mcProjection k famK
      else some (projection k famK)
    let proj ← qs.mapM (prodOf path k)
    let alias? (i : Nat) : Option (Option (Nat × Nat)) :=
      if i < es.size then (aliasesAt es[i]!).head?.map some else some none
    let nodesL ← ts.toList.mapM fun t => do
      let i := t.index
      let cell ← if i % 2 = 1 then do
          let (m, a) ← (aliasesAt es[i / 2]!).head?
          pure (Cell.root m a)
        else do
          let lo ← if i = 0 then pure none else alias? (i / 2 - 1)
          let hi ← alias? (i / 2)
          pure (Cell.sector lo hi)
      let t' := s.push t.sample
      let point ← pointOf t' reqs budget
      let l ← link t' point.sample
      let path' := path ++ [{ cell, family := fam, members : LevelInfo N }]
      let known (l : Nat) (v : Nat) (a : KPoly) : Option (Option Known) :=
        if levelLE l a then do
          let sign ← signWitness point.sample a
          let factors ← if a.isEmpty then pure { c := 1, d := 1, factors := [] }
            else prodOf path' v a
          pure (some { sign, factors : Known })
        else pure none
      let answer ← if k + 1 = n then
          (Hex.Coverings.Kernel.atomPolys ψ.kernelBody).mapM fun a => do (← known n n a)
        else pure []
      if t.children.isEmpty && t'.size ≥ n then
        let atoms ← (Hex.Coverings.Kernel.atomPolys P.matrix.kernelBody).mapM (known (k + 1) N)
        pure (Node.leaf cell members point atoms t.truth answer, l)
      else
        let sub ← exportCover P ψ budget fuel t' (some point.sample) path' t.children
        pure (Node.split cell members point sub answer, l)
    let assign := if full then List.range ts.size else []
    return .mk famK proj chain chainLinks (nodesL.map (·.1)) (nodesL.flatMap (·.2)) assign

/-- Export a certificate for a `qe` problem lifted to `root`, with answer
`ψ`. -/
def exportCert {N n : Nat} (P : Problem N) (ψ : QF n) (root : Array Tree)
    (budget : Coverings.Budget := {}) : Option QECert :=
  if P.projection.operator = .lazard then none
  else if N = 0 then some (.mk [] [] [] [] [] [] [0])
  else exportCover P ψ budget (N + 1) #[] none [] root

/-- Eliminate the quantifiers of `φ` and export a certificate for the answer, under the
operator of `opts` when it is McCallum's and Collins' otherwise. A McCallum run whose certificate
fails to export or to check is rerun with Collins' operator. -/
def certify {n : Nat} (φ : Prenex n) (opts : Options := {})
    (budget : Coverings.Budget := {}) : Except String (Result n × Statement × QECert) := do
  let v := φ.toView
  -- The operator of the run, and its certificate if it exported and checked.
  let attempt (opts : Options) :
      Except String (Operator × Option (Result n × Statement × QECert)) := do
    let run ← qeRun n v.prefix.toArray v.matrix (certOptions opts)
    let r := run.result
    let S : Statement :=
      { n, qs := v.prefix, φ := v.matrix.kernelBody, ψ := r.formula.kernelBody
        operator := r.operator }
    return (r.operator, match exportCert run.problem r.formula run.tree budget with
      | some c => if r.operator = .collins || checkQE S c then some (r, S, c) else none
      | none => none)
  let fail := "certificate export failed (export fuel, degree or determinant budget)"
  match ← attempt opts with
  | (_, some x) => return x
  | (.collins, none) => throw fail
  | (_, none) =>
    match ← attempt { opts with operator := .collins } with
    | (_, some x) => return x
    | (_, none) => throw fail

end Hex.CAD.Cert
