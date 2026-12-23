/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCAD.QE
public import HexCoverings.Resultant
public import HexCoverings.McCallum
public import HexCoverings.RefuteExport

@[expose] public section

/-!
Quantifier-elimination certificates: decomposition trees over root-index
cells, checked against the answer.

A certificate for `Q y. φ (x, y) ↔ ψ x`, with `n` free coordinates and the
quantifiers `qs` of coordinates `n, …, N - 1`, is a tree of coverings in the
format of `HexCoverings`' refutation certificates (`Hex.Coverings.Cert`):
each `Cover` of coordinate `x_k` stores the level's family, a product
identity for every member of its projection under `Statement.operator`
(none at a Collins root, whose projection is not replayed), a chain of
boundary points with root-count facts, and children over root-index cells,
with an assignment to the cells of the chain where coverage is required.
Two things change.

* A leaf carries a truth value and optional signs at its point for the atoms of the matrix, each of
  level at most the leaf's and, unless the atom's kernel list is empty, factored over the path; the
  value must follow from them by Kleene evaluation. A full sample is a leaf of level `N`; in partial
  mode a leaf of lower level is a truncated cell.
* A cover of a bound coordinate folds its children's values: `∃` is true
  when some child is, `∀` when all are. A child cell is valid at its point,
  hence nonempty over every point of the base, so a witnessing child (a true
  child under `∃`, a false one under `∀`) fixes the value without the other
  cells; otherwise, and always at free coordinates, the children must cover
  every cell of the chain.

Every node of level `n` (a cell of the last free coordinate) also carries sign evidence for the
atoms of `ψ`, factored over the path unless the atom's kernel list is empty, which must evaluate `ψ`
to the node's value. With no free coordinates, the closed answer is compared with the root's fold
instead, or, at arity zero, the two constant formulas are compared directly.
`HexCADTheory.checkQE_sound` proves that an accepted certificate gives `∀ x, (Q y. φ (x, y)) ↔ ψ x`.

Under McCallum's operator (`Statement.operator`) each cover checks
McCallum's projection of its family instead (`mcProjection`): the family must
be a squarefree basis, with primitivity certified one base variable at a time
(`primIn`), and every child is a cell of the whole family's stack. Under
Lazard's operator each cover checks Lazard's projection (`lzProjection`), and
replays the Lazard evaluation of every member whose fibre entry has nonempty
exponents (the exporter's choice for the members nullified over the parent
sample): the cover's root counts are read for the evaluation. Below the root,
both operators need evidence that every member's fibre over the parent sample
is not identically zero (`fibreFamily`). `checkQE` accepts certificates under
every operator. The `cad` tactic certifies under Lazard's operator by default and falls back to
Collins' (`proveM`).

`exportCert` produces a certificate from a `qe` run under any operator.
-/

namespace Hex.CAD.Cert

open Hex Hex.RealFormula Hex.Coverings.Cert

/-- A cell of a cover (`Hex.Coverings.Cert.Cell`): a root indexed within a family member, or an
open sector with optional root-index endpoints, an absent endpoint denoting an unbounded side. -/
abbrev Cell := Hex.Coverings.Cert.Cell

open Hex.Coverings in
/-- Evidence that the first coordinates of a child sample `C` are the coordinates of the parent
sample `P`: `θ_P = r(θ_C) / e`, because `r(θ_C) / e` is a root of `m_P` in `P`'s isolating
interval, and each parent coordinate `a(θ_P) / d` equals the child's. Each identity is a sign
witness at `C`. -/
structure Link where
  /-- The numerator polynomial: the parent's generator is `r(θ_C) / e`. -/
  r : ZPoly
  /-- The positive denominator of the parent's generator. -/
  e : Int
  /-- `m_P(r / e)`, cleared by `e ^ deg m_P`, vanishes at `θ_C`. -/
  root : SignWitness
  /-- Witness that `r(θ_C) / e` is strictly above `P.lo`. -/
  loSide : SignWitness
  /-- Witness that `r(θ_C) / e` is strictly below `P.hi`. -/
  hiSide : SignWitness
  /-- One vanishing identity per parent coordinate. -/
  coords : List SignWitness

open Hex.Coverings in
/-- Homogeneous Horner steps for the coefficients of `p` below `j`, from the top down:
`acc · r + p_{j-1} · E`, with `E` multiplied by `e` at each step. -/
def homEval.go (p r : ZPoly) (e : Int) : Nat → ZPoly → Int → ZPoly
  | 0, acc, _ => acc
  | j + 1, acc, E => go p r e j (acc * r + LiteralSample.constZ (p.coeff j * E)) (E * e)

open Hex.Coverings in
/-- `e ^ deg p · p(r / e)`, by homogeneous Horner evaluation: one product by `r` per
coefficient. -/
def homEval (p r : ZPoly) (e : Int) : ZPoly :=
  homEval.go p r e p.size 0 1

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

open Hex.Coverings in
/-- Evidence, at the parent sample of a McCallum or Lazard cover, for the fibre of one member: a
nonzero coefficient of the member, or, under Lazard's operator for an entry with nonempty
exponents, of the Lazard replay of those exponents (`lazardOf`). The exporter gives nonempty
exponents exactly for the members nullified over the parent sample; the checker also accepts an
all-zero list of length `k` whose witness checks. -/
structure Fibre where
  /-- Empty to use the original member's fibre; otherwise one exponent per base coordinate, the
  power of `x_j - s_j` removed there, requesting Lazard replay. With `zeros` and `nonzero` it
  certifies the exponents. The exporter leaves it empty when the original fibre is nonzero. -/
  exps : List Nat := []
  /-- Sign-zero witnesses at the parent sample for the coefficients of the lower-order divided
  derivatives (`lazardSteps`). -/
  zeros : List SignWitness := []
  /-- The coefficient of `x_k ^ deg` of the fibre's polynomial is nonzero at the parent
  sample. -/
  deg : Nat
  /-- The witness that the coefficient of `x_k ^ deg` is nonzero at the parent sample. -/
  nonzero : SignWitness

mutual
/-- A child cell of a covering. `answer` is sign evidence for the atoms of
`ψ`, used at nodes of the last free coordinate; the exporter leaves it empty
elsewhere, where the checker ignores it. -/
inductive Node where
  /-- A leaf: its cell, subfamily and point, optional sign evidence for the matrix atoms, and
  the value that evidence must give by Kleene evaluation. -/
  | leaf (cell : Cell) (members : List Nat) (point : Point) (atoms : List (Option Known))
      (value : Bool) (answer : List Known)
  /-- An inner node: its cell, subfamily and point, and the covering of the next coordinate over
  it, from which its value is folded (the placeholder `true` when that coordinate is free). -/
  | split (cell : Cell) (members : List Nat) (point : Point) (cover : Cover)
      (answer : List Known)

/-- A covering of one coordinate. Below the root, `chainLinks` and
`childLinks` link the chain's and the children's points to the parent's. Under
McCallum's and Lazard's operators, `fibres` holds one entry per member below the root, showing
that its fibre over the parent sample (under Lazard's operator, for an entry with nonempty
exponents, its Lazard replay) is not identically zero; it is empty otherwise. -/
inductive Cover where
  /-- A covering: the family, its projection's product identities, the chain of boundary points
  and their links, the children and their links, `assign[i]` naming the child that covers chain
  cell `i` when coverage is required, the fibre evidence and the resultant certificates. -/
  | mk (family : List KPoly) (proj : List Prod) (chain : List Boundary)
      (chainLinks : List Link) (children : List Node) (childLinks : List Link)
      (assign : List Nat) (fibres : List Fibre) (resCerts : ResCerts)
end

/-- The cell, subfamily and point of a child. -/
def Node.head : Node → Cell × List Nat × Point
  | .leaf c m p _ _ _ | .split c m p _ _ => (c, m, p)

/-- The sign evidence for the answer's atoms. -/
def Node.answer : Node → List Known
  | .leaf _ _ _ _ _ a | .split _ _ _ _ a => a

/-- Kleene value of a formula of arity `v` at a sample from optional atom
signs, each of level at most `l`, checked at the sample and, unless the atom's kernel list is
empty, factored over the path; `none` if any evidence fails or the value is undetermined. -/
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
  /-- The number of free coordinates. -/
  n : Nat
  /-- The quantifiers of the coordinates `n, …`, outermost first. -/
  qs : List Quantifier
  /-- The matrix, over the free and the quantified coordinates. -/
  φ : Kernel.Body
  /-- The answer, over the free coordinates. -/
  ψ : Kernel.Body
  /-- The projection operator of the certificate's covers. -/
  operator : Operator := .collins

/-- The options of a run whose decomposition is exported: the producer's McCallum and Lazard
primitivity checks of each projected level (every level above the first) are certified with
coefficient-degree bound `replayDetSize / 2` in each base variable, so that such a level whose
members `primIn` would not accept is refused. -/
def certOptions (opts : Options := {}) : Options :=
  { opts with certified := some (replayDetSize / 2) }

/-- The divided derivative `(1 / u!) ∂^u g / ∂x_j^u`: a term with coefficient `c` and exponent
`e ≥ u` in `x_j` becomes one with coefficient `c · binom(e, u)` and exponent `e - u`. -/
def divDerivK (j u : Nat) (g : KPoly) : KPoly :=
  g.filterMap fun (e, c) =>
    let ej := e.getD j 0
    if ej < u then none else some (e.set j (ej - u), c * (Hex.Nat.binom ej u : Int))

/-- The coefficients of `g` as a polynomial in the coordinates after `x_j`, each a kernel list
in `x_0, …, x_j`. -/
def coeffsAfter (j : Nat) (g : KPoly) : List KPoly :=
  (g.map (·.1.drop (j + 1))).eraseDups.map fun τ =>
    g.filterMap fun (e, c) => if e.drop (j + 1) == τ then some (e.take (j + 1), c) else none

/-- The divided derivative of `f` of orders `exps` in `x_0, x_1, …`, and the coefficients that
must vanish at the base sample for `exps` to be the exponents of its Lazard evaluation: those of
the derivative of each order below `exps[j]` in `x_j`, after the derivatives in `x_0, …,
x_{j-1}`. Differentiation in `x_j` commutes with substituting the earlier coordinates, so the
Lazard evaluation is this derivative's specialization when it does not vanish identically. -/
def lazardSteps (f : KPoly) (exps : List Nat) : KPoly × List KPoly :=
  exps.zipIdx.foldl (fun (g, obls) (v, j) =>
    (divDerivK j v g, obls ++ (List.range v).flatMap fun u => coeffsAfter j (divDerivK j u g)))
    (f, [])

open Hex.Coverings in
/-- The coefficient of `x_k ^ e.deg` of `g` is nonzero at the sample `P`. The coefficient is read
off the kernel list (`bucket`) and canonicalized (merging equal monomials, dropping zero terms
and ordering), so a noncanonical `g` gives the same list as its dense view. -/
def nonzeroAt (P : LiteralSample) (k : Nat) (g : KPoly) (e : Fibre) : Bool :=
  P.checkSign (MvPoly.Kernel.normalize (bucket k e.deg g)) e.nonzero && e.nonzero.sign != 0

open Hex.Coverings in
/-- The polynomial of the member `f` of a Lazard cover in `k + 1` variables whose specialization
at the parent sample `P` is its fibre: `f` itself when `e.exps` is empty, and otherwise the
divided derivative of orders `e.exps`, whose specialization is `f`'s Lazard evaluation; `none`
unless every witness checks. Each exponent is at most `f`'s degree in its coordinate, which
bounds the replay. The lower-order vanishing witnesses and the final nonzero witness together
establish the exponents. -/
def lazardOf (P : LiteralSample) (k : Nat) (f : KPoly) (e : Fibre) : Option KPoly :=
  if e.exps.isEmpty then (if e.zeros.isEmpty && nonzeroAt P k f e then some f else none) else
  if !(e.exps.length == k && e.exps.zipIdx.all fun (v, j) => v ≤ degIn j f) then none else
  let (g, obls) := lazardSteps f e.exps
  if obls.length == e.zeros.length &&
      (obls.zip e.zeros).all (fun (q, w) => P.checkSign q w && w.sign == 0) &&
      nonzeroAt P k g e then some g
  else none

open Hex.Coverings in
/-- The family whose root counts a cover's points certify. Below the root, McCallum's and
Lazard's operators need one entry of `fs` per member, showing that its fibre over the parent
sample `P` is not identically zero: McCallum's for the member itself; Lazard's for the member
when the entry's exponents are empty, and otherwise for the Lazard replay of those exponents,
which replaces it (`lazardOf`). McCallum's
projection contains every coefficient, which has constant order on the base cell, so a member
whose fibre is nonzero at the sample is not nullified anywhere on the cell. -/
def fibreFamily (op : Operator) (parent : Option LiteralSample) (k : Nat) (fam : List KPoly)
    (fs : List Fibre) : Option (List KPoly) :=
  match parent, op with
  | some P, .mcCallum =>
    if fs.length == fam.length && (fam.zip fs).all (fun (f, e) =>
      e.exps.isEmpty && e.zeros.isEmpty && nonzeroAt P k f e) then some fam else none
  | some P, .lazard =>
    if fs.length == fam.length then (fam.zip fs).mapM fun (f, e) => lazardOf P k f e else none
  | _, _ => if fs.isEmpty then some fam else none

/-- The projection of a cover's family under `op`, each member a product of path factors.
Collins' projection is not checked over `ℝ⁰` (`k = 0`), where every polynomial is
sign-invariant. -/
def projOK (op : Operator) (path : Path) (k : Nat) (fam : List KPoly) (proj : List Prod)
    (rc : ResCerts := {}) : Bool :=
  match op with
  | .collins => k == 0 ||
    (let qs := projection k fam
     qs.length == proj.length && (qs.zip proj).all fun (q, pr) => pr.check path k q)
  | .mcCallum => match mcProjection k fam rc with
    | some qs => qs.length == proj.length && (qs.zip proj).all fun (q, pr) => pr.check path k q
    | none => false
  | .lazard => match lzProjection k fam rc with
    | some qs => qs.length == proj.length && (qs.zip proj).all fun (q, pr) => pr.check path k q
    | none => false

/-- Number of coordinates of the matrix. -/
def Statement.arity (S : Statement) : Nat := S.n + S.qs.length

mutual
/-- Check a child of a covering of level `k + 1` with family `fam` and
checked chain points `pts`, returning its value. Root counts are read for `famL`, the family
with the Lazard replays of the fibre entries with nonempty exponents in place of their members
(`fibreFamily`). -/
def checkNode (S : Statement) : Nat → Path → Nat → List KPoly → List KPoly →
    List (Boundary × Counts) → Option Hex.Coverings.LiteralSample → Option Link → Node →
    Option Bool
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, path, k, fam, famL, pts, parent, link, node => do
    let (cell, members, point) := node.head
    let cs ← point.counts
    let path' := path ++ [{ cell, family := fam, members }]
    guard (point.sample.coords.length == k + 1 && members.all (· < fam.length) &&
      cell.bounds.all members.contains && linked parent point.sample link &&
      cell.mem cs (k + 1) famL &&
      checkSector cs (k + 1) famL pts members cell &&
      (S.operator == .collins || members == List.range fam.length))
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
linked to `parent`, not checked against `path`, which supplies the factors of
the projection and answer witnesses: the result is meaningful only when
`parent` is `none` at the root and otherwise a sample whose point lies in the
cells of the path read for the families whose root counts the earlier covers
checked (`fibreFamily`; `HexCADTheory.ParentOK` of the semantic path), as
`checkQE` and `checkNode` ensure. -/
def checkCover (S : Statement) : Nat → Path → Nat → Option Hex.Coverings.LiteralSample →
    Cover → Option Bool
  | 0, _, _, _, _ => none
  | fuel + 1, path, k, parent,
      .mk fam proj chain chainLinks children childLinks assign fibres rc => do
    let cl ← linksFor parent chain.length chainLinks
    let nl ← linksFor parent children.length childLinks
    guard (path.length == k &&
      fam.all (fun f => f.all fun t => t.1.length == k + 1) &&
      projOK S.operator path k fam proj rc)
    let famL ← fibreFamily S.operator parent k fam fibres
    let pts ← chain.mapM fun b => b.point.counts.map (b, ·)
    guard ((pts.zip cl).all (fun ((b, cs), l) => b.point.sample.coords.length == k + 1 &&
        linked parent b.point.sample l &&
        !b.aliases.isEmpty && b.aliases.all fun (m, a) => isRootOf cs (k + 1) famL m a) &&
      (pts.zip (pts.drop 1)).all fun ((b, _), (_, cs')) => match b.aliases.head? with
        | some bd => aboveLo cs' (k + 1) famL (some bd)
        | none => false)
    let vs ← (children.zip nl).mapM fun (c, l) =>
      checkNode S fuel path k fam famL pts parent l c
    let covered := assign.length == 2 * pts.length + 1 &&
      assign.zipIdx.all fun (c, i) => match children[c]? with
        | some child => contains (k + 1) famL pts i child.head.1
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

/-- Check a certificate for `Q y. φ (x, y) ↔ ψ x` under any operator, by replaying it; its
soundness is `HexCADTheory.checkQE_sound`. A matrix of arity zero is evaluated from its
constant atoms and the certificate is ignored. -/
def checkQE (S : Statement) (cert : QECert) : Bool :=
  decide (S.φ.Valid S.arity) && decide (S.ψ.Valid S.n) &&
  if S.arity == 0 then
    closedValue S.φ == closedValue S.ψ && (closedValue S.φ).isSome
  else match checkCover S (2 * S.arity + 2) [] 0 none cert with
    | some v => S.n != 0 || closedValue S.ψ == some v
    | none => false

/-! # Native pre-check

`checkQEM` is a ticked copy of `checkQE`, for the `cad` tactic's native pre-check. With
`tick = pure ()` in `Id` it is `checkQE` (`checkQEM_id`). A certificate is quoted only once
`checkQEM` accepts it, and the kernel then evaluates `checkQE` itself. A rejection reports a
failed native check; a wrong-answer diagnosis rests on native acceptance of a certificate of the
run's own answer and a free sample where the two answers differ. The tactic emits no kernel proof
for either outcome. -/

/-- `projOK`, running `tick` through the projection and before each product check. -/
def projOKM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (op : Operator) (path : Path) (k : Nat)
    (fam : List KPoly) (proj : List Prod) (rc : ResCerts := {}) : m Bool := do
  if op == .collins && k == 0 then return true
  let qs? ← match op with
    | .collins => some <$> Hex.Coverings.Cert.projectionM tick k fam
    | .mcCallum => mcProjectionM tick k fam rc
    | .lazard => lzProjectionM tick k fam rc
  let some qs := qs? | return false
  if qs.length != proj.length then return false
  (qs.zip proj).allM fun (q, pr) => do tick; pure (pr.check path k q)

mutual
/-- `checkNode`, running `tick` at every node and through `checkCoverM`. -/
def checkNodeM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (S : Statement) :
    Nat → Path → Nat → List KPoly → List KPoly → List (Boundary × Counts) →
    Option Hex.Coverings.LiteralSample → Option Link → Node → OptionT m Bool
  | 0, _, _, _, _, _, _, _, _ => failure
  | fuel + 1, path, k, fam, famL, pts, parent, link, node => do
    tick
    let (cell, members, point) := node.head
    let cs ← liftOption point.counts
    let path' := path ++ [{ cell, family := fam, members }]
    guard (point.sample.coords.length == k + 1 && members.all (· < fam.length) &&
      cell.bounds.all members.contains && linked parent point.sample link &&
      cell.mem cs (k + 1) famL &&
      checkSector cs (k + 1) famL pts members cell &&
      (S.operator == .collins || members == List.range fam.length))
    let value ← match node with
      | .leaf _ _ _ atoms value _ => do
        guard (k + 1 ≥ S.n && evalAt S.arity S.φ path' (k + 1) point.sample atoms == some value)
        pure value
      | .split _ _ _ cover _ => do
        guard (k + 2 ≤ S.arity)
        checkCoverM tick S fuel path' (k + 1) (some point.sample) cover
    if k + 1 == S.n then
      guard (evalAt S.n S.ψ path' S.n point.sample (node.answer.map some) == some value)
    return value

/-- `checkCover`, running `tick` at every cover and chain point and through `projOKM` and
`checkNodeM`. -/
def checkCoverM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (S : Statement) :
    Nat → Path → Nat → Option Hex.Coverings.LiteralSample → Cover → OptionT m Bool
  | 0, _, _, _, _ => failure
  | fuel + 1, path, k, parent,
      .mk fam proj chain chainLinks children childLinks assign fibres rc => do
    tick
    let cl ← liftOption (linksFor parent chain.length chainLinks)
    let nl ← liftOption (linksFor parent children.length childLinks)
    guard (path.length == k && fam.all (fun f => f.all fun t => t.1.length == k + 1))
    guard (← (projOKM tick S.operator path k fam proj rc : m Bool))
    let famL ← liftOption (fibreFamily S.operator parent k fam fibres)
    let pts ← chain.mapM fun b => do
      tick
      liftOption (b.point.counts.map (b, ·))
    guard ((pts.zip cl).all (fun ((b, cs), l) => b.point.sample.coords.length == k + 1 &&
        linked parent b.point.sample l &&
        !b.aliases.isEmpty && b.aliases.all fun (i, a) => isRootOf cs (k + 1) famL i a) &&
      (pts.zip (pts.drop 1)).all fun ((b, _), (_, cs')) => match b.aliases.head? with
        | some bd => aboveLo cs' (k + 1) famL (some bd)
        | none => false)
    let vs ← (children.zip nl).mapM fun (c, l) =>
      checkNodeM tick S fuel path k fam famL pts parent l c
    let covered := assign.length == 2 * pts.length + 1 &&
      assign.zipIdx.all fun (c, i) => match children[c]? with
        | some child => contains (k + 1) famL pts i child.head.1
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
    | none => failure
end

/-- `checkQE`, running `tick` through the replay (`checkCoverM`). -/
def checkQEM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (S : Statement) (cert : QECert) :
    m Bool := do
  if !(decide (S.φ.Valid S.arity) && decide (S.ψ.Valid S.n)) then return false
  if S.arity == 0 then
    return closedValue S.φ == closedValue S.ψ && (closedValue S.φ).isSome
  match ← (checkCoverM tick S (2 * S.arity + 2) [] 0 none cert).run with
  | some v => return S.n != 0 || closedValue S.ψ == some v
  | none => return false

/-! `OptionT Id` is `Option`: the walks at `m := Id` run in `Option`'s monad. -/

private theorem optionTId_bind {α β : Type} (x : OptionT Id α) (f : α → OptionT Id β) :
    x >>= f = ((x : Option α) >>= (f · : α → Option β) : Option β) := by
  change Option α at x
  cases x <;> rfl

private theorem optionTId_liftOption {α : Type} (x : Option α) :
    (liftOption x : OptionT Id α) = x := by
  cases x <;> rfl

private theorem optionTId_guard (p : Prop) [Decidable p] :
    (guard p : OptionT Id Unit) = (guard p : Option Unit) := rfl

private theorem optionTId_pure {α : Type} (a : α) :
    (pure a : OptionT Id α) = (pure a : Option α) := rfl

private theorem optionTId_failure {α : Type} :
    (failure : OptionT Id α) = (failure : Option α) := rfl

private theorem optionTId_mapM {α β : Type} (f : α → OptionT Id β) :
    ∀ l : List α, l.mapM f = (l.mapM (m := Option) (f · : α → Option β) : Option (List β))
  | [] => rfl
  | a :: l => by
    simp only [List.mapM_cons, optionTId_bind, optionTId_pure, optionTId_mapM f l]

/-- With the no-op tick in `Id`, `projOKM` is `projOK`. -/
private theorem projOKM_id (op : Operator) (path : Path) (k : Nat) (fam : List KPoly)
    (proj : List Prod) (rc : ResCerts) :
    Id.run (projOKM (pure ()) op path k fam proj rc) = projOK op path k fam proj rc := by
  have h1 : (Operator.collins == Operator.collins) = true := rfl
  cases op with
  | collins =>
    by_cases hk : k = 0
    · subst hk
      simp [projOKM, projOK]
    · have hk' : (k == 0) = false := by simpa using hk
      simp only [projOKM, projOK, h1, hk', Bool.true_and, Bool.false_or, Bool.false_eq_true,
        ite_false, Id.run_bind, Id.run_map, Hex.Coverings.Cert.projectionM_id]
      by_cases hl : (Hex.Coverings.Cert.projection k fam).length = proj.length <;> simp [hl]
  | mcCallum =>
    have h0 : (Operator.mcCallum == Operator.collins) = false := rfl
    simp only [projOKM, projOK, h0, Bool.false_and, Bool.false_eq_true, ite_false, Id.run_bind,
      mcProjectionM_id]
    generalize mcProjection k fam rc = o
    rcases o with _ | qs
    · rfl
    · by_cases hl : qs.length = proj.length <;> simp [hl]
  | lazard =>
    have h0 : (Operator.lazard == Operator.collins) = false := rfl
    simp only [projOKM, projOK, h0, Bool.false_and, Bool.false_eq_true, ite_false, Id.run_bind,
      lzProjectionM_id]
    generalize lzProjection k fam rc = o
    rcases o with _ | qs
    · rfl
    · by_cases hl : qs.length = proj.length <;> simp [hl]

mutual
/-- With the no-op tick in `Id`, `checkNodeM` is `checkNode`. -/
private theorem checkNodeM_id (S : Statement) :
    ∀ (fuel : Nat) (path : Path) (k : Nat) (fam famL : List KPoly)
      (pts : List (Boundary × Counts)) (parent : Option Hex.Coverings.LiteralSample)
      (link : Option Link) (node : Node),
      checkNodeM (m := Id) (pure ()) S fuel path k fam famL pts parent link node =
        (checkNode S fuel path k fam famL pts parent link node : OptionT Id Bool)
  | 0, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, path, k, fam, famL, pts, parent, link, node => by
    simp only [checkNodeM, checkNode, checkCoverM_id S fuel, optionTId_bind, optionTId_liftOption,
      optionTId_guard, optionTId_pure]
    cases node <;> simp [Option.pure_def, Option.bind_some] <;> rfl

/-- With the no-op tick in `Id`, `checkCoverM` is `checkCover`. -/
private theorem checkCoverM_id (S : Statement) :
    ∀ (fuel : Nat) (path : Path) (k : Nat) (parent : Option Hex.Coverings.LiteralSample)
      (cover : Cover),
      checkCoverM (m := Id) (pure ()) S fuel path k parent cover =
        (checkCover S fuel path k parent cover : OptionT Id Bool)
  | 0, _, _, _, _ => rfl
  | fuel + 1, path, k, parent,
      .mk fam proj chain chainLinks children childLinks assign fibres rc => by
    have hp : projOKM (m := Id) (pure ()) S.operator path k fam proj rc =
        projOK S.operator path k fam proj rc := projOKM_id ..
    simp only [checkCoverM, checkCover, hp, checkNodeM_id S fuel, optionTId_bind,
      optionTId_liftOption, optionTId_guard, optionTId_pure, optionTId_failure, optionTId_mapM]
    cases (path.length == k && fam.all fun f => f.all fun t => t.1.length == k + 1) <;>
      cases projOK S.operator path k fam proj rc <;> simp [Option.pure_def] <;> rfl
end

/-- With the no-op tick in `Id`, the compiled checker `checkQEM` is the kernel checker
`checkQE`. -/
theorem checkQEM_id (S : Statement) (cert : QECert) :
    Id.run (checkQEM (pure ()) S cert) = checkQE S cert := by
  unfold checkQEM checkQE
  simp only [OptionT.run, checkCoverM_id]
  cases decide (S.φ.Valid S.arity) <;> cases decide (S.ψ.Valid S.n) <;>
    cases S.arity == 0 <;> rfl

/-! # Export -/

open Hex.Coverings in
/-- The witnesses of a link from the exported sample `P` to the exported sample `C`, given
the coordinates `r / e` of `P`'s generator in `C`'s field (`linkOfM`). -/
def linkWith (P C : LiteralSample) (r : ZPoly) (e : Int) : Option Link := do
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
/-- The coordinates `r / e` of a field element `q` of `γc`'s field, with integer polynomial `r`. -/
def coordsOf (γc : AlgebraicNumber) (q : QAdjoin γc) : ZPoly × Int :=
  let (r, d) := clearRat (show PolyQuot γc.p γc.x from q).coeffs
  (r, (d : Int))

open Hex.Coverings in
/-- The primitive generator of an exported sample, running `tick` through the primitive-element
search (`presentationM`); `none` for a rational sample, whose literal sample is `θ = 0`
(`exportSample`). -/
def generatorOfM {m : Type → Type} [Monad m] (tick : m Unit) (s : Array RAN) :
    m (Option AlgebraicNumber) :=
  match s.mapM RealAlgebraicNumber.toRat? with
  | some _ => pure none
  | none => do
    let pres ← presentationM tick (s.map RealAlgebraicNumber.toAlgebraic)
    pure (some pres.generator)

open Hex.Coverings in
/-- A link from the exported sample `P` of `s` to the exported sample `C` of `t`, which extends `s`,
running `tick` through the primitive-element searches (`generatorOfM`) and the coordinates of the
parent's generator in the child's field (`QAdjoin.ofAlgebraicM`). The child's generator is computed
only below a nonrational parent. -/
def linkOfM {m : Type → Type} [Monad m] (tick : m Unit) (s t : Array RAN)
    (P C : LiteralSample) : m (Option Link) := do
  let re : Option (ZPoly × Int) ← match ← generatorOfM tick s with
    | none => pure (some ((0 : ZPoly), (1 : Int)))
    | some γp => do
      match ← generatorOfM tick t with
      | none => pure none
      | some γc => pure ((← QAdjoin.ofAlgebraicM tick γc γp).map (coordsOf γc))
  tick
  return re.bind fun (r, e) => linkWith P C r e

open Hex.Coverings in
/-- The fibre evidence of the kernel list `f` over the parent sample `P`, with the polynomial `g`
whose specialization is the fibre (`f` itself when `exps` is empty, else its divided derivative
of orders `exps`): sign-zero witnesses for the lower-order obligations of `exps`, and the first
coefficient of `g`, in increasing degree, with a nonzero sign witness; `none` if these witnesses
cannot be produced. -/
def fibreOf (P : LiteralSample) (k : Nat) (f : KPoly) (exps : List Nat) :
    Option (Fibre × KPoly) := do
  let (g, obls) := if exps.isEmpty then (f, []) else lazardSteps f exps
  let zeros ← obls.mapM fun q => do
    let w ← signWitness P q
    if w.sign == 0 then some w else none
  let (deg, nonzero) ← (List.range (degIn k g + 1)).findSome? fun d => do
    let w ← signWitness P (MvPoly.Kernel.normalize (bucket k d g))
    if w.sign != 0 then some (d, w) else none
  return ({ exps, zeros, deg, nonzero }, g)

/-- The export error for an answer atom whose polynomial is not, up to a constant factor, a
product of the projection factors on the cell's path (or whose sign witness at the cell's sample
cannot be formed). The `cad` tactic then tries to prove the equivalence true instead, so that
both of its sides are projected. -/
def answerUnfactored : String := "the answer's atoms must be products of projection factors"

open Hex.Coverings in
/-- Export the covering of the stack over `s`, whose children in the
decomposition are `ts`, running `tick` before each sample point, projection
member and cell. A partial-mode stack that stopped at a deciding cell before its
last cell exports only that cell, with the chain points that bound it and no
assignment; one that stopped at its last cell is complete and is exported whole. The error says why
export failed, naming the export limit when one was hit. -/
def exportCoverM {m : Type → Type} [Monad m] [MonadCharge m] [Coverings.Factorizer m] (tick : m Unit) {N n : Nat} (P : Problem N)
    (ψ : QF n) (budget : Coverings.Budget) :
    Nat → Array RAN → Option LiteralSample → List (LevelInfo N) → Array Tree →
    ExceptT String m Cover
  | 0, _, _, _, _ => throw "internal error: export fuel exhausted"
  | fuel + 1, s, parent, path, ts => do
    tick
    let k := s.size
    let op := P.projection.operator
    let fam := P.projection.level k
    let famK := fam.map (toK (k + 1))
    let members := List.range fam.length
    -- Below the root, McCallum and Lazard covers show that every member's fibre is nonzero;
    -- Lazard covers replace a nullified member by its Lazard evaluation.
    let fibres : List (Fibre × Poly N × KPoly) ← Cert.needM (m := m) (match parent, op with
      | some Ps, .mcCallum | some Ps, .lazard =>
        (fam.zip famK).mapM fun (p, f) => do
          tick
          if (← specializeM tick s p).all (· == 0) then
            guard (op = .lazard)
            let (exps, gP) ← lazardExpsM tick s p
            let some (e, g) := fibreOf Ps k f exps | failure
            return (e, gP, g)
          else
            let some (e, g) := fibreOf Ps k f [] | failure
            return (e, p, g)
      | _, _ => pure [])
      "no fibre evidence for a member over the parent sample"
    let famL : List (Poly N × KPoly) :=
      if fibres.isEmpty then fam.zip famK else fibres.map (·.2)
    let fibres := fibres.map (·.1)
    let roots ← famL.mapM fun (p, _) => do
      tick
      return ((← rootsOverM tick s p).toList.mergeSort fun a b => decide (a ≤ b)).toArray
    let aliasesAt (b : RAN) : List (Nat × Nat) :=
      (roots.zipIdx).filterMap fun (rs, i) => (rs.findIdx? (· == b)).map (i, ·)
    -- The stack's roots (`stackOfM`), from the members' roots: a member's fibre
    -- (its Lazard evaluation when nullified) has the roots it contributes to the stack.
    let es := ((roots.foldl (· ++ ·) #[]).toList.mergeSort fun a b => decide (a ≤ b)).foldl
      (fun acc x => if acc.back? == some x then acc else acc.push x) #[]
    let full := ts.size = 2 * es.size + 1
    let ts := if full then ts else ts.extract (ts.size - 1) ts.size
    -- Chain positions of the roots that the exported cells need.
    let used : List Nat := if full then List.range es.size else
      (ts.toList.flatMap fun t => let i := t.index
        if i % 2 = 1 then [i / 2] else (if i = 0 then [] else [i / 2 - 1]) ++
          (if i / 2 < es.size then [i / 2] else []))
    -- Points below the root are linked to the parent's, so only this level needs facts.
    let reqs : List (Coverings.Cert.Request N) := (famL.zip roots).map fun ((p, f), rs) =>
      { level := k + 1, poly := p, key := f, roots := rs }
    let link (t : Array RAN) (C : LiteralSample) : m (Option (List Link)) :=
      match parent with
      | none => pure (some [])
      | some Ps => return (← linkOfM tick s t Ps C).map ([·])
    let chainPts ← used.mapM fun i => do
      tick
      let b := es[i]!
      let point ← Coverings.Cert.pointOfM tick (s.push b) reqs budget
      return ({ aliases := aliasesAt b, point : Boundary },
        ← Cert.need (← ExceptT.lift (link (s.push b) point.sample))
          "internal error: no link to the parent sample")
    let chain := chainPts.map (·.1)
    let chainLinks := chainPts.flatMap (·.2)
    let rc ← if op == .collins then pure {} else (resCertsM tick k famK : m _)
    let refused := "the family is not a basis that the operator's certificate accepts"
    let qs ← match op with
      | .mcCallum => Cert.need (← (mcProjectionM tick k famK rc : m _)) refused
      | .lazard => Cert.need (← (lzProjectionM tick k famK rc : m _)) refused
      | .collins => if k = 0 then pure [] else (projectionM tick k famK : m _)
    if let some e :=
        Coverings.Cert.projectionDeclineK? budget.projectionSize budget.projectionRemedy N qs then
      throw e
    let proj ← qs.mapM fun q => do
      tick
      Hex.Coverings.Cert.needM (prodOfM tick path k q)
        "a projection member is not a product of path factors"
    let alias? (i : Nat) : Option (Option (Nat × Nat)) :=
      if i < es.size then (aliasesAt es[i]!).head?.map some else some none
    let nodesL ← ts.toList.mapM fun t => do
      tick
      let i := t.index
      let cell ← Cert.need (if i % 2 = 1 then do
          let (member, a) ← (aliasesAt es[i / 2]!).head?
          pure (Cell.root member a)
        else do
          let lo ← if i = 0 then pure none else alias? (i / 2 - 1)
          let hi ← alias? (i / 2)
          pure (Cell.sector lo hi))
        "internal error: a cell endpoint outside the chain"
      let t' := s.push t.sample
      let point ← Coverings.Cert.pointOfM tick t' reqs budget
      let l ← Cert.need (← ExceptT.lift (link t' point.sample))
        "internal error: no link to the parent sample"
      let path' := path ++ [{ cell, family := fam, members, roots := roots.toArray : LevelInfo N }]
      let known (l : Nat) (v : Nat) (a : KPoly) : OptionT m (Option Known) :=
        if levelLE l a then do
          let sign ← liftOption (signWitness point.sample a)
          let factors ← if a.isEmpty then pure { c := 1, d := 1, factors := [] }
            else prodOfM tick path' v a
          pure (some { sign, factors : Known })
        else pure none
      tick
      let answer ← if k + 1 = n then
          (Hex.Coverings.Kernel.atomPolys ψ.kernelBody).mapM fun a =>
            Hex.Coverings.Cert.needM (do liftOption (← known n n a))
              answerUnfactored
        else pure []
      if t.children.isEmpty && t'.size ≥ n then
        tick
        let atoms ←
          (Hex.Coverings.Kernel.atomPolys P.matrix.kernelBody).mapM fun a =>
            Hex.Coverings.Cert.needM (known (k + 1) N a)
              "internal error: a matrix atom is not a product of path factors"
        pure (Node.leaf cell members point atoms t.truth answer, l)
      else
        let sub ← exportCoverM tick P ψ budget fuel t' (some point.sample) path' t.children
        pure (Node.split cell members point sub answer, l)
    let assign := if full then List.range ts.size else []
    return .mk famK proj chain chainLinks (nodesL.map (·.1)) (nodesL.flatMap (·.2)) assign fibres
      rc

/-- Export a certificate for a `qe` problem lifted to `root`, with answer
`ψ`, running `tick` before each sample point, projection member and cell. At
arity zero the certificate carries a fixed empty cover, which `checkQE` ignores:
it compares the constant formulas. -/
def exportCertM {m : Type → Type} [Monad m] [MonadCharge m] [Coverings.Factorizer m] (tick : m Unit) {N n : Nat} (P : Problem N)
    (ψ : QF n) (root : Array Tree) (budget : Coverings.Budget := {}) :
    ExceptT String m QECert :=
  if N = 0 then pure (.mk [] [] [] [] [] [] [0] [] {})
  else exportCoverM tick P ψ budget (N + 1) #[] none [] root

/-- Export a certificate for a `qe` problem lifted to `root`, with answer
`ψ`. -/
def exportCert {N n : Nat} (P : Problem N) (ψ : QF n) (root : Array Tree)
    (budget : Coverings.Budget := {}) : Option QECert :=
  (Id.run (exportCertM (pure ()) P ψ root budget).run).toOption

mutual
/-- Every resultant witness of a covering of level `k + 1` and of those below it has
`Kron.pointFor`'s point (`ResCerts.canonical`), running `tick` before each witness
(`ResCerts.canonicalM`). `certify` and `proveM` apply this guard before the native check and
decline a certificate that fails it; `checkQE` and `checkQEM` do not require it.
`Cover.canonical` is its run at `Id` with the no-op tick, and `Cover.canonicalEIO` its run in
`EIO`. -/
def Cover.canonicalM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) : Cover → m Bool
  | .mk _ _ _ _ children _ _ _ rc => do
    if !(← rc.canonicalM tick k) then return false
    Node.canonicalM tick k children

/-- `Cover.canonicalM` of the cover of every split among `ns`, children of a covering of level
`k + 1`. -/
def Node.canonicalM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) :
    List Node → m Bool
  | [] => pure true
  | .leaf .. :: ns => Node.canonicalM tick k ns
  | .split _ _ _ c _ :: ns => do
    if !(← c.canonicalM tick (k + 1)) then return false
    Node.canonicalM tick k ns
end

/-- `Cover.canonicalM` at `Id` with the no-op tick. -/
def Cover.canonical (k : Nat) (c : Cover) : Bool := Id.run (c.canonicalM (pure ()) k)

/-- `Cover.canonicalM` from level `0` in `EIO`, compiled in this library for the reason given
at `qeRunEIO`. -/
@[noinline] def Cover.canonicalEIO {ε : Type} (tick : EIO ε Unit) (c : Cover) : EIO ε Bool :=
  c.canonicalM tick 0

/-- Eliminate the quantifiers of `φ` and export a certificate for the answer, under the operator of
`opts`. A certificate is returned only once it passes the canonical-point guard (`Cover.canonical`)
and the native check (`checkQEM`), Collins' ones included. A McCallum or Lazard run whose
certificate fails to export, the canonical-point guard or the check is rerun with Collins' operator;
operator refusals are retried under Collins' inside the run (`qeRunM`). The export checks the
projection members it recomputes against `opts.projectionSize`, as the run does. -/
def certify {n : Nat} (φ : Prenex n) (opts : Options := {})
    (budget : Coverings.Budget := {}) : Except String (Result n × Statement × QECert) := do
  let v := φ.toView
  let budget := { budget with
    projectionSize := opts.projectionSize, projectionRemedy := opts.projectionRemedy }
  -- The operator of the run, and its certificate or the reason it failed to export or check.
  let attempt (opts : Options) :
      Except String (Operator × Except String (Result n × Statement × QECert)) := do
    let run ← qeRun n v.prefix.toArray v.matrix (certOptions opts)
    let r := run.result
    let S : Statement :=
      { n, qs := v.prefix, φ := v.matrix.kernelBody, ψ := r.formula.kernelBody
        operator := r.operator }
    return (r.operator, match Id.run (exportCertM (pure ()) run.problem r.formula run.tree
        budget).run with
      | .ok c => if !c.canonical 0 then .error nonCanonical
        else if Id.run (checkQEM (pure ()) S c) then .ok (r, S, c)
        else .error "the checker rejects the exported certificate"
      | .error e => .error e)
  let fail (e : String) := s!"certificate export failed: {e}"
  -- A thunk, so that the Collins rerun is computed only when it is needed.
  let collins (_ : Unit) : Except String (Result n × Statement × QECert) := do
    match ← attempt { opts with operator := .collins } with
    | (_, .ok x) => return x
    | (_, .error e) => throw (fail e)
  match attempt opts with
  | .ok (_, .ok x) => return x
  | .ok (.collins, .error e) => throw (fail e)
  | .ok (_, .error _) => collins ()
  | .error e => throw e

/-- Why a McCallum or Lazard run falls back to Collins' operator (`qeRunM`, `proveM`). -/
def fallbackCauses : String :=
  "a projection level is not a certified squarefree basis (or a coefficient's degree in a base \
  variable exceeds replayDetSize / 2 = " ++ toString (replayDetSize / 2) ++ "), McCallum's \
  lifting refuses a nullified factor, the answer is not definable by the projection factors, or \
  the certificate fails to export or check"

/-- The outcome of certifying a stated answer. -/
inductive Outcome where
  /-- The stated answer is wrong, by a compiled diagnosis that no proof backs: a certificate of
  the run's own answer passes the native check (`checkQEM`), which the kernel does not replay,
  and the two answers differ at a free sample. -/
  | wrong
  /-- No certificate exports, or the exported one fails the canonical-point guard; `reason` is
  the export error (an export limit, a missing link, an unfactored answer atom, …) or
  `nonCanonical`. -/
  | unexported (reason : String)
  /-- The compiled checker rejects the exported certificate. -/
  | rejected
  /-- A certificate that the checker accepts for the statement. -/
  | certified (S : Statement) (cert : QECert)

/-- Eliminate the quantifiers of `φ` under the operator of `opts` and certify that `ψ` is the
answer, running `tick` through the elimination, the export and the native check (`checkQEM`).
Agreement with the run's answer at the free samples does not decide whether `ψ` is the answer, since
the cells are sign-invariant only for the projection factors: agreement at every free sample leads
to an attempt to certify `ψ`, and a certificate that passes the check establishes the equivalence,
while an export failure or rejection leaves it unresolved. When a free cell disagrees with `ψ`, the
outcome is `wrong` only once a certificate of the run's own answer passes the native check and that
answer differs from `ψ` at the cell's sample; otherwise the export failure or rejection of that
certificate is the outcome. A McCallum or Lazard run whose certificate fails to export or to pass
the canonical-point guard or to check is rerun with Collins' operator; the run returned is the one
the outcome is about. An elimination error is not retried: `qeRunM` has already fallen back to
Collins' operator wherever another operator does not apply. The export checks the projection members
it recomputes against `opts.projectionSize`, as the run does (`projectionDeclineK?`). -/
def proveM {m : Type → Type} [Monad m] [MonadCharge m] [Coverings.Factorizer m] (tick : m Unit) {n : Nat} (φ : Prenex n) (ψ : QF n)
    (opts : Options := {}) (budget : Coverings.Budget := {}) :
    ExceptT String m (Run n × Outcome) := do
  let v := φ.toView
  let budget := { budget with
    projectionSize := opts.projectionSize, projectionRemedy := opts.projectionRemedy }
  let attempt (opts : Options) : ExceptT String m (Run n × Outcome) := do
    let run ← qeRunM tick n v.prefix.toArray v.matrix (certOptions opts)
    let S : Statement :=
      { n, qs := v.prefix, φ := v.matrix.kernelBody, ψ := ψ.kernelBody
        operator := run.result.operator }
    -- Certify `ans` as the answer, with the outcome `ok` when the certificate checks.
    let certifyAs (ans : QF n) (ok : Statement → QECert → Outcome) :
        ExceptT String m (Run n × Outcome) := do
      let S := { S with ψ := ans.kernelBody }
      match ← ExceptT.lift (exportCertM tick run.problem ans run.tree budget).run with
      | .error e => return (run, .unexported e)
      | .ok c =>
        -- Before the check, so that a wide point is never evaluated.
        if !(← ExceptT.lift (c.canonicalM tick 0)) then return (run, .unexported nonCanonical)
        tick
        return (run, if ← ExceptT.lift (checkQEM tick S c) then ok S c else .rejected)
    for c in run.cells do
      tick
      let vψ ← Coverings.holdsAtM tick c.sample ψ
      unless vψ == c.truth do
        -- A false verdict is reported only once the run's own answer is certified. That answer
        -- has value `c.truth` at every free sample (`qeRunM` checks it), so it differs from `ψ`
        -- at this one.
        return ← certifyAs run.result.formula fun _ _ => .wrong
    certifyAs ψ .certified
  if opts.operator = .collins then return ← attempt opts
  let (run, r) ← attempt opts
  match r with
  | .unexported _ | .rejected =>
    if run.result.operator = .collins then return (run, r)
    else attempt { opts with operator := .collins }
  | _ => return (run, r)

-- The specialization of `proveM` to `EIO ε` includes the ticked canonical arithmetic of
-- `Sample.evalM`, which needs more than the default compiler heartbeats.
set_option maxHeartbeats 1000000 in
/-- `proveM` in `EIO ε`, compiled in this library, for the reason given at `qeRunEIO`. -/
@[noinline] def proveEIO {ε : Type} (tick : EIO ε Unit) {n : Nat} (φ : Prenex n) (ψ : QF n)
    (opts : Options := {}) (budget : Coverings.Budget := {}) :
    EIO ε (Except String (Run n × Outcome)) :=
  (proveM tick φ ψ opts budget).run

end Hex.CAD.Cert
