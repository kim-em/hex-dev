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

`exportCert` produces a certificate from a `qe` run under Collins'
operator.
-/

namespace Hex.CAD.Cert

open Hex Hex.RealFormula Hex.Coverings.Cert

abbrev KPoly := Hex.Coverings.KPoly
abbrev Cell := Hex.Coverings.Cert.Cell

mutual
/-- A child cell of a covering. `answer` is sign evidence for the atoms of
`ψ`, used at nodes of the last free coordinate and empty elsewhere. -/
inductive Node where
  | leaf (cell : Cell) (members : List Nat) (point : Point) (atoms : List (Option Known))
      (value : Bool) (answer : List Known)
  | split (cell : Cell) (members : List Nat) (point : Point) (cover : Cover)
      (answer : List Known)

/-- A covering of one coordinate. -/
inductive Cover where
  | mk (family : List KPoly) (proj : List Prod) (chain : List Boundary)
      (children : List Node) (assign : List Nat)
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

/-- The options of a run whose decomposition is exported: Collins' operator, with projection
levels refused above the replay bound before their determinants are expanded. -/
def certOptions (opts : Options := {}) : Options :=
  { opts with operator := .collins, maxDegree := some (replayDetSize / 2) }

/-- Number of coordinates of the matrix. -/
def Statement.arity (S : Statement) : Nat := S.n + S.qs.length

mutual
/-- Check a child of a covering of level `k + 1` with family `fam` and
checked chain points `pts`, returning its value. -/
def checkNode (S : Statement) : Nat → Path → Nat → List KPoly →
    List (Boundary × Counts) → Node → Option Bool
  | 0, _, _, _, _, _ => none
  | fuel + 1, path, k, fam, pts, node => do
    let (cell, members, point) := node.head
    let cs ← point.counts
    let path' := path ++ [{ cell, family := fam, members }]
    guard (point.sample.coords.length == k + 1 && members.all (· < fam.length) &&
      cell.bounds.all members.contains && memPath cs path && cell.mem cs (k + 1) fam &&
      checkSector cs (k + 1) fam pts members cell)
    let value ← match node with
      | .leaf _ _ _ atoms value _ => do
        guard (k + 1 ≥ S.n && evalAt S.arity S.φ path' (k + 1) point.sample atoms == some value)
        pure value
      | .split _ _ _ cover _ => do
        guard (k + 2 ≤ S.arity)
        checkCover S fuel path' (k + 1) cover
    if k + 1 == S.n then
      guard (evalAt S.n S.ψ path' S.n point.sample (node.answer.map some) == some value)
    return value

/-- Check a covering of level `k + 1` over a path of length `k`, returning
the fold of its children's values (`true` at free coordinates). -/
def checkCover (S : Statement) : Nat → Path → Nat → Cover → Option Bool
  | 0, _, _, _ => none
  | fuel + 1, path, k, .mk fam proj chain children assign => do
    guard (path.length == k && detBounded k fam &&
      fam.all (fun f => f.all fun t => t.1.length == k + 1) &&
      (let qs := projection k fam
       qs.length == proj.length && (qs.zip proj).all fun (q, pr) => pr.check path k q))
    let pts ← chain.mapM fun b => b.point.counts.map (b, ·)
    guard (pts.all (fun (b, cs) => b.point.sample.coords.length == k + 1 && memPath cs path &&
        !b.aliases.isEmpty && b.aliases.all fun (m, a) => isRootOf cs (k + 1) fam m a) &&
      (pts.zip (pts.drop 1)).all fun ((b, _), (_, cs')) => match b.aliases.head? with
        | some bd => aboveLo cs' (k + 1) fam (some bd)
        | none => false)
    let vs ← children.mapM (checkNode S fuel path k fam pts)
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
  decide (S.φ.Valid S.arity) && decide (S.ψ.Valid S.n) &&
  if S.arity == 0 then
    closedValue S.φ == closedValue S.ψ && (closedValue S.φ).isSome
  else match checkCover S (2 * S.arity + 2) [] 0 cert with
    | some v => S.n != 0 || closedValue S.ψ == some v
    | none => false

/-! # Export -/

open Hex.Coverings in
/-- Export the covering of the stack over `s`, whose children in the
decomposition are `ts`. A partial-mode stack that stopped at a deciding cell
exports only that cell, with the chain points that bound it and no
assignment. -/
def exportCover {N n : Nat} (P : Problem N) (ψ : QF n) (budget : Coverings.Budget) :
    Nat → Array RAN → List (LevelInfo N) → Array Tree → Option Cover
  | 0, _, _, _ => none
  | fuel + 1, s, path, ts => do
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
    let reqs : List (Nat × Poly N) :=
      (path.zipIdx 1).flatMap (fun (l, j) => l.cell.bounds.filterMap fun m => (l.family[m]?).map (j, ·))
        ++ fam.map (k + 1, ·)
    let chain ← used.mapM fun i => do
      let b := es[i]!
      return { aliases := aliasesAt b, point := ← pointOf (s.push b) reqs budget }
    let proj ← (projection k famK).mapM (prodOf path k)
    let alias? (i : Nat) : Option (Option (Nat × Nat)) :=
      if i < es.size then (aliasesAt es[i]!).head?.map some else some none
    let nodes ← ts.toList.mapM fun t => do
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
        pure (Node.leaf cell members point atoms t.truth answer)
      else
        let sub ← exportCover P ψ budget fuel t' path' t.children
        pure (Node.split cell members point sub answer)
    let assign := if full then List.range ts.size else []
    return .mk famK proj chain nodes assign

/-- Export a certificate for a `qe` problem lifted to `root`, with answer
`ψ`. -/
def exportCert {N n : Nat} (P : Problem N) (ψ : QF n) (root : Array Tree)
    (budget : Coverings.Budget := {}) : Option QECert :=
  if N = 0 then some (.mk [] [] [] [] [0])
  else exportCover P ψ budget (N + 1) #[] [] root

/-- Eliminate the quantifiers of `φ` under Collins' operator and export a
certificate for the answer. -/
def certify {n : Nat} (φ : Prenex n) (opts : Options := {})
    (budget : Coverings.Budget := {}) : Except String (Result n × Statement × QECert) := do
  let v := φ.toView
  let run ← qeRun n v.prefix.toArray v.matrix (certOptions opts)
  let r := run.result
  let S : Statement := { n, qs := v.prefix, φ := v.matrix.kernelBody, ψ := r.formula.kernelBody }
  match exportCert run.problem r.formula run.tree budget with
  | some c => return (r, S, c)
  | none => throw "certificate export failed (export fuel, degree or determinant budget)"

end Hex.CAD.Cert
