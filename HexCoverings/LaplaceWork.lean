/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Covering

@[expose] public section

/-!
Compiled estimate of the Laplace expansion work that kernel replay of a certificate performs.

The kernel evaluates the reference definitions the compiled checker replaces through
`@[csimp]`, so it computes some principal subresultant coefficients and resultants with
`SubresultantMinor.det`, a first-row Laplace expansion. It does so at four sites:

* the Collins projection of a family (`Cert.projection`);
* the principal subresultant coefficients of the reducta of a pair of members (`Covering.cross`);
* a resultant of McCallum's or Lazard's projection without an accepted chain certificate
  (`Chain.resultant`, through `Chain.laplace`);
* a resultant of the primitivity check without an accepted chain certificate
  (`Hex.CAD.Cert.primIn`).

The expansion skips the minor of a zero entry: the reference product folds over its left factor,
the entry, and kernel reduction does not evaluate the minor when that factor has no terms. The
work of a matrix is therefore counted on its nonzero entries:

* `nodes`, the number of minor evaluations of the expansion, which has no memo: one for each
  path that takes, row by row from the first, a column whose entry in that row is nonzero,
  including the empty path;
* `products`, the number of monomial products of the full expansion: the sum over complete
  such paths of the product of the entries' term counts.

Both are computed by a dynamic program over the column sets such paths reach, memoized on the
set. A matrix that reaches more than `stateCap` sets saturates: its nodes and products are
recorded as `stateCap`, a lower bound on its nodes, with `saturated` set; a sum stops past
`budget` units, also with `saturated` set. The estimate computes no resultant. The kernel reduces a
recurring check once (the projection of a family that every cell of a level shares), so the
estimate counts each distinct check once, keyed on its level and polynomials; chain
certificates are taken to be those export attaches, which its checker accepts. On an exported
certificate the count is the kernel's, up to saturation. On another certificate the checker
accepts, the estimate can be off in either direction: a supplied witness that fails, or a
primitivity check that reads past the supplied witnesses, costs Laplace work the estimate does
not count, and supplied witnesses past the first nonzero primitivity resultant, which the checker
never reads, are counted (#12221).

`laplaceInfo` is the threshold of `cost` above which `nra` and `cad` report the expected kernel
work before the kernel check. The estimate never changes what is exported or checked.
-/

namespace Hex.Coverings.LaplaceWork

open Hex Hex.RealFormula

/-- Cost units above which `nra` and `cad` report the kernel's Laplace work before the kernel
check, at most about 12 s of kernel time. Kernel replay of the Collins projection of dense and
sparse bivariate families and trivariate families with 3- and 4-term coefficients, from `1` to
`126035` units (`hexcoverings_laplace_calibrate`), takes 0.35 to 0.58 ms per unit on every
family above 1000 units, and that of the families of the explicit-Collins `cad` corpus
certificates up to 1.2 ms per unit (`hexcad_laplace_census`; data of both in
`reports/data/hexcoverings-laplace-work`), so this many units is 3.5 to 12 s. -/
def laplaceInfo : Nat := 10000

/-- Cost units at which the estimate stops, recording its work so far as a lower bound: a hundred
times `laplaceInfo`, well past any kernel check that finishes. It bounds the estimate of a
family of many large matrices, such as a projected level of the kissing-number instances, to
well under a second. -/
def budget : Nat := 100 * laplaceInfo

/-- Laplace expansion work of a set of kernel determinants. -/
structure Work where
  /-- Minors evaluated, over all determinants. -/
  nodes : Nat := 0
  /-- Monomial products of the full expansions, over all determinants. -/
  products : Nat := 0
  /-- Cost units, over all determinants: the nodes of each times its size plus the cube of the
  mean term count of its nonzero entries (`ofCounts`). -/
  cost : Nat := 0
  /-- Determinants of size at least `3`. -/
  dets : Nat := 0
  /-- Size of the heaviest determinant, the one with the most nodes. -/
  size : Nat := 0
  /-- Nodes of that determinant. -/
  maxNodes : Nat := 0
  /-- Site of that determinant. -/
  site : String := ""
  /-- Some determinant reached more than `stateCap` column sets, or the estimate stopped at
  `budget`: the work is a lower bound. -/
  saturated : Bool := false
  deriving Inhabited, Repr

/-- The sum of two work records: the counters add, the heaviest determinant (the most nodes,
the left one on a tie) is kept with its size, nodes and site, and saturation propagates from
either side. -/
instance : Add Work where
  add a b :=
    let (size, maxNodes, site) :=
      if b.maxNodes > a.maxNodes then (b.size, b.maxNodes, b.site)
      else (a.size, a.maxNodes, a.site)
    { nodes := a.nodes + b.nodes, products := a.products + b.products, cost := a.cost + b.cost,
      dets := a.dets + b.dets, size, maxNodes, site, saturated := a.saturated || b.saturated }

/-- `a`, marked as a lower bound once its cost is past `budget`, and otherwise `a + b ()`. -/
def andThen (a : Work) (b : Unit → Work) : Work :=
  if a.cost > budget then { a with saturated := true } else a + b ()

/-- The sum of the work of `xs`, stopping once it is past `budget`. -/
def sum {α : Type} (xs : List α) (f : α → Work) : Work :=
  xs.foldl (fun w x => andThen w fun _ => f x) {}

/-- Largest number of column sets the dynamic program of one matrix visits. A matrix that
reaches more evaluates at least this many minors in the kernel, so its cost is at least
`stateCap` times its size, above `laplaceInfo`; the cap keeps the estimate of a family of large
dense matrices to milliseconds per matrix. -/
def stateCap : Nat := 20000

/-- Nodes and monomial products below the column set `S` of a matrix of term counts `t`
(`0` for a zero entry), memoized on `S` in `memo`; `none` once more than `stateCap` sets have
been visited. -/
partial def visit (t : Array (Array Nat)) (n : Nat) (S : Nat) (r : Nat) :
    StateM (Std.HashMap Nat (Nat × Nat)) (Option (Nat × Nat)) := do
  if r == n then return some (1, 1)
  if let some v := (← get)[S]? then return some v
  if (← get).size ≥ stateCap then return none
  let row := t[r]!
  let mut nodes := 1
  let mut products := 0
  for c in [0:n] do
    let w := row[c]!
    if w != 0 && (S >>> c) % 2 == 0 then
      match ← visit t n (S ||| (1 <<< c)) (r + 1) with
      | some (a, b) =>
        nodes := nodes + a
        products := products + w * b
      | none => return none
  modify (·.insert S (nodes, products))
  return some (nodes, products)

/-- The cost weight of one node of a matrix of size `n` whose nonzero entries have term counts
`t`: `n`, for the columns a node's expansion runs over, plus the cube of the mean term count
(rounded up), for the products of an entry with its minor. -/
def nodeWeight (n : Nat) (t : Array (Array Nat)) : Nat :=
  let ws := t.foldl (fun acc row => acc ++ row.filter (· != 0)) #[]
  if ws.isEmpty then n else
  let s := ws.foldl (· + ·) 0
  let z := ws.size
  n + (s ^ 3 + z ^ 3 - 1) / z ^ 3

/-- The work of one determinant with term counts `t` (`n` rows of `n` entries) at `site`. -/
def ofCounts (site : String) (n : Nat) (t : Array (Array Nat)) : Work :=
  let w := nodeWeight n t
  match (visit t n 0 0).run' {} with
  | some (nodes, products) =>
    { nodes, products, cost := nodes * w, dets := if n ≥ 3 then 1 else 0, size := n,
      maxNodes := nodes, site }
  | none =>
    { nodes := stateCap, products := stateCap, cost := stateCap * w, dets := 1, size := n,
      maxNodes := stateCap, site, saturated := true }

/-- The work of the kernel's `SubresultantMinor.det M` at `site`. -/
def det {k size : Nat} (site : String) (M : SubresultantMinor.Square (Poly k) size) : Work :=
  ofCounts site size <| (Array.range size).map fun i =>
    (Array.range size).map fun j =>
      if h : i < size ∧ j < size then (M ⟨i, h.1⟩ ⟨j, h.2⟩).termCount else 0

/-- The work of `DensePoly.Subresultant.pscsWith Poly.detSquare f g` at `site`. -/
def pscs {k : Nat} (site : String) (f g : DensePoly (Poly k)) : Work :=
  sum (List.range (min f.natDegree g.natDegree + 1)) fun j =>
    det site (DensePoly.Subresultant.coeffMatrixAt f.natDegree g.natDegree j j f g)

/-- The work of `DensePoly.collinsProjectionWith Poly.detSquare F`: each distinct reductum with
its derivative, and each pair of distinct reducta in list order (a reductum with itself is in
closed form). -/
def collins {k : Nat} (F : List (DensePoly (Poly k))) : Work :=
  let T := eraseDupsOn viewKey (F.flatMap DensePoly.reducta)
  andThen (sum T fun r => pscs "Collins derivative" r r.derivative) fun _ =>
    sum T.zipIdx fun (r, i) => sum (T.drop (i + 1)) (pscs "Collins pair" r)

/-- The work of `Cert.projection k family`. -/
def projection (k : Nat) (family : List KPoly) : Work :=
  collins (family.map (Covering.view k))

/-- The work of `Covering.cross k f g`. -/
def cross (k : Nat) (f g : KPoly) : Work :=
  let tf := eraseDupsOn viewKey (DensePoly.reducta (Covering.view k f))
  let tg := eraseDupsOn viewKey (DensePoly.reducta (Covering.view k g))
  sum tf fun r => sum tg fun s => pscs "Collins cross pair" r s

/-- The work of `Chain.resultant k w f g` at `site`: none for a linear input or a supplied
witness, and otherwise the Laplace determinant of `Chain.laplace`. A supplied witness counts as
none because export keeps only witnesses its checker accepts; a witness that fails would send
the kernel to `Chain.laplace` instead, which this does not count. -/
def resultant (site : String) (k : Nat) (w : Option Chain.Witness) (f g : List KPoly) : Work :=
  -- The shapes `Chain.linearRes` accepts, without computing its substitution.
  let linear := match g, f with
    | [_, _], _ :: _ :: _ => true
    | _ :: _ :: _, [_, _] => true
    | _, _ => false
  match linear, w with
  | true, _ => {}
  | false, some _ => {}
  | false, none =>
    let F := Chain.Fp (k := k) f
    let G := Chain.Fp (k := k) g
    det site (DensePoly.Subresultant.coeffMatrixAt F.natDegree G.natDegree 0 0 F G)

/-- The work of `Hex.CAD.Cert.anyNonzero k ps cs`, which stops at the first nonzero resultant.
Export certifies the pairs it reads, one witness per pair up to that resultant
(`Hex.CAD.Cert.primCertsM`), so the pairs counted are the supplied witnesses' pairs, or with no
witnesses the first pair only. These are the pairs the kernel reads for an exported
certificate; for another one it can read further pairs, which this does not count, or stop at a
nonzero resultant before the last supplied witness, whose later pairs this still counts. No
resultant is computed. -/
def anyNonzero (k : Nat) (ps : List (List KPoly × List KPoly))
    (cs : List (Option Chain.Witness)) : Work :=
  let read := if cs.isEmpty then (ps.take 1).map (·, none) else ps.zip cs
  sum read fun ((v, w), c) => resultant "primitivity resultant" k c v w

/-- The work of `Hex.CAD.Cert.primIn k j cs ps`. -/
def primIn (k j : Nat) (cs : List KPoly) (ps : List (Option Chain.Witness)) : Work :=
  if !(cs.all fun q => 2 * Hex.CAD.Cert.degIn j q ≤ Hex.CAD.Cert.replayDetSize) then {} else
  let vs := cs.map (Hex.CAD.Cert.splitIn k j)
  if vs.any (·.length ≤ 1) then {} else anyNonzero (k - 1) (Hex.CAD.Cert.pairs vs) ps

/-- The work of `Hex.CAD.Cert.mcProjection k family rc`, and of `lzProjection`, which checks
the same basis and resultants, on a family the checker accepts. -/
def mcCallum (k : Nat) (family : List KPoly) (rc : Hex.CAD.Cert.ResCerts) : Work :=
  let cs := Hex.CAD.Cert.members k family
  let basis := sum cs.zipIdx fun (c, m) =>
    sum (List.range k) fun j =>
      primIn k j (c.filter (!·.isEmpty)) ((rc.prim.getD m []).getD j [])
  andThen basis fun _ =>
    let args := Hex.CAD.Cert.mcArgs cs
    let ws := rc.args ++ List.replicate (args.length - rc.args.length) none
    sum (args.zip ws) fun ((f, g), w) => resultant "McCallum resultant" k w f g

/-- One projection check of a covering: the polynomials `polys` of a required family of level
`k`, with the chain certificates `rc` of McCallum's resultants. -/
structure Item where
  /-- The level `k` of the base: the covering has level `k + 1` and `polys` are in `k + 1`
  variables. -/
  k : Nat
  /-- The members of the required family; `items` records only families of one or two
  members. -/
  polys : List KPoly
  /-- The chain certificates for McCallum's resultants and coefficient-primitivity checks of
  the family, read only under McCallum's operator. -/
  rc : Hex.CAD.Cert.ResCerts := {}

/-- The work of the check `it` under `op`: under Collins' operator the projection of a single
member or the cross coefficients of a pair (none at level `0`), under McCallum's its resultants
and primitivity checks. -/
def item (op : Covering.Operator) (it : Item) : Work :=
  match op, it.polys with
  | .collins, [f] => if it.k == 0 then {} else projection it.k [f]
  | .collins, [f, g] => if it.k == 0 then {} else cross it.k f g
  | .mcCallum, polys => mcCallum it.k polys it.rc
  | _, _ => {}

/-- The projection checks of `Covering.checkCover` on a covering of level `k + 1`, in the order
it reaches them. -/
partial def items (k : Nat) : Covering.Cover → List Item
  | .mk fam _ chain children _ certs =>
    let pts := chain.filterMap fun b => b.point.counts.map (b, ·)
    let here := (Covering.required k fam pts children).zipIdx.filterMap fun (F, i) =>
      let polys := F.filterMap (fam[·]?)
      if polys.length == F.length && (polys.length == 1 || polys.length == 2) then
        some { k, polys, rc := certs.getD i {} }
      else none
    here ++ children.flatMap fun
      | .split _ _ _ c => items (k + 1) c
      | .conflict .. => []

/-- The work of `Covering.checkRefutationWith op n φ cert` on a certificate it accepts. A check
that recurs, with the same level and polynomials, is counted once: the kernel reduces the
recurring subterm once (`reports/data/hexcoverings-laplace-work/uses.jsonl`). -/
def refutation (op : Covering.Operator) (n : Nat) (cert : Covering.Cover) : Work :=
  if n == 0 then {} else
  sum (eraseDupsOn (fun it : Item => (it.k, it.polys)) (items 0 cert)) (item op)

/-- Why McCallum's projection does not cover a family of a covering of level `k + 1`: a member
with a coefficient above the primitivity check's degree bound (`Hex.CAD.Cert.primIn`), a required
family with a resultant above `replayDetSize` that has no accepted chain certificate
(`Covering.famCertsM`), or neither, read off the exported Collins certificate rather than recorded
by the search. For the trace of a Collins certificate only; it is not part of the timed estimate. -/
partial def collinsTrigger (k : Nat) : Covering.Cover → List String
  | .mk fam _ chain children _ _ =>
    let pts := chain.filterMap fun b => b.point.counts.map (b, ·)
    let fams := Covering.required k fam pts children
    let degree := (Hex.CAD.Cert.members k fam).any fun c =>
      (List.range k).any fun j => c.any fun q =>
        Hex.CAD.Cert.replayDetSize < 2 * Hex.CAD.Cert.degIn j q
    let here :=
      if degree then "primIn degree"
      else if fams.any fun F => (Id.run (Covering.famCertsM (pure ()) k fam F)).isNone then
        "missing chain certificate"
      else "other"
    (here :: children.flatMap fun
      | .split _ _ _ c => collinsTrigger (k + 1) c
      | .conflict .. => []).eraseDups

/-- The report for work above `laplaceInfo`, or `none`. -/
def report? (w : Work) : Option String :=
  if w.cost ≤ laplaceInfo then none else
  some s!"kernel replay expands Laplace determinants: {if w.saturated then "at least " else ""}\
    {w.nodes} minor evaluations, {w.dets} determinants of size 3 or more, the heaviest \
    {w.size} × {w.size} ({w.site}, {w.maxNodes} minor evaluations); expect a long kernel check"

end Hex.Coverings.LaplaceWork
