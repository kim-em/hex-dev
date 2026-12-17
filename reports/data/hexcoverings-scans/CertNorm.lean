/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCoverings.Corpus
import HexCoverings.Literal

/-!
Order-normalized certificates (measurement only, not a library target). For every unsat corpus
case it exports the `Cert` refutation and the `Covering` refutations under Collins' and
McCallum's operators and `refutationAuto`, and prints the hash of each literal certificate
(`raw`), and of the certificate with every child's members sorted, repeats kept, and, for
`Covering`, each product paired with the projection member it factors and each chain certificate
with its required family, the pairs sorted (`norm`), with the number of children whose members
repeat (`repeats`). Two builds whose `norm` columns agree and whose `repeats` are zero export the
same certificates up to the order of members and of the required families.

`hexcoverings_cert_norm` prints `format,case,raw,norm,repeats`.
-/

open Hex Hex.RealFormula Hex.Coverings

namespace Hex.Coverings.CertNorm

/-- Members sorted, keeping repeats. -/
def sortIdx (ms : List Nat) : List Nat := ms.mergeSort (· ≤ ·)

def sortBy {α} (key : α → String) (xs : List α) : List α :=
  (xs.map fun x => (key x, x)).mergeSort (fun a b => decide (a.1 ≤ b.1)) |>.map (·.2)

/-- Children with a repeated member. -/
def repeats (ms : List Nat) : Nat := if ms.eraseDups.length == ms.length then 0 else 1

mutual
partial def certNode : Cert.Node → Cert.Node × Nat
  | .conflict c ms p a => (.conflict c (sortIdx ms) p a, repeats ms)
  | .split c ms p sub => let (s, r) := certCover sub; (.split c (sortIdx ms) p s, repeats ms + r)
partial def certCover : Cert.Cover → Cert.Cover × Nat
  | .mk fam proj chain children assign =>
    let cs := children.map certNode
    (.mk fam proj chain (cs.map (·.1)) assign, (cs.map (·.2)).sum)
end

-- A covering with members sorted, each product `req[i]` paired with the projection member it
-- factors and each chain certificate `certs[i]` with its required family, the pairs sorted by
-- literal text: the content of the covering up to the order of members and of the required
-- families. As in the checker, a missing chain certificate is the empty one (`certs.headD {}`),
-- so `certs` is padded to the required families; extra certificates are counted, not paired.
-- The second component counts repeated members; the third counts covers above level 0 whose
-- products and projection members differ in number (the checker rejects those; at level 0 it
-- checks no products), which `run` reports as an error rather than letting `zip` drop the
-- excess.
mutual
partial def covNode (op : Covering.Operator) (k : Nat) : Covering.Node → String × Nat × Nat
  | .conflict c ms p a =>
    (Literal.Covering.node (.conflict c (sortIdx ms) p a), repeats ms, 0)
  | .split c ms p sub =>
    let (s, r, m) := covCover op (k + 1) sub
    (s!"split {Literal.Covering.cell c} {sortIdx ms} {Literal.point p} [{s}]", repeats ms + r, m)
partial def covCover (op : Covering.Operator) (k : Nat) : Covering.Cover → String × Nat × Nat
  | .mk fam req chain children assign certs =>
    let pts := (chain.mapM fun (b : Covering.Bound) => b.point.counts.map (b, ·)).getD []
    let fams := Covering.required k fam pts children
    let qs := match op with
      | .collins => Covering.requiredProjection k fam fams
      | .mcCallum => (Covering.requiredMcProjection k fam fams certs).getD []
    let reqs := sortBy id ((qs.zip req).map fun (q, pr) => s!"{Literal.terms q} ↦ {Literal.prod pr}")
    let extra := req.length - qs.length
    let padded := certs ++ List.replicate (fams.length - certs.length) ({} : Hex.CAD.Cert.ResCerts)
    let fc := sortBy id ((fams.zip padded).map fun (F, rc) => s!"{F} ↦ {Literal.Covering.resCerts rc}")
    let cs := children.map (covNode op k)
    let mismatch := if k == 0 || qs.length == req.length then 0 else 1
    (s!"cover {fam.map Literal.terms} {reqs} +{extra} {chain.map fun (b : Covering.Bound) => s!"⟨{b.member}, {b.index}, {Literal.point b.point}⟩"} " ++
      s!"{cs.map (·.1)} {assign} {fc} +{certs.length - fams.length}", (cs.map (·.2.1)).sum,
      mismatch + (cs.map (·.2.2)).sum)
end

def run : IO UInt32 := do
  IO.println "format,case,raw,norm,repeats"
  for c in Corpus.all do
    let φ := c.formula
    let .unsat cov := search φ | continue
    if let some cert := Cert.refutation φ cov then
      let (n, r) := certCover cert
      IO.println s!"cert,{c.name},{hash (Literal.cover cert)},{hash (Literal.cover n)},{r}"
    let covs : List (String × Covering.Operator × Covering.Cover) :=
      ((match Covering.refutation φ cov {} .collins with | .ok x => [("collins", .collins, x)] | _ => []) ++
       (match Covering.refutation φ cov {} .mcCallum with | .ok x => [("mccallum", .mcCallum, x)] | _ => []) ++
       (match Covering.refutationAuto φ cov with | .ok (op, x) => [("auto", op, x)] | _ => []))
    for (fmt, op, x) in covs do
      let (n, r, m) := covCover op 0 x
      if m != 0 then
        throw <| IO.userError s!"{fmt} {c.name}: {m} covers whose products and projection members differ in number"
      IO.println s!"{fmt},{c.name},{hash (Literal.Covering.cover x)},{hash n},{r}"
  return 0

end Hex.Coverings.CertNorm

def main : IO UInt32 := Hex.Coverings.CertNorm.run
