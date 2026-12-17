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
(`raw`) and of the certificate with every child's members sorted and repeats dropped and, for
`Covering`, every covering's products `req` and chain certificates `certs` sorted by their
literal text (`norm`). Two builds whose `norm` columns agree export the same certificates up to
the order of members and of the required families.

`hexcoverings_cert_norm` prints `format,case,raw,norm`.
-/

open Hex Hex.RealFormula Hex.Coverings

namespace Hex.Coverings.CertNorm

def sortIdx (ms : List Nat) : List Nat := (ms.mergeSort (· ≤ ·)).eraseReps

def sortBy {α} (key : α → String) (xs : List α) : List α :=
  (xs.map fun x => (key x, x)).mergeSort (fun a b => decide (a.1 ≤ b.1)) |>.map (·.2)

mutual
partial def certNode : Cert.Node → Cert.Node
  | .conflict c ms p a => .conflict c (sortIdx ms) p a
  | .split c ms p sub => .split c (sortIdx ms) p (certCover sub)
partial def certCover : Cert.Cover → Cert.Cover
  | .mk fam proj chain children assign => .mk fam proj chain (children.map certNode) assign
end

mutual
partial def covNode : Covering.Node → Covering.Node
  | .conflict c ms p a => .conflict c (sortIdx ms) p a
  | .split c ms p sub => .split c (sortIdx ms) p (covCover sub)
partial def covCover : Covering.Cover → Covering.Cover
  | .mk fam req chain children assign certs =>
    .mk fam (sortBy Literal.prod req) chain (children.map covNode) assign
      (sortBy Literal.Covering.resCerts certs)
end

def run : IO UInt32 := do
  IO.println "format,case,raw,norm"
  for c in Corpus.all do
    let φ := c.formula
    let .unsat cov := search φ | continue
    if let some cert := Cert.refutation φ cov then
      IO.println s!"cert,{c.name},{hash (Literal.cover cert)},{hash (Literal.cover (certCover cert))}"
    let covs : List (String × Covering.Cover) :=
      ((match Covering.refutation φ cov {} .collins with | .ok x => [("collins", x)] | _ => []) ++
       (match Covering.refutation φ cov {} .mcCallum with | .ok x => [("mccallum", x)] | _ => []) ++
       (match Covering.refutationAuto φ cov with | .ok (_, x) => [("auto", x)] | _ => []))
    for (fmt, x) in covs do
      IO.println s!"{fmt},{c.name},{hash (Literal.Covering.cover x)},{hash (Literal.Covering.cover (covCover x))}"
  return 0

end Hex.Coverings.CertNorm

def main : IO UInt32 := Hex.Coverings.CertNorm.run
