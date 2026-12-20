/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCoverings.Corpus

/-!
Kernel share of the factor reads of `Cert.Prod.check` (measurement only, not a library target).
For every unsat corpus case and both operators of its `Covering` refutation, every projection
product of every covering above `x₀` is kernel-checked twice, each as its own closed `… = true`
theorem: the whole `Prod.check path k q pr`, and `reads path pr`, the factor reads alone
(`path[j - 1]?`, `members.contains`, `family[k]?`), as `Prod.check` makes them.

`hexcoverings_prod_lookup` prints `op,case,products,factors,check_ns,reads_ns` per certificate.
-/

open Lean Hex Hex.RealFormula Hex.Coverings

namespace Hex.Coverings.ProdLookup

/-- The factor reads of `Cert.Prod.check`, without the powers and the product identity. -/
def reads (path : Cert.Path) (pr : Cert.Prod) : Bool :=
  (pr.factors.mapM (fun ((j, k, _) : Nat × Nat × Nat) => do
      if j == 0 then none
      let l ← path[j - 1]?
      if !l.members.contains k then none
      l.family[k]?)).isSome

def cellE : Cert.Cell → Expr
  | .root k a => mkApp2 (mkConst ``Cert.Cell.root) (toExpr k) (toExpr a)
  | .sector lo hi => mkApp2 (mkConst ``Cert.Cell.sector) (toExpr lo) (toExpr hi)

def levelE (l : Cert.Level) : Expr :=
  mkApp3 (mkConst ``Cert.Level.mk) (cellE l.cell) (toExpr l.family) (toExpr l.members)

def pathE (p : Cert.Path) : Expr :=
  p.foldr (fun l acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Cert.Level) (levelE l) acc)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Cert.Level))

def prodE (pr : Cert.Prod) : Expr :=
  mkApp3 (mkConst ``Cert.Prod.mk) (toExpr pr.c) (toExpr pr.d) (toExpr pr.factors)

def kernelNs (env : Environment) (check : Expr) (i : Nat) : IO Nat := do
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) check (mkConst ``Bool.true)
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let decl := Declaration.thmDecl { name := Name.mkSimple s!"__prod{i}", levelParams := [], type, value }
  let t0 ← IO.monoNanosNow
  match env.addDeclCore 0 (100000 : Nat).toUSize decl none (doCheck := true) with
  | .ok _ => pure ()
  | .error _ => throw <| IO.userError s!"kernel rejected product {i}"
  return (← IO.monoNanosNow) - t0

/-- The `(path, k, q, pr)` of every checked projection product. -/
partial def products (op : Covering.Operator) (path : Cert.Path) (k : Nat) :
    Covering.Cover → List (Cert.Path × Nat × KPoly × Cert.Prod)
  | .mk fam req chain children _ certs =>
    let pts := (chain.mapM fun (b : Covering.Bound) => b.point.counts.map (b, ·)).getD []
    let fams := Covering.required k fam pts children
    let qs := match op with
      | .collins => Covering.requiredProjection k fam fams
      | .mcCallum => (Covering.requiredMcProjection k fam fams certs).getD []
    let here := if k == 0 then [] else (qs.zip req).map fun (q, pr) => (path, k, q, pr)
    here ++ children.flatMap fun c =>
      match c with
      | .split cell ms _ sub => match cell.resolve chain with
        | some rc => products op (path ++ [{ cell := rc, family := fam, members := ms }]) (k + 1) sub
        | none => []
      | .conflict .. => []

unsafe def run : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `HexCoverings.ProdLookup }] {} (loadExts := true)
  IO.println "op,case,products,factors,check_ns,reads_ns"
  let mut i := 0
  for c in Corpus.all do
    let φ := c.formula
    let .unsat cov := search φ | continue
    for (name, op) in [("collins", Covering.Operator.collins), ("mccallum", .mcCallum)] do
      let .ok cert := Covering.refutation φ cov {} op | continue
      let ps := products op [] 0 cert
      let mut tc := 0
      let mut tr := 0
      let mut nf := 0
      for (path, k, q, pr) in ps do
        i := i + 1
        let pe := pathE path
        nf := nf + pr.factors.length
        tc := tc + (← kernelNs env (mkApp4 (mkConst ``Cert.Prod.check) pe (toExpr k) (toExpr q)
          (prodE pr)) i)
        i := i + 1
        tr := tr + (← kernelNs env (mkApp2 (mkConst ``reads) pe (prodE pr)) i)
      IO.println s!"{name},{c.name},{ps.length},{nf},{tc},{tr}"
      (← IO.getStdout).flush
  return 0

end Hex.Coverings.ProdLookup

unsafe def main : IO UInt32 := Hex.Coverings.ProdLookup.run
