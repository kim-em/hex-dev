/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoveringsTheory
import HexCoverings.Corpus

/-!
Kernel time of the `Covering` refutations of the coverings corpus (measurement only, not a
library target). For every unsat case of `Corpus.all`, the Collins export and the export
`refutationAuto` chooses are each kernel-checked as a closed
`Covering.checkRefutationWith op n φ cert = true` theorem, quoted as `nra` quotes it; search and
export are untimed. One invocation measures one build of the checker; a driver alternates two
builds `AB`/`BA`.

Usage: `hexcoverings_corpus_kernel <trial> <order> <arm>`; prints
`trial,order,arm,case,ns`.
-/

open Lean Meta Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Tactic

namespace Hex.Coverings.CorpusKernel

def kernelNs (env : Environment) (check : Expr) (i : Nat) : IO Nat := do
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) check (mkConst ``Bool.true)
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let decl := Declaration.thmDecl { name := Name.mkSimple s!"__corpus{i}", levelParams := [], type, value }
  let t0 ← IO.monoNanosNow
  match env.addDeclCore 0 (100000 : Nat).toUSize decl none (doCheck := true) with
  | .ok _ => pure ()
  | .error _ => throw <| IO.userError s!"kernel rejected certificate {i}"
  return (← IO.monoNanosNow) - t0

def cmpE : Cmp → Expr
  | .eq => mkConst ``Cmp.eq | .ne => mkConst ``Cmp.ne | .lt => mkConst ``Cmp.lt
  | .le => mkConst ``Cmp.le | .gt => mkConst ``Cmp.gt | .ge => mkConst ``Cmp.ge

/-- A kernel formula as a literal term, so that the kernel does not evaluate the corpus. -/
def bodyE : Kernel.Body → Expr
  | .atom p c => mkApp2 (mkConst ``Kernel.Body.atom) (toExpr p) (cmpE c)
  | .tt => mkConst ``Kernel.Body.tt
  | .ff => mkConst ``Kernel.Body.ff
  | .not p => mkApp (mkConst ``Kernel.Body.not) (bodyE p)
  | .and p q => mkApp2 (mkConst ``Kernel.Body.and) (bodyE p) (bodyE q)
  | .or p q => mkApp2 (mkConst ``Kernel.Body.or) (bodyE p) (bodyE q)
  | .iff p q => mkApp2 (mkConst ``Kernel.Body.iff) (bodyE p) (bodyE q)

unsafe def run (args : List String) : IO UInt32 := do
  let [trial, order, arm] := args
    | throw <| IO.userError "usage: hexcoverings_corpus_kernel <trial> <order> <arm>"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `HexCoveringsTheory }, { module := `HexCoverings.Corpus }] {}
    (loadExts := true)
  let ctx : Core.Context := { fileName := "corpus", fileMap := default, maxHeartbeats := 0 }
  let mut i := 0
  for c in Corpus.all do
    let φ := c.formula
    let .unsat cov := search φ | continue
    let certs : List (String × Covering.Operator × Covering.RefutationCert) :=
      (match Covering.refutation φ cov with
        | .ok cert => [("collins", .collins, cert)]
        | .error _ => []) ++
      (match Covering.refutationAuto φ cov with
        | .ok (op, cert) => [("auto", op, cert)]
        | .error _ => [])
    for (kind, op, cert) in certs do
      i := i + 1
      let (e, _) ← (do
        let Q ← Quote.make
        return mkApp4 (mkConst ``Covering.checkRefutationWith) (Quote.op op) (toExpr c.arity)
          (bodyE φ.kernelBody) (Q.cover cert) : MetaM Expr).toIO ctx { env }
      let ns ← kernelNs env e i
      IO.println s!"{trial},{order},{arm},{kind}/{c.name},{ns}"
      (← IO.getStdout).flush
  return 0

end Hex.Coverings.CorpusKernel

unsafe def main (args : List String) : IO UInt32 := Hex.Coverings.CorpusKernel.run args
