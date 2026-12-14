/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoveringsTheory

/-!
Where the kernel time of an `nra` refutation goes.

The argument is a file holding a universal Lean proposition over `ℝ`. It is
reduced as `nra` reduces it (introduce, reify, search and export), then the
kernel checks, each as its own closed `… = true` theorem: the whole
`Covering.checkRefutationWith op` with the operator `nra` chooses, and separately every sample root count, every
root-count fact, every conflict sign and every checked projection in the
certificate. Separate checks share no kernel cache, so their sum can exceed
the whole. A fact's values are timed only where the checker evaluates them:
none for a zero specialization, and the value at the sample point only for a
root.

Usage: `hexcoverings_replay_profile <proposition file>`; prints one line per
component (`kind,level,detail,ns`) and a total.
-/

open Lean Meta Elab Qq Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Tactic

namespace Hex.Coverings.ReplayProfile

/-- Kernel nanoseconds to check `check = true` by `rfl`. -/
def kernelTime (env : Environment) (check : Expr) (index : Nat) : IO Nat := do
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) check (mkConst ``Bool.true)
  let value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  let decl := Declaration.thmDecl {
    name := Name.mkSimple s!"__profile{index}", levelParams := [], type, value }
  let t0 ← IO.monoNanosNow
  match env.addDeclCore 0 (100000 : Nat).toUSize decl none (doCheck := true) with
  | .ok _ => pure ()
  | .error e => throw <| IO.userError s!"kernel rejected component {index}: {← (e.toMessageData {}).toString}"
  let t1 ← IO.monoNanosNow
  return t1 - t0

/-- A component check: its kind, level, a description and its `Bool` term. -/
structure Item where
  kind : String
  level : Nat
  detail : String
  check : Expr

/-- `(o).isSome` for a closed option term `o : Option α`. -/
def isSomeExpr (o : Expr) : MetaM Expr := mkAppM ``Option.isSome #[o]

/-- Components of a point: its sample count and its facts. -/
def pointItems (Q : Quote) (level : Nat) (p : Cert.Point) : MetaM (List Item) := do
  let s := Q.sample p.sample
  let mut out := [Item.mk "sample" level s!"deg m {p.sample.m.size - 1}"
    (← mkAppM ``LiteralSample.check #[s])]
  for (j, f, fa) in p.facts do
    let o ← mkAppM ``Fact.check #[s, toExpr j, toExpr f, Q.fact fa]
    out := out ++ [Item.mk "fact" level s!"j {j}, chain {fa.chain.steps.length + 1}"
      (← isSomeExpr o)]
    out := out ++ (← factParts Q level s p.sample j f fa)
  return out
where
  /-- The parts of one fact: the specialization, the chain identities, and
  every witnessed value with its polynomial precomputed. -/
  factParts (Q : Quote) (level : Nat) (s : Expr) (sample : LiteralSample) (j : Nat) (f : KPoly)
      (fa : Fact) : MetaM (List Item) := do
    let some (a, d) := sample.coords[j - 1]? | return []
    let dZ := LiteralSample.constZ d
    let F := LiteralSample.specialize sample.coords j f
    let spec ← mkAppM ``BEq.beq #[← mkAppM ``BPoly.beq
      #[← mkAppM ``LiteralSample.specialize #[listExpr q(ZPoly × Nat) (sample.coords.map fun c =>
          pairExpr q(ZPoly) q(Nat) (Q.zpoly c.1) (toExpr c.2)), toExpr j, toExpr f],
        Q.bpoly F], toExpr true]
    let chain ← isSomeExpr (← mkAppM ``Chain.polys #[s, Q.bpoly F, Q.rchain fa.chain])
    let mut out := [Item.mk "fact-specialize" level "" spec, Item.mk "fact-chain" level "" chain]
    let some ps := fa.chain.polys sample F | return out
    if ps.isEmpty then return out
    let isRoot := (Fact.check sample j f fa).any (·.isRoot)
    let (la, ld) := dyadicFrac fa.lo
    let (ha, hd) := dyadicFrac fa.hi
    let values := [(a * ld - la * dZ, fa.loSide), (ha * dZ - a * hd, fa.hiSide)] ++
      (ps.zip fa.loSigns).map (fun (p, w) => (BPoly.evalAt p.1 la ld, w)) ++
      (ps.zip fa.hiSigns).map (fun (p, w) => (BPoly.evalAt p.1 ha hd, w)) ++
      (if isRoot then [(BPoly.evalAt (ps.headD (0, 0)).1 a dZ, fa.atPoint)] else [])
    for (F, w) in values do
      let kind := if w.remainder.isZero then "fact-value-zero"
        else if w.remainder.size ≤ 1 then "fact-value-constant" else "fact-value"
      out := out ++ [Item.mk kind level s!"deg m {sample.m.size - 1}, deg F {F.size - 1}"
        (← mkAppM ``LiteralSample.checkValue #[s, Q.zpoly F, Q.witness w])]
    return out

mutual
partial def nodeItems (Q : Quote) (op : Covering.Operator) (polys : List KPoly) (k : Nat) :
    Covering.Node → MetaM (List Item)
  | .conflict _ _ p atoms => do
    let mut out ← pointItems Q (k + 1) p
    let s := Q.sample p.sample
    for (f, a) in polys.zip atoms do
      if let some w := a then
        out := out ++ [Item.mk "conflict-sign" (k + 1) s!"{f.length} terms"
          (← mkAppM ``LiteralSample.checkSign #[s, toExpr f, Q.witness w.sign])]
    return out
  | .split _ _ p c => do
    return (← pointItems Q (k + 1) p) ++ (← coverItems Q op polys (k + 1) c)

partial def coverItems (Q : Quote) (op : Covering.Operator) (polys : List KPoly) (k : Nat) :
    Covering.Cover → MetaM (List Item)
  | .mk fam _ chain children _ certs => do
    -- Collins' checker checks no projection for the covering of `x₀`; McCallum's checks that
    -- its projection accepts the required families there too.
    let mut out : List Item := []
    if k != 0 || op == .mcCallum then
      let pts := (chain.mapM fun (b : Covering.Bound) => b.point.counts.map (b, ·)).getD []
      let fams := Covering.required k fam pts children
      let args := #[toExpr k, toExpr fam, toExpr fams]
      let (qs, proj) ← match op with
        | .collins =>
          let qs := Covering.requiredProjection k fam fams
          pure (qs, ← mkAppM ``BEq.beq #[← mkAppM ``Covering.requiredProjection args, toExpr qs])
        | .mcCallum =>
          let qs := (Covering.requiredMcProjection k fam fams certs).getD []
          let certsE := listExpr q(Hex.CAD.Cert.ResCerts) (certs.map Quote.resCerts)
          pure (qs, ← mkAppM ``BEq.beq
            #[← mkAppM ``Covering.requiredMcProjection (args.push certsE), toExpr (some qs)])
      -- Timed from the required families, which are computed here.
      out := [Item.mk "projection" k
        s!"{fam.length} members, {fams.length} required families (selection untimed), {qs.length} factors" proj]
    for b in chain do
      out := out ++ (← pointItems Q (k + 1) b.point)
    for c in children do
      out := out ++ (← nodeItems Q op polys k c)
    return out
end

unsafe def run (args : List String) : IO UInt32 := do
  let [path] := args | throw <| IO.userError "usage: hexcoverings_replay_profile <proposition file>"
  let src ← IO.FS.readFile path
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `HexCoveringsTheory }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := path, fileMap := default, maxHeartbeats := 0 }
  let ((whole, items), _) ← (Term.TermElabM.run' (do
      let stx ← IO.ofExcept (Parser.runParserCategory (← getEnv) `term src.trimAscii.toString)
      let prop ← Term.elabTerm stx (some (.sort .zero))
      Term.synthesizeSyntheticMVarsNoPostponing
      let goal ← mkFreshExprMVar (← instantiateMVars prop)
      let (fvars, g) ← goal.mvarId!.intros
      g.withContext do
        let params ← localReals
        let mut hyps := #[]
        for x in fvars do
          if ← isProp (← inferType (.fvar x)) then hyps := hyps.push (.fvar x)
        let (qf, _, φ) ← reifyQF (← instantiateMVars (← g.getType)) params hyps
        let n := params.size
        match solve (QF.not φ) with
        | .unsat op cert =>
          let body ← mkAppM ``QF.kernelBody #[← mkAppM ``QF.not #[qf]]
          let Q ← Quote.make
          let whole := mkApp4 (mkConst ``Covering.checkRefutationWith) (Quote.op op) (toExpr n) body
            (Q.cover cert)
          let polys := Kernel.atomPolys (QF.not φ).kernelBody
          return (whole, ← coverItems Q op polys 0 cert)
        | .sat _ => throwError "the goal is false"
        | .unknown r => throwError "nra declined: {r}") : MetaM _).toIO ctx { env }
  let out ← IO.getStdout
  out.putStrLn "kind,level,detail,ns"
  let total ← kernelTime env whole 0
  out.putStrLn s!"whole,0,checkRefutation,{total}"
  let mut index := 0
  for it in items do
    index := index + 1
    let ns ← kernelTime env it.check index
    out.putStrLn s!"{it.kind},{it.level},{it.detail},{ns}"
    out.flush
  return 0

end Hex.Coverings.ReplayProfile

unsafe def main (args : List String) : IO UInt32 := Hex.Coverings.ReplayProfile.run args
