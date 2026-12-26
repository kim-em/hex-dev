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
the whole. A fact is timed as `Point.counts` checks it (`Fact.checkAt`, over
`ℤ` at rational coordinates); its parts time the check at the literal sample
(`Fact.check`), whose values are timed only where that check evaluates them:
none for a zero specialization, and the value at the sample point only for a
root.

It also checks three copies of `Covering.checkRefutationWith op` that differ only in
the projection check, for measurement only: `ablate-0` checks everything,
`ablate-1` computes each required projection but checks no product identity,
and `ablate-2` checks no projection at all. Each singleton projection is also
timed in parts (`single-part0` coefficients, `1` reductum–derivative pairs,
`2` pairs of distinct reducta).

Kernel checks after the first in one process run markedly slower (about 1.6×
on imo1964p2), so a run of all checks in one process is exploratory only, and a
comparison should time each check as the first of a fresh process, in repeated
interleaved trials: `ONLY=i` checks only entry `i` (0-based) of
`whole, ablate-0, ablate-1, ablate-2`, and `ITEM=i` only component `i`
(1-based, in output order). `CPUTIME=1` reports the process's CPU time
(`/proc/self/stat`, 10 ms ticks) instead of wall-clock time, which is robust
to sharing the CPU. A `hash` line, printed first in every mode, fingerprints
the quoted check (formula and certificate), so two runs can be checked to replay
the same one. Details print `;` for `,`. The parts and ablations are standalone
workloads beside the checker, not an exact split of its time.

Usage: `[ONLY=i | ITEM=i] [CPUTIME=1] hexcoverings_replay_profile <proposition file>`;
prints one line per check (`kind,level,detail,ns`).
-/

open Lean Meta Elab Qq Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Tactic

namespace Hex.Coverings.ReplayProfile

/-- User plus system CPU time of this process in nanoseconds, from
`/proc/self/stat` (clock ticks of 10 ms). -/
def cpuNanos : IO Nat := do
  let stat ← IO.FS.readFile "/proc/self/stat"
  -- Fields after the parenthesized command name; utime and stime are fields 14 and 15.
  let rest := (stat.splitOn ") ").getLast!
  let fields := rest.splitOn " "
  let ticks := (fields[11]!.toNat!) + (fields[12]!.toNat!)
  return ticks * 10000000

/-- Wall-clock kernel nanoseconds to check `check = true` by `rfl`. -/
def kernelWall (env : Environment) (check : Expr) (index : Nat) : IO Nat := do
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

/-- Kernel nanoseconds to check `check = true` by `rfl`: wall-clock, or process
CPU time when `CPUTIME=1`. -/
def kernelTime (env : Environment) (check : Expr) (index : Nat) : IO Nat := do
  if (← IO.getEnv "CPUTIME") == some "1" then
    let c0 ← cpuNanos
    let _ ← kernelWall env check index
    return (← cpuNanos) - c0
  kernelWall env check index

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
    let o ← mkAppM ``Fact.checkAt #[s, toExpr j, toExpr f, Q.fact fa]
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


/-! Ablations of the whole check, for measurement only: mode 0 is `checkCover op`
itself, mode 1 computes each required projection of `op` but checks no product
identity, and mode 2 checks no projection at all. -/

/-- The projection check of `checkCover op` (`Covering.projOK`) under ablation `mode`. -/
def ablProj (mode : Nat) (op : Covering.Operator) (path : Cert.Path) (k : Nat)
    (fam : List KPoly) (fams : List (List Nat)) (req : List Cert.Prod)
    (certs : List Hex.CAD.Cert.ResCerts) : Bool :=
  if mode == 0 then Covering.projOK op path k fam fams req certs
  else if mode == 2 then true
  else match op with
    | .collins => k == 0 || (Covering.requiredProjection k fam fams).length == req.length
    | .mcCallum => match Covering.requiredMcProjection k fam fams certs with
      | some qs => k == 0 || qs.length == req.length
      | none => false
mutual
def ablNode (mode : Nat) (op : Covering.Operator) (n : Nat) (φ : Kernel.Body) : Nat → Cert.Path → Nat → List KPoly →
    List Covering.Bound → List (Covering.Bound × Cert.Counts) → Covering.Node → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel + 1, path, k, fam, chain, pts, node =>
    let (cell, members, point) := node.head
    match cell.resolve chain, point.counts with
    | some rc, some cs =>
      let path' := path ++ [{ cell := rc, family := fam, members }]
      let len := fam.length
      point.sample.coords.length == k + 1 &&
      members.all (· < len) &&
      Cert.memPath cs path && rc.mem cs (k + 1) fam &&
      Covering.checkSectorWalk cs (k + 1) fam pts members cell &&
      Covering.childOK op fam members cs (k + 1) &&
      match node with
      | .conflict _ _ _ atoms => Cert.checkConflict n φ path' (k + 1) point.sample atoms
      | .split _ _ _ cover => decide (k + 2 ≤ n) && ablCover mode op n φ fuel path' (k + 1) cover
    | _, _ => false

def ablCover (mode : Nat) (op : Covering.Operator) (n : Nat) (φ : Kernel.Body) :
    Nat → Cert.Path → Nat → Covering.Cover → Bool
  | 0, _, _, _ => false
  | fuel + 1, path, k, .mk fam req chain children assign certs =>
    path.length == k &&
    fam.all (fun f => f.all fun t => t.1.length == k + 1) &&
    match chain.mapM (fun b => b.point.counts.map (b, ·)) with
    | none => false
    | some pts =>
      pts.all (fun (b, cs) => b.point.sample.coords.length == k + 1 && Cert.memPath cs path &&
        Cert.isRootOf cs (k + 1) fam b.member b.index) &&
      (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) =>
        Cert.aboveLo cs' (k + 1) fam (some (b.member, b.index))) &&
      ablProj mode op path k fam (Covering.required k fam pts children) req certs &&
      children.all (ablNode mode op n φ fuel path k fam chain pts) &&
      assign.length == 2 * pts.length + 1 &&
      assign.zipIdx.all fun (c, i) => match children[c]? with
        | some child => child.head.1.contains i
        | none => false
end

/-- `Covering.checkRefutationWith op` over `ablCover`. -/
def ablRefutation (mode : Nat) (op : Covering.Operator) (n : Nat) (φ : Kernel.Body)
    (cert : Covering.RefutationCert) : Bool :=
  decide (φ.Valid n) &&
  if n == 0 then
    (Cert.kleene φ ((Kernel.atomPolys φ).map fun f =>
      some (Int.sign (f.foldl (fun acc t => acc + t.2) 0)))).1 == some false
  else ablCover mode op n φ (2 * n + 2) [] 0 cert


/-- One part of the singleton Collins projection of `f`: `0` the reducta's
coefficients, `1` the subresultant coefficients of each reductum with its
derivative, `2` those of pairs of distinct reducta. (Each reductum's pairing
with itself is listed in closed form, `DensePoly.selfPscs`.) -/
noncomputable def singlePart (k : Nat) (f : KPoly) (part : Nat) : List KPoly :=
  let T : List (DensePoly (RealFormula.Poly k)) := (DensePoly.reducta (Covering.view k f)).eraseDups
  let pairs : List (DensePoly (RealFormula.Poly k) × DensePoly (RealFormula.Poly k)) :=
    (T.zipIdx.flatMap fun (r, i) => (T.drop i).map fun s => (r, s))
  let qs : List (RealFormula.Poly k) := match part with
    | 0 => T.flatMap fun (r : DensePoly (RealFormula.Poly k)) => (List.range (r.natDegree + 1)).map r.coeff
    | 1 => T.flatMap fun (r : DensePoly (RealFormula.Poly k)) => DensePoly.Subresultant.pscsWith Poly.detSquare r r.derivative
    | _ => (pairs.filter fun (r, s) => !(r == s)).flatMap fun (r, s) =>
        DensePoly.Subresultant.pscsWith Poly.detSquare r s
  qs.map MvPoly.Kernel.toList

/-- The compiled `singlePart`, with the principal subresultant coefficients of each pair from
one Brown run (`pscsM_id`), so that the expected values quoted for the kernel are computed
without Laplace expansion. -/
def singlePartImpl (k : Nat) (f : KPoly) (part : Nat) : List KPoly :=
  let T : List (DensePoly (RealFormula.Poly k)) := (DensePoly.reducta (Covering.view k f)).eraseDups
  let pairs : List (DensePoly (RealFormula.Poly k) × DensePoly (RealFormula.Poly k)) :=
    (T.zipIdx.flatMap fun (r, i) => (T.drop i).map fun s => (r, s))
  let qs : List (RealFormula.Poly k) := match part with
    | 0 => T.flatMap fun (r : DensePoly (RealFormula.Poly k)) => (List.range (r.natDegree + 1)).map r.coeff
    | 1 => T.flatMap fun (r : DensePoly (RealFormula.Poly k)) => Id.run (pscsM (pure ()) r r.derivative)
    | _ => (pairs.filter fun (r, s) => !(r == s)).flatMap fun (r, s) =>
        Id.run (pscsM (pure ()) r s)
  qs.map MvPoly.Kernel.toList

@[csimp] theorem singlePart_eq_impl : @singlePart = @singlePartImpl := by
  funext k f part
  simp only [singlePart, singlePartImpl, pscsM_id]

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
      for fs in fams do
        let one := Covering.requiredProjection k fam [fs]
        let e ← mkAppM ``BEq.beq
          #[← mkAppM ``Covering.requiredProjection #[toExpr k, toExpr fam, toExpr [fs]], toExpr one]
        let degs := fs.map fun q => ((fam[q]?).map fun f => (Covering.view k f).natDegree).getD 0
        out := out ++ [Item.mk (if fs.length == 1 then "proj-single" else "proj-pair") k
          s!"{fs} main degrees {degs} factors {one.length}" e]
        if let [q] := fs then
          if let some f := fam[q]? then
            for part in [0, 1, 2] do
              let v := singlePart k f part
              let e ← mkAppM ``BEq.beq
                #[mkApp3 (mkConst ``singlePart) (toExpr k) (toExpr f) (toExpr part), toExpr v]
              out := out ++ [Item.mk s!"single-part{part}" k s!"{fs} main degrees {degs} count {v.length}" e]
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
  let env ← importModules #[{ module := `HexCoverings.ReplayProfile }] {} (loadExts := true)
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
        let { qf, value := φ, .. } ← reifyQF (← instantiateMVars (← g.getType)) params hyps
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
  let args := whole.getAppArgs
  let abl (mode : Nat) : Expr :=
    mkAppN (mkConst ``ablRefutation) #[toExpr mode, args[0]!, args[1]!, args[2]!, args[3]!]
  let order : List (String × Expr) :=
    [("whole", whole), ("ablate-0", abl 0), ("ablate-1", abl 1), ("ablate-2", abl 2)]
  let sel (name : String) (bound : Nat) (lo : Nat) : IO (Option Nat) := do
    match ← IO.getEnv name with
    | none => pure none
    | some v =>
      match v.toNat? with
      | some i =>
        if lo ≤ i && i < bound + lo then pure (some i)
        else throw <| IO.userError s!"{name}={v} is out of range"
      | none => throw <| IO.userError s!"{name}={v} is not a number"
  let only ← sel "ONLY" order.length 0
  let item ← sel "ITEM" items.length 1
  if only.isSome && item.isSome then throw <| IO.userError "set at most one of ONLY and ITEM"
  out.putStrLn s!"hash,0,certificate,{whole.hash}"
  let order := match only with
    | some i => (order.drop i).take 1
    | none => if item.isSome then [] else order
  let mut j := 100000
  for (name, e) in order do
    j := j + 1
    out.putStrLn s!"{name},0,,{← kernelTime env e j}"
    out.flush
  if only.isSome then return 0
  let items := match item with
    | some i => (items.drop (i - 1)).take 1
    | none => items
  let mut index := 0
  for it in items do
    index := index + 1
    let ns ← kernelTime env it.check index
    out.putStrLn s!"{it.kind},{it.level},{it.detail.replace "," ";"},{ns}"
    out.flush
  return 0

end Hex.Coverings.ReplayProfile

unsafe def main (args : List String) : IO UInt32 := Hex.Coverings.ReplayProfile.run args
