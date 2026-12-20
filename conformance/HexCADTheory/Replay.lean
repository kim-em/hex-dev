/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCADTheory.Tactic
public import HexCAD.Corpus
public meta import HexCADTheory.Tactic
public meta import HexCAD.Corpus

public meta section

/-! Kernel replay of quantifier-elimination certificates for corpus cases, under a chosen
projection operator. `#cad_replay c op` certifies the case `c` under `op`, requires that the
run used `op`, quotes the certificate and has the kernel evaluate `Hex.CAD.Cert.checkQE`, whose
soundness under every operator is `HexCADTheory.checkQE_sound`. The `cad` tactic tries Lazard's
operator first by default and falls back to Collins', so the operator it certifies under depends on the goal;
this fixes the operator per case and tests the checker and the exporter under each of them,
not the tactic. -/

namespace Hex.CAD.Replay

open Lean Meta Elab Command Hex Hex.RealFormula Hex.CAD

/-- Quote a comparison. -/
def cmpE : Cmp → Expr
  | .eq => mkConst ``Cmp.eq | .ne => mkConst ``Cmp.ne | .lt => mkConst ``Cmp.lt
  | .le => mkConst ``Cmp.le | .gt => mkConst ``Cmp.gt | .ge => mkConst ``Cmp.ge

/-- Quote a kernel formula body. -/
def bodyE : Kernel.Body → Expr
  | .atom p c => mkApp2 (mkConst ``Kernel.Body.atom) (toExpr p) (cmpE c)
  | .tt => mkConst ``Kernel.Body.tt
  | .ff => mkConst ``Kernel.Body.ff
  | .not p => mkApp (mkConst ``Kernel.Body.not) (bodyE p)
  | .and p q => mkApp2 (mkConst ``Kernel.Body.and) (bodyE p) (bodyE q)
  | .or p q => mkApp2 (mkConst ``Kernel.Body.or) (bodyE p) (bodyE q)
  | .iff p q => mkApp2 (mkConst ``Kernel.Body.iff) (bodyE p) (bodyE q)

/-- Quote an operator. -/
def operatorE : Operator → Expr
  | .collins => mkConst ``Operator.collins
  | .mcCallum => mkConst ``Operator.mcCallum
  | .lazard => mkConst ``Operator.lazard

private unsafe def evalCaseUnsafe (c : Name) : MetaM Corpus.Case :=
  evalExpr Corpus.Case (mkConst ``Corpus.Case) (mkConst c)

@[implemented_by evalCaseUnsafe]
private opaque evalCase (c : Name) : MetaM Corpus.Case

/-- Certify the corpus case `c` under `op` and kernel-check the certificate. Returns the
operator of the run, and the export and kernel times in milliseconds. -/
def replay (c : Name) (op : Operator) : MetaM (Operator × Nat × Nat) := do
  let case ← evalCase c
  let t0 ← IO.monoMsNow
  let (r, S, cert) ← match Cert.certify case.formula { operator := op } with
    | .ok x => pure x
    | .error e => throwError "{c}: {e}"
  -- `certify` has already checked a McCallum or Lazard certificate.
  unless r.operator != .collins || Cert.checkQE S cert do
    throwError "{c}: the compiled checker rejects the certificate"
  let t1 ← IO.monoMsNow
  let φ := mkApp (mkConst ``Corpus.Case.formula) (mkConst c)
  let n := toExpr case.free
  let view ← mkAppOptM ``Prenex.toView #[n, φ]
  let SE ← mkAppM ``Cert.Statement.mk #[n, ← mkAppM ``Prenex.View.prefix #[view],
    ← mkAppOptM ``QF.kernelBody #[none, ← mkAppM ``Prenex.View.matrix #[view]],
    bodyE S.ψ, operatorE S.operator]
  let certE := Hex.CAD.Tactic.Quote.cover (← Hex.Coverings.Tactic.Quote.make) cert
  let type ← mkEq (mkApp2 (mkConst ``Cert.checkQE) SE certE) (mkConst ``Bool.true)
  let decl := Declaration.thmDecl
    { name := (← mkFreshUserName `replay), levelParams := [], type
      value := ← mkEqRefl (mkConst ``Bool.true) }
  let t2 ← IO.monoMsNow
  match Lean.Kernel.Environment.addDecl (← getEnv).toKernelEnv (← getOptions) decl with
  | .ok _ => pure ()
  | .error e =>
    throwError "{c}: the kernel rejects the certificate: {e.toMessageData (← getOptions)}"
  return (r.operator, t1 - t0, (← IO.monoMsNow) - t2)

/-- `#cad_replay c op`: the certificate of the corpus case `c` under `op` is exported under `op`
and accepted by the kernel. -/
elab "#cad_replay " c:ident op:ident : command => liftTermElabM do
  let op ← match op.getId with
    | `collins => pure Operator.collins
    | `mcCallum => pure Operator.mcCallum
    | `lazard => pure Operator.lazard
    | _ => throwError "unknown operator {op.getId}"
  let c := `Hex.CAD.Corpus ++ c.getId
  let (used, _, _) ← replay c op
  unless used == op do throwError "{c}: the run fell back to {repr used}"

end Hex.CAD.Replay

#cad_replay disc mcCallum
#cad_replay sqrtExists mcCallum
#cad_replay quadraticNonneg mcCallum
#cad_replay inverseExists mcCallum
#cad_replay discriminantWitness mcCallum
#cad_replay disc collins
-- Lazard certificates, with members nullified below the root (`x y - a` over `x = a = 0`).
#cad_replay productValue lazard
#cad_replay quadraticRoot lazard
#cad_replay disc lazard
