/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCAD.Cert
public import HexCoverings.LaplaceWork

@[expose] public section

/-!
Compiled estimate of the Laplace expansion work of kernel replay of a quantifier-elimination
certificate (`Hex.Coverings.LaplaceWork`): every cover checks the projection of its family under
the statement's operator (`projOK`). Collins' projection is skipped at the root; McCallum's and
Lazard's are checked there too.
-/

namespace Hex.CAD.Cert.LaplaceWork

open Hex.Coverings.LaplaceWork

/-- The estimated work of `projOK op path k fam proj rc` on an exported cover the checker accepts:
none for Collins' projection over `ℝ⁰` (`k = 0`), which `projOK` short-circuits. Off export the
estimate can be off in either direction (`Hex.Coverings.LaplaceWork`). -/
def projOK (op : Operator) (k : Nat) (fam : List KPoly) (rc : ResCerts) : Work :=
  match op with
  | .collins => if k == 0 then {} else projection k fam
  | .mcCallum | .lazard => mcCallum k fam rc

/-- The covers of a covering of level `k + 1`, each with the base dimension `k` of its level, in
the order `checkCover` reaches them. -/
partial def covers (k : Nat) : Cover → List (Nat × List KPoly × ResCerts)
  | .mk fam _ _ _ children _ _ _ rc =>
    (k, fam, rc) :: children.flatMap fun
      | .split _ _ _ c _ => covers (k + 1) c
      | .leaf .. => []

/-- The estimated work of `checkQE S cert` on an exported certificate it accepts; off export the
estimate can be off in either direction (`Hex.Coverings.LaplaceWork`). For nonzero arity, a
projection that recurs with the same base dimension and family is counted once, at its first
cover, approximating the kernel's reuse of recurring subterms even when the covers carry
different resultant evidence. -/
def qe (S : Statement) (cert : QECert) : Work :=
  if S.arity == 0 then {} else
  let distinct := Hex.Coverings.eraseDupsOn (fun (k, fam, _) => (k, fam)) (covers 0 cert)
  sum distinct fun (k, fam, rc) => projOK S.operator k fam rc

end Hex.CAD.Cert.LaplaceWork
