/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Covering
public import HexCoverings.RefuteExport

@[expose] public section

/-!
Export of covering-characterization certificates (`Covering.Cover`) from a
covering tree of `search`.

The family of a covering is the union of its children's boundaries, its chain
the sorted endpoints of the children's cells, and the defining polynomial of a
chain point is chosen by `definingPolys`, as in the search's
`coveringPairs`. The required projection of the operator is computed by the
checker's own `required` and `requiredProjection` (or `requiredMcProjection`) on the
exported chain and children, and factored over the path. Its members are
factors of the projection the search generalized with, under either
`Budget.characterization`, so the factors are in the subfamilies of the
ancestor cells. Under McCallum's projection each covering carries the chain
certificates of its required families (`famCerts`). McCallum's projection may
refuse a required family, a resultant above the replayed determinant size may have
no accepted chain certificate, or a member may be nullified over a child's point;
`refutationAuto` then falls back to Collins' projection for the whole
certificate.
-/

namespace Hex.Coverings.Covering

open Hex Hex.RealFormula
open Cert (Point Prod Known LevelInfo need needM pointOf prodOf prodOfM toK qfAtoms)

/-- `cross`, running `tick` before every principal subresultant coefficient and inside its
determinant. -/
def crossM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (f g : KPoly) :
    m (List KPoly) := do
  let tf := (DensePoly.reducta (view k f)).eraseDups
  let tg := (DensePoly.reducta (view k g)).eraseDups
  let qs ← tf.flatMapM fun r => tg.flatMapM fun s => pscsM tick r s
  return ((qs.map MvPoly.Kernel.toList).filter fun q => !q.isEmpty).eraseDups

/-- `requiredProjection`, running `tick` before each required family and through its
determinants. -/
def requiredProjectionM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (fam : List KPoly)
    (fams : List (List Nat)) : m (List KPoly) := do
  let mut out : List KPoly := []
  for q in fams do
    tick
    out := out ++ (← match q with
      | [q] => match fam[q]? with
        | some f => Cert.projectionM tick k [f]
        | none => pure []
      | [q, d] => match fam[q]?, fam[d]? with
        | some f, some g => crossM tick k f g
        | _, _ => pure []
      | _ => pure [])
  return out.eraseDups

/-- Export a covering over the prefix `s` with the projection of `op`, running `tick` before
each chain point, child, atom and required family. The error says why export failed, naming
the export limit when one was hit. -/
def exportCoverM {m : Type → Type} [Monad m] (tick : m Unit) (atoms : List (Poly n))
    (budget : Budget) (op : Operator := .collins) : Nat → Array RAN → List (LevelInfo n) →
    List (Tree n) → ExceptT String m Cover
  | 0, _, _, _ => throw "internal error: export fuel exhausted"
  | fuel + 1, s, path, children => do
    tick
    let k := s.size
    let fam := unionAll (children.map (·.info.boundary))
    let famK := fam.map (toK (k + 1))
    let roots ← fam.toArray.mapM fun p => do
      tick
      return ((rootsOver s p).toList.mergeSort fun a b => decide (a ≤ b)).toArray
    let reqs : List (Nat × Poly n) :=
      (path.zipIdx 1).flatMap (fun (l, j) => l.cell.bounds.filterMap fun k => (l.family[k]?).map (j, ·))
        ++ fam.map (k + 1, ·)
    let es := sortedEndpoints (children.map (·.info.cell))
    let defs ← need ((definingPolys k fam roots es).toList.mapM id)
      "internal error: a chain point without a defining polynomial"
    let chain ← (es.toList.zip defs).mapM fun (b, d) => do
      tick
      let index ← need ((roots[d]?).bind (·.findIdx? (· == b)))
        "internal error: a chain point is not a root of its defining polynomial"
      return { member := d, index, point := ← pointOf (s.push b) reqs budget }
    let at? (b : RAN) : Option Nat := es.findIdx? (· == b)
    let nodes ← children.mapM fun t => do
      tick
      let info := t.info
      let members ← need (info.boundary.mapM fun p => fam.findIdx? (· == p))
        "internal error: a boundary polynomial outside the family"
      let cell ← need (match info.cell with
        | .section r => (at? r).map Cell.section
        | .sector lo hi => do pure (Cell.sector (← lo.mapM at?) (← hi.mapM at?)))
        "internal error: a cell endpoint outside the chain"
      let rc ← need (cell.resolve chain) "internal error: a cell does not resolve on the chain"
      let point ← pointOf (s.push info.sample) reqs budget
      let path' := path ++ [{ cell := rc, family := fam, members : LevelInfo n }]
      match t with
      | .conflict _ =>
        let just := info.boundary ++ info.lower
        let known ← atoms.mapM fun a => do
          tick
          -- Factor `a` only once its level qualifies, as the short-circuit `&&` did.
          if Poly.level a ≤ k + 1 then
            if (← (Poly.factorsM tick a : m _)).all just.contains then
              let f := MvPoly.Kernel.toList a
              let sign ← need (signWitness point.sample f)
                "internal error: no sign witness for an atom"
              let factors ← if f.isEmpty then pure { c := 1, d := 1, factors := [] } else
                needM (prodOfM tick path' n f)
                  "internal error: an atom is not a product of factors"
              pure (some { sign, factors : Known })
            else pure none
          else pure none
        pure (Node.conflict cell members point known)
      | .split _ cs =>
        let sub ← exportCoverM tick atoms budget op fuel (s.push info.sample) path' cs
        pure (Node.split cell members point sub)
    -- Over `ℝ⁰` the products are unchecked, but McCallum's projection must still accept
    -- every required family (`projOK`).
    let (req, certs) ← if k == 0 && op == .collins then pure ([], []) else do
      let pts ← need (chain.mapM fun b => b.point.counts.map (b, ·))
        "internal error: a chain point without root counts"
      let fams := required k famK pts nodes
      let (qs, certs) ← match op with
        | .collins => pure ((← (requiredProjectionM tick k famK fams : m _)), [])
        | .mcCallum => do
          let certs ← fams.mapM fun F => do
            tick
            need (famCerts k famK F)
              "McCallum: a large resultant has no accepted chain certificate"
          tick
          let qs ← need (requiredMcProjection k famK fams certs)
            "McCallum's projection refuses a required family"
          pure (qs, certs)
      let req ← if k == 0 then pure [] else qs.mapM fun q => do
        tick
        needM (prodOfM tick path k q)
          "internal error: a projection member is not a product of path factors"
      pure (req, certs)
    let assign ← (List.range (2 * es.size + 1)).mapM fun i => do
      tick
      need (children.findIdx? fun t => Cert.chainIn es i t.info.cell)
        "internal error: a chain cell outside every child"
    return .mk famK req chain nodes assign certs

/-- Export a refutation certificate from a covering of `x₀` with the projection of `op`,
running `tick` through the export (`exportCoverM`). -/
def refutationM {m : Type → Type} [Monad m] (tick : m Unit) (φ : QF n) (cover : List (Tree n))
    (budget : Budget := {}) (op : Operator := .collins) : ExceptT String m RefutationCert :=
  if n = 0 then pure (.mk [] [] [] [] [0])
  else exportCoverM tick (qfAtoms φ) budget op (n + 1) #[] [] cover

/-- Export a refutation certificate from a covering of `x₀`, with the projection of `op`. -/
def refutation (φ : QF n) (cover : List (Tree n)) (budget : Budget := {})
    (op : Operator := .collins) : Except String RefutationCert :=
  Id.run (refutationM (pure ()) φ cover budget op).run

/-- Export a refutation certificate from a covering of `x₀` and check it with
`checkRefutationWith`: with McCallum's projection if it is exported and accepted, and otherwise
with Collins'. Runs `tick` through both exports and before each check. Returns the operator with
the certificate, or why Collins' export failed. -/
def refutationAutoM {m : Type → Type} [Monad m] (tick : m Unit) (φ : QF n)
    (cover : List (Tree n)) (budget : Budget := {}) :
    m (Except String (Operator × RefutationCert)) := do
  if let .ok cert ← (refutationM tick φ cover budget .mcCallum).run then
    tick
    if checkRefutationWith .mcCallum n φ.kernelBody cert then return .ok (.mcCallum, cert)
  match ← (refutationM tick φ cover budget).run with
  | .ok cert =>
    tick
    return if checkRefutation n φ.kernelBody cert then .ok (.collins, cert)
      else .error "exported refutation rejected"
  | .error e => return .error s!"refutation export failed: {e}"

/-- `refutationAutoM` without ticks. -/
def refutationAuto (φ : QF n) (cover : List (Tree n)) (budget : Budget := {}) :
    Except String (Operator × RefutationCert) :=
  Id.run (refutationAutoM (pure ()) φ cover budget)

end Hex.Coverings.Covering
