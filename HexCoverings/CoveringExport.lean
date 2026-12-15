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
open Cert (Point Prod Known LevelInfo pointOf prodOf toK qfAtoms)

/-- Export a covering over the prefix `s`, with the projection of `op`. -/
def exportCover (atoms : List (Poly n)) (budget : Budget) (op : Operator := .collins) :
    Nat → Array RAN → List (LevelInfo n) → List (Tree n) → Option Cover
  | 0, _, _, _ => none
  | fuel + 1, s, path, children => do
    let k := s.size
    let fam := children.foldl (fun acc t => union acc t.info.boundary) []
    guard (k == 0 || budget.detSizeOk k fam)
    let famK := fam.map (toK (k + 1))
    let roots := (fam.map fun p =>
      ((rootsOver s p).toList.mergeSort fun a b => decide (a ≤ b)).toArray).toArray
    let reqs : List (Nat × Poly n) :=
      (path.zipIdx 1).flatMap (fun (l, j) => l.cell.bounds.filterMap fun k => (l.family[k]?).map (j, ·))
        ++ fam.map (k + 1, ·)
    let es := sortedEndpoints (children.map (·.info.cell))
    let defs ← (definingPolys k fam roots es).toList.mapM id
    let chain ← (es.toList.zip defs).mapM fun (b, d) => do
      let index ← (roots[d]?).bind (·.findIdx? (· == b))
      return { member := d, index, point := ← pointOf (s.push b) reqs budget }
    let at? (b : RAN) : Option Nat := es.findIdx? (· == b)
    let nodes ← children.mapM fun t => do
      let info := t.info
      let members ← info.boundary.mapM fun p => fam.findIdx? (· == p)
      let cell ← match info.cell with
        | .section r => (at? r).map Cell.section
        | .sector lo hi => do pure (Cell.sector (← lo.mapM at?) (← hi.mapM at?))
      let rc ← cell.resolve chain
      let point ← pointOf (s.push info.sample) reqs budget
      let path' := path ++ [{ cell := rc, family := fam, members : LevelInfo n }]
      match t with
      | .conflict _ =>
        let just := info.boundary ++ info.lower
        let known ← atoms.mapM fun a =>
          if Poly.level a ≤ k + 1 && (Poly.factors a).all just.contains then do
            let f := MvPoly.Kernel.toList a
            let sign ← signWitness point.sample f
            let factors ← if f.isEmpty then pure { c := 1, d := 1, factors := [] }
              else prodOf path' n f
            pure (some { sign, factors : Known })
          else pure none
        pure (Node.conflict cell members point known)
      | .split _ cs =>
        let sub ← exportCover atoms budget op fuel (s.push info.sample) path' cs
        pure (Node.split cell members point sub)
    -- Over `ℝ⁰` the products are unchecked, but McCallum's projection must still accept
    -- every required family (`projOK`).
    let (req, certs) ← if k == 0 && op == .collins then pure ([], []) else do
      let pts ← chain.mapM fun b => b.point.counts.map (b, ·)
      let fams := required k famK pts nodes
      let (qs, certs) ← match op with
        | .collins => pure (requiredProjection k famK fams, [])
        | .mcCallum =>
          let certs ← fams.mapM (famCerts k famK)
          pure (← requiredMcProjection k famK fams certs, certs)
      pure (← if k == 0 then pure [] else qs.mapM (prodOf path k), certs)
    let assign ← (List.range (2 * es.size + 1)).mapM fun i =>
      children.findIdx? fun t => Cert.chainIn es i t.info.cell
    return .mk famK req chain nodes assign certs

/-- Export a refutation certificate from a covering of `x₀`, with the projection of `op`. -/
def refutation (φ : QF n) (cover : List (Tree n)) (budget : Budget := {})
    (op : Operator := .collins) : Option RefutationCert :=
  if n = 0 then some (.mk [] [] [] [] [0])
  else exportCover (qfAtoms φ) budget op (n + 1) #[] [] cover

/-- Export a refutation certificate from a covering of `x₀` and check it with
`checkRefutationWith`: with McCallum's projection if it is accepted, and otherwise with
Collins'. Returns the operator with the certificate, or why Collins' export failed. -/
def refutationAuto (φ : QF n) (cover : List (Tree n)) (budget : Budget := {}) :
    Except String (Operator × RefutationCert) :=
  let checked (op : Operator) := (refutation φ cover budget op).filter
    (checkRefutationWith op n φ.kernelBody)
  match checked .mcCallum with
  | some cert => .ok (.mcCallum, cert)
  | none => match refutation φ cover budget with
    | some cert =>
      if checkRefutation n φ.kernelBody cert then .ok (.collins, cert)
      else .error "exported refutation rejected"
    | none => .error "refutation export failed"

end Hex.Coverings.Covering
