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
certificates of its required families (`famCertsM`). McCallum's projection may
refuse a required family, a resultant above the replayed determinant size may have
no accepted chain certificate, or a member may be nullified over a child's point;
`refutationAuto` then falls back to Collins' projection for the whole
certificate.
-/

namespace Hex.Coverings.Covering

open Hex Hex.RealFormula
open Cert (Point Prod Known LevelInfo Request pathRequests need needM pointOfM prodOf prodOfM
  toK qfAtoms Counts Path memPath isRootOf aboveLo checkConflict kleene)

/-- `cross`, running `tick` as `pscsM` (before every Brown step). -/
def crossM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (f g : KPoly) :
    m (List KPoly) := do
  let tf := eraseDupsOn viewKey (DensePoly.reducta (view k f))
  let tg := eraseDupsOn viewKey (DensePoly.reducta (view k g))
  let qs ← tf.flatMapM fun r => tg.flatMapM fun s => pscsM tick r s
  return eraseDupsOn id ((qs.map MvPoly.Kernel.toList).filter fun q => !q.isEmpty)

/-- `requiredProjection`, running `tick` before each required family and through its
projections (`Cert.projectionM` for a singleton, `crossM` for a pair). -/
def requiredProjectionM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (fam : List KPoly)
    (fams : List (List Nat)) : m (List KPoly) := do
  let mut out : Array KPoly := #[]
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
  return eraseDupsOn id out.toList

/-! # Native pre-check

`checkRefutationWithM` is a ticked copy of `checkRefutationWith`, for the `nra` tactic's native
pre-check. It is native only and is not proved equal to `checkRefutationWith`: the kernel
evaluates `checkRefutationWith` independently, so these functions only decide whether a
certificate is rejected before the kernel replay. -/

/-- `requiredMcProjection`, running `tick` before each required family and through its
resultants (`Hex.CAD.Cert.mcProjectionM`). Native only (see the section header). -/
def requiredMcProjectionM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat)
    (fam : List KPoly) (fams : List (List Nat)) (certs : List Hex.CAD.Cert.ResCerts := []) :
    m (Option (List KPoly)) := do
  let mut out : Array KPoly := #[]
  let mut certs := certs
  for F in fams do
    tick
    let rc := certs.headD {}
    certs := certs.tail
    let qs? ← match F with
      | [q] => match fam[q]? with
        | some f => Hex.CAD.Cert.mcProjectionM tick k [f] rc
        | none => pure (some [])
      | [q, d] => match fam[q]?, fam[d]? with
        | some f, some g => Hex.CAD.Cert.mcProjectionM tick k [f, g] rc
        | _, _ => pure (some [])
      | _ => pure (some [])
    let some qs := qs? | return none
    out := out ++ qs
  return some (eraseDupsOn id out.toList)

/-- `projOK`, running `tick` through the required projection and before each product check.
Native only (see the section header). -/
def projOKM {m : Type → Type} [Monad m] (tick : m Unit) (op : Operator) (path : Path) (k : Nat)
    (fam : List KPoly) (fams : List (List Nat)) (req : List Prod)
    (certs : List Hex.CAD.Cert.ResCerts := []) : m Bool := do
  let qs ← match op with
    | .collins =>
      if k == 0 then return true
      requiredProjectionM tick k fam fams
    | .mcCallum => do
      let some qs ← requiredMcProjectionM tick k fam fams certs | return false
      if k == 0 then return true
      pure qs
  if qs.length != req.length then return false
  (qs.zip req).allM fun (q, pr) => do tick; pure (pr.check path k q)

mutual
/-- `checkNode`, running `tick` at every node and through `checkCoverM`. Native only (see the
section header). -/
def checkNodeM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (φ : Kernel.Body)
    (op : Operator) : Nat → Path → Nat → List KPoly → List Bound → List (Bound × Counts) →
    Node → m Bool
  | 0, _, _, _, _, _, _ => pure false
  | fuel + 1, path, k, fam, chain, pts, node => do
    tick
    let (cell, members, point) := node.head
    let (some rc, some cs) := (cell.resolve chain, point.counts) | return false
    let path' := path ++ [{ cell := rc, family := fam, members }]
    let len := fam.length
    unless point.sample.coords.length == k + 1 &&
        members.all (· < len) &&
        memPath cs path && rc.mem cs (k + 1) fam &&
        checkSectorWalk cs (k + 1) fam pts members cell &&
        childOK op fam members cs (k + 1) do
      return false
    match node with
    | .conflict _ _ _ atoms => return checkConflict n φ path' (k + 1) point.sample atoms
    | .split _ _ _ cover =>
      if !decide (k + 2 ≤ n) then return false
      checkCoverM tick n φ op fuel path' (k + 1) cover

/-- `checkCover`, running `tick` at every cover and chain point and through `projOKM` and
`checkNodeM`. Native only (see the section header). -/
def checkCoverM {m : Type → Type} [Monad m] (tick : m Unit) (n : Nat) (φ : Kernel.Body)
    (op : Operator) : Nat → Path → Nat → Cover → m Bool
  | 0, _, _, _ => pure false
  | fuel + 1, path, k, .mk fam req chain children assign certs => do
    tick
    unless path.length == k && fam.all (fun f => f.all fun t => t.1.length == k + 1) do
      return false
    let mut acc : Array (Bound × Counts) := #[]
    for b in chain do
      tick
      let some cs := b.point.counts | return false
      acc := acc.push (b, cs)
    let pts := acc.toList
    unless pts.all (fun (b, cs) => b.point.sample.coords.length == k + 1 && memPath cs path &&
          isRootOf cs (k + 1) fam b.member b.index) &&
        (pts.zip (pts.drop 1)).all (fun ((b, _), (_, cs')) =>
          aboveLo cs' (k + 1) fam (some (b.member, b.index))) do
      return false
    unless ← projOKM tick op path k fam (required k fam pts children) req certs do return false
    unless ← children.allM (checkNodeM tick n φ op fuel path k fam chain pts) do return false
    return assign.length == 2 * pts.length + 1 &&
      assign.zipIdx.all fun (c, i) => match children[c]? with
        | some child => child.head.1.contains i
        | none => false
end

/-- `checkRefutationWith`, running `tick` through the replay (`checkCoverM`). Native only (see
the section header). -/
def checkRefutationWithM {m : Type → Type} [Monad m] (tick : m Unit) (op : Operator) (n : Nat)
    (φ : Kernel.Body) (cert : RefutationCert) : m Bool := do
  if !decide (φ.Valid n) then return false
  if n == 0 then
    return (kleene φ ((Kernel.atomPolys φ).map fun f =>
      some (Int.sign (f.foldl (fun acc t => acc + t.2) 0)))).1 == some false
  checkCoverM tick n φ op (2 * n + 2) [] 0 cert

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
    let famIdx := indexOf fam
    let roots ← fam.toArray.mapM fun p => do
      tick
      return ((← rootsOverM tick s p).toList.mergeSort fun a b => decide (a ≤ b)).toArray
    -- Every point of this covering needs facts for the path bounds and the family; their
    -- roots were isolated once, over the path prefixes and over `s`.
    let reqs : List (Request n) :=
      pathRequests path ++ (fam.zip roots.toList).map fun (p, rs) => Request.of (k + 1) p rs
    let es := sortedEndpoints (children.map (·.info.cell))
    let defs ← need ((definingPolys k fam roots es).toList.mapM id)
      "internal error: a chain point without a defining polynomial"
    let chain ← (es.toList.zip defs).mapM fun (b, d) => do
      tick
      let index ← need ((roots[d]?).bind (·.findIdx? (· == b)))
        "internal error: a chain point is not a root of its defining polynomial"
      return { member := d, index, point := ← pointOfM tick (s.push b) reqs budget }
    let table := endpointTable es
    let at? := endpointIndex es table
    let nodes ← children.mapM fun t => do
      tick
      let info := t.info
      let members := Cert.sortIndices (← need (info.boundary.mapM fun p => famIdx[p.termsList]?)
        "internal error: a boundary polynomial outside the family")
      let cell ← need (match info.cell with
        | .section r => (at? r).map Cell.section
        | .sector lo hi => do pure (Cell.sector (← lo.mapM at?) (← hi.mapM at?)))
        "internal error: a cell endpoint outside the chain"
      let rc ← need (cell.resolve chain) "internal error: a cell does not resolve on the chain"
      let point ← pointOfM tick (s.push info.sample) reqs budget
      let path' := path ++ [{ cell := rc, family := fam, members, roots : LevelInfo n }]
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
            need (← (famCertsM tick k famK F : m _))
              "McCallum: a large resultant has no accepted chain certificate"
          let qs ← need (← (requiredMcProjectionM tick k famK fams certs : m _))
            "McCallum's projection refuses a required family"
          pure (qs, certs)
      let req ← if k == 0 then pure [] else qs.mapM fun q => do
        tick
        needM (prodOfM tick path k q)
          "internal error: a projection member is not a product of path factors"
      pure (req, certs)
    let owners := slotOwners es (children.map (·.info.cell))
    let assign ← (List.range (2 * es.size + 1)).mapM fun i => do
      tick
      need (match owners with
        | some o => o[i]!
        | none => children.findIdx? fun t => Cert.chainIn es i t.info.cell)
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

/-- Every resultant witness of a covering of level `k + 1` and of those below it has
`Kron.pointFor`'s point (`Hex.CAD.Cert.ResCerts.canonical`). It is `partial`: it runs only in
compiled code (`refutationAutoM`'s pre-validation, and tests), never in the kernel. -/
partial def Cover.canonical (k : Nat) : Cover → Bool
  | .mk _ _ _ children _ certs =>
    certs.all (·.canonical k) && children.all fun
      | .conflict .. => true
      | .split _ _ _ c => c.canonical (k + 1)

/-- Export a refutation certificate from a covering of `x₀` and check it with
`checkRefutationWith`: with McCallum's projection if it is exported and accepted, and otherwise
with Collins'. Runs `tick` through both exports and both checks (`checkRefutationWithM`).
Returns the operator with the certificate, or why Collins' export failed. A certificate with a
witness whose point is not `Kron.pointFor`'s (`Cover.canonical`) is declined
(`Hex.CAD.Cert.nonCanonical`) before it is checked, so that a wide point is never evaluated. -/
def refutationAutoM {m : Type → Type} [Monad m] (tick : m Unit) (φ : QF n)
    (cover : List (Tree n)) (budget : Budget := {}) :
    m (Except String (Operator × RefutationCert)) := do
  let declined := s!"exported refutation declined: {Hex.CAD.Cert.nonCanonical}"
  if let .ok cert ← (refutationM tick φ cover budget .mcCallum).run then
    if !cert.canonical 0 then return .error declined
    if ← checkRefutationWithM tick .mcCallum n φ.kernelBody cert then
      return .ok (.mcCallum, cert)
  match ← (refutationM tick φ cover budget).run with
  | .ok cert =>
    if !cert.canonical 0 then return .error declined
    return if ← checkRefutationWithM tick .collins n φ.kernelBody cert then .ok (.collins, cert)
      else .error "exported refutation rejected"
  | .error e => return .error s!"refutation export failed: {e}"

/-- `refutationAutoM` without ticks. -/
def refutationAuto (φ : QF n) (cover : List (Tree n)) (budget : Budget := {}) :
    Except String (Operator × RefutationCert) :=
  Id.run (refutationAutoM (pure ()) φ cover budget)

end Hex.Coverings.Covering
