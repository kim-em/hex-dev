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
  projectionDeclineK? toK qfAtoms Counts Path memPath isRootOf aboveLo checkConflict kleene)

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
  let qss ← fams.mapM fun q => do
    tick
    match q with
    | [q] => match fam[q]? with
      | some f => Cert.projectionM tick k [f]
      | none => pure []
    | [q, d] => match fam[q]?, fam[d]? with
      | some f, some g => crossM tick k f g
      | _, _ => pure []
    | _ => pure []
  return eraseDupsOn id qss.flatten

/-! # Native pre-check

`checkRefutationWithM` is a ticked copy of `checkRefutationWith`, for the `nra` tactic's native
pre-check. With `tick = pure ()` in `Id` it is `checkRefutationWith` (`checkRefutationWithM_id`),
so a pre-check that runs to completion returns the kernel replay's verdict; a tick may still
stop it first (on heartbeats or cancellation in the tactic). -/

/-- `mcProjectionOf`, by `Hex.CAD.Cert.mcProjectionM`. -/
def mcProjectionOfM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (fam : List KPoly)
    (F : List Nat) (rc : Hex.CAD.Cert.ResCerts) : m (Option (List KPoly)) :=
  match F with
  | [q] => match fam[q]? with
    | some f => Hex.CAD.Cert.mcProjectionM tick k [f] rc
    | none => pure (some [])
  | [q, d] => match fam[q]?, fam[d]? with
    | some f, some g => Hex.CAD.Cert.mcProjectionM tick k [f, g] rc
    | _, _ => pure (some [])
  | _ => pure (some [])

/-- `mcProjectionsM` after the projections `acc`, as a tail-recursive loop. -/
def mcProjectionsM.go {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (fam : List KPoly) :
    List (List Nat) → List Hex.CAD.Cert.ResCerts → Array (List KPoly) →
      m (Option (List (List KPoly)))
  | [], _, acc => pure (some acc.toList)
  | F :: fams, certs, acc => do
    tick
    let some qs ← mcProjectionOfM tick k fam F (certs.headD {}) | return none
    mcProjectionsM.go tick k fam fams certs.tail (acc.push qs)

/-- `mcProjections`, running `tick` before each required family and through its projection
(`mcProjectionOfM`). -/
def mcProjectionsM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat) (fam : List KPoly)
    (fams : List (List Nat)) (certs : List Hex.CAD.Cert.ResCerts) :
    m (Option (List (List KPoly))) :=
  mcProjectionsM.go tick k fam fams certs #[]

/-- `requiredMcProjection`, by `mcProjectionsM`. -/
def requiredMcProjectionM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (k : Nat)
    (fam : List KPoly) (fams : List (List Nat)) (certs : List Hex.CAD.Cert.ResCerts := []) :
    m (Option (List KPoly)) := do
  return (← mcProjectionsM tick k fam fams certs).map fun qss => eraseDupsOn id qss.flatten

/-- `projOK`, running `tick` through the required projection and before each product check. -/
def projOKM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (op : Operator) (path : Path) (k : Nat)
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

/-- The chain points with their counts (`chain.mapM` of `Point.counts`), running `tick` before
each point, or `none` at the first point without counts. -/
def countsM {m : Type → Type} [Monad m] (tick : m Unit) (chain : List Bound) :
    m (Option (List (Bound × Counts))) :=
  go chain #[]
where
  /-- `countsM` after the points `acc`, as a tail-recursive loop. -/
  go : List Bound → Array (Bound × Counts) → m (Option (List (Bound × Counts)))
    | [], acc => pure (some acc.toList)
    | b :: bs, acc => do
      tick
      let some cs := b.point.counts | return none
      go bs (acc.push (b, cs))

mutual
/-- `checkNode`, running `tick` at every node and through `checkCoverM`. -/
def checkNodeM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (n : Nat) (φ : Kernel.Body)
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
`checkNodeM`. -/
def checkCoverM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (n : Nat) (φ : Kernel.Body)
    (op : Operator) : Nat → Path → Nat → Cover → m Bool
  | 0, _, _, _ => pure false
  | fuel + 1, path, k, .mk fam req chain children assign certs => do
    tick
    unless path.length == k && fam.all (fun f => f.all fun t => t.1.length == k + 1) do
      return false
    let some pts ← countsM tick chain | return false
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

/-- `checkRefutationWith`, running `tick` through the replay (`checkCoverM`). -/
def checkRefutationWithM {m : Type → Type} [Monad m] [MonadCharge m] (tick : m Unit) (op : Operator) (n : Nat)
    (φ : Kernel.Body) (cert : RefutationCert) : m Bool := do
  if !decide (φ.Valid n) then return false
  if n == 0 then
    return (kleene φ ((Kernel.atomPolys φ).map fun f =>
      some (Int.sign (f.foldl (fun acc t => acc + t.2) 0)))).1 == some false
  checkCoverM tick n φ op (2 * n + 2) [] 0 cert

/-- `crossM` with the trivial tick in `Id` is `cross`. -/
theorem crossM_id (k : Nat) (f g : KPoly) : Id.run (crossM (pure ()) k f g) = cross k f g := by
  rw [cross_eq_impl]
  simp only [crossM, crossImpl, Id.run_bind, Id.run_pure, idRun_flatMapM]

/-- `requiredProjectionM` with the trivial tick in `Id` is `requiredProjection`. -/
theorem requiredProjectionM_id (k : Nat) (fam : List KPoly) (fams : List (List Nat)) :
    Id.run (requiredProjectionM (pure ()) k fam fams) = requiredProjection k fam fams := by
  rw [requiredProjection_eq_impl]
  simp only [requiredProjectionM, requiredProjectionImpl, Id.run_bind, Id.run_pure,
    Chain.idRun_mapM, List.flatMap_def]
  congr 2
  apply List.map_congr_left
  intro q _
  match q with
  | [q] => rcases h : fam[q]? with _ | f <;> simp [h, Cert.projectionM_id]
  | [q, d] =>
    rcases h : fam[q]? with _ | f <;> rcases h' : fam[d]? with _ | g <;> simp [h, h', crossM_id]
  | [] => rfl
  | _ :: _ :: _ :: _ => rfl

/-- `mcProjectionOfM` with the trivial tick in `Id` is `mcProjectionOf`. -/
theorem mcProjectionOfM_id (k : Nat) (fam : List KPoly) (F : List Nat)
    (rc : Hex.CAD.Cert.ResCerts) :
    Id.run (mcProjectionOfM (pure ()) k fam F rc) = mcProjectionOf k fam F rc := by
  match F with
  | [q] =>
    rcases h : fam[q]? with _ | f <;>
      simp [mcProjectionOfM, mcProjectionOf, h, Hex.CAD.Cert.mcProjectionM_id]
  | [q, d] =>
    rcases h : fam[q]? with _ | f <;> rcases h' : fam[d]? with _ | g <;>
      simp [mcProjectionOfM, mcProjectionOf, h, h', Hex.CAD.Cert.mcProjectionM_id]
  | [] => rfl
  | _ :: _ :: _ :: _ => rfl

/-- The loop of `mcProjectionsM` with the trivial tick in `Id`, after the projections `acc`, is
`mcProjections` with `acc` prepended to its result. -/
theorem mcProjectionsM_go_id (k : Nat) (fam : List KPoly) :
    ∀ (fams : List (List Nat)) (certs : List Hex.CAD.Cert.ResCerts) (acc : Array (List KPoly)),
      Id.run (mcProjectionsM.go (pure ()) k fam fams certs acc) =
        (mcProjections k fam fams certs).map (acc.toList ++ ·)
  | [], _, acc => by simp [mcProjectionsM.go, mcProjections]
  | F :: fams, certs, acc => by
    simp only [mcProjectionsM.go, mcProjections, Id.run_bind, pure_bind]
    rw [← mcProjectionOfM_id]
    cases Id.run (mcProjectionOfM (pure ()) k fam F (certs.headD {})) with
    | none => rfl
    | some qs =>
      rw [mcProjectionsM_go_id k fam fams certs.tail (acc.push qs)]
      cases mcProjections k fam fams certs.tail <;> simp

/-- `mcProjectionsM` with the trivial tick in `Id` is `mcProjections`. -/
theorem mcProjectionsM_id (k : Nat) (fam : List KPoly) (fams : List (List Nat))
    (certs : List Hex.CAD.Cert.ResCerts) :
    Id.run (mcProjectionsM (pure ()) k fam fams certs) = mcProjections k fam fams certs := by
  simp [mcProjectionsM, mcProjectionsM_go_id]

/-- `requiredMcProjectionM` with the trivial tick in `Id` is `requiredMcProjection`. -/
theorem requiredMcProjectionM_id (k : Nat) (fam : List KPoly) (fams : List (List Nat))
    (certs : List Hex.CAD.Cert.ResCerts) :
    Id.run (requiredMcProjectionM (pure ()) k fam fams certs) =
      requiredMcProjection k fam fams certs := by
  rw [requiredMcProjection_eq_impl]
  simp only [requiredMcProjectionM, requiredMcProjectionImpl, Id.run_bind, Id.run_pure,
    mcProjectionsM_id, mcProjectionsArr_toArray]

/-- `projOKM` with the trivial tick in `Id` is `projOK`. -/
theorem projOKM_id (op : Operator) (path : Path) (k : Nat) (fam : List KPoly)
    (fams : List (List Nat)) (req : List Prod) (certs : List Hex.CAD.Cert.ResCerts) :
    Id.run (projOKM (pure ()) op path k fam fams req certs) =
      projOK op path k fam fams req certs := by
  cases op with
  | collins =>
    by_cases hk : k = 0
    · simp [projOKM, projOK, hk]
    · simp only [projOKM, projOK]
      by_cases hl : (requiredProjection k fam fams).length = req.length <;>
        simp [hk, hl, requiredProjectionM_id]
  | mcCallum =>
    simp only [projOKM, projOK, Id.run_bind]
    rw [requiredMcProjectionM_id]
    cases requiredMcProjection k fam fams certs with
    | none => rfl
    | some qs =>
      by_cases hk : k = 0
      · simp [hk]
      · by_cases hl : qs.length = req.length <;> simp [hk, hl]

/-- The loop of `countsM` with the trivial tick in `Id`, after the points `acc`, pairs each chain
point with its counts, failing if one has none, and prepends `acc`. -/
theorem countsM_go_id : ∀ (chain : List Bound) (acc : Array (Bound × Counts)),
    Id.run (countsM.go (pure ()) chain acc) =
      (chain.mapM fun (b : Bound) => b.point.counts.map (b, ·)).map (acc.toList ++ ·)
  | [], acc => by simp [countsM.go]
  | b :: bs, acc => by
    simp only [countsM.go, Id.run_bind, List.mapM_cons]
    cases b.point.counts with
    | none => rfl
    | some cs =>
      rw [countsM_go_id bs (acc.push (b, cs))]
      cases bs.mapM (fun b => b.point.counts.map (b, ·)) <;> simp

/-- `countsM` with the trivial tick in `Id` pairs each chain point with its counts, or is `none`
if one has none. -/
theorem countsM_id (chain : List Bound) :
    Id.run (countsM (pure ()) chain) = chain.mapM fun b => b.point.counts.map (b, ·) := by
  simp [countsM, countsM_go_id]

mutual
/-- `checkNodeM` with the trivial tick in `Id` is `checkNode`. -/
theorem checkNodeM_id (n : Nat) (φ : Kernel.Body) (op : Operator) :
    ∀ (fuel : Nat) (path : Path) (k : Nat) (fam : List KPoly) (chain : List Bound)
      (pts : List (Bound × Counts)) (node : Node),
      Id.run (checkNodeM (pure ()) n φ op fuel path k fam chain pts node) =
        checkNode n φ op fuel path k fam chain pts node
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, path, k, fam, chain, pts, node => by
    simp only [checkNodeM, checkNode, pure_bind]
    rcases hh : node.head with ⟨cell, members, point⟩
    cases cell.resolve chain with
    | none => rfl
    | some rc =>
      cases point.counts with
      | none => cases rc <;> rfl
      | some cs =>
        simp only
        cases (point.sample.coords.length == k + 1 && members.all (· < fam.length) &&
            memPath cs path && rc.mem cs (k + 1) fam &&
            checkSectorWalk cs (k + 1) fam pts members cell &&
            childOK op fam members cs (k + 1)) with
        | false => rfl
        | true =>
          cases node with
          | conflict => rfl
          | split _ _ _ cover =>
            by_cases h : k + 2 ≤ n <;>
              simp [h, checkCoverM_id n φ op fuel]

/-- `checkCoverM` with the trivial tick in `Id` is `checkCover`. -/
theorem checkCoverM_id (n : Nat) (φ : Kernel.Body) (op : Operator) :
    ∀ (fuel : Nat) (path : Path) (k : Nat) (cover : Cover),
      Id.run (checkCoverM (pure ()) n φ op fuel path k cover) = checkCover n φ op fuel path k cover
  | 0, _, _, _ => rfl
  | fuel + 1, path, k, .mk fam req chain children assign certs => by
    simp only [checkCoverM, checkCover, Id.run_bind, Chain.idRun_ite, Id.run_pure, countsM_id]
    cases (path.length == k && fam.all fun f => f.all fun t => t.1.length == k + 1) with
    | false => rfl
    | true =>
      simp only [ite_true, Bool.true_and]
      cases chain.mapM (fun b => b.point.counts.map (b, ·)) with
      | none => rfl
      | some pts =>
        simp only [Id.run_bind, Chain.idRun_ite, Id.run_pure, projOKM_id, idRun_allM,
          checkNodeM_id n φ op fuel]
        cases ((pts.all fun (b, cs) => b.point.sample.coords.length == k + 1 &&
            memPath cs path && isRootOf cs (k + 1) fam b.member b.index) &&
          (pts.zip (pts.drop 1)).all fun ((b, _), (_, cs')) =>
            aboveLo cs' (k + 1) fam (some (b.member, b.index))) <;>
          cases projOK op path k fam (required k fam pts children) req certs <;>
          cases children.all (checkNode n φ op fuel path k fam chain pts) <;> rfl
end

/-- `checkRefutationWithM` with the trivial tick in `Id` is `checkRefutationWith`. -/
theorem checkRefutationWithM_id (op : Operator) (n : Nat) (φ : Kernel.Body)
    (cert : RefutationCert) :
    Id.run (checkRefutationWithM (pure ()) op n φ cert) = checkRefutationWith op n φ cert := by
  unfold checkRefutationWithM checkRefutationWith
  by_cases h : φ.Valid n <;> cases n <;> simp [h, checkCoverM_id]

/--
info: 'Hex.Coverings.Covering.checkRefutationWithM_id' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms checkRefutationWithM_id

/-- Export a covering over the prefix `s` with the projection of `op`, running `tick` before
each chain point, child, atom and required family. The error says why export failed, naming
the export limit when one was hit. -/
def exportCoverM {m : Type → Type} [Monad m] [MonadCharge m] [Factorizer m] (tick : m Unit) (atoms : List (Poly n))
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
            if (← (Factorizer.factors tick a : m _)).all just.contains then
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
      if let some e := projectionDeclineK? budget.projectionSize budget.projectionRemedy n qs then
        throw e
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
def refutationM {m : Type → Type} [Monad m] [MonadCharge m] [Factorizer m] (tick : m Unit) (φ : QF n) (cover : List (Tree n))
    (budget : Budget := {}) (op : Operator := .collins) : ExceptT String m RefutationCert :=
  if n = 0 then pure (.mk [] [] [] [] [0])
  else exportCoverM tick (qfAtoms φ) budget op (n + 1) #[] [] cover

/-- Export a refutation certificate from a covering of `x₀`, with the projection of `op`. -/
def refutation (φ : QF n) (cover : List (Tree n)) (budget : Budget := {})
    (op : Operator := .collins) : Except String RefutationCert :=
  Id.run (refutationM (pure ()) φ cover budget op).run

mutual
/-- Every resultant witness of a covering of level `k + 1` and of those below it has
`Kron.pointFor`'s point (`Hex.CAD.Cert.ResCerts.canonical`), running `tick` before each witness
(`Hex.CAD.Cert.ResCerts.canonicalM`). `refutationAutoM` declines a certificate for which it is
`false` before checking it. `Cover.canonical` is its run at `Id` with the no-op tick. -/
def Cover.canonicalM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) : Cover → m Bool
  | .mk _ _ _ children _ certs => do
    if !(← certs.allM (·.canonicalM tick k)) then return false
    Node.canonicalM tick k children

/-- `Cover.canonicalM` of the cover of every split among `ns`, children of a covering of level
`k + 1`. -/
def Node.canonicalM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) :
    List Node → m Bool
  | [] => pure true
  | .conflict .. :: ns => Node.canonicalM tick k ns
  | .split _ _ _ c :: ns => do
    if !(← c.canonicalM tick (k + 1)) then return false
    Node.canonicalM tick k ns
end

/-- `Cover.canonicalM` at `Id` with the no-op tick. -/
def Cover.canonical (k : Nat) (c : Cover) : Bool := Id.run (c.canonicalM (pure ()) k)

/-- The reason `why` that Collins' certificate failed, followed on a second line by the reason
`mc` that McCallum's was not used, unless the two are the same. -/
def fallbackReason (why mc : String) : String :=
  if why == mc then why else s!"{why}\nMcCallum's projection was not used: {mc}"

/-- Export a refutation certificate from a covering of `x₀` and check it with
`checkRefutationWith`: with McCallum's projection if it is exported and accepted, and with
Collins' when McCallum's export fails or its check rejects it. Runs `tick` through both exports,
both canonical-point pre-checks (`Cover.canonicalM`) and both checks (`checkRefutationWithM`).
Returns the operator with the certificate, or why it declined. A certificate with a witness
whose point is not `Kron.pointFor`'s (`Cover.canonicalM`) is declined (`Hex.CAD.Cert.nonCanonical`)
before it is checked, so that a wide point is never evaluated; a McCallum certificate declined so
is not retried with Collins'. When Collins' certificate fails, the decline also says why
McCallum's was not used (`fallbackReason`). -/
def refutationAutoM {m : Type → Type} [Monad m] [MonadCharge m] [Factorizer m] (tick : m Unit) (φ : QF n)
    (cover : List (Tree n)) (budget : Budget := {}) :
    m (Except String (Operator × RefutationCert)) := do
  let declined := s!"exported refutation declined: {Hex.CAD.Cert.nonCanonical}"
  let mut mc := ""
  match ← (refutationM tick φ cover budget .mcCallum).run with
  | .ok cert =>
    if !(← cert.canonicalM tick 0) then return .error declined
    if ← checkRefutationWithM tick .mcCallum n φ.kernelBody cert then
      return .ok (.mcCallum, cert)
    mc := "its certificate was rejected"
  | .error e => mc := s!"refutation export failed: {e}"
  match ← (refutationM tick φ cover budget).run with
  | .ok cert =>
    if !(← cert.canonicalM tick 0) then return .error (fallbackReason declined mc)
    return if ← checkRefutationWithM tick .collins n φ.kernelBody cert then .ok (.collins, cert)
      else .error (fallbackReason "internal error: exported refutation rejected" mc)
  | .error e => return .error (fallbackReason s!"refutation export failed: {e}" mc)

/-- `refutationAutoM` without ticks. -/
def refutationAuto (φ : QF n) (cover : List (Tree n)) (budget : Budget := {}) :
    Except String (Operator × RefutationCert) :=
  Id.run (refutationAutoM (pure ()) φ cover budget)

end Hex.Coverings.Covering
