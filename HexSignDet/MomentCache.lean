/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexSignDet.Produce

public section

/-! Moment data shared by every domain on one head.

A moment row's reduction and signed remainder chain depend only on the head,
the reduced operands and the exponent row, not on the interval endpoints. A
`MomentCache` keeps them, together with the result of replaying both, for
reuse by later domains with the same head. Each entry carries the producer
equations and the exact replay result as proofs, so the first component of
`buildPreparedWith` is `buildPrepared` (`buildPreparedWith_eq`) and
`Replay.checkWith` the same value as `Replay.check` (`Replay.checkWith_eq`).
Endpoint signs, variations, systems and supports are recomputed for every
domain. -/
namespace Hex.SignDet

open scoped Hex

variable {E : Type u} {Ctx : Type v} [Zero E] [DecidableEq E]
  [One E] [Add E] [Sub E] [Mul E] [NatCast E]

/-- The row-shape or reduction guard of `checkMoment`. -/
@[expose] def rowCheck (sign : E → Int) (p : DensePoly E) (qs : List (DensePoly E))
    (es : List Nat) : Option (Reduction E) → Bool
  | none => decide (qs.length = es.length) && es.all (· ≤ 2)
  | some r => r.check sign p qs es

section
variable [DecidableEq Ctx]

/-- The endpoint sign and variation checks of `TarskiCertificate.checkQuery`. -/
@[expose] def checkEndpointSigns (sign : E → Int) (a b : Endpoint E) (value : Int)
    (cert : TarskiCertificate E E Ctx) : Bool :=
  decide (cert.lowerSigns =
    TarskiCertificate.signs sign (EndpointSigns.ofSign sign) cert.remainders.chain a) &&
  decide (cert.upperSigns =
    TarskiCertificate.signs sign (EndpointSigns.ofSign sign) cert.remainders.chain b) &&
  cert.lowerSigns.toList.all (fun s => -1 ≤ s && s ≤ 1) &&
  cert.upperSigns.toList.all (fun s => -1 ≤ s && s ≤ 1) &&
  decide (cert.lowerVariations = signVar cert.lowerSigns.toList) &&
  decide (cert.upperVariations = signVar cert.upperSigns.toList) &&
  decide (value = (cert.lowerVariations : Int) - cert.upperVariations)

/-- `TarskiCertificate.check` without replaying the query chain. -/
@[expose] def checkUnshared (sign : E → Int) (context : Ctx) (p f : DensePoly E)
    (a b : Endpoint E) (value : Int) (cert : TarskiCertificate E E Ctx) : Bool :=
  TarskiCertificate.checkBindings context p f a b value cert &&
    TarskiCertificate.checkDomain sign (EndpointSigns.ofSign sign) p a b cert.squarefree &&
    checkEndpointSigns sign a b value cert

/-- The checks of `Sturm.checkCached` other than replaying the query chain.
The domain is replayed only when the shared domain does not bind it. -/
@[expose] def checkRest (sign : E → Int) (context : Ctx) (p f : DensePoly E)
    (a b : Endpoint E) (value : Int)
    (cache : Option (TarskiCertificate.Domain.Checked (Ctx := Ctx) sign
      (EndpointSigns.ofSign sign)))
    (cert : TarskiCertificate E E Ctx) : Bool :=
  match cache with
  | none => checkUnshared sign context p f a b value cert
  | some d =>
    if d.data.binds context p a b cert.squarefree then
      TarskiCertificate.checkBindings context p f a b value cert &&
        checkEndpointSigns sign a b value cert
    else checkUnshared sign context p f a b value cert

/-- `Sturm.checkCached` is the query chain replay followed by `checkRest`. -/
theorem checkCached_split (sign : E → Int) (context : Ctx) (p f : DensePoly E)
    (a b : Endpoint E) (value : Int)
    (cache : Option (TarskiCertificate.Domain.Checked (Ctx := Ctx) sign
      (EndpointSigns.ofSign sign)))
    (cert : TarskiCertificate E E Ctx) :
    Sturm.checkCached sign context p f a b value cache cert =
      (SignedRemainderChain.check sign p f cert.remainders &&
        checkRest sign context p f a b value cache cert) := by
  cases hc : SignedRemainderChain.check sign p f cert.remainders <;>
  cases cache <;>
  simp only [Sturm.checkCached, TarskiCertificate.checkCached, TarskiCertificate.check,
    TarskiCertificate.checkBody, TarskiCertificate.checkQuery, checkRest, checkUnshared,
    checkEndpointSigns, SignedRemainderChain.checkList_eq_check, hc,
    Bool.and_false, Bool.false_and, Bool.true_and, Bool.and_assoc] <;>
  split <;> rfl

end

variable [Neg E] [Inv E]

/-- The head-only data of one moment row: its reduction, its signed remainder
chain, and the replay result of both. -/
structure MomentCache.Entry (sign : E → Int) (head : DensePoly E) (reduced : Bool) where
  /-- The reduced operands of the node using this row. -/
  operands : List (DensePoly E)
  /-- The exponent row. -/
  row : List Nat
  /-- The row's reduction, present exactly on the reduced positive-degree path. -/
  reduction : Option (Reduction E)
  /-- The signed remainder chain of the row's query polynomial. -/
  chain : SignedRemainderChain E
  /-- The result of replaying the reduction and the chain. -/
  ok : Bool
  /-- The reduction is the producer's reduction on the reduced positive-degree path. -/
  reduction_eq : reduction = if reduced && decide (0 < head.natDegree) then
    some (Reduction.build sign head operands row) else none
  /-- The chain is the producer's chain for the row's query polynomial. -/
  chain_eq : chain = SignedRemainderChain.build sign (Sturm.normalize sign) head
    (queryPoly operands row reduction)
  /-- `ok` is the replay result of the reduction and the chain. -/
  ok_eq : ok = (rowCheck sign head operands row reduction &&
    SignedRemainderChain.check sign head (queryPoly operands row reduction) chain)

/-- Moment entries for one head, sign operation and reduction choice. -/
abbrev MomentCache (sign : E → Int) (head : DensePoly E) (reduced : Bool) :=
  List (MomentCache.Entry sign head reduced)

namespace MomentCache

variable {sign : E → Int} {head p : DensePoly E} {reduced : Bool}

/-- Compute one entry. The chain comes from the domain, so query one reuses
its squarefree chain. -/
@[expose] def Entry.make (domain : Sturm.PreparedDomain E)
    (h : domain.sign = sign ∧ domain.head = head) (operands : List (DensePoly E))
    (row : List Nat) : Entry sign head reduced :=
  let reduction := if reduced && decide (0 < head.natDegree) then
    some (Reduction.build sign head operands row) else none
  let query := queryPoly operands row reduction
  let chain := domain.chain query
  { operands, row, reduction, chain
    ok := rowCheck sign head operands row reduction &&
      SignedRemainderChain.check sign head query chain
    reduction_eq := rfl
    chain_eq := by
      show domain.chain _ = _
      rw [Sturm.PreparedDomain.chain_eq, h.1, h.2]
    ok_eq := rfl }

/-- The entry for exactly these operands and row, if present. -/
@[expose] def find? (cache : MomentCache sign head reduced) (operands : List (DensePoly E))
    (row : List Nat) : Option (Entry sign head reduced) :=
  List.find? (fun (e : Entry sign head reduced) => decide (e.row = row) &&
    decide (e.operands = operands)) cache

/-- A found entry binds exactly the requested operands and row. -/
theorem find?_some {cache : MomentCache sign head reduced} {operands : List (DensePoly E)}
    {row : List Nat} {e : Entry sign head reduced} (h : find? cache operands row = some e) :
    e.operands = operands ∧ e.row = row := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨hp.2, hp.1⟩

/-- The cached entry, or a new entry flagged for insertion. -/
@[expose] def get (cache : MomentCache sign head reduced) (domain : Sturm.PreparedDomain E)
    (h : domain.sign = sign ∧ domain.head = head) (operands : List (DensePoly E))
    (row : List Nat) : Entry sign head reduced × Bool :=
  match find? cache operands row with
  | some e => (e, false)
  | none => (Entry.make domain h operands row, true)

/-- The returned entry binds exactly the requested operands and row. -/
theorem get_bindings (cache : MomentCache sign head reduced) (domain : Sturm.PreparedDomain E)
    (h : domain.sign = sign ∧ domain.head = head) (operands : List (DensePoly E))
    (row : List Nat) :
    (get cache domain h operands row).1.operands = operands ∧
      (get cache domain h operands row).1.row = row := by
  unfold get
  split
  · rename_i e he
    exact find?_some he
  · exact ⟨rfl, rfl⟩

/-- Every returned reduction is the node producer's reduction. -/
theorem get_reduction (cache : MomentCache sign head reduced) (domain : Sturm.PreparedDomain E)
    (h : domain.sign = sign ∧ domain.head = head) (operands : List (DensePoly E))
    (row : List Nat) :
    (get cache domain h operands row).1.reduction = nodeReduction reduced domain operands row := by
  have hb := get_bindings cache domain h operands row
  rw [(get cache domain h operands row).1.reduction_eq, hb.1, hb.2]
  obtain ⟨hs, hh⟩ := h
  subst hs hh
  rfl

/-- Every returned chain is the domain's chain for the row's query. -/
theorem get_chain (cache : MomentCache sign head reduced) (domain : Sturm.PreparedDomain E)
    (h : domain.sign = sign ∧ domain.head = head) (operands : List (DensePoly E))
    (row : List Nat) :
    (get cache domain h operands row).1.chain = domain.chain
      (queryPoly operands row (get cache domain h operands row).1.reduction) := by
  have hb := get_bindings cache domain h operands row
  rw [(get cache domain h operands row).1.chain_eq, hb.1, hb.2,
    Sturm.PreparedDomain.chain_eq, h.1, h.2]

end MomentCache

open MomentCache

variable {sign : E → Int} {head p : DensePoly E} {reduced : Bool}

/-- `buildNode` taking each row's reduction and chain from the cache when
present. Also returns the entries computed here. -/
@[expose] def buildNodeWith (cache : MomentCache sign head reduced) (context : Ctx)
    (domain : Sturm.PreparedDomain E) (hd : domain.sign = sign ∧ domain.head = head)
    (qs : List (DensePoly E)) (rows : List (List Nat)) (columns : List (List Int))
    (inverse : Option (Int × Matrix Int rows.length rows.length) := none)
    (preparation : Option (QueryReduction E) := none) :
    Except BuildError (Node E Ctx × MomentCache sign head reduced) := do
  if h : rows.length = columns.length then
    if !rows.all (fun e => decide (e.length = qs.length) && e.all (· ≤ 2)) then
      throw .system
    if !columns.all (fun c => decide (c.length = qs.length) &&
        c.all (fun x => decide (x = -1 ∨ x = 0 ∨ x = 1))) || !decide columns.Nodup then
      throw .system
    let es := rows.toArray.toVector
    let cs : Vector (List Int) rows.length := h ▸ columns.toArray.toVector
    let preparation := nodePreparation reduced domain qs preparation
    let operands := QueryReduction.operands qs preparation
    let found := es.map (get cache domain hd operands)
    let reductions := found.map (·.1.reduction)
    let moments : Vector (TarskiCertificate E E Ctx) rows.length := Vector.ofFn fun i =>
      TarskiCertificate.fromChains domain.sign (EndpointSigns.ofSign domain.sign) context
        domain.head (queryPoly operands es[i] reductions[i]) domain.lower domain.upper
        domain.squarefree found[i].1.chain
    let values := moments.map (fun (c : TarskiCertificate E E Ctx) => c.value)
    let solved := match inverse with
      | none => solveSystem qs.length es cs values
      | some (d, a) => solveScaled qs.length es cs values d a
    match solved with
    | .error err => throw err
    | .ok s => return ({
        context, head := domain.head, lower := domain.lower, upper := domain.upper
        queries := qs, size := rows.length, system := s, moments, reductions, preparation
        basis := Matrix.rankCert s.retainedMatrix },
      found.toList.filterMap fun e => if e.2 then some e.1 else none)
  else throw .dimensions

/-- The cache changes only which entries are recomputed, never the node. -/
theorem buildNodeWith_eq (cache : MomentCache sign head reduced) (context : Ctx)
    (domain : Sturm.PreparedDomain E) (hd : domain.sign = sign ∧ domain.head = head)
    (qs : List (DensePoly E)) (rows : List (List Nat)) (columns : List (List Int))
    (inverse : Option (Int × Matrix Int rows.length rows.length))
    (preparation : Option (QueryReduction E)) :
    Prod.fst <$> buildNodeWith cache context domain hd qs rows columns inverse preparation =
      buildNode context domain qs rows columns reduced inverse preparation := by
  have hr : ∀ (operands : List (DensePoly E)),
      ((rows.toArray.toVector.map (get cache domain hd operands)).map (·.1.reduction)) =
        rows.toArray.toVector.map (nodeReduction reduced domain operands) := by
    intro operands
    ext i hi
    simp only [Vector.getElem_map, get_reduction]
  have hm : ∀ (operands : List (DensePoly E)),
      (Vector.ofFn fun (i : Fin rows.length) =>
        (TarskiCertificate.fromChains domain.sign (EndpointSigns.ofSign domain.sign) context
          domain.head (queryPoly operands rows.toArray.toVector[i]
            ((rows.toArray.toVector.map (get cache domain hd operands)).map (·.1.reduction))[i])
          domain.lower domain.upper domain.squarefree
          (rows.toArray.toVector.map (get cache domain hd operands))[i].1.chain :
            TarskiCertificate E E Ctx)) =
      Vector.ofFn fun (i : Fin rows.length) =>
        (Sturm.certifyPrepared context domain (queryPoly operands rows.toArray.toVector[i]
          (rows.toArray.toVector.map (nodeReduction reduced domain operands))[i]) :
            TarskiCertificate E E Ctx) := by
    intro operands
    ext i hi
    simp only [Vector.getElem_ofFn, Fin.getElem_fin, Vector.getElem_map, get_reduction,
      get_chain, Sturm.certifyPrepared]
  unfold buildNodeWith buildNode
  split
  · dsimp only
    simp only [hm]
    simp only [hr]
    split
    · rfl
    · split
      · rfl
      · rcases inverse with _ | ⟨d, a⟩ <;> dsimp only <;> split <;>
          next _ heq => rw [heq]; rfl
  · rfl

/-- `buildTreeFrom` using one cache for every node. Also returns the entries
computed here. -/
@[expose] def buildTreeFromWith (cache : MomentCache sign head reduced) (context : Ctx)
    (domain : Sturm.PreparedDomain E) (hd : domain.sign = sign ∧ domain.head = head)
    (qs : List (DensePoly E)) (preparation : Option (QueryReduction E)) :
    Except BuildError (Replay E Ctx × MomentCache sign head reduced) := do
  if _h : qs.length ≤ 1 then
    let (n, fresh) ← buildNodeWith cache context domain hd qs (leafRows qs.length)
      (leafColumns qs.length) none preparation
    return (.leaf n, fresh)
  else
    let (l, fl) ← buildTreeFromWith cache context domain hd (qs.take (qs.length / 2))
      (preparation.map fun r => r.slice 0 (qs.length / 2))
    let (r, fr) ← buildTreeFromWith cache context domain hd (qs.drop (qs.length / 2))
      (preparation.map fun r => r.slice (qs.length / 2) (qs.length - qs.length / 2))
    let (n, fn) ← buildNodeWith cache context domain hd qs (product l.node.rows r.node.rows)
      (product l.node.system.support r.node.system.support)
      (some (l.node.basis.denom * r.node.basis.denom, parentInverse l.node r.node)) preparation
    return (.split n l r, fl ++ fr ++ fn)
termination_by qs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- The cache changes only which entries are recomputed, never the tree. -/
theorem buildTreeFromWith_eq (cache : MomentCache sign head reduced) (context : Ctx)
    (domain : Sturm.PreparedDomain E) (hd : domain.sign = sign ∧ domain.head = head)
    (qs : List (DensePoly E)) (preparation : Option (QueryReduction E)) :
    Prod.fst <$> buildTreeFromWith cache context domain hd qs preparation =
      buildTreeFrom context domain qs reduced preparation := by
    rw [buildTreeFromWith, buildTreeFrom]
    split
    · rw [← buildNodeWith_eq cache context domain hd]
      cases buildNodeWith cache context domain hd qs (leafRows qs.length)
        (leafColumns qs.length) none preparation <;> rfl
    · rename_i hq
      have hl : (qs.take (qs.length / 2)).length < qs.length := by
        simp only [List.length_take]; omega
      have hr : (qs.drop (qs.length / 2)).length < qs.length := by
        simp only [List.length_drop]; omega
      rw [← buildTreeFromWith_eq cache context domain hd (qs.take (qs.length / 2)),
        ← buildTreeFromWith_eq cache context domain hd (qs.drop (qs.length / 2))]
      cases buildTreeFromWith cache context domain hd (qs.take (qs.length / 2))
        (preparation.map fun r => r.slice 0 (qs.length / 2)) with
      | error e => rfl
      | ok lt =>
        cases buildTreeFromWith cache context domain hd (qs.drop (qs.length / 2))
          (preparation.map fun r => r.slice (qs.length / 2) (qs.length - qs.length / 2)) with
        | error e => rfl
        | ok rt =>
          obtain ⟨l, fl⟩ := lt
          obtain ⟨r, fr⟩ := rt
          show Prod.fst <$> (buildNodeWith cache context domain hd qs (product l.node.rows r.node.rows)
            (product l.node.system.support r.node.system.support)
            (some (l.node.basis.denom * r.node.basis.denom, parentInverse l.node r.node))
              preparation >>= fun x => pure (Replay.split x.1 l r, fl ++ fr ++ x.2)) =
            (buildNode context domain qs (product l.node.rows r.node.rows)
            (product l.node.system.support r.node.system.support) reduced
            (some (l.node.basis.denom * r.node.basis.denom, parentInverse l.node r.node))
              preparation >>= fun n => pure (Replay.split n l r))
          rw [← buildNodeWith_eq cache context domain hd]
          cases buildNodeWith cache context domain hd qs (product l.node.rows r.node.rows)
            (product l.node.system.support r.node.system.support)
            (some (l.node.basis.denom * r.node.basis.denom, parentInverse l.node r.node))
              preparation <;> rfl
termination_by qs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

variable [DecidableEq Ctx]

/-- `checkMoment` replaying a row's reduction and chain only when they differ
from the cached entry. -/
@[expose] def checkMomentWith (cache : MomentCache sign p reduced) (context : Ctx)
    (a b : Endpoint E) (qs : List (DensePoly E)) (es : List Nat)
    (value : Int) (cert : TarskiCertificate E E Ctx) (reduction : Option (Reduction E))
    (shared : Option (TarskiCertificate.Domain.Checked (Ctx := Ctx) sign
      (EndpointSigns.ofSign sign))) : Bool :=
  match find? cache qs es with
  | some e =>
    if reduction = e.reduction ∧ cert.remainders = e.chain then
      e.ok && checkRest sign context p (queryPoly qs es reduction) a b value shared cert
    else checkMoment sign context p a b qs es value cert reduction shared
  | none => checkMoment sign context p a b qs es value cert reduction shared

/-- Cached moment replay has exactly the result of `checkMoment`. -/
theorem checkMomentWith_eq (cache : MomentCache sign p reduced) (context : Ctx)
    (a b : Endpoint E) (qs : List (DensePoly E)) (es : List Nat)
    (value : Int) (cert : TarskiCertificate E E Ctx) (reduction : Option (Reduction E))
    (shared : Option (TarskiCertificate.Domain.Checked (Ctx := Ctx) sign
      (EndpointSigns.ofSign sign))) :
    checkMomentWith cache context a b qs es value cert reduction shared =
      checkMoment sign context p a b qs es value cert reduction shared := by
  unfold checkMomentWith
  split
  · rename_i e he
    split
    · rename_i hm
      obtain ⟨hq, hr⟩ := find?_some he
      obtain ⟨hred, hch⟩ := hm
      rw [e.ok_eq, hq, hr, ← hred, ← hch]
      unfold checkMoment
      rw [checkCached_split, ← Bool.and_assoc]
      cases reduction <;> rfl
    · rfl
  · rfl

/-- `Node.check` taking the moment replay results from the cache. -/
@[expose] def Node.checkWith (cache : MomentCache sign p reduced)
    (context : Ctx) (a b : Endpoint E)
    (qs : List (DensePoly E)) (n : Node E Ctx)
    (shared : Option (TarskiCertificate.Domain.Checked (Ctx := Ctx) sign
      (EndpointSigns.ofSign sign))) : Bool :=
  let k := n.system.positive.length
  decide (n.context = context ∧ n.head = p ∧ n.lower = a ∧ n.upper = b ∧ n.queries = qs) &&
  n.system.check qs.length &&
  decide (n.basis.rank = k) &&
  decide (n.basis.cols.toList.map Fin.val = List.range k) &&
  (let retained := n.system.retainedMatrix
   Matrix.checkRank retained n.basis &&
   decide (n.basis.adj * Matrix.selectedSubmatrix retained n.basis.rows n.basis.cols =
     Matrix.scale n.basis.denom (Matrix.identity n.basis.rank)) &&
   (match n.preparation with | none => true | some r => r.check sign p qs) &&
   (let domain := n.cache sign context p a b shared
    (List.finRange n.size).all (fun i =>
     checkMomentWith cache context a b (QueryReduction.operands qs n.preparation)
       n.system.rows[i] n.system.values[i]
       n.moments[i] n.reductions[i] domain)))

/-- Cached node replay has exactly the result of `Node.check`, for any shared domain. -/
theorem Node.checkWith_eq (cache : MomentCache sign p reduced)
    (context : Ctx) (a b : Endpoint E)
    (qs : List (DensePoly E)) (n : Node E Ctx)
    (shared : Option (TarskiCertificate.Domain.Checked (Ctx := Ctx) sign
      (EndpointSigns.ofSign sign))) :
    n.checkWith cache context a b qs shared = n.check sign context p a b qs := by
  rw [← Node.check_cache sign context p a b qs n shared]
  simp only [Node.checkWith, Node.check, checkMomentWith_eq]
  cases n.preparation <;> rfl

/-- `Replay.check` with cached moment replay and one validated domain shared
by every node. -/
@[expose] def Replay.checkWith (cache : MomentCache sign p reduced)
    (shared : Option (TarskiCertificate.Domain.Checked (Ctx := Ctx) sign
      (EndpointSigns.ofSign sign)))
    (context : Ctx) (a b : Endpoint E) (qs : List (DensePoly E)) : Replay E Ctx → Bool
  | .leaf n =>
    decide (qs.length ≤ 1) &&
    decide (n.system.columns.toList = leafColumns qs.length) &&
    decide (n.system.rows.toList = leafRows qs.length) &&
    n.checkWith cache context a b qs shared
  | .split n l r =>
    decide (1 < qs.length) &&
    l.checkWith cache shared context a b (qs.take (qs.length / 2)) &&
    r.checkWith cache shared context a b (qs.drop (qs.length / 2)) &&
    decide (n.system.columns.toList = product l.node.system.support r.node.system.support) &&
    decide (n.system.rows.toList = product l.node.rows r.node.rows) &&
    n.checkWith cache context a b qs shared

/-- Cached tree replay has exactly the result of `Replay.check`, for any shared domain. -/
theorem Replay.checkWith_eq (cache : MomentCache sign p reduced)
    (shared : Option (TarskiCertificate.Domain.Checked (Ctx := Ctx) sign
      (EndpointSigns.ofSign sign)))
    (context : Ctx) (a b : Endpoint E) (qs : List (DensePoly E)) (t : Replay E Ctx) :
    t.checkWith cache shared context a b qs = t.check sign context p a b qs := by
  induction t generalizing qs with
  | leaf n => simp only [Replay.checkWith, Replay.check, Node.checkWith_eq]
  | split n l r ihl ihr =>
    simp only [Replay.checkWith, Replay.check, Node.checkWith_eq, ihl, ihr]

/-- `buildPrepared` reusing and extending a cache for the domain's head.
When the domain replays, every node shares that replay; otherwise each node
falls back to its ordinary domain check. -/
@[expose] def buildPreparedWith (cache : MomentCache sign head reduced) (context : Ctx)
    (domain : Sturm.PreparedDomain E) (hd : domain.sign = sign ∧ domain.head = head)
    (qs : List (DensePoly E)) :
    Except BuildError {t : Replay E Ctx //
      t.check domain.sign context domain.head domain.lower domain.upper qs = true} ×
      MomentCache sign head reduced :=
  match buildTreeFromWith cache context domain hd qs (nodePreparation reduced domain qs none) with
  | .error err => (.error err, cache)
  | .ok (t, fresh) =>
    let cache := fresh ++ cache
    let shared := TarskiCertificate.Domain.replay? sign (EndpointSigns.ofSign sign)
      (⟨context, head, domain.lower, domain.upper, domain.squarefree⟩ :
        TarskiCertificate.Domain E E Ctx)
    if h : t.checkWith cache shared context domain.lower domain.upper qs = true then
      (.ok ⟨t, by rw [Replay.checkWith_eq, ← hd.1, ← hd.2] at h; exact h⟩, cache)
    else (.error .replay, cache)

/-- Building with a cache returns exactly `buildPrepared`. -/
theorem buildPreparedWith_eq (cache : MomentCache sign head reduced) (context : Ctx)
    (domain : Sturm.PreparedDomain E) (hd : domain.sign = sign ∧ domain.head = head)
    (qs : List (DensePoly E)) :
    (buildPreparedWith cache context domain hd qs).1 =
      buildPrepared context domain qs reduced := by
  have ht := buildTreeFromWith_eq cache context domain hd qs (nodePreparation reduced domain qs none)
  unfold buildPreparedWith buildPrepared buildTree
  rw [← ht]
  cases buildTreeFromWith cache context domain hd qs (nodePreparation reduced domain qs none) with
  | error e => rfl
  | ok tf =>
    obtain ⟨t, fresh⟩ := tf
    obtain ⟨hs, hh⟩ := hd
    subst hs hh
    dsimp only
    split
    · rename_i h
      rw [Replay.checkWith_eq] at h
      simp only [Functor.map, Except.map, bind, Except.bind, h, ↓reduceDIte, pure, Except.pure]
    · rename_i h
      rw [Replay.checkWith_eq] at h
      simp only [Functor.map, Except.map, bind, Except.bind, h, ↓reduceDIte, throw,
        throwThe, MonadExceptOf.throw, Bool.false_eq_true]

end Hex.SignDet
