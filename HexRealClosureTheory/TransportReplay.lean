/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosureTheory.TransportMoment
public import HexSignDet.Replay

public section

/-!
# Transporting Ben-Or–Kozen–Reif replays

A sign-determination `Replay` is the recursion tree of the Ben-Or–Kozen–Reif algorithm, with a
`Node` at each step holding its preprocessing, moments, integer linear system and rank
certificate. `node` and `replay` interpret the coefficients and context of each node, keeping
the integer data and the tree's shape. `node_check` and `replay_check` show that an accepted
replay is still accepted after interpretation, under the obligations collected in `NodeData` and
`ReplayData`.

The `Finite` versions assume only the reached arithmetic obligations; `Finite.NodeData.of_closed`
and `Finite.ReplayData.of_closed` derive them from a `Closed` domain.
-/

namespace Hex.RealClosure.Transport

variable {E : Type u} {K : Type v} {C : Type w} {D : Type z}
variable [Zero E] [DecidableEq E] [CommRing K] [DecidableEq K]

/-- Interpret literal node coefficients and context while retaining its complete
integer system, moment positions and rank certificate. -/
@[expose] def node (read : E → K) (contextMap : C → D) (n : Hex.SignDet.Node E C) :
    Hex.SignDet.Node K D :=
  { context := contextMap n.context
    head := polynomial read n.head
    lower := endpoint read n.lower
    upper := endpoint read n.upper
    queries := n.queries.map (polynomial read)
    size := n.size
    system := n.system
    moments := n.moments.map (query read contextMap)
    reductions := n.reductions.map (Option.map (reduction read))
    preparation := n.preparation.map (preparation read)
    basis := n.basis }

variable [One E] [Add E] [Sub E] [Mul E] [NatCast E]

/-- Finite obligations of the node's actual shared preprocessing and indexed
moments. The retained integer system and rank witness need no interpretation. -/
structure NodeData (read : E → K) (S : E → Prop) (sourceSign : E → Int) (targetSign : K → Int)
    (p : Hex.DensePoly E) (a b : Hex.Endpoint E) (qs : List (Hex.DensePoly E))
    (n : Hex.SignDet.Node E C) : Prop where
  /-- If `p` is nonempty, `read` keeps its leading stored coefficient nonzero. -/
  head : Leading read p
  /-- Every stored coefficient of every query operand lies in `S`: the queries `qs` when the node
has no preparation, otherwise the `next` polynomials stored in the preparation steps. -/
  members : ∀ q ∈ Hex.SignDet.QueryReduction.operands qs n.preparation,
    ∀ i < q.size, S (q.coeff i)
  /-- If the node stores a query preparation, its reduction steps satisfy `PreparationData`. -/
  preparation : ∀ r, n.preparation = some r → PreparationData read sourceSign targetSign p qs r.steps
  /-- Every stored product reduction of a moment row satisfies `ReductionData` for that row's
factors of the query operands. -/
  reductions : ∀ i : Fin n.size, ∀ r, n.reductions[i] = some r →
    ReductionData read sourceSign targetSign p 1
      (Hex.SignDet.factors (Hex.SignDet.QueryReduction.operands qs n.preparation) n.system.rows[i])
      r.steps r.result
  /-- Every stored Tarski query certificate satisfies `QueryData` for its row's query
polynomial and the endpoints `a`, `b`. -/
  moments : ∀ i : Fin n.size, QueryData read sourceSign targetSign p
    (Hex.SignDet.queryPoly (Hex.SignDet.QueryReduction.operands qs n.preparation)
      n.system.rows[i] n.reductions[i]) a b n.moments[i]

namespace Finite

/-- Finite data for the actual node: only unreduced moments need power/product
operations; reduced moments retain their literal checked reduction witnesses. -/
structure NodeData (read : E → K) (sourceSign : E → Int) (targetSign : K → Int)
    (p : Hex.DensePoly E) (a b : Hex.Endpoint E) (qs : List (Hex.DensePoly E))
    (n : Hex.SignDet.Node E C) : Prop where
  /-- If `p` is nonempty, `read` keeps its leading stored coefficient nonzero. -/
  head : Leading read p
  /-- If the node stores a query preparation, its reduction steps satisfy `PreparationData`. -/
  preparation : ∀ r, n.preparation = some r → PreparationData read sourceSign targetSign p qs r.steps
  /-- Every moment row without a stored reduction satisfies `MomentData` for the power and
product computation of its moment polynomial. -/
  products : ∀ i : Fin n.size, n.reductions[i] = none →
    MomentData read (Hex.SignDet.QueryReduction.operands qs n.preparation) n.system.rows[i]
  /-- Every stored product reduction of a moment row satisfies `ReductionData` for that row's
factors of the query operands. -/
  reductions : ∀ i : Fin n.size, ∀ r, n.reductions[i] = some r →
    ReductionData read sourceSign targetSign p 1
      (Hex.SignDet.factors (Hex.SignDet.QueryReduction.operands qs n.preparation) n.system.rows[i])
      r.steps r.result
  /-- Every stored Tarski query certificate satisfies `QueryData` for its row's query
polynomial and the endpoints `a`, `b`. -/
  moments : ∀ i : Fin n.size, QueryData read sourceSign targetSign p
    (Hex.SignDet.queryPoly (Hex.SignDet.QueryReduction.operands qs n.preparation)
      n.system.rows[i] n.reductions[i]) a b n.moments[i]

omit [DecidableEq K] in
/-- Existing closed-domain node data supplies each reached finite operation. -/
theorem NodeData.of_closed (read : E → K) (S : E → Prop) (closed : Closed read S)
    (sourceSign : E → Int) (targetSign : K → Int)
    (p : Hex.DensePoly E) (a b : Hex.Endpoint E) (qs : List (Hex.DensePoly E))
    (n : Hex.SignDet.Node E C)
    (data : Hex.RealClosure.Transport.NodeData read S sourceSign targetSign p a b qs n) :
    NodeData read sourceSign targetSign p a b qs n :=
  ⟨data.head, data.preparation, fun _ _ => MomentData.of_closed read S closed _ _ data.members,
    data.reductions, data.moments⟩

/-- Full node replay transports every literal binding, preprocessing step and
moment, retaining the native rank and left-inverse checks on the same integers. -/
theorem node_check [DecidableEq C] [DecidableEq D]
    (read : E → K) (zero : read 0 = 0) (unit : read 1 = 1) (contextMap : C → D)
    (sourceSign : E → Int) (targetSign : K → Int) (context : C)
    (p : Hex.DensePoly E) (a b : Hex.Endpoint E) (qs : List (Hex.DensePoly E))
    (n : Hex.SignDet.Node E C) (data : NodeData read sourceSign targetSign p a b qs n)
    (accepted : n.check sourceSign context p a b qs = true) :
    (node read contextMap n).check targetSign (contextMap context) (polynomial read p)
      (endpoint read a) (endpoint read b) (qs.map (polynomial read)) = true := by
  simp only [Hex.SignDet.Node.check_eq, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at accepted
  simp only [Hex.SignDet.Node.check_eq, node, List.length_map, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]
  rcases accepted with ⟨contextEq, headEq, lowerEq, upperEq, queriesEq,
    system, rank, columns, matrix, inverse, prepared, moments⟩
  refine ⟨congrArg contextMap contextEq, congrArg (polynomial read) headEq,
    congrArg (endpoint read) lowerEq, congrArg (endpoint read) upperEq,
    congrArg (List.map (polynomial read)) queriesEq, system, rank, columns, matrix, inverse, ?_, ?_⟩
  · cases h : n.preparation with
    | none => rfl
    | some r =>
      have checked : r.check sourceSign p qs = true := by simpa only [h] using prepared
      exact preparation_check read zero unit sourceSign targetSign p qs r
        data.head (data.preparation r h) checked
  · rw [List.all_eq_true] at moments ⊢
    intro i member
    have checked := moment_check read zero unit contextMap sourceSign targetSign context p a b
      (Hex.SignDet.QueryReduction.operands qs n.preparation) n.system.rows[i] n.system.values[i]
      n.moments[i] n.reductions[i] (data.products i) (data.reductions i) (data.moments i) (moments i member)
    simpa only [preparation_operands, Fin.getElem_fin, Vector.getElem_map] using checked

end Finite

/-- Full node replay transports every literal binding, preprocessing step and
moment, retaining the native rank and left-inverse checks on the same integers. -/
theorem node_check [DecidableEq C] [DecidableEq D]
    (read : E → K) (S : E → Prop) (closed : Closed read S) (contextMap : C → D)
    (sourceSign : E → Int) (targetSign : K → Int) (context : C)
    (p : Hex.DensePoly E) (a b : Hex.Endpoint E) (qs : List (Hex.DensePoly E))
    (n : Hex.SignDet.Node E C) (data : NodeData read S sourceSign targetSign p a b qs n)
    (accepted : n.check sourceSign context p a b qs = true) :
    (node read contextMap n).check targetSign (contextMap context) (polynomial read p)
      (endpoint read a) (endpoint read b) (qs.map (polynomial read)) = true := by
  exact Finite.node_check read closed.read_zero closed.read_one contextMap
    sourceSign targetSign context p a b qs n
    (Finite.NodeData.of_closed read S closed sourceSign targetSign p a b qs n data) accepted

/-- Interpret every supplied node, retaining the finite tree's actual shape. -/
@[expose] def replay (read : E → K) (contextMap : C → D) :
    Hex.SignDet.Replay E C → Hex.SignDet.Replay K D
  | .leaf n => .leaf (node read contextMap n)
  | .split n l r => .split (node read contextMap n)
      (replay read contextMap l) (replay read contextMap r)

omit [One E] [Add E] [Sub E] [Mul E] [NatCast E] in
/-- The mapped tree's root is the mapped original root node. -/
theorem replay_node (read : E → K) (contextMap : C → D) (t : Hex.SignDet.Replay E C) :
    (replay read contextMap t).node = node read contextMap t.node := by
  cases t <;> rfl

/-- Each recursion edge uses the checker's original positional query slice. -/
@[expose] def ReplayData (read : E → K) (S : E → Prop) (sourceSign : E → Int)
    (targetSign : K → Int) (p : Hex.DensePoly E) (a b : Hex.Endpoint E)
    (qs : List (Hex.DensePoly E)) : Hex.SignDet.Replay E C → Prop
  | .leaf n => NodeData read S sourceSign targetSign p a b qs n
  | .split n l r => NodeData read S sourceSign targetSign p a b qs n ∧
      ReplayData read S sourceSign targetSign p a b (qs.take (qs.length / 2)) l ∧
      ReplayData read S sourceSign targetSign p a b (qs.drop (qs.length / 2)) r

namespace Finite

/-- Finite obligations follow the actual tree and its positional query slices. -/
@[expose] def ReplayData (read : E → K) (sourceSign : E → Int)
    (targetSign : K → Int) (p : Hex.DensePoly E) (a b : Hex.Endpoint E)
    (qs : List (Hex.DensePoly E)) : Hex.SignDet.Replay E C → Prop
  | .leaf n => NodeData read sourceSign targetSign p a b qs n
  | .split n l r => NodeData read sourceSign targetSign p a b qs n ∧
      ReplayData read sourceSign targetSign p a b (qs.take (qs.length / 2)) l ∧
      ReplayData read sourceSign targetSign p a b (qs.drop (qs.length / 2)) r

omit [DecidableEq K] in
/-- Closed replay data derives finite data without altering a node or query slice. -/
theorem ReplayData.of_closed (read : E → K) (S : E → Prop) (closed : Closed read S)
    (sourceSign : E → Int) (targetSign : K → Int)
    (p : Hex.DensePoly E) (a b : Hex.Endpoint E) (qs : List (Hex.DensePoly E))
    (t : Hex.SignDet.Replay E C)
    (data : Hex.RealClosure.Transport.ReplayData read S sourceSign targetSign p a b qs t) :
    ReplayData read sourceSign targetSign p a b qs t := by
  induction t generalizing qs with
  | leaf n => exact NodeData.of_closed read S closed sourceSign targetSign p a b qs n data
  | split n l r ihl ihr =>
    exact ⟨NodeData.of_closed read S closed sourceSign targetSign p a b qs n data.1,
      ihl _ data.2.1, ihr _ data.2.2⟩

/-- Complete recursive BKR replay transports both child checks, exact product
supports and retained rows, every node's integer evidence, and all moments. -/
theorem replay_check [DecidableEq C] [DecidableEq D]
    (read : E → K) (zero : read 0 = 0) (unit : read 1 = 1) (contextMap : C → D)
    (sourceSign : E → Int) (targetSign : K → Int) (context : C)
    (p : Hex.DensePoly E) (a b : Hex.Endpoint E) (qs : List (Hex.DensePoly E))
    (t : Hex.SignDet.Replay E C) (data : ReplayData read sourceSign targetSign p a b qs t)
    (accepted : t.check sourceSign context p a b qs = true) :
    (replay read contextMap t).check targetSign (contextMap context) (polynomial read p)
      (endpoint read a) (endpoint read b) (qs.map (polynomial read)) = true := by
  induction t generalizing qs with
  | leaf n =>
    have accepted := Hex.SignDet.Replay.check_leaf.mp accepted
    apply Hex.SignDet.Replay.check_leaf.mpr
    simp only [node, List.length_map]
    exact ⟨accepted.1, accepted.2.1, accepted.2.2.1,
      node_check read zero unit contextMap sourceSign targetSign context p a b qs n data accepted.2.2.2⟩
  | split n l r ihl ihr =>
    have accepted := Hex.SignDet.Replay.check_split.mp accepted
    apply Hex.SignDet.Replay.check_split.mpr
    simp only [replay_node, node, List.length_map]
    refine ⟨accepted.1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [List.map_take] using ihl _ data.2.1 accepted.2.1
    · simpa only [List.map_drop] using ihr _ data.2.2 accepted.2.2.1
    · rw [replay_node, replay_node]
      exact accepted.2.2.2.1
    · exact accepted.2.2.2.2.1
    · exact node_check read zero unit contextMap sourceSign targetSign context p a b qs n
        data.1 accepted.2.2.2.2.2

end Finite

/-- Complete recursive BKR replay transports both child checks, exact product
supports and retained rows, every node's integer evidence, and all moments. -/
theorem replay_check [DecidableEq C] [DecidableEq D]
    (read : E → K) (S : E → Prop) (closed : Closed read S) (contextMap : C → D)
    (sourceSign : E → Int) (targetSign : K → Int) (context : C)
    (p : Hex.DensePoly E) (a b : Hex.Endpoint E) (qs : List (Hex.DensePoly E))
    (t : Hex.SignDet.Replay E C) (data : ReplayData read S sourceSign targetSign p a b qs t)
    (accepted : t.check sourceSign context p a b qs = true) :
    (replay read contextMap t).check targetSign (contextMap context) (polynomial read p)
      (endpoint read a) (endpoint read b) (qs.map (polynomial read)) = true := by
  exact Finite.replay_check read closed.read_zero closed.read_one contextMap
    sourceSign targetSign context p a b qs t
    (Finite.ReplayData.of_closed read S closed sourceSign targetSign p a b qs t data) accepted

end Hex.RealClosure.Transport

/-- info: 'Hex.RealClosure.Transport.node_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.node_check
/-- info: 'Hex.RealClosure.Transport.replay_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.replay_node
/-- info: 'Hex.RealClosure.Transport.replay_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.replay_check

/-- info: 'Hex.RealClosure.Transport.Finite.NodeData.of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.Finite.NodeData.of_closed

/-- info: 'Hex.RealClosure.Transport.Finite.node_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.Finite.node_check

/-- info: 'Hex.RealClosure.Transport.Finite.ReplayData.of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.Finite.ReplayData.of_closed

/-- info: 'Hex.RealClosure.Transport.Finite.replay_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hex.RealClosure.Transport.Finite.replay_check
