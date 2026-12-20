/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Index.Basic
public import HexGroebnerTheory.Refines.Index
import all HexGroebnerTheory.Refines.Settle.Index.Basic
import all HexGroebner.Runtime
import all HexGroebner.Reducer
import all HexGroebner.Monomial
import all HexGroebnerTheory.Refines.Index
import all HexGroebnerTheory.Refines.Index.Build

/-! Stability of `ReducerIndex.build`.

The insertion loop charges work and edge bytes determined by the basis and the
exponents of its leading monomials, and its only failure is the identifier cap.
The packed encoding is attempted only when the remaining work and bytes cover
its charge (`encodeNeed`); reserving them makes `encode` attempt it whenever
the trie passes its structural checks, so the encoding is fixed by the trie
(`build_stable`). The postcondition carries
the merged `Index.build_indexes` and `Index.build_charges`. -/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation Index

variable {f : Flags} {P : Workspace → Prop}

private theorem descend_stable (table : MonomialTable) (leading coordinate : Nat)
    (nodes : Array DivisorNode) (node : Nat) :
    Stable f P (fun L => descend L table leading coordinate nodes node) (fun _ _ => True) := by
  unfold descend
  dsimp only
  repeat' stable_step

private theorem insert_stable (context : Context) (basis : Array BasisElement) (table : MonomialTable)
    (reducer : Nat) (nodes : Array DivisorNode) :
    Stable f P (fun L => Index.insert context L basis table reducer nodes) (fun _ _ => True) := by
  unfold Index.insert
  dsimp only
  repeat' first | stable_step |
    exact Stable.weaken (descend_stable _ _ _ _ _) (fun _ h => h) (fun r _ _ => by cases r <;> trivial)

/-- The insertion loop reads the table only through its exponents. -/
private theorem insert_table (context : Context) (L : Limits) (basis : Array BasisElement)
    {t t' : MonomialTable} (h : t.exponent = t'.exponent) :
    Index.insert context L basis t = Index.insert context L basis t' := by
  unfold Index.insert descend
  rw [h]

/-- A read-and-test of the workspace whose test fails under the requirement `q`
reduces to its else branch. -/
private theorem get_ite {α : Type} {c : Workspace → Limits → Bool}
    {g h : Limits → Workspace → Computation α} {Q : α → Workspace → Prop} (q : Values → Need)
    (hc : ∀ s L, Fits L s (q (values s)) → c s L = false)
    (hh : Stable f P (fun L => (MonadState.get : Computation Workspace) >>= h L) Q) :
    Stable f P (fun L => (MonadState.get : Computation Workspace) >>= fun st =>
      if c st L = true then g L st else h L st) Q := by
  refine Stable.guard q hh fun s L _ _ hfit => ?_
  show (if c s L = true then g L s else h L s).run s = (h L s).run s
  rw [hc s L hfit]
  rfl

/-- `priorities` reads the table only through its degrees. -/
private theorem priorities_work (t : MonomialTable) (w : Nat) (basis : Array BasisElement)
    (nodes : Array DivisorNode) :
    ReducerIndex.priorities { t with work := w } basis nodes = ReducerIndex.priorities t basis nodes := by
  unfold ReducerIndex.priorities
  rfl

/-- The work and bytes `encode` charges for `nodes`. -/
private def encodeNeed (nodes : Array DivisorNode) : Need :=
  let edges := nodes.foldl (fun n node => n + node.edges.size / 8) 0
  let leaves := nodes.foldl (fun n node => n + if node.reducer.isSome then 1 else 0) 0
  { work := 16 * (nodes.size + edges + 1) + leaves * (leaves + 1).log2
    packedBytes := nodes.size * 24 + edges * 8 }

private theorem encode_stable (context : Context) (nodes : Array DivisorNode)
    (basis : Array BasisElement) :
    Stable f P (fun L => ReducerIndex.encode context L nodes basis) (fun _ _ => True) := by
  unfold ReducerIndex.encode
  dsimp only
  refine Stable.ite (fun _ => Stable.pure _ (fun _ _ => trivial)) (fun _ => ?_)
  refine Stable.ite (fun _ => Stable.pure _ (fun _ _ => trivial)) (fun _ => ?_)
  refine get_ite (fun _ => encodeNeed nodes)
    (fun s L hfit => ?_) ?_
  · have hw := hfit.work
    have hb := hfit.packedBytes
    simp only [encodeNeed, packedUsage] at hw hb
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) (fun s₀ _ => ?_)
  · have h : ReducerIndex.priorities s.table basis nodes = ReducerIndex.priorities s'.table basis nodes := by
      rw [← priorities_work s.table 0, ← priorities_work s'.table 0]
      have e := congrArg (fun v : Values => v.table) hv
      dsimp only [values] at e
      rw [e]
    rw [h]
  · repeat' stable_step

private theorem stable (context : Context) (basis : Array BasisElement) :
    Stable f P (fun L => ReducerIndex.build context L basis) (fun _ _ => True) := by
  refine Stable.congr (y := fun L => (MonadState.get : Computation Workspace) >>= fun st =>
    forIn [:basis.size] (#[{}] : Array DivisorNode) (Index.insert context L basis st.table) >>=
      fun nodes => pack context L nodes basis >>= fun packed => Pure.pure { nodes, packed, leaves := ReducerIndex.leafMap nodes })
    ?_ fun L _ => build_eq context L basis
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) (fun s₀ _ => ?_)
  · have h : s.table.exponent = s'.table.exponent :=
      congrArg (fun v : Values => v.table.exponent) hv
    simp only [insert_table context L basis h]
  · refine Stable.weaken (P := fun _ => True) ?_ (fun _ _ => trivial) (fun _ _ h => h)
    refine Stable.bind (Q := fun _ _ => True) ?_ fun nodes =>
      Stable.bind (Q := fun _ _ => True) (encode_stable context nodes basis) fun _ =>
        Stable.pure _ fun _ _ => trivial
    exact Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True)
      (fun _ _ _ _ => Stable.weaken (insert_stable context basis s₀.table _ _) (fun _ h => h)
        (fun r _ _ => by cases r <;> trivial))
      (fun _ _ _ => trivial)

@[expose] public section

/-- `ReducerIndex.build` is stable: once the work and bytes for the trie and its
packed encoding are reserved, the trie and the encoding are fixed by the input
values. A successful build indexes the nonzero basis elements over the
workspace table (`Index.build_indexes`) and changes only the work and
allocation counters (`Index.build_charges`). -/
theorem build_stable (context : Context) (basis : Array BasisElement) :
    Stable f P (fun L => ReducerIndex.build context L basis) (fun index s' => ∃ s, P s ∧
      Indexes index s.table context.variables basis ∧ Index.Charges s s') :=
  ((stable (P := P) context basis).and_run (R := fun s index s' =>
      Indexes index s.table context.variables basis ∧ Index.Charges s s')
    fun _ _ _ _ _ _ h => ⟨build_indexes h, build_charges h⟩).weaken (fun _ h => h) fun _ _ h => h.2

end

end HexGroebnerTheory.Refines.Settle

/--
info: 'HexGroebnerTheory.Refines.Settle.build_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.build_stable
