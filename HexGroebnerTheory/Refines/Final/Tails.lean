/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Final.Basic
import all HexGroebner.Symbolic
import all HexGroebnerTheory.Refines.Solve.Run

@[expose] public section

/-! The tails of final interreduction and their full reductions.

`extractTail field p` is the tail `F4.interreduce` extracts from a basis member: `p`
without its leading term when `p` has at least two terms, and the empty
polynomial otherwise (`extractTail_denote`, `extractTail_bound`). Both tail-reduction paths
fully reduce each tail by the minimal basis, in the sense of `Remainder`:

* `remainder_rem`: one `Polynomial.remainderWith`, given `Closure`, through
  `Solve.remainderWith_spec`; `remainders_rem` for the per-tail `Array.mapM`.
* `merge_loop` and `filter_getElem`: the batch path reduces the nonzero tails
  with one `SymbolicMatrix.reduce` and scatters the remainders back into the
  positions of the nonzero tails, keeping the zero tails. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Final
open Hex.Groebner Solve

variable {context : Context}

/-- The tail of a basis member as `F4.interreduce` extracts it. -/
def extractTail (field : PrimeField) (p : Hex.Groebner.Polynomial) : Hex.Groebner.Polynomial :=
  if p.size > 1 then tail field p else {}

theorem canonical_empty (T : MonomialTable) : Canonical context T {} := by
  have he : ({} : Hex.Groebner.Polynomial).size = 0 := size_empty
  exact ⟨by rw [he]; rfl, by rw [he]; rfl, fun i hi => by omega, fun i hi => by omega,
    fun i hi => by omega, fun i j _ hj => by omega⟩

theorem extractTail_canonical {T : MonomialTable} {p : Hex.Groebner.Polynomial}
    (hp : Canonical context T p) : Canonical context T (extractTail context.field p) := by
  unfold extractTail
  split
  · exact hp.tail
  · exact canonical_empty T

/-- A nonempty polynomial is its leading term plus its extracted tail. -/
theorem extractTail_denote {T : MonomialTable} (hT : T.arity = context.variables)
    {p : Hex.Groebner.Polynomial} (hp : 0 < p.size) :
    denotePoly context T p = MvPolynomial.monomial (mono T context.variables (p.monomial 0))
        ((p.coefficient context.field 0).toNat : ZMod context.field.modulus.toNat) +
      denotePoly context T (extractTail context.field p) := by
  rw [denotePoly_split context hT hp]
  unfold extractTail
  split
  · rfl
  · rw [denotePoly_empty, denotePoly_of_size context T (by simp; omega)]

/-- A nonzero extracted tail lies strictly below the leading monomial. -/
theorem extractTail_bound {T : MonomialTable} (hT : T.arity = context.variables)
    {p : Hex.Groebner.Polynomial} (hp : Canonical context T p)
    (hc : 0 < (extractTail context.field p).size) :
    (order context).toSyn ((order context).degree (denotePoly context T (extractTail context.field p))) <
      (order context).toSyn (mono T context.variables (p.monomial 0)) := by
  by_cases h1 : p.size > 1
  · simp only [extractTail, h1, ↓reduceIte] at hc ⊢
    rw [hp.tail.degree hT hc, monomial_tail]
    exact hp.decreasing 0 1 (by omega) h1
  · simp only [extractTail, h1, ↓reduceIte, size_empty] at hc
    omega

/-! Per-tail remainders. -/

theorem holds_map {α β : Type} (g : α → β) (x : Hex.Groebner.Computation α) (s : Workspace)
    (Q : β → Workspace → Prop) (E : ComputeError → Workspace → Prop) :
    Holds ((g <$> x).run s) Q E ↔ Holds (x.run s) (fun a s' => Q (g a) s') E := by
  rw [map_eq_pure_bind, holds_bind]
  simp only [holds_pure]

/-- What the reducer index and minimal basis give each tail reduction. -/
structure IndexedBasis (context : Context) (T₀ : MonomialTable) (index : ReducerIndex)
    (basis : Array BasisElement) : Prop where
  table : TableValid T₀ context.variables
  index : Index.Indexes index T₀ context.variables basis
  basis : ∀ g ∈ basis, Canonical context T₀ g.polynomial ∧ 0 < g.polynomial.size

/-- The workspace invariant of tail reduction: a valid arena extending the
index arena, and valid support scratch. -/
structure WorkspaceValid (context : Context) (T₀ : MonomialTable) (s : Workspace) : Prop where
  extend : Extends T₀ s.table
  table : TableValid s.table context.variables
  support : Support.SupportValid s.support

/-- A successful `remainderWith` of a canonical tail over the minimal basis is
a full reduction, keeping the workspace invariant. -/
theorem remainder_rem {limits : Limits} (hC : Closure context limits) {T₀ : MonomialTable}
    {index : ReducerIndex} {basis : Array BasisElement} (hS : IndexedBasis context T₀ index basis)
    {p : Hex.Groebner.Polynomial} {s : Workspace} (hs : WorkspaceValid context T₀ s)
    (hp : Canonical context s.table p) :
    Holds ((Hex.Groebner.Polynomial.remainderWith context limits index basis p).run s)
      (fun q s' => Extends s.table s'.table ∧ WorkspaceValid context T₀ s' ∧ Remainder context s'.table basis p q)
      (fun _ _ => True) := by
  have hT : s.table.arity = context.variables := hs.table.arity
  have hprep : ∀ s₀ s₁ sugar M, Frame s s₀ →
      (SymbolicMatrix.prepareWith context limits index basis #[⟨p, sugar⟩]).run s₀ = (.ok M, s₁) →
      Closed context s.table s₁.table basis #[⟨p, sugar⟩] M ∧ Support.SupportValid s₁.support := by
    intro s₀ s₁ sugar M hf hrun
    have := hC T₀ index basis #[⟨p, sugar⟩] .empty s₀ s₁ M hS.table (hf.1 ▸ hs.extend)
      (hf.1 ▸ hs.table) (hf.2 ▸ hs.support) hS.index hS.basis
      (fun t ht => by simp at ht; rw [ht, hf.1]; exact hp) (Cache.Valid.empty _ _) hrun
    rwa [hf.1] at this
  rcases hrun : (Hex.Groebner.Polynomial.remainderWith context limits index basis p).run s with
    ⟨_ | q, s'⟩
  · trivial
  obtain ⟨hx, hq, hid, hμ⟩ := remainderWith_spec hp
    (fun s₀ s₁ sugar M hf h => (hprep s₀ s₁ sugar M hf h).1.input) hrun
  -- The final workspace is that of the preprocessing run, up to the elimination frame.
  have hfresh : WorkspaceValid context T₀ s' := by
    have H : Holds ((Hex.Groebner.Polynomial.remainderWith context limits index basis p).run s)
        (fun _ s' => WorkspaceValid context T₀ s') (fun _ _ => True) := by
      unfold Hex.Groebner.Polynomial.remainderWith
      simp only [holds_bind, holds_ite, holds_get, holds_pure]
      split
      · exact hs
      refine holds_mono (holds_spend limits _ s) (fun _ s1 h1 => ?_) (fun _ _ _ => trivial)
      rcases hpw : (SymbolicMatrix.prepareWith context limits index basis _).run s1 with
        ⟨_ | M, s2⟩
      · trivial
      rw [holds_ok]
      obtain ⟨hP, hsup⟩ := hprep _ _ _ _ h1 hpw
      rcases hel : (SymbolicMatrix.eliminate context limits M false).run s2 with ⟨_ | out, s3⟩
      · trivial
      rw [holds_ok]
      have hM := hP.valid
      have hf3 := (solve_ok hel hM.columns (fun r hr => ids_cover (hM.reducer_cover r hr))
        (fun t ht => ids_cover (hM.target_cover t ht))).1
      refine ⟨?_, ?_, ?_⟩
      · rw [hf3.1]; exact hs.extend.trans hP.extend
      · rw [hf3.1]; exact hP.table
      · rw [hf3.2]; exact hsup
    exact H.ok hrun
  refine ⟨hx, hfresh, hq, hid, fun μ hm g hg hpos => (hμ μ hm).1 g hg hpos, fun μ hm => ⟨?_, (hμ μ hm).2⟩⟩
  rcases Nat.eq_zero_or_pos p.size with h0 | h0
  · -- An empty tail is returned unchanged.
    have hpq : q = p := by
      have := hrun
      unfold Hex.Groebner.Polynomial.remainderWith at this
      simp only [h0, beq_self_eq_true, ↓reduceIte] at this
      exact (Prod.mk.inj this).1 |> fun h => by cases h; rfl
    subst hpq
    rw [denotePoly_of_size context _ h0] at hm
    simp at hm
  · exact h0

/-- The per-tail path: `Array.mapM` of `remainderWith` fully reduces every
canonical tail, in order, keeping the workspace invariant. -/
theorem remainders_rem {limits : Limits} (hC : Closure context limits) {T₀ : MonomialTable}
    {index : ReducerIndex} {basis : Array BasisElement} (hS : IndexedBasis context T₀ index basis)
    (inputs : Array BasisElement) (hin : ∀ x ∈ inputs, Canonical context T₀ x.polynomial)
    {s : Workspace} (hs : WorkspaceValid context T₀ s) :
    Holds ((inputs.mapM fun (t : BasisElement) => do
        let r ← Hex.Groebner.Polynomial.remainderWith context limits index basis t.polynomial
        pure (⟨r, t.sugar⟩ : BasisElement)).run s)
      (fun tails s' => Extends s.table s'.table ∧ WorkspaceValid context T₀ s' ∧
        List.Forall₂ (fun t r => Remainder context s'.table basis t.polynomial r.polynomial)
          inputs.toList tails.toList)
      (fun _ _ => True) := by
  have hT₀ := hS.table.arity
  rw [Array.mapM_eq_mapM_toList, holds_map]
  have hin' : ∀ x ∈ inputs.toList, Canonical context T₀ x.polynomial := fun x hx => hin x (by simpa using hx)
  clear hin
  generalize inputs.toList = l at hin' ⊢
  induction l generalizing s with
  | nil => exact ⟨Extends.refl _, hs, by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons, holds_bind, holds_bind]
    have hx0 := hin' x List.mem_cons_self
    refine holds_mono (remainder_rem hC hS hs (hx0.extend hT₀ hs.extend)) ?_ (fun _ _ _ => trivial)
    rintro q s1 ⟨hx1, hf1, hr1⟩
    rw [holds_pure, holds_bind]
    refine holds_mono (ih hf1 (fun y hy => hin' y (List.mem_cons_of_mem _ hy))) ?_
      (fun _ _ _ => trivial)
    rintro tails s2 ⟨hx2, hf2, hall⟩
    rw [holds_pure]
    refine ⟨hx1.trans hx2, hf2, ?_⟩
    exact .cons (hr1.extend hf1.table.arity hx2 (hx0.extend hT₀ hf1.extend)
      (fun g hg => (hS.basis g hg).1.extend hT₀ hf1.extend)) hall

/-! The batch path. -/

theorem push_get_lt {α : Type} [Inhabited α] {a : Array α} (y : α) {i : Nat} (h : i < a.size) :
    (a.push y)[i]! = a[i]! := by
  rw [getElem!_pos _ i (by simp; omega), getElem!_pos a i h, Array.getElem_push_lt]

theorem push_get_eq {α : Type} [Inhabited α] (a : Array α) (y : α) : (a.push y)[a.size]! = y := by
  rw [getElem!_pos _ a.size (by simp), Array.getElem_push_eq]

/-- The scatter loop of the batch path: zero tails are kept, and the `k`-th
nonzero tail is replaced by the `k`-th remainder. -/
theorem merge_loop (rs inputs : Array BasisElement)
    (f : BasisElement → Nat × Array BasisElement →
      Hex.Groebner.Computation (ForInStep (Nat × Array BasisElement)))
    (hf : ∀ x c out s, Holds ((f x (c, out)).run s)
      (fun r s' => r = .yield (if x.polynomial.size = 0 then (c, out.push x)
        else (c + 1, out.push rs[c]!)) ∧ Frame s s') (fun _ _ => True))
    (s : Workspace) :
    Holds ((forIn inputs (0, #[]) f).run s)
      (fun r s' => Frame s s' ∧ r.2.size = inputs.size ∧ ∀ i (hi : i < inputs.size),
        r.2[i]! = if inputs[i].polynomial.size = 0 then inputs[i]
          else rs[((inputs.toList.take i).filter fun p : BasisElement => p.polynomial.size != 0).length]!)
      (fun _ _ => True) := by
  rw [← Array.forIn_toList]
  refine holds_forIn' inputs.toList (0, #[]) f
    (fun l r s' => ∃ pre, inputs.toList = pre ++ l ∧ r.1 = (pre.filter fun p : BasisElement => p.polynomial.size != 0).length ∧
      r.2.size = pre.length ∧ (∀ i (hi : i < pre.length), r.2[i]! =
        if pre[i].polynomial.size = 0 then pre[i] else rs[((pre.take i).filter fun p : BasisElement => p.polynomial.size != 0).length]!) ∧
      Frame s s') _ _ ?_ ?_ s ⟨[], by simp, rfl, rfl, by simp, Frame.refl s⟩
  · rintro x l ⟨c, out⟩ s1 ⟨pre, hxs, hc, hsz, hout, hf1⟩
    refine holds_mono (hf x c out s1) ?_ (fun _ _ h => h)
    rintro r s2 ⟨rfl, hf2⟩
    refine ⟨pre ++ [x], by simp [hxs], ?_, ?_, fun i hi => ?_, hf2.trans hf1⟩
    · simp only at hc
      by_cases hx : x.polynomial.size = 0 <;> simp [hx, hc, List.filter_append]
    · simp only at hsz
      by_cases hx : x.polynomial.size = 0 <;> simp [hx, hsz]
    · simp only [List.length_append, List.length_singleton] at hi
      have hsz' : out.size = pre.length := hsz
      rcases Nat.lt_or_ge i pre.length with h | h
      · have e1 : (pre ++ [x])[i] = pre[i] := List.getElem_append_left h
        have e2 : (pre ++ [x]).take i = pre.take i := List.take_append_of_le_length (by omega)
        rw [e1, e2, ← hout i h]
        by_cases hx : x.polynomial.size = 0 <;>
          simp only [hx, ↓reduceIte] <;> rw [push_get_lt _ (by omega)]
      · obtain rfl : i = pre.length := by omega
        have e1 : (pre ++ [x])[pre.length] = x := by simp
        have e2 : (pre ++ [x]).take pre.length = pre := by simp
        rw [e1, e2]
        simp only at hc
        by_cases hx : x.polynomial.size = 0
        · simp only [hx, ↓reduceIte]; rw [← hsz', push_get_eq]
        · simp only [hx, ↓reduceIte]; rw [← hsz', push_get_eq, hc]
  · rintro ⟨c, out⟩ s1 ⟨pre, hxs, hc, hsz, hout, hf1⟩
    simp only [List.append_nil] at hxs
    subst hxs
    refine ⟨hf1, by simpa using hsz, fun i hi => ?_⟩
    have := hout i (by simpa using hi)
    simpa using this

/-- In a filtered list, the entry at the count of earlier selected entries is
the selected entry itself. -/
theorem filter_getElem {α : Type} (P : α → Bool) (l : List α) (i : Nat) (hi : i < l.length)
    (hP : P l[i] = true) :
    ∃ h : ((l.take i).filter P).length < (l.filter P).length,
      (l.filter P)[((l.take i).filter P).length] = l[i] := by
  have hl : l = l.take i ++ l[i] :: l.drop (i + 1) := by simp
  have hf : l.filter P = (l.take i).filter P ++ l[i] :: (l.drop (i + 1)).filter P := by
    conv => lhs; rw [hl]
    rw [List.filter_append, List.filter_cons]
    simp only [hP, ↓reduceIte]
  refine ⟨by rw [hf]; simp, ?_⟩
  simp only [hf]
  simp

/-- The batch path: each scattered output is a full reduction of its tail. -/
theorem batch_rem {T T' : MonomialTable} {basis inputs rs : Array BasisElement}
    {M : SymbolicMatrix}
    (hC : Closed context T T' basis (inputs.filter fun p => p.polynomial.size != 0) M)
    (hR : Reduced context T' M rs) (hT : T.arity = context.variables)
    (hin : ∀ x ∈ inputs, Canonical context T x.polynomial) {i : Nat} (hi : i < inputs.size)
    {out : BasisElement} (hout : out = if inputs[i].polynomial.size = 0 then inputs[i]
      else rs[((inputs.toList.take i).filter fun p : BasisElement => p.polynomial.size != 0).length]!) :
    Remainder context T' basis inputs[i].polynomial out.polynomial := by
  split at hout
  · subst hout
    exact rem_self ((hin _ (Array.getElem_mem hi)).extend hT hC.extend) ‹_›
  · rename_i h0
    subst hout
    obtain ⟨hk, heq⟩ := filter_getElem (fun p : BasisElement => p.polynomial.size != 0)
      inputs.toList i (by simpa using hi) (by simpa using h0)
    set k := ((inputs.toList.take i).filter fun p : BasisElement => p.polynomial.size != 0).length
    have hkM : k < M.targets.size := by
      rw [hC.targets, ← Array.length_toList, Array.toList_filter]; exact hk
    have hkR : k < rs.size := by rw [hR.size]; exact hkM
    have e2 : M.targets[k]? = some inputs[i] := by
      rw [hC.targets, ← Array.getElem?_toList, Array.toList_filter, List.getElem?_eq_getElem hk, heq]
      simp
    rw [Array.getElem?_eq_getElem hkM] at e2
    have e3 := Option.some.inj e2
    have := rem_of_reduced hC hR (fun t ht => by
      rw [Array.mem_filter] at ht; have := ht.2; simp at this; omega) k hkR
    rw [getElem!_pos rs k hkR]
    simp only [e3] at this
    exact this

end HexGroebnerTheory.Refines.Final
