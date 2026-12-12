/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Solve
public import HexGroebnerTheory.Refines.Index
public import HexGroebnerTheory.Refines.Support
public import HexGroebnerTheory.Refines.Multiply

@[expose] public section

/-! Vocabulary of final interreduction.

* `Closed` is what final interreduction uses of one run of symbolic
  preprocessing (`SymbolicMatrix.prepareWith`) of `targets` over a basis: the
  arena grows validly, the matrix is `Solve.Valid` with exactly the given
  targets, every reducer lies in the ideal of the basis, and the closure is
  complete (every column divisible by a nonzero basis leading monomial is the
  leading monomial of a reducer).
* `Closure context limits` asserts `Closed` for every successful run of
  `prepareWith` on valid input: a valid arena extending the one the reducer
  index was built over, valid support scratch, canonical nonzero basis members,
  canonical targets and a valid reducer cache. It is the obligation symbolic
  preprocessing discharges for finalization.
* `Remainder T basis t r` says `r` is a full reduction of the tail `t` by `basis`:
  `t - r` lies in the ideal of the basis, no term of `r` is divisible by a
  nonzero basis leading monomial, and every term of `r` lies at or below the
  leading monomial of `t`.

`rem_of_reduced` derives `Remainder` for every target of an independent reduction of
a closed matrix, and `Closed.input` turns a closed single-target run into the
`RemainderInput` of `Solve.remainderWith_spec`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Final
open Hex.Groebner Solve

/-- One successful run of symbolic preprocessing of `targets` over `basis`,
growing the arena `T` to `T'`, as finalization uses it. -/
structure Closed (context : Context) (T T' : MonomialTable) (basis targets : Array BasisElement)
    (M : SymbolicMatrix) : Prop where
  extend : Extends T T'
  table : TableValid T' context.variables
  valid : Valid context T' M
  targets : M.targets = targets
  ideal : ∀ r ∈ M.reducers,
    denotePoly context T' r.polynomial ∈ Ideal.span {x | x ∈ denotes context T' basis}
  closure : ∀ c < M.columns.size, ∀ g ∈ basis, 0 < g.polynomial.size →
    (order context).degree (denotePoly context T' g.polynomial) ≤
      mono T' context.variables M.columns[c]! →
    ∃ r ∈ M.reducers, (order context).degree (denotePoly context T' r.polynomial) =
      mono T' context.variables M.columns[c]!

/-- **Symbolic preprocessing closure**, as finalization needs it: every
successful `prepareWith` run on valid input is `Closed` and leaves valid support
scratch. The input is a valid arena `s.table` extending a valid arena `T` over
which `index` indexes the canonical nonzero `basis`, valid support scratch,
targets canonical over `s.table`, and a reducer cache valid over `s.table`. -/
def Closure (context : Context) (limits : Limits) : Prop :=
  ∀ (T : MonomialTable) (index : ReducerIndex) (basis targets : Array BasisElement)
    (cache : ReducerCache) (s s' : Workspace) (M : SymbolicMatrix),
    TableValid T context.variables → Extends T s.table → TableValid s.table context.variables →
    Support.SupportValid s.support →
    Index.Indexes index T context.variables basis →
    (∀ g ∈ basis, Canonical context T g.polynomial ∧ 0 < g.polynomial.size) →
    (∀ t ∈ targets, Canonical context s.table t.polynomial) →
    Cache.Valid s.table context.variables cache →
    (SymbolicMatrix.prepareWith context limits index basis targets cache).run s = (.ok M, s') →
    Closed context s.table s'.table basis targets M ∧ Support.SupportValid s'.support

/-- A closed single-target run is the input `remainderWith_spec` needs. -/
theorem Closed.input {context : Context} {T T' : MonomialTable} {basis : Array BasisElement}
    {p : Hex.Groebner.Polynomial} {sugar : Nat} {M : SymbolicMatrix}
    (h : Closed context T T' basis #[⟨p, sugar⟩] M) : RemainderInput context T T' basis p M where
  extend := h.extend
  valid := h.valid
  size := by rw [h.targets]; rfl
  target t ht := by rw [h.targets] at ht; simp at ht; rw [ht]
  ideal := h.ideal
  closure := h.closure

/-- `r` is a full reduction of `t` by `basis` over the arena `T`. -/
structure Remainder (context : Context) (T : MonomialTable) (basis : Array BasisElement)
    (t r : Hex.Groebner.Polynomial) : Prop where
  canonical : Canonical context T r
  ideal : denotePoly context T t - denotePoly context T r ∈
    Ideal.span {x | x ∈ denotes context T basis}
  irreducible : ∀ μ ∈ (denotePoly context T r).support, ∀ g ∈ basis, 0 < g.polynomial.size →
    ¬ (order context).degree (denotePoly context T g.polynomial) ≤ μ
  bound : ∀ μ ∈ (denotePoly context T r).support, 0 < t.size ∧
    (order context).toSyn μ ≤ (order context).toSyn ((order context).degree (denotePoly context T t))

variable {context : Context}

theorem denotes_extend {T T' : MonomialTable} (hT : T.arity = context.variables)
    (hx : Extends T T') {basis : Array BasisElement}
    (hb : ∀ g ∈ basis, Canonical context T g.polynomial) :
    denotes context T' basis = denotes context T basis := by
  simp only [denotes]
  refine List.map_congr_left fun g hg => ?_
  exact denotePoly_extend context hT hx (hb g (by simpa using hg)).ids

/-- Full reductions survive extensions of the arena. -/
theorem Remainder.extend {T T' : MonomialTable} {basis : Array BasisElement}
    {t r : Hex.Groebner.Polynomial} (h : Remainder context T basis t r) (hT : T.arity = context.variables)
    (hx : Extends T T') (ht : Canonical context T t)
    (hb : ∀ g ∈ basis, Canonical context T g.polynomial) : Remainder context T' basis t r := by
  have er := denotePoly_extend context hT hx h.canonical.ids
  have et := denotePoly_extend context hT hx ht.ids
  have eb := denotes_extend hT hx hb
  have eg : ∀ g ∈ basis, denotePoly context T' g.polynomial = denotePoly context T g.polynomial :=
    fun g hg => denotePoly_extend context hT hx (hb g hg).ids
  refine ⟨h.canonical.extend hT hx, ?_, ?_, ?_⟩
  · rw [er, et, eb]; exact h.ideal
  · intro μ hμ g hg hpos
    rw [eg g hg]; rw [er] at hμ; exact h.irreducible μ hμ g hg hpos
  · intro μ hμ
    rw [et]; rw [er] at hμ; exact h.bound μ hμ

/-- A polynomial without terms is its own full reduction. -/
theorem rem_self {T : MonomialTable} {basis : Array BasisElement} {t : Hex.Groebner.Polynomial}
    (ht : Canonical context T t) (h0 : t.size = 0) : Remainder context T basis t t := by
  have hz := denotePoly_of_size context T h0
  refine ⟨ht, by simp, fun μ hμ => ?_, fun μ hμ => ?_⟩ <;> simp [hz] at hμ

/-- Every output of the independent reduction of a closed matrix is a full
reduction of its target. -/
theorem rem_of_reduced {T T' : MonomialTable} {basis targets : Array BasisElement}
    {M : SymbolicMatrix} {out : Array BasisElement} (hC : Closed context T T' basis targets M)
    (hR : Reduced context T' M out) (hpos : ∀ t ∈ targets, 0 < t.polynomial.size)
    (k : Nat) (hk : k < out.size) :
    Remainder context T' basis (M.targets[k]'(hR.size ▸ hk)).polynomial out[k].polynomial := by
  have hM := hC.valid
  have hcol := hM.columns
  have hT := hcol.arity
  have hcan := hR.canonical _ (Array.getElem_mem hk)
  refine ⟨hcan, ?_, fun μ hμ g hg hgpos hdiv => ?_, fun μ hμ => ⟨?_, hR.bound hM k hk μ hμ⟩⟩
  · obtain ⟨v, hv, heq⟩ := hR.sub k hk
    rw [heq, sub_sub_cancel]
    exact span_le_ideal hC.ideal hv
  · -- `μ` is a column, divisible by a basis lead, hence a reducer lead, where `out[k]` vanishes.
    rw [hcan.denote_support hT, Finset.mem_image] at hμ
    obtain ⟨i, -, rfl⟩ := hμ
    have hin := hR.columns _ (Array.getElem_mem hk) i i.isLt
    obtain ⟨c, hc, hce⟩ := Array.mem_iff_getElem.mp hin
    have hc' : M.columns[c]! = out[k].polynomial.monomial i := by
      rw [getElem!_pos M.columns c hc]; exact hce
    rw [← hc'] at hdiv
    obtain ⟨r, hr, hrd⟩ := hC.closure c hc g hg hgpos hdiv
    have := hR.reduced _ (Array.getElem_mem hk) r hr
    rw [hrd, hc', hcan.coeff_mono hT i.isLt] at this
    exact residue_ne_zero _ (hcan.nonzero i i.isLt) (hcan.residue i i.isLt) this
  · refine hpos _ ?_
    rw [← hC.targets]
    exact Array.getElem_mem _

/-! Loop rules. -/

/-- A success-only postcondition holds when every successful outcome satisfies it. -/
theorem holds_of_ok {α : Type} {x : Except ComputeError α × Workspace} {Q : α → Workspace → Prop}
    (h : ∀ a s', x = (.ok a, s') → Q a s') : Holds x Q (fun _ _ => True) := by
  rcases x with ⟨_ | a, s'⟩
  · trivial
  · exact h a s' rfl

/-- A loop over an array whose body pushes a function of each element and
keeps the frame. -/
theorem holds_forIn_push {α β : Type} (xs : Array α) (init : Array β)
    (f : α → Array β → Hex.Groebner.Computation (ForInStep (Array β))) (g : α → β)
    (s : Workspace)
    (hf : ∀ x acc s', Frame s s' → Holds ((f x acc).run s')
      (fun r s'' => r = .yield (acc.push (g x)) ∧ Frame s' s'') (fun _ _ => True)) :
    Holds ((forIn xs init f).run s)
      (fun out s' => out.toList = init.toList ++ xs.toList.map g ∧ Frame s s')
      (fun _ _ => True) := by
  rw [← Array.forIn_toList]
  refine holds_forIn' xs.toList init f
    (fun l acc s' => ∃ pre, xs.toList = pre ++ l ∧ acc.toList = init.toList ++ pre.map g ∧
      Frame s s') _ _ ?_ ?_ s ⟨[], by simp, by simp, Frame.refl s⟩
  · rintro x l acc s1 ⟨pre, hxs, hacc, hf1⟩
    refine holds_mono (hf x acc s1 hf1) ?_ (fun _ _ h => h)
    rintro r s2 ⟨rfl, hf2⟩
    exact ⟨pre ++ [x], by simp [hxs], by simp [hacc], hf2.trans hf1⟩
  · rintro acc s1 ⟨pre, hxs, hacc, hf1⟩
    simp only [List.append_nil] at hxs
    exact ⟨by rw [hacc, hxs], hf1⟩

/-- A loop over `[:n]` whose body pushes one value satisfying `P i`, keeping
the frame. -/
theorem holds_range_push {β : Type} (n : Nat)
    (f : Nat → Array β → Hex.Groebner.Computation (ForInStep (Array β))) (P : Nat → β → Prop)
    (s : Workspace)
    (hf : ∀ i < n, ∀ acc s', Frame s s' → Holds ((f i acc).run s')
      (fun r s'' => ∃ y, P i y ∧ r = .yield (acc.push y) ∧ Frame s' s'') (fun _ _ => True)) :
    Holds ((forIn [:n] #[] f).run s)
      (fun out s' => Frame s s' ∧ out.size = n ∧ ∀ i (hi : i < out.size), P i out[i])
      (fun _ _ => True) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  refine holds_forIn' (List.range' 0 n) #[] f
    (fun l acc s' => Frame s s' ∧ l = List.range' acc.size (n - acc.size) ∧ acc.size ≤ n ∧
      ∀ i (hi : i < acc.size), P i acc[i]) _ _ ?_ ?_ s ⟨Frame.refl s, by simp, by simp, by simp⟩
  · rintro x l acc s1 ⟨hf1, hl, hle, hacc⟩
    have hlt : acc.size < n := by
      rcases Nat.lt_or_ge acc.size n with h | h
      · exact h
      · simp [show n - acc.size = 0 by omega] at hl
    rw [show n - acc.size = (n - acc.size - 1) + 1 by omega, List.range'_succ] at hl
    obtain ⟨rfl, rfl⟩ := List.cons.inj hl
    refine holds_mono (hf _ hlt acc s1 hf1) ?_ (fun _ _ h => h)
    rintro r s2 ⟨y, hy, rfl, hf2⟩
    refine ⟨hf2.trans hf1, by simp; omega, by simp; omega, fun i hi => ?_⟩
    simp only [Array.size_push] at hi
    rcases Nat.lt_or_ge i acc.size with h | h
    · rw [Array.getElem_push_lt h]; exact hacc i h
    · obtain rfl : i = acc.size := by omega
      rw [Array.getElem_push_eq]; exact hy
  · rintro acc s1 ⟨hf1, hl, hle, hacc⟩
    have : acc.size = n := by
      rcases Nat.lt_or_ge acc.size n with h | h
      · rw [show n - acc.size = (n - acc.size - 1) + 1 by omega, List.range'_succ] at hl
        simp at hl
      · omega
    exact ⟨hf1, this, hacc⟩

end HexGroebnerTheory.Refines.Final
