/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Round.Basic
import all HexGroebner.F4
import all HexGroebner.Pairs

@[expose] public section

/-! Pair installation in the F4 driver.

`install_spec`: the driver's installation loop `F4.install`, from basis index
`start` to the end of a canonical, nonzero basis with pairwise distinct leading
identifiers, extends the coverage invariant (`Coverage.install_inv`) to the whole
basis and keeps the remaining driver facts: the arena stays valid and is
extended, the support scratch is unchanged, every heap pair's LCM identifier
denotes the LCM of its endpoints' leading monomials (newly queued pairs intern it
by `combine`), and every resolved pair has a standard representation strictly
below its LCM (pairs resolved by installation satisfy Buchberger's product
criterion, `RepBelow.coprime`).

The Gebauer–Möller hypothesis of `install_inv`, at most `2^32` considered
indices, follows from distinct leading identifiers: the basis has at most as
many elements as the arena has identifiers, fewer than `2^32`. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Round
open Hex.Groebner Hex.Groebner.PairQueue Solve Queue
open scoped Solve

variable {context : Context}

/-- The standard representation of a resolved pair's S-polynomial over the
basis denotations, strictly below its LCM. -/
def Resolved (context : Context) (T : MonomialTable) (B : Array BasisElement) (k : ℕ × ℕ) : Prop :=
  RepBelow (order context) {x | x ∈ denotes context T B}
    (lcmSyn (order context) (den context T B k.1) (den context T B k.2))
    ((order context).sPolynomial (den context T B k.1) (den context T B k.2))

/-- The heap pair `p` carries an LCM identifier denoting the LCM of its
endpoints' leading monomials, with leading monomials read in `T₀`. -/
def LcmAt (context : Context) (T₀ T : MonomialTable) (B : Array BasisElement) (p : CriticalPair) : Prop :=
  p.lcm < T.count ∧ mono T context.variables p.lcm = lm context T₀ B p.left ⊔ lm context T₀ B p.right

theorem LcmAt.extend {T₀ T T' : MonomialTable} {B : Array BasisElement} {p : CriticalPair}
    (h : LcmAt context T₀ T B p) (hT : T.arity = context.variables) (hx : Extends T T') :
    LcmAt context T₀ T' B p :=
  ⟨Nat.lt_of_lt_of_le h.1 hx.count, by rw [Normalize.mono_extend context hT hx h.1]; exact h.2⟩

/-! Leading monomials as the coverage invariant reads them. -/

/-- The coverage invariant only reads leading monomials of indices below its size. -/
theorem _root_.HexGroebnerTheory.Refines.Coverage.Inv.congr {σ : Type*} {m : MonomialOrder σ}
    {lm lm' : ℕ → σ →₀ ℕ} {lev : ℕ → ℕ → ℕ} {size : ℕ} {Q : PairQueue}
    (h : Coverage.Inv m lm lev size Q) (he : ∀ i < size, lm' i = lm i) :
    Coverage.Inv m lm' lev size Q := by
  have hμ : ∀ a b, a < size → b < size →
      Coverage.measure m lm' lev a b = Coverage.measure m lm lev a b := fun a b ha hb => by
    simp only [Coverage.measure, he a ha, he b hb]
  obtain ⟨rank, hr⟩ := h.retire
  refine ⟨h.wf, h.ordered, h.heap, h.resolved, h.frontier, h.sorted, h.below, ⟨rank, fun i hi ha => ?_⟩,
    fun i j hij hj => ?_⟩
  · obtain ⟨k, hk, hle, hka⟩ := hr i hi ha
    have hf := h.frontier
    exact ⟨k, hk, by rwa [he k (by omega), he i (by omega)], hka⟩
  · rcases h.cover i j hij hj with hq | hr | ⟨k, hk, hd, h1, h2⟩
    · exact .inl hq
    · exact .inr (.inl hr)
    · refine .inr (.inr ⟨k, hk, ?_, ?_, ?_⟩)
      · rwa [he k hk, he i (by omega), he j hj]
      · rwa [hμ i k (by omega) hk, hμ i j (by omega) hj]
      · rwa [hμ k j hk hj, hμ i j (by omega) hj]

theorem mono_lcm {T T' : MonomialTable} {n a b l : ℕ}
    (hv : vec T' n l = combineVec .lcm (vec T n a) (vec T n b)) :
    mono T' n l = mono T n a ⊔ mono T n b := by
  ext i
  simp only [mono, Finsupp.sup_apply, HexMvPolyTheory.monoEquiv_apply, hv, Fin.getElem_fin]
  rw [Table.getElem_combineVec _ _ _ _ i.isLt]
  rfl

/-- Successful LCM interning steps keep the arena valid and extend it. -/
theorem Combines.valid {limits : Limits} {T T' : MonomialTable} (h : Coverage.Combines limits T T')
    (hT : TableValid T context.variables) : TableValid T' context.variables ∧ Extends T T' := by
  induction h with
  | refl => exact ⟨hT, Extends.refl _⟩
  | @step T T' v v' a b l hv hc _ ih =>
    subst hv
    have := Table.run_combine hT limits .lcm a b
    rw [hc] at this
    obtain ⟨h1, h2, -⟩ := this
    obtain ⟨h3, h4⟩ := ih h1
    exact ⟨h3, h2.trans h4⟩

/-- A pair LCM interned by a `combine` inside a chain of LCM interning steps
denotes the LCM of the two leading monomials. -/
theorem lcm_of_combine {limits : Limits} {T₀ T' : MonomialTable} {B : Array BasisElement}
    {v v' : Workspace} {p : CriticalPair} (hB : Basis context T₀ B) (hT₀ : TableValid T₀ context.variables)
    (hl : p.left < B.size) (hr : p.right < B.size) (hv : TableValid v.table context.variables)
    (hx : Extends T₀ v.table) (hc : (Computation.combine limits .lcm (Index.lead B p.left) (Index.lead B p.right)).run.run v =
      (.ok p.lcm, v'))
    (h2 : Coverage.Combines limits v'.table T') : LcmAt context T₀ T' B p := by
  have hA := hT₀.arity
  have := Table.run_combine hv limits .lcm (Index.lead B p.left) (Index.lead B p.right)
  rw [hc] at this
  obtain ⟨hv', hx', -, -, hid⟩ := this
  obtain ⟨-, -, hlt, hvec, -⟩ := hid _ rfl
  obtain ⟨-, hx''⟩ := Combines.valid h2 hv'
  refine LcmAt.extend ⟨hlt, ?_⟩ hv'.arity hx''
  rw [mono_lcm hvec]
  unfold lm
  rw [Normalize.mono_extend context hA hx (lead_lt hB hl), Normalize.mono_extend context hA hx (lead_lt hB hr)]

/-- Disjoint leading monomials give the product criterion. -/
theorem resolved_coprime {T : MonomialTable} {B : Array BasisElement} (hB : Basis context T B)
    (hT : T.arity = context.variables) {i j : ℕ} (hi : i < B.size) (hj : j < B.size)
    (h : ∀ c : Fin context.variables, lm context T B i c = 0 ∨ lm context T B j c = 0) :
    Resolved context T B (i, j) := by
  refine RepBelow.coprime (order context) (den_mem hi) (den_mem hj) ?_
  rw [hB.degree hT hi, hB.degree hT hj]
  ext c
  simp only [Finsupp.inf_apply, Finsupp.coe_zero, Pi.zero_apply]
  rcases h c with h | h <;> rw [h] <;> simp

/-! One installation. -/

/-- The facts the installation loop carries for the first `size` basis entries,
over the starting arena `T₀` and the current workspace `w`. -/
structure Carry (context : Context) (T₀ : MonomialTable) (B : Array BasisElement) (s w : Workspace)
    (size : ℕ) (Q : PairQueue) : Prop where
  table : TableValid w.table context.variables
  extend : Extends T₀ w.table
  support : w.support = s.support
  queue : ∃ lev, Coverage.Inv (order context) (lm context T₀ B) lev size Q
  lcm : ∀ p ∈ PairHeap.toMultiset Q.heap, LcmAt context T₀ w.table B p
  resolved : ∀ k ∈ Q.resolved, Resolved context T₀ B k
  /-- The cached leads are the leading monomials of the active indices. -/
  leads : Q.leads = Q.active.map (Index.lead B)

private theorem key_lt {i j : ℕ} (h : i < j) : key i j = (i, j) := by
  simp [key, Nat.min_eq_left h.le, Nat.max_eq_right h.le]

theorem lead_eq (B : Array BasisElement) (i : ℕ) : Queue.lead B i = Index.lead B i := rfl

/-- Exponents of `T` that vanish give vanishing coordinates of a leading monomial read in `T₀`. -/
private theorem lm_zero {T₀ T : MonomialTable} {B : Array BasisElement} (hB : Basis context T₀ B)
    (hA : T₀.arity = context.variables) (hx : Extends T₀ T) {i : ℕ} (hi : i < B.size)
    (c : Fin context.variables) (h : T.exponent (Index.lead B i) c = 0) : lm context T₀ B i c = 0 := by
  unfold lm
  rw [← Normalize.mono_extend context hA hx (lead_lt hB hi), Coverage.mono_apply, h]
  rfl

private theorem coprime_true {n : ℕ} {a b : Array ℕ} (h : Native.Install.coprime n a b = true) (c : Fin n) :
    Coverage.monoOfArray n a c = 0 ∨ Coverage.monoOfArray n b c = 0 := by
  unfold Native.Install.coprime at h
  have := Array.all_iff_forall.mp h c.1 (by simp) ⟨Nat.zero_le _, by simp⟩
  simpa using this

/-- One `PairQueue.install` of basis entry `new` preserves `Carry`. -/
theorem install_step {limits : Limits} {T₀ : MonomialTable} {B : Array BasisElement}
    {s w w' : Workspace} {Q Q' : PairQueue} {new : ℕ}
    (hT₀ : TableValid T₀ context.variables) (hB : Basis context T₀ B) (hnew : new < B.size)
    (h : Carry context T₀ B s w new Q)
    (hrun : (Hex.Groebner.PairQueue.install context limits Q B new).run.run w = (.ok Q', w')) :
    Carry context T₀ B s w' (new + 1) Q' := by
  have hA := hT₀.arity
  obtain ⟨lev, hQ⟩ := h.queue
  have hlmw : ∀ i ≤ new, mono w.table context.variables (lead B i) = lm context T₀ B i :=
    fun i hi => Normalize.mono_extend context hA h.extend (lead_lt hB (by omega))
  have hsize : (Coverage.considered Q new).size ≤ 2 ^ 32 := by
    have := hQ.considered_size
    have := hB.size_le
    have := hT₀.count
    omega
  obtain ⟨lev', -, hQ', hL'⟩ := Coverage.install_inv hQ h.table.coherent hlmw h.leads
    (fun _ => hsize) hrun
  have hres' : ∀ k ∈ Q'.resolved, k.1 < k.2 ∧ k.2 < new + 1 := hQ'.resolved
  have hheap' : ∀ p ∈ PairHeap.toMultiset Q'.heap, p.left < p.right ∧ p.right < new + 1 := hQ'.heap
  by_cases hroute : limits.gebauerMoller = false ∨ new < Q.frontier
  · -- Buchberger installation
    have bi := install_buchberger hroute hrun
    obtain ⟨st, out, h0, hfin, hsteps, hheap, hres⟩ := bi.run
    have hval : ∀ k ≤ new, TableValid (st k).table context.variables ∧
        ∀ j ≤ k, Extends (st j).table (st k).table := by
      intro k hk
      induction k with
      | zero => exact ⟨h0 ▸ h.table, fun j hj => by
          rw [Nat.le_zero.mp hj]; exact Extends.refl _⟩
      | succ k ih =>
        obtain ⟨hv, hx⟩ := ih (by omega)
        have hs := hsteps k (by omega)
        have step : TableValid (st (k + 1)).table context.variables ∧
            Extends (st k).table (st (k + 1)).table := by
          cases ho : out k with
          | none => rw [ho] at hs; rw [hs.2]; exact ⟨hv, Extends.refl _⟩
          | some p =>
            rw [ho] at hs
            obtain ⟨-, v, v', lcm, hvt, hc, hut, -⟩ := hs
            have := Table.run_combine (hvt ▸ hv) limits .lcm (lead B k) (lead B new)
            rw [hc] at this
            rw [hut]
            exact ⟨this.1, hvt ▸ this.2.1⟩
        refine ⟨step.1, fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le hj with hj | rfl
        · exact (hx j (by omega)).trans step.2
        · exact Extends.refl _
    have hx0 : ∀ j ≤ new, Extends T₀ (st j).table := fun j hj =>
      h.extend.trans (h0 ▸ (hval j hj).2 0 (Nat.zero_le _))
    subst hfin
    refine ⟨(hval new le_rfl).1, hx0 new le_rfl, bi.support.trans h.support, ⟨lev', hQ'⟩,
      ?_, ?_, hL'⟩
    · intro p hp
      rw [hheap] at hp
      rcases Multiset.mem_add.1 hp with hp | hp
      · exact (h.lcm p hp).extend h.table.arity (h0 ▸ (hval new le_rfl).2 0 (Nat.zero_le _))
      · obtain ⟨j, hj, hjp⟩ := List.mem_filterMap.1 (Multiset.mem_coe.1 hp)
        have hj := List.mem_range.1 hj
        have hs := hsteps j hj
        rw [hjp] at hs
        obtain ⟨-, v, v', lcm, hvt, hc, hut, rfl⟩ := hs
        have hcv := Table.run_combine (hvt ▸ (hval j (by omega)).1) limits .lcm (lead B j) (lead B new)
        rw [hc] at hcv
        obtain ⟨-, -, -, -, hid⟩ := hcv
        obtain ⟨-, -, hlt, hvec, -⟩ := hid _ rfl
        dsimp only at hlt hvec
        refine LcmAt.extend (T := (st (j + 1)).table) ⟨by rw [hut]; exact hlt, ?_⟩
          (hval (j + 1) (by omega)).1.arity ((hval new le_rfl).2 (j + 1) (by omega))
        simp only [Buchberger.pair]
        rw [hut, mono_lcm hvec, hvt]
        unfold lm
        simp only [lead_eq]
        rw [Normalize.mono_extend context hA (hx0 j (by omega)) (lead_lt hB (by omega)),
          Normalize.mono_extend context hA (hx0 j (by omega)) (lead_lt hB hnew)]
    · intro k hk
      rcases (hres k).1 hk with hk | ⟨j, hj, ho, rfl⟩
      · exact h.resolved k hk
      · have hs := hsteps j hj
        rw [ho] at hs
        have hco := Queue.CoprimeTest.sound (hval j (by omega)).1.coherent
          (Nat.lt_of_lt_of_le (lead_lt hB (by omega)) (hx0 j (by omega)).count)
          (Nat.lt_of_lt_of_le (lead_lt hB hnew) (hx0 j (by omega)).count) hs.1
        rw [key_lt hj]
        refine resolved_coprime hB hA (by omega) hnew fun c => ?_
        rcases hco c.1 c.2 with hc | hc
        · exact .inl (lm_zero hB hA (hx0 j (by omega)) (by omega) c hc)
        · exact .inr (lm_zero hB hA (hx0 j (by omega)) hnew c hc)
  · -- Gebauer–Möller installation
    simp only [not_or, Bool.not_eq_false, Nat.not_lt] at hroute
    have gi := Coverage.install_gm hroute.1 hroute.2 h.leads hsize hrun
    obtain ⟨hv', hx'⟩ := Combines.valid gi.table h.table
    refine ⟨hv', h.extend.trans hx', gi.support.trans h.support, ⟨lev', hQ'⟩, ?_, ?_, hL'⟩
    · obtain ⟨pushed, hheap, hpushed, -⟩ := gi.heap
      intro p hp
      have hb := hheap' p hp
      rw [hheap] at hp
      rcases Multiset.mem_add.1 hp with hp | hp
      · exact (h.lcm p hp).extend h.table.arity hx'
      · obtain ⟨-, -, -, -, hright, v, v', h1, hc, h2⟩ := hpushed p (Multiset.mem_coe.1 hp)
        rw [← hright] at hc
        obtain ⟨hv1, hx1⟩ := Combines.valid h1 h.table
        exact lcm_of_combine hB hT₀ (by omega) (by omega) hv1 (h.extend.trans hx1) hc h2
    · intro k hk
      rcases (gi.resolved k).1 hk with hk | ⟨p, hp, hprod, rfl⟩
      · exact h.resolved k hk
      have hmem : (Coverage.considered Q new)[p]! ∈ (Coverage.considered Q new).toList := by
        rw [getElem!_pos _ p hp]; exact Array.getElem_mem_toList _
      have hlt : (Coverage.considered Q new)[p]! < new := by
        rcases Coverage.mem_considered.1 hmem with hi | hi
        · have := hQ.below _ hi; have := hQ.frontier; omega
        · exact hi.2
      refine resolved_coprime hB hA (by omega) hnew fun c => ?_
      have e : (Coverage.input w.table B Q new).leads[p]! = lead B (Coverage.considered Q new)[p]! := by
        simp only [Coverage.input]
        rw [getElem!_pos _ p (by simpa using hp), Array.getElem_map, getElem!_pos _ p hp]
      have hprod' : Native.Install.coprime context.variables
          (Native.Install.row w.table.exponents w.table.width.bytes w.table.arity
            (lead B (Coverage.considered Q new)[p]!))
          (Native.Install.row w.table.exponents w.table.width.bytes w.table.arity (lead B new)) = true := by
        have := (Coverage.input w.table B Q new).product_coprime gi.valid
          (Coverage.maskSound h.table.coherent B Q new) (by simpa [Coverage.input] using hp) hprod
        simp only [Install.Input.lead, Install.Input.newLead, e] at this
        rw [← h.table.arity]
        exact this
      have hc := coprime_true hprod' c
      rw [Coverage.monoOfArray_row h.table.arity, Coverage.monoOfArray_row h.table.arity] at hc
      rw [← hlmw _ hlt.le, ← hlmw new le_rfl]
      exact hc

end HexGroebnerTheory.Refines.Round

namespace HexGroebnerTheory.Refines.Round
open Hex.Groebner Solve
open scoped Solve

variable {context : Context}

private theorem install_spec {limits : Limits} {T₀ : MonomialTable} {B : Array BasisElement}
    {s s' : Workspace} {Q Q' : PairQueue} {start : ℕ}
    (hT₀ : TableValid T₀ context.variables) (hB : Basis context T₀ B) (hstart : start ≤ B.size)
    (h : Carry context T₀ B s s start Q)
    (hrun : (F4.install context limits B Q start).run s = (.ok Q', s')) :
    Carry context T₀ B s s' B.size Q' := by
  refine Holds.ok (E := fun _ _ => True) (Q := fun Q' s' => Carry context T₀ B s s' B.size Q') ?_ hrun
  unfold F4.install
  rw [Solve.holds_ite]
  split
  · rw [holds_bind, Solve.holds_throw]; trivial
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel,
    Nat.div_one]
  rw [holds_bind]
  refine holds_mono (holds_forIn _ _ _ (fun xs Q w => ∃ k, xs = List.range' k (B.size - k) ∧
      k ≤ B.size ∧ Carry context T₀ B s w k Q) (fun Q w => Carry context T₀ B s w B.size Q)
      (fun _ _ => True) ?_ ?_ s ⟨start, rfl, hstart, h⟩) (fun Q w h => h)
      (fun _ _ _ => trivial)
  · rintro x xs Q w ⟨k, hk, hkB, hc⟩
    have hlt : k < B.size := by
      rcases Nat.lt_or_ge k B.size with h | h
      · exact h
      · rw [Nat.sub_eq_zero_of_le h] at hk; simp at hk
    obtain ⟨rfl, rfl⟩ : x = k ∧ xs = List.range' (k + 1) (B.size - (k + 1)) := by
      rw [show B.size - k = (B.size - (k + 1)) + 1 by omega, List.range'_succ] at hk
      simp only [List.cons.injEq] at hk
      exact ⟨hk.1, hk.2⟩
    rw [holds_bind]
    rcases hq : (PairQueue.install context limits Q B x).run w with ⟨_ | Q'', w'⟩
    · trivial
    · exact ⟨x + 1, rfl, hlt, install_step hT₀ hB hlt hc hq⟩
  · rintro Q w ⟨k, hk, hkB, hc⟩
    have : k = B.size := by
      rcases Nat.lt_or_ge k B.size with h | h
      · rw [show B.size - k = (B.size - (k + 1)) + 1 by omega, List.range'_succ] at hk; simp at hk
      · omega
    exact this ▸ hc

end HexGroebnerTheory.Refines.Round
/--
info: '_private.HexGroebnerTheory.Refines.Round.Install.0.HexGroebnerTheory.Refines.Round.install_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.install_spec
/-- info: 'HexGroebnerTheory.Refines.Round.install_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Round.install_step
