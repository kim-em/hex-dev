/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Signature.Cases
public import HexGroebnerTheory.Refines.Signature.Grow
public import HexGroebnerTheory.Refines.Signature.Prepare
public import HexGroebnerTheory.Refines.Signature.Classify
public import HexGroebnerTheory.Refines.Signature.Select
public import HexGroebnerTheory.Refines.Ordered
import all HexGroebner.Signature.F4
import all HexGroebner.Runtime
import all HexGroebnerTheory.Refines.Signature.Select
import all HexGroebnerTheory.Refines.Signature.Classify

@[expose] public section

/-! One labelled round (`PLAN-refines-signature.md` §2.4, `round_spec`).

`round_exit`: a successful `Signature.F4.round` from the labelled invariant
reaches an exit (`Driver.Exit`). With no pending signature the round stops at
`.interreduce` (`Inv.ready`); a handover keeps the echelon form; a unit new
element is the unit exit. Otherwise the round selects pending signatures,
prepares their rows, eliminates in signature order, classifies the pivots and
pushes the new elements (`grow`), and coverage is restored: a pending J-pair
signature that was selected is a syzygy signature, or its rewriter covers it
(the 1-singular rule), or a new element covers it or pairs with the smaller
element of the pair into a pending signature (`pivot_cover`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Signature Solve Queue
open scoped Solve

variable {context : Context} {r : ℕ} {f : Fin r → Poly context}
  {lab : ℕ → Label (order context) f}

/-- A handover exit survives an extension of the arena. -/
theorem handover_extend {F : List (Poly context)} {s s' : Workspace} {echelon : Array BasisElement}
    (h : Driver.Handover context F s echelon) (hT : TableValid s'.table context.variables)
    (hS : Support.SupportValid s'.support) (hx : Extends s.table s'.table) :
    Driver.Handover context F s' echelon := by
  refine ⟨hT, hS, h.basis.extend h.table.arity hx, fun hne => ?_⟩
  rw [Round.denotes_extend h.table.arity hx h.basis.canonical]
  exact h.ideal hne

/-- `Valid` reads the labels only below the basis size. -/
theorem Valid.congr {T : MonomialTable} {state : State} {lab' : ℕ → Label (order context) f}
    (hv : Valid context T f lab state) (hl : ∀ k < state.basis.size, lab' k = lab k) :
    Valid context T f lab' state :=
  { hv with
    poly := fun k hk => by rw [hl k hk]; exact hv.poly k hk
    exact := fun k hk => by rw [hl k hk]; exact hv.exact k hk
    sig := fun k hk => by rw [hl k hk]; exact hv.sig k hk
    packed := fun k hk => by rw [hl k hk]; exact hv.packed k hk }

/-- A handover discards the labelled state and keeps the echelon form. -/
private theorem handOver_ok {cp cp' : Signature.Checkpoint} {reason : Handover} {s s' : Workspace}
    (h : (Signature.F4.handOver cp reason).run.run s = (.ok cp', s')) :
    Frame s s' ∧ cp'.phase = .handover ∧ cp'.echelon = cp.echelon := by
  unfold Signature.F4.handOver Signature.F4.bump at h
  obtain ⟨_, s₁, h₁, h⟩ := bind_ok.1 h
  obtain ⟨_, s₂, h₂, h⟩ := bind_ok.1 h
  rw [modify_ok] at h₁ h₂
  obtain ⟨rfl, rfl⟩ := pure_ok.1 h
  subst h₁ h₂
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- A handover from an extension of the arena is the handover exit. -/
private theorem handOver_exit {F : List (Poly context)} {I : Workspace → Signature.Checkpoint → Prop}
    {cp cp' : Signature.Checkpoint} {reason : Handover} {s₀ s s' : Workspace}
    (hH : Driver.Handover context F s₀ cp.echelon) (hT : TableValid s.table context.variables)
    (hS : Support.SupportValid s.support) (hx : Extends s₀.table s.table)
    (h : (Signature.F4.handOver cp reason).run.run s = (.ok cp', s')) :
    Driver.Exit context F I s' cp' := by
  obtain ⟨⟨h1, h2⟩, hp, he⟩ := handOver_ok h
  unfold Driver.Exit
  rw [hp, he]
  exact handover_extend hH (h1 ▸ hT) (h2 ▸ hS) (h1 ▸ hx)

/-- The portable divisibility count reads the workspace only. -/
private theorem divisibleLoop_frame {limits : Limits} {state : State} {old : ℕ}
    {fresh : Array (Hex.Groebner.Polynomial × Sig)} {n : ℕ} {s s' : Workspace}
    (h : (Signature.F4.divisibleLoop context limits state old fresh).run.run s = (.ok n, s')) :
    Frame s s' := by
  unfold Signature.F4.divisibleLoop at h
  obtain ⟨w, s₁, h₀, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := get_ok.1 h₀
  obtain ⟨c, s₂, hl, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := pure_ok.1 h
  rw [← Array.forIn_toList] at hl
  refine forIn_inv (fun _ _ w => Frame s w) ?_ (Frame.refl s) hl
  rintro pref ⟨g, sn⟩ suff - c w res w' hw hbody
  dsimp only at hbody
  obtain ⟨_, w₁, hsp, hbody⟩ := bind_ok.1 hbody
  have hf₁ : Frame s w₁ := by rw [(spend_ok.1 hsp).2]; exact hw
  obtain ⟨fd, w₂, hin, hbody⟩ := bind_ok.1 hbody
  have hf₂ : Frame s w₂ := by
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.div_one] at hin
    refine forIn_inv (fun _ _ w => Frame s w) ?_ hf₁ hin
    rintro - k - - b v res' v' hv hb
    split at hb
    · obtain ⟨_, v₁, hsp, hb⟩ := bind_ok.1 hb
      have hv₁ : Frame s v₁ := by rw [(spend_ok.1 hsp).2]; exact hv
      split at hb <;> (obtain ⟨rfl, rfl⟩ := pure_ok.1 hb; exact hv₁)
    · obtain ⟨rfl, rfl⟩ := pure_ok.1 hb; exact hv
  split at hbody <;> (obtain ⟨rfl, rfl⟩ := pure_ok.1 hbody; exact hf₂)

/-- `spendEach` charges work only. -/
private theorem spendEach_frame {limits : Limits} {count unit : ℕ} {s s' : Workspace} {u : Unit}
    (h : (Computation.spendEach limits count unit).run.run s = (.ok u, s')) : Frame s s' := by
  unfold Computation.spendEach at h
  split at h
  · obtain ⟨-, rfl⟩ := pure_ok.1 h; exact Frame.refl s
  · obtain ⟨_, _, h₀, h⟩ := bind_ok.1 h
    obtain ⟨rfl, rfl⟩ := get_ok.1 h₀
    dsimp only at h
    split at h
    · rw [set_ok] at h; subst h; exact ⟨rfl, rfl⟩
    · simp only [bind_ok, set_ok, throw_ok, exists_false, and_false] at h

/-- The charges of the native divisibility count read the workspace only. -/
private theorem charge_frame {limits : Limits} {arity old m : ℕ} {found : ByteArray} {n : ℕ}
    {s s' : Workspace}
    (h : (Signature.F4.charge limits arity old m found).run.run s = (.ok n, s')) : Frame s s' := by
  unfold Signature.F4.charge at h
  obtain ⟨c, s₁, hl, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := pure_ok.1 h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at hl
  refine forIn_inv (fun _ _ w => Frame s w) ?_ (Frame.refl s) hl
  rintro - j - - b v res v' hv hb
  obtain ⟨_, v₁, hsp, hb⟩ := bind_ok.1 hb
  have hv₁ : Frame s v₁ := by rw [(spend_ok.1 hsp).2]; exact hv
  obtain ⟨_, v₂, hse, hb⟩ := bind_ok.1 hb
  obtain ⟨rfl, rfl⟩ := pure_ok.1 hb
  exact (spendEach_frame hse).trans hv₁

/-- The divisibility count of the handover gate reads the workspace only. -/
private theorem divisible_frame {limits : Limits} {state : State} {old : ℕ}
    {fresh : Array (Hex.Groebner.Polynomial × Sig)} {n : ℕ} {s s' : Workspace}
    (h : (Signature.F4.divisible context limits state old fresh).run.run s = (.ok n, s')) :
    Frame s s' := by
  unfold Signature.F4.divisible at h
  obtain ⟨w, s₁, h₀, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := get_ok.1 h₀
  dsimp only at h
  split at h
  · split at h
    · exact charge_frame h
    · exact divisibleLoop_frame h
  · exact divisibleLoop_frame h

/-- **Growing the basis by the new elements**: pushing them, then computing
their principal syzygies, then installing their pairs. -/
theorem grow {limits : Limits} {state st₁ st₂ st₃ : State}
    {fresh : Array (Hex.Groebner.Polynomial × Sig)} {s s₁ s₂ s₃ : Workspace}
    (hT : TableValid s.table context.variables) (hv : Valid context s.table f lab state)
    (hfresh : ∀ j < fresh.size, Canonical context s.table fresh[j]!.1 ∧ 0 < fresh[j]!.1.size ∧
      (lab (state.basis.size + j)).poly = denotePoly context s.table fresh[j]!.1 ∧
      Labelled (order context) f (lab (state.basis.size + j)).sig (lab (state.basis.size + j)).poly ∧
      fresh[j]!.2.schreyer < s.table.count ∧
      Represents s.table fresh[j]!.2 (lab (state.basis.size + j)).sig)
    (h₁ : (forIn fresh state fun x st => do
        let t ← Computation.combine limits .quotient x.2.schreyer st.leading[x.2.index]!
        let d ← get
        let st' ← st.push context limits { polynomial := x.1, sugar := d.table.degree x.2.schreyer }
          x.2.index t x.2.schreyer
        pure (ForInStep.yield st') : Hex.Groebner.Computation State).run.run s = (.ok st₁, s₁))
    (h₂ : (forIn [state.basis.size:st₁.basis.size] st₁ fun n st => do
        let st' ← st.principal context limits n
        pure (ForInStep.yield st') : Hex.Groebner.Computation State).run.run s₁ = (.ok st₂, s₂))
    (h₃ : (forIn [state.basis.size:st₂.basis.size] st₂ fun n st => do
        let st' ← st.install context limits n
        pure (ForInStep.yield st') : Hex.Groebner.Computation State).run.run s₂ = (.ok st₃, s₃)) :
    TableValid s₃.table context.variables ∧ Extends s.table s₃.table ∧ s₃.support = s.support ∧
      Valid context s₃.table f lab st₃ ∧ st₃.basis.size = state.basis.size + fresh.size ∧
      (∀ t, InPending context s.table f state.pending t →
        InPending context s₃.table f st₃.pending t) ∧
      ∀ n, state.basis.size ≤ n → n < state.basis.size + fresh.size → ∀ i < n,
        Paired s₃.table f lab st₃.pending n i ∧ Paired s₃.table f lab st₃.pending i n := by
  have hA := hT.arity
  -- Pushing.
  rw [← Array.forIn_toList] at h₁
  have inv := forIn_inv (fun pref (st : State) w =>
      TableValid w.table context.variables ∧ Extends s.table w.table ∧ w.support = s.support ∧
        Valid context w.table f lab st ∧ st.basis.size = state.basis.size + pref.length ∧
        st.pending = state.pending) ?_ (init := state) (hrun := h₁)
    (h0 := ⟨hT, Extends.refl _, rfl, hv, rfl, rfl⟩)
  swap
  · rintro pref x suff hxs st w res w' ⟨hw1, hw2, hw3, hw4, hw5, hw6⟩ hbody
    have hj : pref.length < fresh.size := by
      have := congrArg List.length hxs
      simp only [Array.length_toList, List.length_append, List.length_cons] at this
      omega
    have hx : x = fresh[pref.length]! := by
      rw [getElem!_pos fresh _ hj, ← Array.getElem_toList (by simpa using hj)]
      simp [hxs]
    obtain ⟨hcan, hpos, hpoly, hexact, hsc, hrep⟩ := hfresh _ hj
    rw [← hx] at hcan hpos hpoly hsc hrep
    obtain ⟨t, w₁, hc, hbody⟩ := bind_ok.1 hbody
    have hC := Table.run_combine hw1 limits .quotient x.2.schreyer st.leading[x.2.index]!
    rw [hc] at hC
    obtain ⟨hT₁, hx₁, hs₁, -, -⟩ := hC
    obtain ⟨d, w₂, hg, hbody⟩ := bind_ok.1 hbody
    obtain ⟨rfl, rfl⟩ := get_ok.1 hg
    obtain ⟨st', w₃, hpush, hbody⟩ := bind_ok.1 hbody
    obtain ⟨rfl, rfl⟩ := pure_ok.1 hbody
    have hX : Extends s.table w₁.table := hw2.trans hx₁
    have hsize : state.basis.size + pref.length = st.basis.size := hw5.symm
    rw [hsize] at hpoly hexact hrep
    obtain ⟨ht', hs', hv', hb', hp', -⟩ := Valid.push hT₁ (hw4.extend hw1 hT₁ hx₁)
      (hcan.extend hA hX) hpos
      (by rw [hpoly, denotePoly_extend context hA hX hcan.ids])
      hexact (Nat.lt_of_lt_of_le hsc hX.count) (represents_extend hA hX hsc hrep) hpush
    refine ⟨ht' ▸ hT₁, ht' ▸ hX, by rw [hs', hs₁, hw3], ht' ▸ hv', ?_, by rw [hp', hw6]⟩
    rw [hb', Array.size_push, hw5]
    simp only [List.length_append, List.length_singleton]
    omega
  obtain ⟨hT₁, hX₁, hS₁, hv₁, hb₁, hp₁⟩ := inv
  simp only [Array.length_toList] at hb₁
  -- Principal syzygies, then pairs.
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel,
    Nat.div_one] at h₂ h₃
  have hl : ∀ n ∈ List.range' state.basis.size (st₁.basis.size - state.basis.size),
      n < st₁.basis.size := fun n hn => by
    rw [List.mem_range'_1] at hn; omega
  obtain ⟨ht₂, hs₂, hv₂, he₂⟩ := principal_loop hT₁ hv₁ _ hl h₂
  have hb₂ : st₂.basis = st₁.basis := by rw [he₂]
  have hp₂ : st₂.pending = st₁.pending := by rw [he₂]
  rw [hb₂] at h₃
  obtain ⟨ht₃, hs₃, hv₃, he₃, hpres, hpair⟩ :=
    install_loop (ht₂ ▸ hT₁) hv₂ _ (fun n hn => hb₂ ▸ hl n hn) h₃
  have hb₃ : st₃.basis = st₁.basis := by rw [he₃, hb₂]
  have et : s₃.table = s₁.table := ht₃.trans ht₂
  refine ⟨et ▸ hT₁, et ▸ hX₁, by rw [hs₃, hs₂, hS₁], hv₃, by rw [hb₃, hb₁], fun t ht => ?_,
    fun n hn hn' i hi => ?_⟩
  · rw [ht₃]
    apply hpres
    rw [hp₂, hp₁, ht₂]
    exact ht.extend hA hX₁
  · rw [ht₃]
    exact hpair n (by rw [List.mem_range'_1]; omega) i hi

/-- The matrix of a round's rows, as `round` passes it to the ordered elimination. -/
private def matrix (R : Hex.Groebner.Signature.Round) : SymbolicMatrix :=
  { columns := R.columns
    reducers := R.rows.mapIdx fun i r =>
      { basis := r.source, multiplier := r.multiplier, polynomial := r.polynomial, sugar := i }
    targets := #[], cache := R.cache }

/-- The row modes of a round, as `round` passes them to the ordered elimination. -/
private def modes (R : Hex.Groebner.Signature.Round) : ByteArray :=
  ⟨R.rows.map fun r =>
    if r.selected then Native.Signature.selectedMode
    else if r.duplicate then Native.Signature.duplicateMode else Native.Signature.reducerMode⟩

private theorem matrix_size (R : Hex.Groebner.Signature.Round) : (matrix R).reducers.size = R.rows.size := by
  simp [matrix]

private theorem matrix_poly (R : Hex.Groebner.Signature.Round) {k : ℕ} (hk : k < R.rows.size) :
    ((matrix R).reducers[k]'(by rw [matrix_size]; exact hk)).polynomial = R.rows[k]!.polynomial := by
  rw [getElem!_pos _ k hk]
  simp [matrix]

private theorem mem_matrix {R : Hex.Groebner.Signature.Round} {x : SymbolicReducer}
    (hx : x ∈ (matrix R).reducers) : ∃ k < R.rows.size, x.polynomial = R.rows[k]!.polynomial := by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hx
  have hk' : k < R.rows.size := by rw [matrix_size] at hk; exact hk
  exact ⟨k, hk', matrix_poly R hk'⟩

private theorem rowAt_matrix {T : MonomialTable} (R : Hex.Groebner.Signature.Round) {k : ℕ}
    (hk : k < R.rows.size) :
    rowAt context T (matrix R) k = denotePoly context T R.rows[k]!.polynomial := by
  unfold rowAt
  rw [dif_pos (by rw [matrix_size]; exact hk), matrix_poly R hk]

private theorem modes_dup (R : Hex.Groebner.Signature.Round) {k : ℕ} (hk : k < R.rows.size)
    (hs : R.rows[k]!.selected = true → R.rows[k]!.duplicate = false) :
    (modes R)[k]! = Native.Signature.duplicateMode ↔ R.rows[k]!.duplicate = true := by
  have hsz : k < (modes R).size := by simpa [modes, ByteArray.size] using hk
  rw [getElem!_pos (modes R) k hsz, ByteArray.getElem_eq_getElem_data]
  simp only [modes, Array.getElem_map]
  rw [← getElem!_pos R.rows k hk]
  by_cases h1 : R.rows[k]!.selected = true
  · simp [h1, hs h1, Native.Signature.selectedMode, Native.Signature.duplicateMode]
  · by_cases h2 : R.rows[k]!.duplicate = true <;>
      simp [h1, h2, Native.Signature.reducerMode, Native.Signature.duplicateMode]

/-- A selected row has the selected mode. -/
private theorem modes_sel (R : Hex.Groebner.Signature.Round) {k : ℕ} (hk : k < R.rows.size)
    (hs : R.rows[k]!.selected = true) : (modes R)[k]! = Native.Signature.selectedMode := by
  have hsz : k < (modes R).size := by simpa [modes, ByteArray.size] using hk
  rw [getElem!_pos (modes R) k hsz, ByteArray.getElem_eq_getElem_data]
  simp only [modes, Array.getElem_map]
  rw [← getElem!_pos R.rows k hk]
  simp [hs]

/-- The leading monomial of a monomial multiple. -/
theorem degree_shift {p : Poly context} (hp : p ≠ 0) (a : Fin context.variables →₀ ℕ) :
    (order context).degree (MvPolynomial.monomial a 1 * p) = a + (order context).degree p := by
  classical
  rw [MonomialOrder.degree_mul (by simp) hp, MonomialOrder.degree_monomial, if_neg one_ne_zero]

/-- A step that ends at `.rounds` with the labelled invariant is that exit. -/
theorem exit_rounds {F : List (Poly context)} {I : Workspace → Signature.Checkpoint → Prop}
    {s : Workspace} {cp : Signature.Checkpoint} (hp : cp.phase = .rounds) (h : I s cp) :
    Driver.Exit context F I s cp := by
  unfold Driver.Exit
  rw [hp]
  exact h

/-- **`round_spec`.** A successful labelled round from the labelled invariant
reaches an exit. -/
theorem round_exit {F : List (Poly context)} {limits : Limits} {cp cp' : Signature.Checkpoint}
    {s s' : Workspace} (hI : Inv context F s cp) (hp : cp.phase = .rounds)
    (h : (Signature.F4.round context limits cp).run.run s = (.ok cp', s')) :
    Driver.Exit context F (Inv context F) s' cp' := by
  unfold Signature.F4.round at h
  simp only at h
  by_cases hpe : cp.state.pending.isEmpty = true
  · rw [if_pos hpe, pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hI.ready hpe
  rw [if_neg hpe] at h
  obtain ⟨r, f, lab, hspan, hg, hv, hc⟩ := hI.labelled.resolve_right fun h => hpe h.2.1
  by_cases hcap : cp.ordinal ≥ Signature.F4.roundCap
  · rw [if_pos hcap] at h
    by_cases hpol : cp.policy = true
    · rw [if_pos hpol] at h
      exact handOver_exit hI.handover hI.table hI.support (Extends.refl _) h
    · rw [if_neg hpol] at h
      obtain ⟨_, _, h, -⟩ := bind_ok.1 h
      cases h
  rw [if_neg hcap] at h
  obtain ⟨w, s₀, h₀, h⟩ := bind_ok.1 h
  obtain ⟨hw, rfl⟩ := get_ok.1 h₀
  subst hw
  by_cases hrl : s.statistics.rounds ≥ limits.rounds
  · rw [if_pos hrl] at h
    obtain ⟨_, _, h, -⟩ := bind_ok.1 h
    cases h
  rw [if_neg hrl] at h
  obtain ⟨_, s₀, h₀, h⟩ := bind_ok.1 h
  rw [set_ok] at h₀
  have hf₀ : Frame s s₀ := by rw [← h₀]; exact ⟨rfl, rfl⟩
  clear h₀
  obtain ⟨⟨selected, state₁, whole⟩, s₁, hsel, h⟩ := bind_ok.1 h
  obtain ⟨_, s₁', h₀, h⟩ := bind_ok.1 h
  rw [modify_ok] at h₀
  have hf₁ : Frame s₁ s₁' := by rw [← h₀]; exact ⟨rfl, rfl⟩
  clear h₀
  have hT := hI.table
  have hv₀ : Valid context s₀.table f lab cp.state := hf₀.1 ▸ hv
  obtain ⟨hT₁, hx₁, hS₁, hst₁, hal₁, hin₁, hbd₁, hids, -, hnd, hpend⟩ :=
    select_spec (hf₀.1 ▸ hT) hv₀ hsel
  have e₁ : s₁'.table = s₁.table := hf₁.1
  have hT₁' : TableValid s₁'.table context.variables := e₁ ▸ hT₁
  have hS₁' : Support.SupportValid s₁'.support := by rw [hf₁.2, hS₁, hf₀.2]; exact hI.support
  have hX : Extends s.table s₁'.table := by rw [e₁, ← hf₀.1]; exact hx₁
  have hv₁ : Valid context s₁'.table f lab state₁ := by
    have := (hv₀.extend (hf₀.1 ▸ hT) hT₁ hx₁).withPending hal₁ hin₁ hbd₁
    rw [← hst₁] at this
    exact e₁ ▸ this
  have hbasis : state₁.basis = cp.state.basis := by rw [hst₁]
  have hrank : state₁.rank = cp.state.rank := by rw [hst₁]
  have hpend' : ∀ t : Term (order context) f, InPending context s.table f cp.state.pending t →
      InPending context s₁'.table f state₁.pending t ∨
        (∃ a ∈ selected, Represents s₁'.table a t) ∨ Syzygy (order context) f t := by
    intro t ht
    rw [e₁]
    exact hpend t (hf₀.1 ▸ ht)
  -- A round without a matrix: every selected signature was consumed.
  have hempty : ∀ (R : Round) (G : Gate) (w : Workspace),
      TableValid w.table context.variables → Support.SupportValid w.support →
      Extends s₁'.table w.table → Cache.Valid w.table context.variables R.cache →
      (∀ a ∈ selected, ∀ A : Term (order context) f, Represents s₁'.table a A →
        ∃ g < state₁.basis.size, (lab g).sig ∣ A ∧
          (∀ x < state₁.basis.size, (lab x).sig ∣ A → state₁.rank[x]! ≤ state₁.rank[g]!) ∧
          ∀ d < state₁.basis.size, (order context).degree (lab d).poly ≤
            A.mono - (lab g).sig.mono + (order context).degree (lab g).poly →
            state₁.rank[g]! ≤ state₁.rank[d]!) →
      Inv context F w
        { cp with state := state₁, cache := R.cache, gate := G, ordinal := cp.ordinal + 1 } := by
    intro R G w hTw hSw hxw hcw hcons
    refine ⟨hTw, hSw, hcw, handover_extend hI.handover hTw hSw (hX.trans hxw), .inl
      ⟨r, f, lab, hspan, by rw [hbasis]; exact hg, hv₁.extend hT₁' hTw hxw, ?_⟩⟩
    intro a ha b hb hr
    rw [hbasis] at ha hb ⊢
    rcases hc a ha b hb hr with h | h | h
    · exact .inl h
    · rcases hpend' _ h with h | ⟨x, hx, hrep⟩ | h
      · exact .inr (.inl (h.extend hT₁'.arity hxw))
      · obtain ⟨g, hgs, hgd, hmax, hcon⟩ := hcons x hx _ hrep
        rw [hbasis] at hgs hmax hcon
        rw [hrank] at hmax hcon
        exact .inr (.inr (consumed_cover hT.coherent hv ha hb hgs hr hgd hmax hcon))
      · exact .inl h
    · exact .inr (.inr h)
  have hc₁ : Cache.Valid s₁'.table context.variables cp.cache :=
    Cache.Valid.extend hT.arity hX hI.cache
  by_cases hsE : (selected, state₁, whole).1.isEmpty = true
  · rw [if_pos hsE] at h
    obtain ⟨R, s₂, hR, h⟩ := bind_ok.1 h
    obtain ⟨hR, hs₂⟩ := pure_ok.1 hR
    have hre : R.rows.isEmpty = true := by rw [← hR]; rfl
    rw [if_pos hre] at h
    obtain ⟨_, s₃, hb, h⟩ := bind_ok.1 h
    simp only [Signature.F4.bump, modify_ok] at hb
    have hf₃ : Frame s₁' s₃ := by rw [← hb, ← hs₂]; exact ⟨rfl, rfl⟩
    clear hb
    have hcons : ∀ a ∈ selected, ∀ A : Term (order context) f, Represents s₁'.table a A →
        ∃ g < state₁.basis.size, (lab g).sig ∣ A ∧
          (∀ x < state₁.basis.size, (lab x).sig ∣ A → state₁.rank[x]! ≤ state₁.rank[g]!) ∧
          ∀ d < state₁.basis.size, (order context).degree (lab d).poly ≤
            A.mono - (lab g).sig.mono + (order context).degree (lab g).poly →
            state₁.rank[g]! ≤ state₁.rank[d]! := by
      intro a ha
      simp only [Array.isEmpty_iff] at hsE
      simp [hsE] at ha
    have hT₃ : TableValid s₃.table context.variables := hf₃.1 ▸ hT₁'
    have hS₃ : Support.SupportValid s₃.support := hf₃.2 ▸ hS₁'
    have hx₃ : Extends s₁'.table s₃.table := hf₃.1 ▸ Extends.refl _
    have hc₃ : Cache.Valid s₃.table context.variables R.cache := by rw [← hR]; exact hf₃.1 ▸ hc₁
    by_cases hw : (!(cp.policy && (selected, state₁, whole).2.2)) = true
    · rw [if_pos hw, pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact exit_rounds hp (hempty R cp.gate s₃ hT₃ hS₃ hx₃ hc₃ hcons)
    rw [if_neg hw] at h
    rcases hcl : (Signature.F4.close cp.gate (selected, state₁, whole).2.1.basis.size).1 with _ | reason
    · rw [hcl] at h
      obtain ⟨rfl, rfl⟩ := pure_ok.1 h
      exact exit_rounds hp (hempty R _ s₃ hT₃ hS₃ hx₃ hc₃ hcons)
    · rw [hcl] at h
      exact handOver_exit hI.handover hT₃ hS₃ (hX.trans hx₃) h
  rw [if_neg hsE] at h
  obtain ⟨R, s₂, hR, h⟩ := bind_ok.1 h
  have hP : Prepared context s₁' s₂ f lab state₁ selected R :=
    prepare_spec hT₁' hS₁' hc₁ hv₁ (fun a ha => by rw [e₁]; exact hids a ha) hnd
      (by simpa using hsE) hR
  obtain ⟨hT₂, hx₂, hS₂, hc₂, hcol, hcov, S, hrow, hsorted, hstrict, hselnd, hselR⟩ := hP
  by_cases hre : R.rows.isEmpty = true
  · rw [if_pos hre] at h
    obtain ⟨_, s₃, hb, h⟩ := bind_ok.1 h
    simp only [Signature.F4.bump, modify_ok] at hb
    have hf₃ : Frame s₂ s₃ := by rw [← hb]; exact ⟨rfl, rfl⟩
    clear hb
    have hcons : ∀ a ∈ selected, ∀ A : Term (order context) f, Represents s₁'.table a A →
        ∃ g < state₁.basis.size, (lab g).sig ∣ A ∧
          (∀ x < state₁.basis.size, (lab x).sig ∣ A → state₁.rank[x]! ≤ state₁.rank[g]!) ∧
          ∀ d < state₁.basis.size, (order context).degree (lab d).poly ≤
            A.mono - (lab g).sig.mono + (order context).degree (lab g).poly →
            state₁.rank[g]! ≤ state₁.rank[d]! := by
      intro a ha A hA
      obtain ⟨g, hg, hgd, hmax, hcon | ⟨k, hk, -⟩⟩ := hselR a ha A hA
      · exact ⟨g, hg, hgd, hmax, hcon⟩
      · simp only [Array.isEmpty_iff] at hre
        simp [hre] at hk
    have hT₃ : TableValid s₃.table context.variables := hf₃.1 ▸ hT₂
    have hS₃ : Support.SupportValid s₃.support := hf₃.2 ▸ hS₂
    have hx₃ : Extends s₁'.table s₃.table := hf₃.1 ▸ hx₂
    have hc₃ : Cache.Valid s₃.table context.variables R.cache := hf₃.1 ▸ hc₂
    by_cases hw : (!(cp.policy && (selected, state₁, whole).2.2)) = true
    · rw [if_pos hw, pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact exit_rounds hp (hempty R cp.gate s₃ hT₃ hS₃ hx₃ hc₃ hcons)
    rw [if_neg hw] at h
    rcases hcl : (Signature.F4.close cp.gate (selected, state₁, whole).2.1.basis.size).1 with _ | reason
    · rw [hcl] at h
      obtain ⟨rfl, rfl⟩ := pure_ok.1 h
      exact exit_rounds hp (hempty R _ s₃ hT₃ hS₃ hx₃ hc₃ hcons)
    · rw [hcl] at h
      exact handOver_exit hI.handover hT₃ hS₃ (hX.trans hx₃) h
  rw [if_neg hre] at h
  obtain ⟨_, s₃, hb, h⟩ := bind_ok.1 h
  simp only [Signature.F4.bump, modify_ok] at hb
  have hf₃ : Frame s₂ s₃ := by rw [← hb]; exact ⟨rfl, rfl⟩
  clear hb
  obtain ⟨_, s₄, hsp, h⟩ := bind_ok.1 h
  have hf₄ : Frame s₂ s₄ := by
    rw [(spend_ok.1 hsp).2]; exact hf₃
  clear hsp
  have hT₄ : TableValid s₄.table context.variables := hf₄.1 ▸ hT₂
  have hS₄ : Support.SupportValid s₄.support := hf₄.2 ▸ hS₂
  have hX₄ : Extends s.table s₄.table := hX.trans (hf₄.1 ▸ hx₂)
  by_cases hwk : (Option.any (fun x => decide (cp.gate.subs > x))
      (if cp.policy = true then Signature.F4.workBound cp.gate.previous else none)) = true
  · rw [if_pos hwk] at h
    exact handOver_exit hI.handover hT₄ hS₄ hX₄ h
  rw [if_neg hwk] at h
  by_cases hdn : (cp.policy && Signature.F4.dense R) = true
  · rw [if_pos hdn] at h
    exact handOver_exit hI.handover hT₄ hS₄ hX₄ h
  rw [if_neg hdn] at h
  obtain ⟨⟨out, subs⟩, s₅, hord, h⟩ := bind_ok.1 h
  have hord' : (SymbolicMatrix.ordered context limits (matrix R) (modes R) (Signature.F4.kept (modes R))
      _).run s₄ = (.ok (out, subs), s₅) := hord
  obtain ⟨hf₅, hspec⟩ := ordered_spec hord' (hf₄.1 ▸ hcol)
    (fun x hx => by
      obtain ⟨k, hk, hp⟩ := mem_matrix hx
      rw [hp, hf₄.1]; exact (hrow k hk).canonical)
    (fun x hx i hi => by
      obtain ⟨k, hk, hp⟩ := mem_matrix hx
      rw [hp] at hi ⊢
      exact hcov _ (by rw [getElem!_pos R.rows k hk]; exact Array.getElem_mem hk) i hi)
  have hT₅ : TableValid s₅.table context.variables := hf₅.1 ▸ hT₄
  have hS₅ : Support.SupportValid s₅.support := hf₅.2 ▸ hS₄
  have hX₅ : Extends s.table s₅.table := hf₅.1 ▸ hX₄
  rcases out with _ | pivots
  · change (Signature.F4.handOver cp .work).run.run s₅ = _ at h
    exact handOver_exit hI.handover hT₅ hS₅ hX₅ h
  have hO := hspec pivots rfl
  clear hspec hord hord'
  have e₅ : s₅.table = s₂.table := hf₅.1.trans hf₄.1
  -- The rows are exactly labelled.
  have hlab : ∀ j < R.rows.size, Labelled (order context) f (S j) (rowAt context s₄.table (matrix R) j) := by
    intro j hj
    have hr := hrow j hj
    rw [rowAt_matrix R hj, hf₄.1, hr.poly, hr.label]
    exact (hv₁.exact _ hr.source).mul _ one_ne_zero
  have hmode : ∀ k < R.rows.size, R.rows[k]!.duplicate = false →
      (modes R)[k]! ≠ Native.Signature.duplicateMode := fun k hk hd heq => by
    rw [modes_dup R hk (hselnd k hk)] at heq
    rw [hd] at heq
    exact absurd heq (by simp)
  have hv₅ : Valid context s₅.table f lab state₁ := e₅ ▸ hv₁.extend hT₁' hT₂ hx₂
  dsimp only at h
  obtain ⟨w₅, s₅', h₀, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := get_ok.1 h₀
  obtain ⟨⟨fresh, state₂⟩, s₆, hcl, h⟩ := bind_ok.1 h
  have hcl' : (Signature.F4.classify context limits state₁ R.rows pivots).run.run s₅ =
      (.ok (fresh, state₂), s₆) := (classify_labels ..).symm ▸ hcl
  obtain ⟨hf₆t, hf₆s, hv₂, hst₂, hfr, hfr'⟩ := classify_spec hT₅ hv₅ hO.sorted
    (fun k hk hd hno => ⟨S k, e₅ ▸ (hrow k hk).sig,
      hO.syzygy (s := S) (by rw [matrix_size]; exact hk) (fun j hj => hlab j (by omega))
        (hstrict k hk hd) (hmode k hk hd) hno⟩) hcl'
  clear hcl hcl'
  -- The new elements.
  have hnew : ∀ x ∈ fresh, ∃ k < R.rows.size, R.rows[k]!.duplicate = false ∧ x.2 = R.rows[k]!.sig ∧
      Canonical context s₄.table x.1 ∧ 0 < x.1.size ∧
      (order context).leadingCoeff (denotePoly context s₄.table x.1) = 1 ∧
      Labelled (order context) f (S k) (denotePoly context s₄.table x.1) ∧
      (order context).toSyn ((order context).degree (denotePoly context s₄.table x.1)) ≤
        (order context).toSyn ((order context).degree (rowAt context s₄.table (matrix R) k)) := by
    intro x hx
    obtain ⟨e, he, hlt, hd, hsome, hsig⟩ := hfr x hx
    obtain ⟨g, hlc, hform, hdup, hdeg, -, -, rd, hkeep, hnkeep⟩ := hO.entry e he
    have hk : Signature.F4.kept (modes R) e.1 e.2.1 rd = true := by
      by_contra hk
      rw [hnkeep (by simpa using hk)] at hsome
      exact absurd hsome (by simp)
    obtain ⟨p, hp, hcan, hden, -⟩ := hkeep hk
    rw [hsome] at hp
    obtain rfl := Option.some.inj hp
    have hpos : 0 < x.1.size := by
      by_contra h0
      have := (hcan.size_eq_zero hT₄.arity).mp (by omega)
      rw [hden] at this
      rw [this] at hlc
      simp at hlc
    refine ⟨e.1, hlt, hd, hsig, hcan, hpos, by rw [hden]; exact hlc, ?_, by rw [hden]; exact hdeg⟩
    rw [hden]
    exact pivot_label (fun j hj => hlab j (by omega)) (fun _ => hstrict e.1 hlt hd) hform hdup
  have hT₆ : TableValid s₆.table context.variables := hf₆t ▸ hT₅
  have hS₆ : Support.SupportValid s₆.support := hf₆s ▸ hS₅
  have hX₆ : Extends s.table s₆.table := hf₆t ▸ hX₅
  obtain ⟨w₆, s₆', h₀, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := get_ok.1 h₀
  obtain ⟨w₆', s₆'', h₀, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := get_ok.1 h₀
  rcases hfind : Array.find? (fun x => s₆.table.degree (x.1.monomial 0) == 0) fresh with _ | ⟨g, sg⟩
  swap
  · -- A unit new element.
    rw [hfind] at h
    dsimp only at h
    by_cases hb0 : (limits.basis == 0) = true
    · rw [if_pos hb0] at h
      obtain ⟨_, _, h, -⟩ := bind_ok.1 h
      cases h
    rw [if_neg hb0, pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    have hmem := Array.mem_of_find?_eq_some hfind
    have hdeg0 := Array.find?_some hfind
    obtain ⟨k, hk, -, -, hcan, hpos, hlc, hl, -⟩ := hnew _ hmem
    have h1 : denotePoly context s₄.table g = 1 :=
      Round.one_of_unit hT₄.coherent hcan hpos hlc (by rw [hf₄.1, ← e₅, ← hf₆t]; simpa using hdeg0)
    refine ⟨⟨g, 0⟩, rfl, hT₆, hS₆, by rw [hf₆t, e₅, ← hf₄.1]; exact hcan, hpos,
      by rw [hf₆t, e₅, ← hf₄.1]; exact h1, ?_⟩
    rw [← hspan, ← h1]
    exact hl.mem
  rw [hfind] at h
  dsimp only at h
  -- Labels of the new elements.
  have eT : s₆.table = s₄.table := hf₆t.trans hf₅.1
  have hb₂ : state₂.basis = cp.state.basis := by rw [hst₂]; exact hbasis
  have hp₂ : state₂.pending = state₁.pending := by rw [hst₂]
  choose kf hkf using fun j : Fin fresh.size => hnew fresh[j] (Array.getElem_mem j.isLt)
  set n₀ := cp.state.basis.size with hn₀
  let lab' : ℕ → Label (order context) f := fun k =>
    if hk : n₀ ≤ k ∧ k - n₀ < fresh.size then
      ⟨S (kf ⟨k - n₀, hk.2⟩), denotePoly context s₄.table fresh[k - n₀].1⟩
    else lab k
  have hlo : ∀ k < n₀, lab' k = lab k := fun k hk => dif_neg (by omega)
  have hhi : ∀ j (hj : j < fresh.size),
      lab' (n₀ + j) = ⟨S (kf ⟨j, hj⟩), denotePoly context s₄.table fresh[j].1⟩ := by
    intro j hj
    have e : n₀ + j - n₀ = j := by omega
    simp only [lab', dif_pos (show n₀ ≤ n₀ + j ∧ n₀ + j - n₀ < fresh.size by omega), e]
  -- Committing the new elements restores the invariant.
  have hcommit : ∀ (st₁ st₂ st₃ : State) (w w₁ w₂ w₃ : Workspace) (G : Gate), Frame s₆ w →
      (forIn fresh state₂ fun x st => do
        let t ← Computation.combine limits .quotient x.2.schreyer st.leading[x.2.index]!
        let d ← get
        let st' ← st.push context limits { polynomial := x.1, sugar := d.table.degree x.2.schreyer }
          x.2.index t x.2.schreyer
        pure (ForInStep.yield st') : Hex.Groebner.Computation State).run.run w = (.ok st₁, w₁) →
      (forIn [state₂.basis.size:st₁.basis.size] st₁ fun n st => do
        let st' ← st.principal context limits n
        pure (ForInStep.yield st') : Hex.Groebner.Computation State).run.run w₁ = (.ok st₂, w₂) →
      (forIn [state₂.basis.size:st₂.basis.size] st₂ fun n st => do
        let st' ← st.install context limits n
        pure (ForInStep.yield st') : Hex.Groebner.Computation State).run.run w₂ = (.ok st₃, w₃) →
      Inv context F w₃
        { cp with phase := .rounds, state := st₃, cache := R.cache, gate := G, ordinal := cp.ordinal + 1 } := by
    intro st₁ st₂ st₃ w w₁ w₂ w₃ G hfw h₁ h₂ h₃
    have ewT : w.table = s₄.table := hfw.1.trans eT
    have hTw : TableValid w.table context.variables := ewT ▸ hT₄
    have hvw : Valid context w.table f lab' state₂ :=
      (ewT.trans (hf₅.1.symm.trans rfl) ▸ hv₂).congr fun k hk => hlo k (by rw [hb₂] at hk; exact hk)
    have e₄ : s₄.table = s₂.table := hf₄.1
    obtain ⟨hT₃, hx₃, hS₃', hv₃, hsz₃, hpres, hpair⟩ := grow hTw hvw (fun j hj => by
      obtain ⟨hk', -, hsig', hcan', hpos', -, hl', -⟩ := hkf ⟨j, hj⟩
      have hsig'' : fresh[j].2 = R.rows[kf ⟨j, hj⟩]!.sig := hsig'
      rw [getElem!_pos fresh j hj, hb₂, hhi j hj, ewT]
      refine ⟨hcan', hpos', rfl, hl', ?_, ?_⟩
      · rw [hsig'', e₄]; exact (hrow _ hk').schreyer
      · rw [hsig'', e₄]; exact (hrow _ hk').sig) h₁ h₂ h₃
    have hsz : st₃.basis.size = n₀ + fresh.size := by rw [hsz₃, hb₂]
    have hlabs : labels context f lab n₀ ⊆ labels context f lab' st₃.basis.size := by
      rw [← labels_congr hlo]; exact labels_mono (by omega)
    have hold : ∀ t, InPending context s.table f cp.state.pending t →
        InPending context w₃.table f st₃.pending t ∨ (∃ a ∈ selected, Represents s₁'.table a t) ∨
          Syzygy (order context) f t := by
      intro t ht
      rcases hpend' t ht with h | h | h
      · left
        exact hpres t (by rw [hp₂, ewT, e₄]; exact h.extend hT₁'.arity hx₂)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    refine ⟨hT₃, by rw [hS₃', hfw.2]; exact hS₆,
      Cache.Valid.extend hT₂.arity ((ewT.trans e₄) ▸ hx₃) hc₂,
      handover_extend hI.handover hT₃ (by rw [hS₃', hfw.2]; exact hS₆) (hX₆.trans (hfw.1 ▸ hx₃)),
      .inl ⟨r, f, lab', hspan, fun i => ?_, hv₃, ?_⟩⟩
    · obtain ⟨hi, hs, hpo⟩ := hg i
      exact ⟨by rw [hsz]; omega, by rw [hlo i hi]; exact hs, by rw [hlo i hi]; exact hpo⟩
    intro a ha b hb hr
    rw [hsz] at ha hb
    by_cases hab : a < n₀ ∧ b < n₀
    · obtain ⟨ha₀, hb₀⟩ := hab
      rw [hlo a ha₀, hlo b hb₀] at hr ⊢
      have ha₁ : a < state₁.basis.size := by rw [hbasis]; exact ha₀
      have hb₁ : b < state₁.basis.size := by rw [hbasis]; exact hb₀
      rcases hc a ha₀ b hb₀ hr with h | h | h
      · exact .inl h
      · rcases hold _ h with h | ⟨x, hx, hrep⟩ | h
        · exact .inr (.inl h)
        · obtain ⟨g, hgs, hgd, hmax, hcon | ⟨k, hk, hks, hSk, hsrc⟩⟩ := hselR x hx _ hrep
          · exact .inr (.inr ((consumed_cover hT₁'.coherent hv₁ ha₁ hb₁ hgs hr hgd hmax hcon).mono
              (by rw [hbasis]; exact hlabs)))
          have hkd := hselnd k hk hks
          by_cases hpiv : ∃ e ∈ pivots, e.1 = k
          swap
          · left
            rw [← hSk]
            exact hO.syzygy (s := S) (by rw [matrix_size]; exact hk) (fun j hj => hlab j (by omega))
              (hstrict k hk hkd) (hmode k hk hkd) fun e he heq => hpiv ⟨e, he, heq⟩
          obtain ⟨e, he, rfl⟩ := hpiv
          obtain ⟨_, _, _, _, _, _, _, rd, hkeep, _⟩ := hO.entry e he
          have hkept : Signature.F4.kept (modes R) e.1 e.2.1 rd = true := by
            simp [Signature.F4.kept, modes_sel R hk hks]
          obtain ⟨p, hpe, -, -, -⟩ := hkeep hkept
          obtain ⟨j, hj, hjeq⟩ := Array.mem_iff_getElem.mp (hfr' e he hk hkd p hpe)
          obtain ⟨hk', hd', hsig', -, -, -, -, hdeg'⟩ := hkf ⟨j, hj⟩
          have hrs : R.rows[kf ⟨j, hj⟩]!.sig = R.rows[e.1]!.sig := by
            have h1 : fresh[j].2 = R.rows[kf ⟨j, hj⟩]!.sig := hsig'
            rw [hjeq] at h1
            exact h1.symm
          have hSeq : S (kf ⟨j, hj⟩) = S e.1 :=
            represents_unique (hrow _ hk').sig (hrs ▸ (hrow _ hk).sig)
          have hkeq : kf ⟨j, hj⟩ = e.1 := by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hl | hl
            · have := hstrict e.1 hk hkd _ hl
              rw [hSeq] at this; exact lt_irrefl _ this
            · have := hstrict _ hk' hd' _ hl
              rw [hSeq] at this; exact lt_irrefl _ this
          have hG : lab' (n₀ + j) ∈ labels context f lab' st₃.basis.size :=
            ⟨n₀ + j, show n₀ + j < st₃.basis.size by rw [hsz]; omega, rfl⟩
          have hs : (lab' (n₀ + j)).sig = Label.jsig (order context) f (lab a) (lab b) := by
            rw [hhi j hj]; exact hSeq.trans hSk
          have hrk := hrow e.1 hk
          have hle : (order context).toSyn ((order context).degree (lab' (n₀ + j)).poly) ≤
              (order context).toSyn ((Label.jsig (order context) f (lab a) (lab b)).mono -
                (lab g).sig.mono + (order context).degree (lab g).poly) := by
            rw [hhi j hj]
            refine hdeg'.trans (le_of_eq ?_)
            rw [hkeq, rowAt_matrix R hk, e₄, hrk.poly, hsrc,
              degree_shift (hv₁.poly_ne_zero hT₁'.arity hgs), ← hSk, hrk.label, hsrc]
            simp
          rcases pivot_cover hT₁'.coherent hv₁ ha₁ hgs hr hgd hmax hG hs hle with h | ⟨hr', hj'⟩
          · exact .inr (.inr h)
          · have hP := (hpair (n₀ + j) (by omega) (by omega) b (by omega)).1
            unfold Paired at hP
            rw [hlo b hb₀] at hP
            rw [← hj']
            rcases hP hr' with h | h
            · exact .inl h
            · exact .inr (.inl h)
        · exact .inl h
      · exact .inr (.inr (h.mono hlabs))
    · have hne : a ≠ b := by rintro rfl; exact Label.RatioLt.irrefl _ hr
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · rcases (hpair b (by omega) (by omega) a hlt).2 hr with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · rcases (hpair a (by omega) (by omega) b hlt).1 hr with h | h
        · exact .inl h
        · exact .inr (.inl h)
  by_cases hpol : cp.policy = true
  swap
  · rw [if_neg hpol] at h
    obtain ⟨st₁, w₁, h₁, h⟩ := bind_ok.1 h
    obtain ⟨st₂, w₂, h₂, h⟩ := bind_ok.1 h
    obtain ⟨st₃, w₃, h₃, h⟩ := bind_ok.1 h
    obtain ⟨rfl, rfl⟩ := pure_ok.1 h
    exact exit_rounds rfl (hcommit st₁ st₂ st₃ _ w₁ w₂ w₃ _ (Frame.refl _) h₁ h₂ h₃)
  rw [if_pos hpol] at h
  obtain ⟨w₇, s₇, h₀, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := get_ok.1 h₀
  obtain ⟨gap, s₇, h₀, h⟩ := bind_ok.1 h
  rw [Array.forIn_pure_yield_eq_foldl, pure_ok] at h₀
  obtain ⟨-, rfl⟩ := h₀
  obtain ⟨dv, s₈, h₀, h⟩ := bind_ok.1 h
  have hf₈ : Frame s₆ s₈ := divisible_frame h₀
  clear h₀
  by_cases hwh : whole = true
  swap
  · rw [if_neg hwh] at h
    obtain ⟨st₁, w₁, h₁, h⟩ := bind_ok.1 h
    obtain ⟨st₂, w₂, h₂, h⟩ := bind_ok.1 h
    obtain ⟨st₃, w₃, h₃, h⟩ := bind_ok.1 h
    obtain ⟨rfl, rfl⟩ := pure_ok.1 h
    exact exit_rounds rfl (hcommit st₁ st₂ st₃ _ w₁ w₂ w₃ _ hf₈ h₁ h₂ h₃)
  rw [if_pos hwh] at h
  split at h
  · exact handOver_exit hI.handover (hf₈.1 ▸ hT₆) (hf₈.2 ▸ hS₆) (hf₈.1 ▸ hX₆) h
  obtain ⟨st₁, w₁, h₁, h⟩ := bind_ok.1 h
  obtain ⟨st₂, w₂, h₂, h⟩ := bind_ok.1 h
  obtain ⟨st₃, w₃, h₃, h⟩ := bind_ok.1 h
  obtain ⟨rfl, rfl⟩ := pure_ok.1 h
  exact exit_rounds rfl (hcommit st₁ st₂ st₃ _ w₁ w₂ w₃ _ hf₈ h₁ h₂ h₃)

end HexGroebnerTheory.Refines.Signature

/--
info: 'HexGroebnerTheory.Refines.Signature.round_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Signature.round_exit
