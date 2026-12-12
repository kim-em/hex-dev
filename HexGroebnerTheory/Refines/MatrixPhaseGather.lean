/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.MatrixState
public import HexGroebner.MatrixState
import all HexGroebnerTheory.Refines.MatrixStep
import all HexGroebnerTheory.Refines.MatrixInv
public import HexGroebnerTheory.Refines.MatrixInv
import HexGroebnerTheory.Refines.MatrixInstall

/-! Preservation of the semantic invariant by the gather phase. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Elimination
open Hex.Groebner Hex.Groebner.MatrixState Rows Step Std.Do


/-- The gather call of the current step. -/
private abbrev out (s : State) : Native.Gather.Result :=
  Native.Gather.portable s.field.modulus s.gather (s.scan.last + 1) 4096
    (s.limits.outputEntries - s.stats.outputEntries) (s.limits.packedBytes - s.stats.packedBytes)
    (s.limits.work - s.stats.work) s.inverse

private theorem one_lt (field : PrimeField) : 1 < field.modulus.toNat :=
  (HexGroebnerTheory.fieldPrime field).one_lt

private theorem inv_gather {s : State} (hphase : s.phase = .gather) (hinv : Inv s) :
    s.result = none ∧ AllValid s ∧ CoreOf s ∧ GatherPhase s := by
  obtain ⟨hres, h⟩ := hinv
  rw [hphase] at h hres
  exact ⟨hres (by simp), h⟩

private theorem factor_bounds (s : State) (d : ℕ → ℕ)
    (hif : if s.independent = true ∧ s.reducers.size ≤ s.input then s.inverse = 1
      else d s.leading * s.inverse.toNat % s.field.modulus.toNat = 1 ∧
        s.inverse.toNat < s.field.modulus.toNat) :
    0 < s.inverse.toNat ∧ s.inverse.toNat < s.field.modulus.toNat := by
  have hp := one_lt s.field
  split at hif
  · rw [hif]; exact ⟨by decide, by simpa using hp⟩
  · obtain ⟨h1, h2⟩ := hif
    refine ⟨Nat.pos_of_ne_zero fun h => ?_, h2⟩
    rw [h, Nat.mul_zero, Nat.zero_mod] at h1
    exact absurd h1 (by decide)

private theorem rowVec_out {field : PrimeField} {columns : Nat} {d : ℕ → ℕ} {start factor : Nat}
    {g : Native.Gather.State} (hg : GatherInv field columns d start factor g) (j : ℕ) :
    rowVec field (outRow g) j = if start ≤ j ∧ j < g.cursor then
      (((d j * factor) % field.modulus.toNat : ℕ) : K field) else 0 := by
  rw [hg.vec, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_Ico]

private theorem status_zero (s : State) (h1 : ¬((out s).status == 1) = true)
    (h01 : ¬((out s).status != 0 && (out s).status != 1) = true) : (out s).status = 0 := by
  simp only [beq_iff_eq, bne_iff_ne, ne_eq, Bool.and_eq_true, not_and,
    not_not] at h1 h01
  by_contra h
  exact h1 (h01 h)

private theorem status_one (s : State) (h1 : ((out s).status == 1) = true) : (out s).status = 1 := by
  simpa using h1

private theorem target_of (s : State)
    (h : (s.independent && decide (s.input ≥ s.reducers.size)) = true) :
    s.independent = true ∧ s.reducers.size ≤ s.input := by
  simpa using h

private theorem not_target_of (s : State)
    (h : ¬(s.independent && decide (s.input ≥ s.reducers.size)) = true) :
    ¬(s.independent = true ∧ s.reducers.size ≤ s.input) := by
  simpa using h

private theorem gather_continue (s : State) (hphase : s.phase = .gather) (hinv : Inv s)
    (h1 : ¬((out s).status == 1) = true)
    (h01 : ¬((out s).status != 0 && (out s).status != 1) = true) (stats : MatrixStats) (q : Nat) :
    Inv { s with gather := (out s).state, stats := stats, quanta := q } := by
  obtain ⟨hres, hvalid, hcore, hin, hsize, hlead, d, hdlt, hspan, hslotd, hbelow, hdL, hslotL,
    hLlast, hlast, hbeyond, hif, hgi⟩ := inv_gather hphase hinv
  have hf := factor_bounds s d hif
  have hgo := (gather_inv s.field s.columns d s.leading s.gather (s.scan.last + 1) _ _ _ s.inverse
    hf.1 hf.2 hgi (Or.inl (status_zero s h1 h01))).1
  refine ⟨fun _ => hres, ?_⟩
  show match s.phase with
    | .check => _ | .validate => _ | .workspace => _ | .input => _ | .scan => _
    | .gather => _ | .order => _ | .done => _
  rw [hphase]
  exact ⟨hvalid, hcore, hin, hsize, hlead, d, hdlt, hspan, hslotd, hbelow, hdL, hslotL, hLlast,
    hlast, hbeyond, hif, hgo⟩

/-- Everything a completed gather provides for installing its row. -/
private theorem gather_done (s : State) (hphase : s.phase = .gather) (hinv : Inv s)
    (h1 : ((out s).status == 1) = true) :
    s.result = none ∧ AllValid s ∧ CoreOf s ∧ s.input < total s ∧
    (s.input < s.reducers.size → slot s.slots (lead (rowOf s)) ≠ 0) ∧
    (out s).state.dense.size = s.columns * s.field.width.bytes ∧
    (∀ j < s.columns, cell s.field (out s).state.dense j = 0) ∧
    RowValid s.field s.columns (outRow (out s).state) ∧
    (∀ c < s.columns, slot s.slots c ≠ 0 → rowVec s.field (outRow (out s).state) c = 0) ∧
    0 < s.inverse.toNat ∧ s.inverse.toNat < s.field.modulus.toNat ∧
    s.leading < s.columns ∧ slot s.slots s.leading = 0 ∧
    (s.independent = true ∧ s.reducers.size ≤ s.input → s.inverse = 1) ∧
    (¬(s.independent = true ∧ s.reducers.size ≤ s.input) →
      Monic s.field (outRow (out s).state) ∧ lead (outRow (out s).state) = s.leading) ∧
    ∃ D : ℕ →₀ K s.field, D - rowVec s.field (rowOf s) ∈ pivotSpan s ∧
      rowVec s.field (outRow (out s).state) = ((s.inverse.toNat : ℕ) : K s.field) • D := by
  obtain ⟨hres, hvalid, hcore, hin, hsize, hlead, d, hdlt, hspan, hslotd, hbelow, hdL, hslotL,
    hLlast, hlast, hbeyond, hif, hgi⟩ := inv_gather hphase hinv
  have hp := one_lt s.field
  have hf := factor_bounds s d hif
  have hst := status_one s h1
  obtain ⟨hgo, hcur⟩ := gather_inv s.field s.columns d s.leading s.gather (s.scan.last + 1) _ _ _
    s.inverse hf.1 hf.2 hgi (Or.inr hst)
  have hcur := hcur hst
  set g := (out s).state with hg
  have hrow := rowVec_out hgo
  have hvalid' : RowValid s.field s.columns (outRow g) :=
    { columns_size := hgo.columns_size
      coefficients_size := hgo.coefficients_size
      column_lt := fun k hk => lt_of_lt_of_le (hgo.column_mem k hk).2 hgo.cursor_le
      increasing := hgo.increasing
      coeff_pos := hgo.coeff_pos
      coeff_lt := hgo.coeff_lt }
  refine ⟨hres, hvalid, hcore, hin, hlead, hgo.size, ?_, hvalid', ?_, hf.1, hf.2, by omega, hslotL,
    ?_, ?_, ?_⟩
  · intro j hj
    rw [hgo.cells j hj]
    split
    · rfl
    · exact hbeyond j hj (by omega)
  · intro c hc hs
    rw [hrow, hslotd c hc hs]
    simp
  · intro h
    simpa [h] using hif
  · intro h
    rw [ite_neg' h] at hif
    obtain ⟨hone, -⟩ := hif
    have hL : rowVec s.field (outRow g) s.leading = 1 := by
      rw [hrow, ite_pos' ⟨le_rfl, by omega⟩, hone, Nat.cast_one]
    have hex : ∃ k < (outRow g).size, column (outRow g) k = s.leading := by
      by_contra hne
      push Not at hne
      rw [rowVec_apply_eq_zero _ _ _ hne] at hL
      have := (ZMod.natCast_eq_natCast_iff' 0 1 s.field.modulus.toNat).mp (by simpa using hL)
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hp] at this
      exact absurd this (by decide)
    obtain ⟨k, hk, hkL⟩ := hex
    have hk0 : k = 0 := by
      by_contra hk0
      have := hgo.increasing 0 k (Nat.pos_of_ne_zero hk0) hk
      have := (hgo.column_mem 0 (by omega)).1
      omega
    subst hk0
    refine ⟨⟨hk, ?_⟩, hkL⟩
    have hc := rowVec_apply_column _ _ _ hvalid' 0 hk
    rw [hkL, hL] at hc
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (hc.symm.trans Nat.cast_one.symm)
    rw [Nat.mod_eq_of_lt (hgo.coeff_lt 0 hk), Nat.mod_eq_of_lt hp] at this
    exact this
  · refine ⟨∑ j ∈ Finset.range s.columns, Finsupp.single j ((d j : ℕ) : K s.field), hspan, ?_⟩
    ext j
    rw [hrow, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range, smul_eq_mul]
    by_cases hjL : s.leading ≤ j
    · by_cases hjc : j < g.cursor
      · have hjcol : j < s.columns := lt_of_lt_of_le hjc hgo.cursor_le
        rw [ite_pos' ⟨hjL, hjc⟩, ite_pos' hjcol, ZMod.natCast_mod, Nat.cast_mul, mul_comm]
      · rw [ite_neg' (fun h => hjc h.2)]
        split
        · rename_i hj; rw [hbeyond j hj (by omega)]; simp
        · simp
    · rw [ite_neg' (fun h => hjL h.1)]
      split
      · rw [hbelow j (by omega)]; simp
      · simp

set_option linter.deprecated.syntax false in
theorem step_gather (s : State) (hphase : s.phase = .gather) (hinv : Inv s) :
    Triple (m := M) (ps := .except MatrixError (.arg State .pure)) (step false)
      (fun st => ⌜st = s⌝) (fun _ st => ⌜Inv st⌝, fun _ _ => ⌜True⌝, PUnit.unit) := by
  unfold step work install completeRow isTarget takeGather
  mvcgen
  all_goals subst_vars
  all_goals try (exfalso; simp only [hphase, reduceCtorEq] at *; done)
  simp only [liftPre]
  split
  · rename_i r1 st1 h1
    mvcgen
    simp only [liftPre]; split
    · rename_i r2 st2 h2
      mvcgen
      simp only [liftPre]; split
      · rename_i r3 st3 h3
        mvcgen
        all_goals dsimp +zetaDelta only
        · simp only [Inv, CoreOf]
          obtain ⟨hres, hvalid, hcore, hin, -, hsize, hcells, hrv, hred, -, -, -, -, h1, -, D,
            hD, hvec⟩ := gather_done _ ‹_› ‹_› ‹_›
          have hind := target_of _ (by assumption)
          refine ⟨fun _ => hres, hvalid, ?_, hsize, hcells⟩
          refine core_remainder hcore hin hind.1 hind.2 (outRow (out _).state) _ hrv ?_ hred
          rw [hvec, h1 hind]
          simpa using hD
        · simp only [Inv, CoreOf, decide_eq_true_eq, ge_iff_le]
          obtain ⟨hres, hvalid, hcore, hin, hlead, hsize, hcells, hrv, hred, hf1, hf2, hLc, hslotL,
            -, hmon, D, hD, hvec⟩ := gather_done _ ‹_› ‹_› ‹_›
          have hnot := not_target_of _ (by assumption)
          obtain ⟨hmonic, hlead'⟩ := hmon hnot
          refine ⟨fun _ => hres, hvalid, ?_, hsize, hcells⟩
          exact core_install hcore hin (outRow (out _).state) _ _ _ D hnot hrv hmonic hlead'
            hLc hslotL hD hf1 hf2 hvec (fun _ => hred) (fun h _ => Or.inl (hlead h))
        · exact gather_continue _ ‹_› ‹_› ‹_› ‹_› _ _
      · trivial
    · trivial
  · trivial

end HexGroebnerTheory.Refines.Elimination
