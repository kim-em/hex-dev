/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.Step

@[expose] public section

/-! The single-row transitions of the row loop of `stepCore`: an empty row, an
unreduced installation, and a skipped duplicate. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native

namespace Call
variable {C : Call}

/-- One row `r` processed on its own. -/
theorem Main.succ {r : Nat} {ps pvs ps' pvs' : Array ByteArray} {sl sl' ks ks' : ByteArray}
    (h : C.Main r ps pvs sl ks) (hr : r < C.rows.size)
    (htable : Table C.p C.w C.columns ps' pvs' sl')
    (hkeep : ∀ i < ps.size, ps'[i]! = ps[i]! ∧ pvs'[i]! = pvs[i]!)
    (hks : ∀ j : Nat, j ≠ r - C.start → ks'[j]! = ks[j]!) (hsize : ks'.size = ks.size)
    (hcount : ps'.size = ps.size + if isPivot ks'[r - C.start]! then 1 else 0)
    (hpiv : isPivot ks'[r - C.start]! = true → C.Pivot r ps'[ps.size]! pvs'[ps.size]!)
    (hrest : isPivot ks'[r - C.start]! = false → C.modes[r]! ≠ Signature.duplicateMode →
      C.vec r ∈ C.V r)
    (hspan : ∀ i < ps'.size, ps.size ≤ i → packedVec C.p C.w ps'[i]! pvs'[i]! ∈ C.V (r + 1)) :
    C.Main (r + 1) ps' pvs' sl' ks' := by
  have hsr := h.start_le
  have hrel : r + 1 - C.start = r - C.start + 1 := by omega
  have hrank : ∀ j ≤ r - C.start, rank ks' j = rank ks j := fun j hj =>
    rank_congr fun i hi => hks i (by omega)
  have hcnt : ps.size = C.pivots.size + rank ks (r - C.start) := h.count
  refine ⟨by omega, by omega, htable, fun i hi => ?_, fun i hi => ?_, by rw [hsize, h.size], ?_,
    fun j hj hp => ?_, fun j hj hp hd => ?_, fun j hj => ?_⟩
  · have := hkeep i (by rw [hcnt]; omega)
    rw [this.1, this.2]; exact h.keep i hi
  · by_cases hi' : i < ps.size
    · rw [(hkeep i hi').1, (hkeep i hi').2]; exact C.V_mono (by omega) (h.span i hi')
    · exact hspan i hi (by omega)
  · rw [hrel, rank, hrank _ le_rfl, hcount, hcnt]; omega
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (hrel ▸ hj) with hj | rfl
    · rw [hks j (by omega)] at hp
      rw [hrank j hj.le]
      have hlt := rank_lt hj hp
      have := hkeep (C.pivots.size + rank ks j) (by rw [hcnt]; omega)
      rw [this.1, this.2]; exact h.pivot j hj hp
    · rw [hrank _ le_rfl, ← hcnt, show C.start + (r - C.start) = r by omega]; exact hpiv hp
  · rcases Nat.lt_succ_iff_lt_or_eq.mp (hrel ▸ hj) with hj | rfl
    · rw [hks j (by omega)] at hp; exact h.rest j hj hp hd
    · rw [show C.start + (r - C.start) = r by omega] at hd ⊢; exact hrest hp hd
  · rw [hks j (by omega)]; exact h.later j (by omega)

theorem isPivot_zero : isPivot 0 = false := rfl

/-- An empty row leaves the table and its zero outcome. -/
theorem Main.empty {r : Nat} {ps pvs : Array ByteArray} {sl ks : ByteArray}
    (h : C.Main r ps pvs sl ks) (hr : r < C.rows.size) (hn : C.rows[r]!.size / 4 = 0) :
    C.Main (r + 1) ps pvs sl ks := by
  have hk : ks[r - C.start]! = 0 := h.later _ le_rfl
  refine h.succ hr h.table (fun i _ => ⟨rfl, rfl⟩) (fun _ _ => rfl) rfl (by simp [hk, isPivot_zero])
    (fun hp => by simp [hk, isPivot_zero] at hp) (fun _ _ => ?_) (fun i hi hi' => by omega)
  have : C.vec r = 0 := by unfold vec packedVec; rw [hn]; rfl
  rw [this]; exact Submodule.zero_mem _

/-- A skipped duplicate. -/
theorem Main.skip {r : Nat} {ps pvs : Array ByteArray} {sl ks : ByteArray}
    (h : C.Main r ps pvs sl ks) (hr : r < C.rows.size) (hd : C.modes[r]! = Signature.duplicateMode) :
    C.Main (r + 1) ps pvs sl (ks.set! (r - C.start) Signature.skippedKind) := by
  have hrs : r - C.start < ks.size := by rw [h.size]; have := h.start_le; omega
  have hk : (ks.set! (r - C.start) Signature.skippedKind)[r - C.start]! = Signature.skippedKind :=
    ByteArray.getElem!_set!_self _ _ _ hrs
  refine h.succ hr h.table (fun i _ => ⟨rfl, rfl⟩) (fun j hj => ByteArray.getElem!_set!_ne _ _ _ _ (Ne.symm hj))
    (by simp) (by rw [hk]; rfl) (fun hp => by rw [hk] at hp; exact absurd hp (by decide))
    (fun _ hd' => absurd hd hd') (fun i hi hi' => by omega)

/-- A product of residues is nonzero modulo a prime when each factor is. -/
theorem mul_mod_ne {p a b : Nat} (hp : p.Prime) (ha : a % p ≠ 0) (hb : b % p ≠ 0) : a * b % p ≠ 0 := by
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp (Nat.dvd_of_mod_eq_zero h) with h' | h'
  · exact ha (Nat.mod_eq_zero_of_dvd h')
  · exact hb (Nat.mod_eq_zero_of_dvd h')

/-- A reducer or duplicate row whose leading column is free is installed,
scaled to be monic. -/
theorem Main.install {r inv : Nat} {ps pvs : Array ByteArray} {sl ks : ByteArray}
    (h : C.Main r ps pvs sl ks) (hr : r < C.rows.size) (hp : C.p.Prime) (hp32 : C.p ≤ 2 ^ 32)
    (hcol : C.columns < 2 ^ 32)
    (hcan : Canon C.p C.w C.columns C.rows[r]! C.values[r]!) (hn : 0 < C.rows[r]!.size / 4)
    (hfree : slotAt sl (C.head r) = 0) (hinv : read C.values[r]! C.w 0 * inv % C.p = 1) :
    C.Main (r + 1) (ps.push C.rows[r]!) (pvs.push (Signature.scale C.p C.w C.values[r]! inv))
      (write sl 4 (4 * C.head r) (ps.size + 1)) (ks.set! (r - C.start) Signature.installedKind) := by
  have hrs : r - C.start < ks.size := by rw [h.size]; have := h.start_le; omega
  have hk : (ks.set! (r - C.start) Signature.installedKind)[r - C.start]! = Signature.installedKind :=
    ByteArray.getElem!_set!_self _ _ _ hrs
  have hp1 := hp.one_lt
  have hinv0 : inv % C.p ≠ 0 := fun h0 => by
    rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod] at hinv; omega
  have hval : ∀ i < C.rows[r]!.size / 4, val C.w C.values[r]! i * inv % C.p ≠ 0 := fun i hi =>
    mul_mod_ne hp (by rw [Nat.mod_eq_of_lt (hcan.val_lt i hi)]; exact (hcan.val_pos i hi).ne') hinv0
  obtain ⟨hcan', hval'⟩ := hcan.scale (width_pos _) (le_width hp32) hval
  have hmon : val C.w (Signature.scale C.p C.w C.values[r]! inv) 0 = 1 := by
    rw [hval' 0 hn]; exact hinv
  have hvec : packedVec C.p C.w C.rows[r]! (Signature.scale C.p C.w C.values[r]! inv) =
      (inv : ZMod C.p) • C.vec r := packedVec_scale hval'
  have hinvz : (inv : ZMod C.p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hd => hinv0 (Nat.mod_eq_zero_of_dvd hd)
  have hpv := h.table.size
  refine h.succ hr (h.table.install hcan' hn hmon hfree hcol) (fun i hi => ⟨push_lt _ _ hi,
      push_lt _ _ (by omega)⟩) (fun j hj => ByteArray.getElem!_set!_ne _ _ _ _ (Ne.symm hj)) (by simp)
    (by rw [hk]; simp; rfl) (fun _ => ?_) (fun hp' => by rw [hk] at hp'; exact absurd hp' (by decide))
    (fun i hi hi' => ?_)
  · rw [push_self, ← hpv, push_self]
    refine ⟨hcan', hn, hmon, le_rfl, hn, fun _ => ⟨(inv : ZMod C.p), hinvz, hvec⟩,
      (inv : ZMod C.p), hinvz, ?_⟩
    rw [hvec, sub_self]; exact Submodule.zero_mem _
  · simp only [Array.size_push] at hi
    have : i = ps.size := by omega
    subst this
    rw [push_self, ← hpv, push_self, hvec]
    exact Submodule.smul_mem _ _ (C.vec_mem r)

end Call

end HexGroebnerTheory.Refines.Ordered
