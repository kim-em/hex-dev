/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.StepBand

@[expose] public section

/-! Installing the remainders of a band as pivots, and the row loop state after
the band. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native

namespace Call
variable (C : Call)

/-- The installation of the nonzero remainders of band rows before `b`. -/
structure Inst (ks1 : ByteArray) (band : Array Nat) (l : Nat) (outs : Array (Array (Nat × Nat)))
    (ps0 pvs0 : Array ByteArray) (b : Nat) (ps pvs : Array ByteArray) (sl ks : ByteArray) : Prop where
  table : Table C.p C.w C.columns ps pvs sl
  keep : ∀ i < ps0.size, ps[i]! = ps0[i]! ∧ pvs[i]! = pvs0[i]!
  ge : ps0.size ≤ ps.size
  span : ∀ i < ps.size, packedVec C.p C.w ps[i]! pvs[i]! ∈ C.V l
  count : ps.size = C.pivots.size + rank ks (nextRow band l b - C.start)
  set : ∀ b' < b, outs[b']! ≠ #[] → ks[band[b']! - C.start]! = Signature.reducedKind
  other : ∀ j : Nat, (∀ b' < b, outs[b']! ≠ #[] → C.start + j ≠ band[b']!) → ks[j]! = ks1[j]!
  pivot : ∀ b' < b, outs[b']! ≠ #[] →
    C.Pivot band[b']! ps[C.pivots.size + rank ks (band[b']! - C.start)]!
      pvs[C.pivots.size + rank ks (band[b']! - C.start)]!
  free : ∀ b' < band.size, b ≤ b' → outs[b']! ≠ #[] → slotAt sl (outs[b']!)[0]!.1 = 0
  size : ks.size = ks1.size

variable {C}

theorem isPivot_skipped : isPivot Signature.skippedKind = false := rfl
theorem isPivot_reduced : isPivot Signature.reducedKind = true := rfl

section
variable {r l : Nat} {ps pvs : Array ByteArray} {sl ks0 ks1 : ByteArray} {band : Array Nat}
  {outs : Array (Array (Nat × Nat))}

theorem inst_start (h : C.Main r ps pvs sl ks0) (hf : C.Form r ks0 ks1 band l)
    (hres : (C.bandOf ps pvs sl band).Result outs) :
    C.Inst ks1 band l outs ps pvs 0 ps pvs sl ks1 := by
  have hs := h.start_le
  refine ⟨h.table, fun _ _ => ⟨rfl, rfl⟩, le_rfl, fun i hi => C.V_mono hf.lt.le (h.span i hi), ?_,
    fun b' hb' => absurd hb' (Nat.not_lt_zero _), fun _ _ => rfl,
    fun b' hb' => absurd hb' (Nat.not_lt_zero _), fun b' hb' _ hne => ?_, rfl⟩
  · rw [h.count, nextRow, ite_eq_left hf.pos, hf.first]
    congr 1
    exact rank_congr fun j hj => (hf.other j (Or.inl (by omega))).symm
  · have := (hres.entries b' (by rw [bandOf_size]; exact hb')).free _ (Band.first_mem hne)
    exact this

/-- Positions of the band from band row `b` to the next carry no pivot outcome
before row `b` is installed. -/
theorem inst_rank {b : Nat} {ps' pvs' : Array ByteArray} {sl' ks : ByteArray} (hf : C.Form r ks0 ks1 band l)
    (hi : C.Inst ks1 band l outs ps pvs b ps' pvs' sl' ks) (hb : b < band.size) :
    ∀ j, band[b]! < C.start + j → C.start + j < nextRow band l (b + 1) → isPivot ks[j]! = false := by
  intro j h1 h2
  obtain ⟨hm, hr, hl⟩ := hf.between hb h1 h2
  rw [hi.other j fun b' _ _ he => hm (he ▸ mem_of_lt (by omega)),
    show j = (C.start + j) - C.start by omega, (hf.dup _ hr hl hm).2]
  rfl

theorem inst_empty {b : Nat} {ps' pvs' : Array ByteArray} {sl' ks : ByteArray}
    (h : C.Main r ps pvs sl ks0) (hf : C.Form r ks0 ks1 band l)
    (hi : C.Inst ks1 band l outs ps pvs b ps' pvs' sl' ks) (hb : b < band.size) (he : outs[b]! = #[]) :
    C.Inst ks1 band l outs ps pvs (b + 1) ps' pvs' sl' ks := by
  have hs := h.start_le
  have hrb := (hf.range b hb).1
  have hbm : C.start + (band[b]! - C.start) = band[b]! := by omega
  have hnext : band[b]! < nextRow band l (b + 1) := by
    unfold nextRow; split_ifs with h'
    · exact hf.sorted b (b + 1) (by omega) h'
    · exact (hf.range b hb).2
  have hk : isPivot ks[band[b]! - C.start]! = false := by
    rw [hi.other _ fun b' hb' _ hbe => by
      rw [hbm] at hbe; exact absurd hbe (hf.sorted b' b hb' hb).ne']
    rw [hf.other _ (Or.inr (Or.inr (by rw [hbm]; exact mem_of_lt hb))), h.later _ (by omega)]
    rfl
  refine ⟨hi.table, hi.keep, hi.ge, hi.span, ?_, fun b' hb' hne => ?_, fun j hj => hi.other j
    fun b' hb' => hj b' (by omega), fun b' hb' hne => ?_, fun b' hb' hle hne => hi.free b' hb' (by omega) hne,
    hi.size⟩
  · rw [hi.count, nextRow, ite_eq_left hb]
    congr 1
    refine (rank_skip (by omega) fun j h1 h2 => ?_).symm
    rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
    · exact inst_rank hf hi hb j (by omega) (by omega)
    · exact hk
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hb' | rfl
    · exact hi.set b' hb' hne
    · exact absurd he hne
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hb' | rfl
    · exact hi.pivot b' hb' hne
    · exact absurd he hne

theorem toList_get {α : Type} [Inhabited α] (a : Array α) (i : Nat) : a.toList[i]! = a[i]! := by
  by_cases hi : i < a.size
  · rw [getElem!_pos a.toList i (by simpa using hi), getElem!_pos a i hi, Array.getElem_toList]
  · rw [getElem!_neg a.toList i (by simpa using hi), getElem!_neg a i hi]

/-- Installing the nonzero remainder of band row `b`, scaled to be monic. -/
theorem inst_push {b inv : Nat} {ps' pvs' : Array ByteArray} {sl' ks : ByteArray}
    (h : C.Main r ps pvs sl ks0) (hf : C.Form r ks0 ks1 band l)
    (hres : (C.bandOf ps pvs sl band).Result outs) (hp : C.p.Prime) (hp32 : C.p ≤ 2 ^ 32)
    (hcol : C.columns < 2 ^ 32)
    (hi : C.Inst ks1 band l outs ps pvs b ps' pvs' sl' ks) (hb : b < band.size) (hne : outs[b]! ≠ #[])
    (hinv : (outs[b]!)[0]!.2 * inv % C.p = 1) :
    C.Inst ks1 band l outs ps pvs (b + 1)
      (ps'.push (((outs[b]!).toList.map Prod.fst).foldl (Gather.push 4) {}))
      (pvs'.push (((outs[b]!).toList.map fun x => x.2 * inv % C.p).foldl (Gather.push C.w) {}))
      (write sl' 4 (4 * (outs[b]!)[0]!.1) (ps'.size + 1))
      (ks.set! (band[b]! - C.start) Signature.reducedKind) := by
  have hs := h.start_le
  have hrb := (hf.range b hb)
  have hb' : b < (C.bandOf ps pvs sl band).rows.size := by rw [bandOf_size]; exact hb
  have E := hres.entries b hb'
  have hp1 := hp.one_lt
  have hinv0 : inv % C.p ≠ 0 := fun h0 => by
    rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod] at hinv; omega
  have hinvz : (inv : ZMod C.p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hd => hinv0 (Nat.mod_eq_zero_of_dvd hd)
  have hpos : 0 < (outs[b]!).toList.length := by
    rw [Array.length_toList]; exact Band.entries_ne_empty hne
  obtain ⟨hcan, hsz, hrd, hvec⟩ := built (columns := C.columns) (p := C.p) (w := C.w) (inv := inv)
    (outs[b]!).toList (le_width hp32) hcol.le E.sorted
    (fun x hx => E.lt x (Array.mem_toList_iff.mp hx))
    (fun x hx => mul_mod_ne hp (by
      have := E.pos x (Array.mem_toList_iff.mp hx)
      have := E.val_lt x (Array.mem_toList_iff.mp hx)
      rw [Nat.mod_eq_of_lt (by assumption)]; omega) hinv0) (by omega)
  have h0 : (outs[b]!).toList[0]! = (outs[b]!)[0]! := toList_get _ _
  have hcol0 : col (((outs[b]!).toList.map Prod.fst).foldl (Gather.push 4) {}) 0 = (outs[b]!)[0]!.1 := by
    rw [(hrd 0 hpos).1, h0]
  have hmon : val C.w (((outs[b]!).toList.map fun x => x.2 * inv % C.p).foldl (Gather.push C.w) {}) 0 = 1 := by
    rw [(hrd 0 hpos).2, h0]; exact hinv
  have hfree := hi.free b hb le_rfl hne
  have htab := hi.table.install hcan (by rw [hsz]; exact hpos) hmon (by rw [hcol0]; exact hfree) hcol
  rw [hcol0] at htab
  have hrem := band_spans h hf hres b hb
  have hsp : entriesVec C.p (outs[b]!).toList - C.vec band[b]! ∈ C.V band[b]! := by
    have := hres.span b hb'
    rw [bandOf_row hb] at this
    exact hrem.1 this
  have hpiv : C.Pivot band[b]! (((outs[b]!).toList.map Prod.fst).foldl (Gather.push 4) {})
      (((outs[b]!).toList.map fun x => x.2 * inv % C.p).foldl (Gather.push C.w) {}) := by
    refine ⟨hcan, by rw [hsz]; exact hpos, hmon, ?_, hf.npos b hb, fun hd => absurd hd (hf.mode b hb),
      (inv : ZMod C.p), hinvz, ?_⟩
    · rw [hcol0, ← bandOf_head (ps := ps) (pvs := pvs) (sl := sl) hb]
      exact E.head_le _ (Band.first_mem hne)
    · rw [hvec, ← smul_sub]; exact Submodule.smul_mem _ _ hsp
  have hpvs := hi.table.size
  have hm : band[b]! - C.start < ks.size := by
    rw [hi.size, hf.size, h.size]; have := hf.le; omega
  have hk' : (ks.set! (band[b]! - C.start) Signature.reducedKind)[band[b]! - C.start]! =
      Signature.reducedKind := ByteArray.getElem!_set!_self _ _ _ hm
  have hne' : ∀ j : Nat, j ≠ band[b]! - C.start →
      (ks.set! (band[b]! - C.start) Signature.reducedKind)[j]! = ks[j]! :=
    fun j hj => ByteArray.getElem!_set!_ne _ _ _ _ (Ne.symm hj)
  have hlow : ∀ m ≤ band[b]! - C.start,
      rank (ks.set! (band[b]! - C.start) Signature.reducedKind) m = rank ks m := fun m hm' =>
    rank_congr fun j hj => hne' j (by omega)
  have hcount : ps'.size = C.pivots.size + rank ks (band[b]! - C.start) := by
    rw [hi.count, nextRow, ite_eq_left hb]
  have hnext : band[b]! < nextRow band l (b + 1) := by
    unfold nextRow; split_ifs with h'
    · exact hf.sorted b (b + 1) (by omega) h'
    · exact hrb.2
  refine ⟨htab, fun i hi' => ?_, by simp; have := hi.ge; omega, fun i hi' => ?_, ?_,
    fun b' hb'' hne'' => ?_, fun j hj => ?_, fun b' hb'' hne'' => ?_, fun b' hb'' hle hne'' => ?_,
    by simp [hi.size]⟩
  · have := hi.ge
    rw [push_lt _ _ (by omega), push_lt _ _ (by omega)]; exact hi.keep i hi'
  · simp only [Array.size_push] at hi'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
    · rw [push_lt _ _ hi', push_lt _ _ (by omega)]; exact hi.span i hi'
    · rw [push_self, ← hpvs, push_self, hvec]
      exact Submodule.smul_mem _ _ (C.V_mono (by omega) hrem.2)
  · simp only [Array.size_push]
    rw [rank_skip (m := band[b]! - C.start + 1) (by omega) fun j h1 h2 => by
        rw [hne' j (by omega)]; exact inst_rank hf hi hb j (by omega) (by omega),
      rank_succ_pivot (by rw [hk']; rfl), hlow _ le_rfl, hcount, Nat.add_assoc]
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb'' with hb'' | rfl
    · have := hf.sorted b' b hb'' hb
      rw [hne' _ (by have := (hf.range b' (by omega)).1; omega)]; exact hi.set b' hb'' hne''
    · exact hk'
  · have hjm : j ≠ band[b]! - C.start := fun he => hj b (Nat.lt_succ_self b) hne (by omega)
    rw [hne' j hjm]; exact hi.other j fun b' hb'' => hj b' (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb'' with hb'' | rfl
    · have hlt := hf.sorted b' b hb'' hb
      have hrb' := (hf.range b' (by omega)).1
      have hset := hi.set b' hb'' hne''
      rw [hlow _ (by omega)]
      have hrk := rank_lt (ks := ks) (show band[b']! - C.start < band[b]! - C.start by omega)
        (by rw [hset]; rfl)
      rw [push_lt _ _ (by omega), push_lt _ _ (by omega)]
      exact hi.pivot b' hb'' hne''
    · rw [hlow _ le_rfl, ← hcount, push_self, ← hpvs, push_self]
      exact hpiv
  · have hd := hres.distinct b' (by rw [bandOf_size]; exact hb'') b hb' (by omega) hne'' hne
    rw [slot_write hd]
    exact hi.free b' hb'' (by omega) hne''

/-- The row loop state after a band. -/
theorem band_done {ps' pvs' : Array ByteArray} {sl' ks : ByteArray}
    (h : C.Main r ps pvs sl ks0) (hf : C.Form r ks0 ks1 band l)
    (hres : (C.bandOf ps pvs sl band).Result outs)
    (hi : C.Inst ks1 band l outs ps pvs band.size ps' pvs' sl' ks) :
    C.Main l ps' pvs' sl' ks := by
  have hs := h.start_le
  have hrl := hf.lt
  -- Positions outside the nonempty band rows keep the outcome before the band.
  have hout : ∀ j : Nat, (C.start + j < r ∨ l ≤ C.start + j) → ks[j]! = ks0[j]! := fun j hj => by
    rw [hi.other j fun b' hb' _ he => by
      have := hf.range b' hb'; omega, hf.other j (by omega)]
  have hlow : ∀ j ≤ r - C.start, rank ks j = rank ks0 j := fun j hj =>
    rank_congr fun i hi' => hout i (Or.inl (by omega))
  have hcnt : ps.size = C.pivots.size + rank ks0 (r - C.start) := h.count
  have hcase : ∀ j : Nat, r ≤ C.start + j → C.start + j < l →
      (∃ b < band.size, band[b]! = C.start + j ∧ outs[b]! ≠ #[]) ∨
      (∃ b < band.size, band[b]! = C.start + j ∧ outs[b]! = #[]) ∨ C.start + j ∉ band := by
    intro j h1 h2
    by_cases hm : C.start + j ∈ band
    · obtain ⟨b, hb, hbe⟩ := exists_of_mem hm
      by_cases he : outs[b]! = #[]
      · exact Or.inr (Or.inl ⟨b, hb, hbe, he⟩)
      · exact Or.inl ⟨b, hb, hbe, he⟩
    · exact Or.inr (Or.inr hm)
  -- A band row with empty remainder, or a skipped duplicate, has no pivot outcome.
  have hnone : ∀ j : Nat, r ≤ C.start + j → C.start + j < l →
      (∀ b < band.size, band[b]! = C.start + j → outs[b]! = #[]) → ks[j]! = ks1[j]! := fun j _ _ hb =>
    hi.other j fun b' hb' hne he => hne (hb b' hb' he.symm)
  refine ⟨by omega, hf.le, hi.table, fun i hi' => ?_, hi.span, by rw [hi.size, hf.size, h.size], ?_,
    fun j hj hp => ?_, fun j hj hp hd => ?_, fun j hj => ?_⟩
  · have := hi.keep i (by omega)
    rw [this.1, this.2]; exact h.keep i hi'
  · rw [hi.count, nextRow, ite_eq_right (lt_irrefl _)]
  · by_cases hjr : C.start + j < r
    · rw [hout j (Or.inl hjr)] at hp
      have hrk := rank_lt (show j < r - C.start by omega) hp
      rw [hlow j (by omega)]
      have := hi.keep (C.pivots.size + rank ks0 j) (by omega)
      rw [this.1, this.2]; exact h.pivot j (by omega) hp
    · rcases hcase j (by omega) (by omega) with ⟨b, hb, hbe, hne⟩ | ⟨b, hb, hbe, he⟩ | hm
      · have := hi.pivot b hb hne
        rwa [hbe, show C.start + j - C.start = j by omega] at this
      · rw [hnone j (by omega) (by omega) fun b' hb' hbe' => by
            rw [← hbe] at hbe'
            rcases Nat.lt_trichotomy b' b with hlt | rfl | hgt
            · exact absurd hbe' (hf.sorted b' b hlt hb).ne
            · exact he
            · exact absurd hbe' (hf.sorted b b' hgt hb').ne',
          hf.other j (Or.inr (Or.inr (hbe ▸ mem_of_lt hb))), h.later j (by omega)] at hp
        exact absurd hp (by decide)
      · rw [hnone j (by omega) (by omega) fun b' hb' hbe' => absurd (hbe' ▸ mem_of_lt hb') hm,
          show j = C.start + j - C.start by omega, (hf.dup _ (by omega) (by omega) hm).2] at hp
        exact absurd hp (by decide)
  · by_cases hjr : C.start + j < r
    · rw [hout j (Or.inl hjr)] at hp; exact h.rest j (by omega) hp hd
    · rcases hcase j (by omega) (by omega) with ⟨b, hb, hbe, hne⟩ | ⟨b, hb, hbe, he⟩ | hm
      · rw [show j = band[b]! - C.start by omega, hi.set b hb hne] at hp
        exact absurd hp (by decide)
      · have hb' : b < (C.bandOf ps pvs sl band).rows.size := by rw [bandOf_size]; exact hb
        have := (band_spans h hf hres b hb).1 (hres.span b hb')
        rw [he, bandOf_row hb] at this
        simp only [entriesVec_nil, zero_sub, neg_mem_iff] at this
        rwa [← hbe]
      · exact absurd (hf.dup _ (by omega) (by omega) hm).1 hd
  · rw [hout j (Or.inr (by omega))]; exact h.later j (by omega)

end

end Call

end HexGroebnerTheory.Refines.Ordered
