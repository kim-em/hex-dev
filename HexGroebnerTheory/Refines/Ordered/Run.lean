/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Ordered.Global
public import HexGroebnerTheory.Refines.Solve.Run
import all HexGroebnerTheory.Refines.Solve.Run
import all HexGroebner.Symbolic
import all HexGroebner.Runtime

@[expose] public section

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native Rows Solve

/-! Packed rows as sparse rows. -/

theorem width_bytes (field : PrimeField) : width field.modulus.toNat = field.width.bytes := by
  unfold width PrimeField.width
  by_cases h1 : field.modulus ≤ 256
  · have : field.modulus.toNat ≤ 256 := UInt64.le_iff_toNat_le.mp h1
    simp [h1, this, Width.bytes]
  · have : ¬field.modulus.toNat ≤ 256 := fun h => h1 (UInt64.le_iff_toNat_le.mpr h)
    by_cases h2 : field.modulus ≤ 65536
    · have : field.modulus.toNat ≤ 65536 := UInt64.le_iff_toNat_le.mp h2
      simp [h1, h2, this, ‹¬field.modulus.toNat ≤ 256›, Width.bytes]
    · have : ¬field.modulus.toNat ≤ 65536 := fun h => h2 (UInt64.le_iff_toNat_le.mpr h)
      simp [h1, h2, this, ‹¬field.modulus.toNat ≤ 256›, Width.bytes]

theorem column_eq (cs vs : ByteArray) (k : Nat) : column ⟨cs, vs⟩ k = col cs k := by
  rw [column, MatrixBytes.packed_read, Nat.mul_comm]; rfl

theorem coeff_eq (field : PrimeField) (cs vs : ByteArray) (k : Nat) :
    coeff field ⟨cs, vs⟩ k = val (width field.modulus.toNat) vs k := by
  rw [coeff, MatrixBytes.packed_read, width_bytes, Nat.mul_comm]

/-- A canonical packed row is a valid sparse row. -/
theorem Canon.valid {field : PrimeField} {columns : Nat} {cs vs : ByteArray}
    (h : Canon field.modulus.toNat (width field.modulus.toNat) columns cs vs) :
    RowValid field columns ⟨cs, vs⟩ := by
  have hw := width_bytes field
  refine ⟨?_, ?_, fun k hk => ?_, fun i j hij hj => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · show cs.size = 4 * (cs.size / 4); have := h.mod; omega
  · show vs.size = cs.size / 4 * field.width.bytes; rw [h.size, hw]
  · rw [column_eq]; exact h.col_lt k hk
  · rw [column_eq, column_eq]; exact h.increasing i j hij hj
  · rw [coeff_eq]; exact h.val_pos k hk
  · rw [coeff_eq]; exact h.val_lt k hk

/-- The vector of a packed row is that of its sparse row. -/
theorem rowVec_eq (field : PrimeField) (cs vs : ByteArray) :
    rowVec field ⟨cs, vs⟩ = packedVec field.modulus.toNat (width field.modulus.toNat) cs vs := by
  unfold rowVec prefixVec packedVec
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [column_eq, coeff_eq]

theorem set_head {sl cs : ByteArray} {n : Nat} (hn : n < 2 ^ 32) :
    Packed.set Width.u32 sl (Packed.read Width.u32 cs 0).toNat n.toUInt64 = write sl 4 (4 * col cs 0) n := by
  rw [MatrixBytes.packed_set, MatrixBytes.packed_read]
  have : n.toUInt64.toNat = n := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  rw [this]
  simp only [Width.bytes, Nat.zero_mul, Nat.mul_comm]

theorem Call.Load.lt {C : Call} {s : Signature.Step} {i : Nat} {ps pvs : Array ByteArray} {sl : ByteArray}
    (hl : C.Load s i ps pvs sl) (h : C.Spec s) (hi : i < s.columns.size) : ps.size < C.columns := by
  obtain ⟨j, -, -, -, hP⟩ := h.row hi
  exact hl.table.size_lt (hP.canon.col_lt 0 hP.pos) (hl.free i hi le_rfl)

theorem cond_eq (k : UInt8) :
    (k != Signature.installedKind && k != Signature.reducedKind) = !isPivot k := by
  simp [isPivot, bne, Bool.not_or]

theorem head_get {columns : Array Nat} {cs : ByteArray} (hc : col cs 0 < columns.size) :
    columns[(Packed.read Width.u32 cs 0).toNat]? = some columns[col cs 0]! := by
  rw [MatrixBytes.packed_read, getElem!_pos columns _ hc]
  exact getElem?_pos columns _ hc

/-- The state of the call loop of `SymbolicMatrix.ordered`. -/
abbrev LoopState :=
  ByteArray × Array ByteArray × Array ByteArray × ByteArray × MatrixStats × Nat × Nat × Bool × Option MatrixError

/-- The call loop with `rem` iterations left: no failure, the invariant before
the current row, and one row per completed iteration unless stopped. -/
def Outer (C : Call) (rem : Nat) : LoopState → Prop
  | (sl, ps, pvs, ks, _, q, _, stopped, failure) =>
    failure = none ∧ Global C q ps pvs sl ks ∧ (stopped = false → C.rows.size + 1 ≤ q + rem)

/-- The call loop after a `break`: unless it failed, the invariant holds and,
unless it stopped, every row is recorded. -/
def Done (C : Call) : LoopState → Prop
  | (sl, ps, pvs, ks, _, q, _, stopped, failure) =>
    failure = none → Global C q ps pvs sl ks ∧ (stopped = false → q = C.rows.size)

/-- The rows of ordered elimination over translated reducers. -/
abbrev base (context : Context) (M : SymbolicMatrix) (modes : ByteArray) (reducers : Array SparseRow) : Call :=
  ⟨context.field.modulus.toNat, M.columns.size, reducers.map (·.columns), reducers.map (·.coefficients), modes,
    0, #[], #[], { data := Array.replicate (4 * M.columns.size) 0 }⟩

/-- An output entry `(k, lead, p?)` of ordered elimination: row `k` has a
pivot, `lead` is its leading monomial, and `p?` decodes it when `keep k lead reduced`,
`reduced` telling whether row `k` was reduced rather than installed unreduced. -/
structure Entry (context : Context) (T : MonomialTable) (M : SymbolicMatrix) (keep : Nat → Nat → Bool → Bool)
    (ps pvs : Array ByteArray) (ks : ByteArray) (x : Nat × Nat × Option Hex.Groebner.Polynomial) : Prop where
  pivot : isPivot ks[x.1]! = true
  lead : x.2.1 = M.columns[col ps[rank ks x.1]! 0]!
  decode : keep x.1 x.2.1 (ks[x.1]! == Native.Signature.reducedKind) = true →
    ∃ b : BasisElement, x.2.2 = some b.polynomial ∧
    Decodes context T M.columns true (⟨ps[rank ks x.1]!, pvs[rank ks x.1]!⟩, 1, x.1) b
  drop : keep x.1 x.2.1 (ks[x.1]! == Native.Signature.reducedKind) = false → x.2.2 = none

/-- Row-level output of ordered elimination: the reducers are encoded as rows
of their polynomials and, unless it stopped, the call loop recorded every row
and the output lists the pivot rows in order. -/
def Output (context : Context) (T : MonomialTable) (M : SymbolicMatrix) (modes : ByteArray)
    (keep : Nat → Nat → Bool → Bool) (out : Option (Array (Nat × Nat × Option Hex.Groebner.Polynomial)) × Nat) :
    Prop :=
  ∃ reducers : Array SparseRow,
    List.Forall₂ (fun x r => RowOf M.columns x.polynomial r) M.reducers.toList reducers.toList ∧
    ∀ output, out.1 = some output → ∃ (ps pvs : Array ByteArray) (sl ks : ByteArray),
      Global (base context M modes reducers) reducers.size ps pvs sl ks ∧
      output.toList.map (·.1) = (List.range reducers.size).filter (fun r => isPivot ks[r]!) ∧
      ∀ x ∈ output, Entry context T M keep ps pvs ks x

theorem ordered_ok {context : Context} {limits : Limits} {M : SymbolicMatrix} {modes : ByteArray}
    {keep : Nat → Nat → Bool → Bool} {cap : Option Nat} {s s' : Workspace}
    {out : Option (Array (Nat × Nat × Option Hex.Groebner.Polynomial)) × Nat}
    (h : (SymbolicMatrix.ordered context limits M modes keep cap).run s = (.ok out, s'))
    (hcol : Ordered context s.table M.columns)
    (hred : ∀ r ∈ M.reducers, ∀ id ∈ Support.ids r.polynomial.support, id ∈ M.columns) :
    Frame s s' ∧ Output context s.table M modes keep out := by
  have H : Holds ((SymbolicMatrix.ordered context limits M modes keep cap).run s)
      (fun out s' => Frame s s' ∧ Output context s.table M modes keep out) (fun _ _ => True) := by
    unfold SymbolicMatrix.ordered
    split
    · exact trivial
    rename_i hdim
    simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or,
      Decidable.not_not, Bool.not_eq_false] at hdim
    have htg : M.targets = #[] := by simpa [Array.isEmpty_iff] using hdim.1
    refine (holds_bind (SymbolicMatrix.translate context limits M true) _ s _ _).mpr ?_
    rcases htr : (SymbolicMatrix.translate context limits M true).run s with ⟨_ | inp, s1⟩
    · trivial
    rw [holds_ok]
    obtain ⟨h1, hcs, hrr, -⟩ := translate_ok htr hcol.nodup hred (by simp [htg])
    have hcol32 : M.columns.size < 2 ^ 32 := by omega
    refine (holds_bind (SymbolicMatrix.matrixLimits limits M.columns.size inp.reducers inp.entries
      inp.inputBytes) _ s1 _ _).mpr ?_
    refine holds_matrixLimits _ _ _ _ _ _ _ _ fun ml => ?_
    refine (holds_bind _ _ s1 _ _).mpr ?_
    set C0 : Call := base context M modes inp.reducers with hC0
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine holds_mono (holds_forIn' _ _ _ (fun xs b s' => s' = s1 ∧ Outer C0 xs.length b)
      (fun b s' => s' = s1 ∧ Done C0 b) _ ?_ ?_ s1 ?_) ?_ (fun _ _ h => h)
    · rintro x xs ⟨sl, ps, pvs, ks, st, q, sb, stp, fl⟩ s' ⟨rfl, hfl, hG, hprog⟩
      dsimp only
      split
      · rename_i hb
        refine ⟨rfl, fun _ => ⟨hG, fun hs => ?_⟩⟩
        simp only [hs, Bool.or_false, decide_eq_true_eq] at hb
        have := hG.le
        simp only [hC0, base, Array.size_map] at this hb ⊢
        omega
      rename_i hb
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hb
      obtain ⟨hqn, hstp⟩ := hb
      have hprog' := hprog hstp
      have hcore : ∀ c : Bool, (c = true → (limits.nativeRows && Native.Signature.admitted M.columns.size
          (Array.map (fun x => x.columns) inp.reducers).size ps.size) = true) →
          (if c = true then Native.Signature.step context.field.modulus M.columns.size
            (inp.reducers.map (·.columns)) (inp.reducers.map (·.coefficients)) modes q ps pvs sl
            (min (2 ^ 40) (ml.work - st.work)) (cap.elim (2 ^ 62) fun x => x - sb)
          else Native.Signature.stepCore context.field.modulus M.columns.size
            (inp.reducers.map (·.columns)) (inp.reducers.map (·.coefficients)) modes q ps pvs sl
            (min (2 ^ 40) (ml.work - st.work)) (cap.elim (2 ^ 62) fun x => x - sb)) =
          Native.Signature.stepCore context.field.modulus M.columns.size
            (inp.reducers.map (·.columns)) (inp.reducers.map (·.coefficients)) modes q ps pvs sl
            (min (2 ^ 40) (ml.work - st.work)) (cap.elim (2 ^ 62) fun x => x - sb) := by
        intro c hc
        cases c
        · rfl
        · have hadm := (Bool.and_eq_true _ _).mp (hc rfl)
          simp only [ite_true, Native.Signature.step, Native.Signature.stepPortable, hadm.2]
      rw [hcore _ id]
      generalize hst : Native.Signature.stepCore context.field.modulus M.columns.size
        (inp.reducers.map (·.columns)) (inp.reducers.map (·.coefficients)) modes q ps pvs sl
        (min (2 ^ 40) (ml.work - st.work)) (cap.elim (2 ^ 62) fun x => x - sb) = st0
      split
      · exact ⟨rfl, fun h => absurd h (by simp)⟩
      split
      · exact ⟨rfl, fun h => absurd h (by simp)⟩
      split
      · exact ⟨rfl, fun h => absurd h (by simp)⟩
      split
      · exact ⟨rfl, fun h => absurd h (by simp)⟩
      rename_i hok _ _ _
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Decidable.not_not,
        not_le] at hok
      have hspec : (C0.from q ps pvs sl).Spec st0 := by
        have := step_spec context.field.modulus M.columns.size (inp.reducers.map (·.columns))
          (inp.reducers.map (·.coefficients)) modes q ps pvs sl (min (2 ^ 40) (ml.work - st.work))
          (cap.elim (2 ^ 62) fun x => x - sb) (fieldPrime context.field) hcol32 hG.span
        rw [hst] at this
        exact this hok.1
      refine (holds_bind _ _ s' _ _).mpr ?_
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      refine holds_mono (holds_forIn' _ _ _
        (fun xs (b : ByteArray × Array ByteArray × Array ByteArray) s'' => s'' = s' ∧
          ∃ i ≤ st0.columns.size, xs = List.range' i (st0.columns.size - i) ∧
            (C0.from q ps pvs sl).Load st0 i b.2.1 b.2.2 b.1)
        (fun b s'' => s'' = s' ∧ (C0.from q ps pvs sl).Load st0 st0.columns.size b.2.1 b.2.2 b.1)
        _ ?_ ?_ s' ⟨rfl, 0, Nat.zero_le _, by simp, Call.load_start hspec⟩) ?_ (fun _ _ h => h)
      · rintro i xs ⟨sl', ps', pvs'⟩ s'' ⟨rfl, i', hi', hxs, hl⟩
        obtain ⟨k, hk⟩ : ∃ k, st0.columns.size - i' = k + 1 := by
          cases h' : st0.columns.size - i' with
          | zero => rw [h'] at hxs; simp at hxs
          | succ k => exact ⟨k, rfl⟩
        rw [hk, List.range'_succ] at hxs
        obtain ⟨rfl, rfl⟩ := List.cons.inj hxs
        have hi : i < st0.columns.size := by omega
        have hlt : ps'.size < M.columns.size := hl.lt hspec hi
        refine ⟨rfl, i + 1, by omega, by congr 1; omega, ?_⟩
        show (C0.from q ps pvs sl).Load st0 (i + 1) (ps'.push st0.columns[i]!) (pvs'.push st0.values[i]!)
          (Packed.set Width.u32 sl' (Packed.read Width.u32 st0.columns[i]! 0).toNat (ps'.size + 1).toUInt64)
        rw [set_head (by omega)]
        exact Call.load_push hspec hl hi hcol32
      · rintro ⟨sl', ps', pvs'⟩ s'' ⟨rfl, i', hi', hxs, hl⟩
        have h0 : st0.columns.size - i' = 0 := by
          cases h' : st0.columns.size - i' with
          | zero => rfl
          | succ k => rw [h', List.range'_succ] at hxs; exact absurd hxs (by simp)
        obtain rfl : i' = st0.columns.size := by omega
        exact ⟨rfl, hl⟩
      · rintro ⟨sl', ps', pvs'⟩ s'' ⟨rfl, hl⟩
        refine ⟨rfl, hfl, global_step hG hspec hl, fun _ => ?_⟩
        simp only [List.length_cons] at hprog'
        omega
    · rintro ⟨sl, ps, pvs, ks, st, q, sb, stp, fl⟩ s' ⟨rfl, hfl, hG, hprog⟩
      refine ⟨rfl, fun _ => ⟨hG, fun hs => ?_⟩⟩
      have := hG.le
      simp only [List.length_nil, Nat.add_zero] at hprog
      have := hprog hs
      omega
    · refine ⟨rfl, rfl, global_start C0 rfl, fun _ => ?_⟩
      simp only [List.length_range', Nat.zero_add]
      simp [hC0, base]
    · rintro ⟨sl, ps, pvs, ks, st, q, sb, stp, fl⟩ s' ⟨rfl, hD⟩
      dsimp only
      refine (holds_get_bind _ s' _ _).mpr ?_
      refine (holds_set_bind _ _ s' _ _).mpr ?_
      cases fl with
      | some e =>
        refine (holds_bind _ _ _ _ _).mpr ?_
        exact holds_matrixOutcome _ _ _ _ (fun a ha => absurd ha (by simp)) (fun _ => trivial)
      | none =>
        obtain ⟨hG, hq⟩ := hD rfl
        cases stp with
        | true => exact ⟨⟨h1.1, h1.2⟩, inp.reducers, hrr, fun o ho => absurd ho (by simp)⟩
        | false =>
          have hqn := hq rfl
          simp only [Bool.false_eq_true, ite_false]
          have hks : ks.size = q := hG.size
          refine holds_spend_bind _ _ _ _ (fun s3 h3 => ?_) (fun _ _ => trivial)
          have h3' : Frame s s3 := h3.trans ⟨h1.1, h1.2⟩
          refine (holds_bind _ _ s3 _ _).mpr ?_
          rw [Std.Legacy.Range.forIn_eq_forIn_range']
          refine holds_mono (holds_forIn' _ _ _
            (fun xs (b : Array (Nat × Nat × Option Hex.Groebner.Polynomial) × Nat) s'' => Frame s s'' ∧
              ∃ r0 ≤ ks.size, xs = List.range' r0 (ks.size - r0) ∧ b.2 = rank ks r0 ∧
                b.1.toList.map (·.1) = (List.range r0).filter (fun r => isPivot ks[r]!) ∧
                ∀ x ∈ b.1, Entry context s.table M keep ps pvs ks x)
            (fun b s'' => Frame s s'' ∧
                b.1.toList.map (·.1) = (List.range ks.size).filter (fun r => isPivot ks[r]!) ∧
                ∀ x ∈ b.1, Entry context s.table M keep ps pvs ks x)
            _ ?_ ?_ s3 ⟨h3', 0, Nat.zero_le _, by simp, rfl, by simp, by simp⟩) ?_ (fun _ _ h => h)
          · rintro r xs ⟨output, pivot⟩ s'' ⟨h4, r0, hr0, hxs, hpiv, hmap, hent⟩
            obtain ⟨k, hk⟩ : ∃ k, ks.size - r0 = k + 1 := by
              cases h' : ks.size - r0 with
              | zero => rw [h'] at hxs; simp at hxs
              | succ k => exact ⟨k, rfl⟩
            rw [hk, List.range'_succ] at hxs
            obtain ⟨rfl, rfl⟩ := List.cons.inj hxs
            dsimp only
            have hrq : r < q := by omega
            have hxs' : List.range' (r + 1) k = List.range' (r + 1) (ks.size - (r + 1)) := by
              congr 1; omega
            rw [cond_eq]
            by_cases hp : isPivot ks[r]! = true
            · rw [hp]
              simp only [Bool.not_true, Bool.false_eq_true, ite_false]
              have hlt : rank ks r < ps.size := by rw [hG.count]; exact rank_lt hrq hp
              have hP : C0.Pivot r ps[rank ks r]! pvs[rank ks r]! := hG.pivot r hrq hp
              subst hpiv
              have hc : col ps[rank ks r]! 0 < M.columns.size := hP.canon.col_lt 0 hP.pos
              rw [head_get hc]
              dsimp only
              have hrank : rank ks (r + 1) = rank ks r + 1 := rank_succ_pivot hp
              have hmap' : ∀ y : Nat × Nat × Option Hex.Groebner.Polynomial, y.1 = r →
                  (output.push y).toList.map (·.1) = (List.range (r + 1)).filter (fun r => isPivot ks[r]!) := by
                intro y hy
                simp [Array.toList_push, List.range_succ, List.filter_append, hp, hmap, hy]
              by_cases hkp : keep r M.columns[col ps[rank ks r]! 0]!
                  (ks[r]! == Native.Signature.reducedKind) = true
              · simp only [hkp, ite_true]
                refine (holds_bind _ _ s'' _ _).mpr ?_
                rcases hd : (SymbolicMatrix.decode context limits M.columns
                    ⟨ps[rank ks r]!, pvs[rank ks r]!⟩ 1 r).run s'' with ⟨_ | b, s4⟩
                · trivial
                rw [holds_ok]
                have hcol' : Ordered context s''.table M.columns := by rw [h4.1]; exact hcol
                have two := context.field.prime.two_le
                obtain ⟨h5, hb⟩ := decode_ok hcol' (Canon.valid hP.canon)
                  ⟨by decide, UInt64.lt_iff_toNat_lt.mpr (by simp; omega)⟩ hd
                refine ⟨h5.trans h4, r + 1, by omega, hxs', hrank.symm, hmap' _ rfl, fun x hx => ?_⟩
                rcases Array.mem_push.mp hx with hx | rfl
                · exact hent x hx
                · exact ⟨hp, rfl, fun _ => ⟨b, rfl, by rw [← h4.1]; exact hb⟩,
                    fun h => absurd h (by simp [hkp])⟩
              · simp only [hkp, Bool.false_eq_true, ite_false]
                refine ⟨h4, r + 1, by omega, hxs', hrank.symm, hmap' _ rfl, fun x hx => ?_⟩
                rcases Array.mem_push.mp hx with hx | rfl
                · exact hent x hx
                · exact ⟨hp, rfl, fun h => absurd h hkp, fun _ => rfl⟩
            · simp only [Bool.not_eq_true] at hp
              simp only [hp, Bool.not_false, ite_true]
              refine ⟨h4, r + 1, by omega, hxs', by show pivot = _; rw [rank, hp]; exact hpiv, ?_, hent⟩
              simp [List.range_succ, List.filter_append, hp, hmap]
          · rintro ⟨output, pivot⟩ s'' ⟨h4, r0, hr0, hxs, hpiv, hmap, hent⟩
            have h0 : ks.size - r0 = 0 := by
              cases h' : ks.size - r0 with
              | zero => rfl
              | succ k => rw [h', List.range'_succ] at hxs; exact absurd hxs (by simp)
            obtain rfl : r0 = ks.size := by omega
            exact ⟨h4, hmap, hent⟩
          · rintro ⟨output, pivot⟩ s'' ⟨h4, hmap, hent⟩
            have hn : q = inp.reducers.size := by rw [hqn]; simp [hC0, base]
            subst hn
            refine ⟨h4, inp.reducers, hrr, fun o ho => ?_⟩
            obtain rfl : output = o := Option.some.inj ho
            exact ⟨ps, pvs, sl, ks, hG, by rw [hmap, hks], hent⟩
  exact H.ok h

end HexGroebnerTheory.Refines.Ordered
