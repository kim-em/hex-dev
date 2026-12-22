/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Symbolic
public import HexGroebnerTheory.Refines.Ordered.Total
public import HexGroebnerTheory.Refines.Ordered.Run
public import HexGroebnerTheory.Refines.Thresholds.Lift
import all HexGroebner.Symbolic
import all HexGroebner.Runtime
import all HexGroebnerTheory.Refines.Settle.Index.Translate
import all HexGroebnerTheory.Refines.Settle.Solve.Decode

@[expose] public section

noncomputable section

namespace HexGroebnerTheory.Refines.Settle.Ordered
open Hex.Groebner Computation

open HexGroebnerTheory.Refines.Ordered (LoopState)

/-- Install the pivots of one call into the slots and pivot arrays. -/
def install (st : Native.Signature.Step) (b : ByteArray × Array ByteArray × Array ByteArray) :
    ByteArray × Array ByteArray × Array ByteArray :=
  (List.range' 0 st.columns.size).foldl (fun b i =>
    (Packed.set .u32 b.1 (Packed.read .u32 st.columns[i]! 0).toNat (b.2.1.size + 1).toUInt64,
      b.2.1.push st.columns[i]!, b.2.2.push st.values[i]!)) b

/-- The statistics after a call. -/
def record (context : Context) (stats : MatrixStats) (start : Nat) (st : Native.Signature.Step) :
    MatrixStats :=
  { work := stats.work + st.work, inputEntries := stats.inputEntries,
    outputEntries := stats.outputEntries + st.columns.foldl (fun n c => n + c.size / 4) 0,
    packedBytes := stats.packedBytes +
      st.columns.foldl (fun n c => n + c.size / 4) 0 * (4 + context.field.width.bytes),
    processedRows := stats.processedRows + (st.next - start),
    reductions := stats.reductions + st.reductions,
    zeroRows := stats.zeroRows +
      st.kinds.foldl (fun n b => if (b == Native.Signature.zeroKind) = true then n + 1 else n) 0 }

/-- The kernel call of one iteration of the call loop of `SymbolicMatrix.ordered`, with
call budget `budget`. -/
def kernel (context : Context) (native : Bool) (columns : Nat) (rows values : Array ByteArray)
    (modes : ByteArray) (cap : Option Nat) (budget : Nat) (st : LoopState) : Native.Signature.Step :=
  if (native && Native.Signature.admitted columns rows.size st.2.1.size) = true then
    Native.Signature.step context.field.modulus columns rows values modes st.2.2.2.2.2.1 st.2.1
      st.2.2.1 st.1 budget (cap.elim (2 ^ 62) fun x => x - st.2.2.2.2.2.2.1)
  else
    Native.Signature.stepCore context.field.modulus columns rows values modes st.2.2.2.2.2.1 st.2.1
      st.2.2.1 st.1 budget (cap.elim (2 ^ 62) fun x => x - st.2.2.2.2.2.2.1)

/-- One iteration of the call loop of `SymbolicMatrix.ordered`: the call budget is
`budget` of the work so far, and `exceeds` reports an exhausted allowance of the new
statistics. -/
def call (context : Context) (native : Bool) (columns : Nat) (rows values : Array ByteArray)
    (modes : ByteArray) (cap : Option Nat) (budget : Nat → Nat)
    (exceeds : MatrixStats → Option MatrixError) (st : LoopState) : ForInStep LoopState :=
  match st with
  | (slots, ps, pvs, kinds, stats, start, subs, stopped, failure) =>
    if (decide (start ≥ rows.size) || stopped) = true then .done st
    else
      let step := kernel context native columns rows values modes cap (budget stats.work) st
      if (step.status != 1 || decide (step.next ≤ start)) = true then
        .done (slots, ps, pvs, kinds, stats, start, subs, stopped, some .dimensions)
      else
        let stats := record context stats start step
        match exceeds stats with
        | some e => .done (slots, ps, pvs, kinds, stats, start, subs, stopped, some e)
        | none =>
          let b := install step (slots, ps, pvs)
          .yield (b.1, b.2.1, b.2.2, kinds ++ step.kinds, stats, step.next, subs + step.subs,
            cap.isSome && step.stop != 0 && decide (step.stop < rows.size), failure)

/-- The allowance checks of the call loop for matrix allowances `ml`. -/
def exceeds (ml : MatrixLimits) (stats : MatrixStats) : Option MatrixError :=
  if stats.work > ml.work then some (.exhausted .work)
  else if stats.outputEntries > ml.outputEntries then some (.exhausted .outputEntries)
  else if stats.packedBytes > ml.packedBytes then some (.exhausted .packedBytes)
  else none

/-- A loop over a list whose body is pure. -/
def runs {β : Type} (g : β → ForInStep β) : List Nat → β → β
  | [], b => b
  | _ :: xs, b => match g b with
    | .done b => b
    | .yield b => runs g xs b

theorem forIn_pure {β : Type} {B : Nat → β → Hex.Groebner.Computation (ForInStep β)}
    (g : β → ForInStep β) (hB : ∀ x b s, (B x b).run s = (.ok (g b), s)) (xs : List Nat) (b : β)
    (s : Workspace) : (forIn xs b B).run s = (.ok (runs g xs b), s) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    show (B x b >>= _).run s = _
    rw [run_bind, hB]
    dsimp only [runs]
    cases g b with
    | done b => rfl
    | yield b => exact ih b

section Canon
variable (context : Context) (native : Bool) (columns : Nat) (rows values : Array ByteArray)
  (modes : ByteArray) (cap : Option Nat)

/-- The call loop with every call budget `2^40` and no allowance checks. -/
def canon : LoopState → ForInStep LoopState :=
  call context native columns rows values modes cap (fun _ => 2 ^ 40) (fun _ => none)

/-- The call loop under matrix allowances `ml`. -/
def under (ml : MatrixLimits) : LoopState → ForInStep LoopState :=
  call context native columns rows values modes cap (fun w => min (2 ^ 40) (ml.work - w))
    (exceeds ml)

/-- The work, output entries and packed bytes of `a` are at most those of `b`. -/
def StatsLe (a b : MatrixStats) : Prop :=
  a.work ≤ b.work ∧ a.outputEntries ≤ b.outputEntries ∧ a.packedBytes ≤ b.packedBytes

theorem StatsLe.trans {a b c : MatrixStats} (h : StatsLe a b) (h' : StatsLe b c) : StatsLe a c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩

theorem StatsLe.refl (a : MatrixStats) : StatsLe a a := ⟨le_rfl, le_rfl, le_rfl⟩

theorem record_ge (stats : MatrixStats) (start : Nat) (st : Native.Signature.Step) :
    StatsLe stats (record context stats start st) := by
  unfold StatsLe record; dsimp only; omega

/-- The canonical loop only grows the statistics. -/
theorem canon_mono (xs : List Nat) (st : LoopState) :
    StatsLe st.2.2.2.2.1 (runs (canon context native columns rows values modes cap) xs st).2.2.2.2.1 := by
  induction xs generalizing st with
  | nil => exact StatsLe.refl _
  | cons x xs ih =>
    obtain ⟨sl, ps, pvs, ks, stats, q, sb, stp, fl⟩ := st
    simp only [runs, canon, call]
    generalize kernel context native columns rows values modes cap (2 ^ 40)
      (sl, ps, pvs, ks, stats, q, sb, stp, fl) = k
    split_ifs
    · exact StatsLe.refl _
    · exact StatsLe.refl _
    · dsimp only
      have := ih ((install k (sl, ps, pvs)).1, (install k (sl, ps, pvs)).2.1,
        (install k (sl, ps, pvs)).2.2, ks ++ k.kinds, record context stats q k, k.next, sb + k.subs,
        cap.isSome && k.stop != 0 && decide (k.stop < rows.size), fl)
      simp only [canon] at this
      exact (record_ge context stats q k).trans this

/-- Under matrix allowances above the final canonical statistics plus one call
budget, the call loop is the canonical one. -/
theorem under_eq (ml : MatrixLimits) (xs : List Nat) (st : LoopState)
    (hw : (runs (canon context native columns rows values modes cap) xs st).2.2.2.2.1.work + 2 ^ 40 ≤
      ml.work)
    (ho : (runs (canon context native columns rows values modes cap) xs st).2.2.2.2.1.outputEntries ≤
      ml.outputEntries)
    (hb : (runs (canon context native columns rows values modes cap) xs st).2.2.2.2.1.packedBytes ≤
      ml.packedBytes) :
    runs (under context native columns rows values modes cap ml) xs st =
      runs (canon context native columns rows values modes cap) xs st := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    have hm := canon_mono context native columns rows values modes cap (x :: xs) st
    obtain ⟨sl, ps, pvs, ks, stats, q, sb, stp, fl⟩ := st
    have hbud : min (2 ^ 40) (ml.work - stats.work) = 2 ^ 40 := by
      have := hm.1; dsimp only at this; omega
    simp only [runs, canon, under, call, hbud] at hw ho hb hm ⊢
    generalize kernel context native columns rows values modes cap (2 ^ 40)
      (sl, ps, pvs, ks, stats, q, sb, stp, fl) = k at hw ho hb hm ⊢
    split_ifs at hw ho hb hm ⊢ with h1 h2
    · rfl
    · rfl
    dsimp only at hw ho hb hm ⊢
    obtain ⟨r1, r2, r3⟩ := canon_mono context native columns rows values modes cap xs
      ((install k (sl, ps, pvs)).1, (install k (sl, ps, pvs)).2.1, (install k (sl, ps, pvs)).2.2,
        ks ++ k.kinds, record context stats q k, k.next, sb + k.subs,
        cap.isSome && k.stop != 0 && decide (k.stop < rows.size), fl)
    simp only [canon] at r1 r2 r3 ih
    have hn : exceeds ml (record context stats q k) = none := by
      unfold exceeds
      split_ifs <;> first | rfl | omega
    simp only [hn]
    simpa only [canon, under] using ih _ hw ho hb

end Canon

section Calls
open HexGroebnerTheory.Refines.Ordered Native

/-- A valid sparse row is a canonical packed row. -/
theorem canon_of_valid {field : PrimeField} {columns : Nat} {r : SparseRow}
    (h : Rows.RowValid field columns r) :
    Canon field.modulus.toNat (width field.modulus.toNat) columns r.columns r.coefficients := by
  obtain ⟨cs, vs⟩ := r
  have hw := width_bytes field
  have h1 := h.columns_size
  have h2 := h.coefficients_size
  simp only [SparseRow.size] at h1 h2
  change cs.size = 4 * (cs.size / 4) at h1
  change vs.size = cs.size / 4 * field.width.bytes at h2
  dsimp only
  refine ⟨by omega, by rw [h2, hw], fun k hk => ?_, fun k hk => ?_, fun k hk => ?_,
    fun i j hij hj => ?_⟩
  · rw [← column_eq cs vs]; exact h.column_lt k (by simp only [SparseRow.size]; omega)
  · rw [← coeff_eq]; exact h.coeff_pos k (by simp only [SparseRow.size]; omega)
  · rw [← coeff_eq]; exact h.coeff_lt k (by simp only [SparseRow.size]; omega)
  · rw [← column_eq cs vs, ← column_eq cs vs]
    exact h.increasing i j hij (by simp only [SparseRow.size]; omega)

/-- Installing the pivots of a successful call loads them. -/
theorem install_load {C : Call} {s : Signature.Step} (h : C.Spec s) (hcol : C.columns < 2 ^ 32) :
    C.Load s s.columns.size (install s (C.slots, C.pivots, C.pivotVs)).2.1
      (install s (C.slots, C.pivots, C.pivotVs)).2.2 (install s (C.slots, C.pivots, C.pivotVs)).1 := by
  suffices H : ∀ n i (b : ByteArray × Array ByteArray × Array ByteArray), s.columns.size - i = n →
      i ≤ s.columns.size → C.Load s i b.2.1 b.2.2 b.1 →
      C.Load s s.columns.size
        ((List.range' i (s.columns.size - i)).foldl (fun b i =>
          (Packed.set .u32 b.1 (Packed.read .u32 s.columns[i]! 0).toNat (b.2.1.size + 1).toUInt64,
            b.2.1.push s.columns[i]!, b.2.2.push s.values[i]!)) b).2.1
        ((List.range' i (s.columns.size - i)).foldl (fun b i =>
          (Packed.set .u32 b.1 (Packed.read .u32 s.columns[i]! 0).toNat (b.2.1.size + 1).toUInt64,
            b.2.1.push s.columns[i]!, b.2.2.push s.values[i]!)) b).2.2
        ((List.range' i (s.columns.size - i)).foldl (fun b i =>
          (Packed.set .u32 b.1 (Packed.read .u32 s.columns[i]! 0).toNat (b.2.1.size + 1).toUInt64,
            b.2.1.push s.columns[i]!, b.2.2.push s.values[i]!)) b).1 from
    H _ 0 _ rfl (Nat.zero_le _) (Call.load_start h)
  intro n
  induction n with
  | zero =>
    intro i b hn hi hl
    obtain rfl : i = s.columns.size := by omega
    simpa using hl
  | succ n ih =>
    intro i b hn hi hl
    have hi' : i < s.columns.size := by omega
    rw [show s.columns.size - i = (s.columns.size - (i + 1)) + 1 by omega, List.range'_succ,
      List.foldl_cons]
    refine ih (i + 1) _ (by omega) hi' ?_
    obtain ⟨sl, ps, pvs⟩ := b
    have hlt : ps.size < C.columns := hl.lt h hi'
    dsimp only
    rw [set_head (by omega)]
    exact Call.load_push h hl hi' hcol

/-- On admitted frames the kernel call is `stepCore`. -/
theorem kernel_eq (context : Context) (native : Bool) (columns : Nat) (rows values : Array ByteArray)
    (modes : ByteArray) (cap : Option Nat) (budget : Nat) (st : LoopState) :
    kernel context native columns rows values modes cap budget st =
      Signature.stepCore context.field.modulus columns rows values modes st.2.2.2.2.2.1 st.2.1
        st.2.2.1 st.1 budget (cap.elim (2 ^ 62) fun x => x - st.2.2.2.2.2.2.1) := by
  unfold kernel
  split
  · rename_i h
    have hadm := (Bool.and_eq_true _ _).mp h
    simp only [Native.Signature.step, Native.Signature.stepPortable, hadm.2, ite_true]
  · rfl

/-- The canonical call loop ends without failure, with the invariant of the
rows before its position and, unless it stopped, at the last row. -/
def Ends (C : Call) : LoopState → Prop
  | (sl, ps, pvs, ks, _, q, _, stopped, failure) =>
    failure = none ∧ Global C q ps pvs sl ks ∧ (stopped = false → q = C.rows.size)

/-- **The canonical call loop succeeds.** Over a prime field of odd
characteristic, on valid rows with modes at most 2, every call of `stepCore`
accepts its input and makes progress (`stepCore_total`), so the loop never
fails and, unless stopped, records every row. -/
theorem canon_ends (context : Context) (native : Bool) (M : SymbolicMatrix) (modes : ByteArray)
    (reducers : Array SparseRow) (cap : Option Nat) (hp3 : 3 ≤ context.field.modulus.toNat)
    (hcol : M.columns.size < 2 ^ 32) (hms : modes.size = reducers.size)
    (hmode : ∀ j < reducers.size, modes[j]! ≤ 2)
    (hrow : ∀ r ∈ reducers, Rows.RowValid context.field M.columns.size r) :
    ∀ (xs : List Nat) (st : LoopState), Outer (base context M modes reducers) xs.length st →
      Ends (base context M modes reducers)
        (runs (canon context native M.columns.size (reducers.map (·.columns))
          (reducers.map (·.coefficients)) modes cap) xs st) := by
  intro xs
  induction xs with
  | nil =>
    rintro ⟨sl, ps, pvs, ks, stats, q, sb, stp, fl⟩ ⟨hfl, hG, hprog⟩
    refine ⟨hfl, hG, fun hs => ?_⟩
    have := hG.le
    have := hprog hs
    simp only [List.length_nil, base, Array.size_map] at *
    omega
  | cons x xs ih =>
    rintro ⟨sl, ps, pvs, ks, stats, q, sb, stp, fl⟩ ⟨hfl, hG, hprog⟩
    simp only [runs, canon, call]
    rw [kernel_eq]
    dsimp only
    have hrows : (reducers.map (·.columns)).size = reducers.size := by simp
    have htot := stepCore_total context.field.modulus M.columns.size (reducers.map (·.columns))
      (reducers.map (·.coefficients)) modes q ps pvs sl (2 ^ 40) (cap.elim (2 ^ 62) fun x => x - sb)
      (fieldPrime context.field) hp3 context.field.bound hcol (by simp) (by simp [hms])
      (fun j hj => hmode j (by simpa using hj))
      (fun j hj => by
        have hj' : j < reducers.size := by simpa using hj
        rw [getElem!_pos _ j hj, getElem!_pos _ j (by simpa using hj'), Array.getElem_map,
          Array.getElem_map]
        exact canon_of_valid (hrow _ (Array.getElem_mem _)))
      hG.table hG.pivots
    split_ifs with h1 h2
    · refine ⟨hfl, hG, fun hs => ?_⟩
      have := hG.le
      simp only [hs, Bool.or_false, decide_eq_true_eq] at h1
      simp only [Array.size_map] at this h1 ⊢
      omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at h1
      obtain ⟨hst, hnext⟩ := htot (by simpa using h1.1)
      exact absurd h2 (by simp only [hst, bne_self_eq_false, Bool.false_or, decide_eq_true_eq]; omega)
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at h1
      obtain ⟨hst, hnext⟩ := htot (by simpa using h1.1)
      have hspec := step_spec context.field.modulus M.columns.size (reducers.map (·.columns))
        (reducers.map (·.coefficients)) modes q ps pvs sl (2 ^ 40)
        (cap.elim (2 ^ 62) fun x => x - sb) (fieldPrime context.field) hcol hG.span hst
      have hl := install_load hspec hcol
      refine ih _ ⟨hfl, global_step hG hspec hl, fun hs => ?_⟩
      have := hprog h1.2
      simp only [List.length_cons] at this ⊢
      omega

end Calls

/-- The matrix allowances are read before a computation whose run from any
fitting workspace returns `R₀` and leaves it unchanged. -/
private theorem limits_guard {β : Type} {f : Flags} {P : Workspace → Prop} {Q : β → Workspace → Prop}
    {K : Limits → LoopState → Hex.Groebner.Computation β}
    {F : Limits → MatrixLimits → Hex.Groebner.Computation LoopState}
    (cols : Nat) (shape : Array SparseRow) (entries inputBytes : Nat) (q : Need) (R₀ : LoopState)
    (hF : ∀ s L, P s → flags L = f → Fits L s q →
      (F L (Thresholds.limitsAt L cols shape entries inputBytes s)).run s = (.ok R₀, s))
    (hK : Stable f P (fun L => K L R₀) Q) :
    Stable f P (fun L => SymbolicMatrix.matrixLimits L cols shape entries inputBytes >>= fun ml =>
      F L ml >>= K L) Q :=
  Stable.guard (fun _ => q) (y := fun L => K L R₀) hK fun s L hs hL hfit => by
    rw [run_bind]
    show (F L (Thresholds.limitsAt L cols shape entries inputBytes s) >>= K L).run s = _
    rw [run_bind, hF s L hs hL hfit]

/-- The workspace after recording the statistics of a matrix call. -/
def recorded (stats : MatrixStats) (inputBytes rows targets : Nat) (s : Workspace) : Workspace :=
  { table := s.table, statistics := s.statistics.recordMatrix stats inputBytes rows targets,
    support := s.support }

/-- Recording the statistics of a matrix call. -/
theorem record_stable {f : Flags} {P : Workspace → Prop}
    (hP : ∀ s st, P s → P { s with statistics := st })
    (stats : MatrixStats) (inputBytes rows targets : Nat) :
    Stable f P (fun _ => ((MonadState.get : Hex.Groebner.Computation Workspace) >>= fun s =>
        set (recorded stats inputBytes rows targets s) : Hex.Groebner.Computation PUnit))
      (fun _ => P) :=
  Stable.modify
    (fun s => { s with statistics := s.statistics.recordMatrix stats inputBytes rows targets }) id
    (fun _ =>
      { work := stats.work, packedBytes := stats.packedBytes - inputBytes,
        matrixEntries := stats.inputEntries + stats.outputEntries, matrixRows := rows })
    (fun _ _ => rfl)
    (fun s _ => ⟨by simp [Statistics.recordMatrix], by simp [packedUsage, Statistics.recordMatrix]; omega,
      by simp [Statistics.recordMatrix], by simp [Statistics.recordMatrix],
      by simp [Statistics.recordMatrix]; omega, by simp [Statistics.recordMatrix]⟩)
    fun s h => hP s _ h

theorem forall₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, R a b
  | _, _, .nil => fun _ hb => absurd hb (List.not_mem_nil)
  | _, _, .cons h t => fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, h'⟩ := forall₂_mem t b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

open HexGroebnerTheory.Refines.Ordered in
/-- **Ordered elimination is stable** over a prime field of odd characteristic,
on canonical reducers over ordered columns covering their supports, with no
targets and one mode at most 2 per reducer. -/
theorem ordered_stable {context : Context} {f : Flags} (M : SymbolicMatrix) (modes : ByteArray)
    (keep : Nat → Nat → Bool → Bool) (cap : Option Nat) (hp3 : 3 ≤ context.field.modulus.toNat)
    (htg : M.targets = #[]) (hms : modes.size = M.reducers.size)
    (hmode : ∀ j < M.reducers.size, modes[j]! ≤ 2) {P : Workspace → Prop}
    (hP : ∀ s s', s'.table = s.table → s'.support = s.support → P s → P s') :
    Stable f (fun s => P s ∧ Solve.Ordered context s.table M.columns ∧
        (∀ r ∈ M.reducers, Canonical context s.table r.polynomial) ∧
        ∀ r ∈ M.reducers, ∀ id ∈ Support.ids r.polynomial.support, id ∈ M.columns)
      (fun L => SymbolicMatrix.ordered context L M modes keep cap) (fun _ s => P s) := by
  unfold SymbolicMatrix.ordered
  have hdim : (!M.targets.isEmpty || modes.size != M.reducers.size) = false := by
    simp [htg, hms]
  simp only [hdim, Bool.false_eq_true, ite_false]
  refine Stable.bind (Q := fun input s' => P s' ∧
      ((∀ r ∈ input.reducers, Rows.RowValid context.field M.columns.size r) ∧
        input.reducers.size = M.reducers.size ∧ M.columns.size < 2 ^ 32))
    ((translate_stable (f := f) (P := fun s => P s ∧ Solve.Ordered context s.table M.columns ∧
        (∀ r ∈ M.reducers, Canonical context s.table r.polynomial) ∧
        ∀ r ∈ M.reducers, ∀ id ∈ Support.ids r.polynomial.support, id ∈ M.columns)
      context M true).weaken (fun _ h => h) ?_) fun input => ?_
  · rintro input s' ⟨s₀, ⟨hp, hcol, hcan, hcov⟩, -, hb, -⟩
    obtain ⟨hfr, hcs, -, -, hrr, -⟩ := hb hcol.nodup hcov (by simp [htg])
    refine ⟨hP _ _ hfr.1 hfr.2 hp, fun r hr => ?_, by simpa using hrr.length_eq.symm, by omega⟩
    obtain ⟨x, hx, hxr⟩ := forall₂_mem hrr r (by simpa using hr)
    exact hxr.valid hcol (hcan x (by simpa using hx))
  refine Grow.assume fun ⟨hval, hsz, hcol32⟩ => ?_
  obtain ⟨R₀, hR₀⟩ : ∃ R, R = runs (canon context f.nativeRows M.columns.size
      (input.reducers.map (·.columns)) (input.reducers.map (·.coefficients)) modes cap)
      (List.range' 0 ((input.reducers.map (·.columns)).size + 1))
      ({ data := Array.replicate (4 * M.columns.size) 0 }, #[], #[], ∅,
        { inputEntries := input.entries, packedBytes := input.inputBytes }, 0, 0, false, none) :=
    ⟨_, rfl⟩
  refine limits_guard M.columns.size input.reducers input.entries input.inputBytes
    { work := R₀.2.2.2.2.1.work + 2 ^ 40,
      packedBytes := R₀.2.2.2.2.1.packedBytes - input.inputBytes,
      matrixEntries := R₀.2.2.2.2.1.outputEntries + input.entries } R₀ ?_ ?_
  · intro s L hs hL hfit
    have hn : L.nativeRows = f.nativeRows := by rw [← hL]; rfl
    have hr : ∀ n, List.range' [:n].start [:n].size [:n].step = List.range' 0 n := by
      intro n; simp [Std.Legacy.Range.size]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', hr,
      forIn_pure (under context L.nativeRows M.columns.size (input.reducers.map (·.columns))
        (input.reducers.map (·.coefficients)) modes cap
        (Thresholds.limitsAt L M.columns.size input.reducers input.entries input.inputBytes s)) ?hB]
    case hB =>
      intro x b s'
      generalize hml : Thresholds.limitsAt L M.columns.size input.reducers input.entries
        input.inputBytes s = ml
      generalize hk : (if (L.nativeRows && Native.Signature.admitted M.columns.size
          (Array.map (fun x => x.columns) input.reducers).size b.2.1.size) = true then
          Native.Signature.step context.field.modulus M.columns.size
            (Array.map (fun x => x.columns) input.reducers)
            (Array.map (fun x => x.coefficients) input.reducers) modes b.2.2.2.2.2.1 b.2.1
            b.2.2.1 b.1 (min (2 ^ 40) (ml.work - b.2.2.2.2.1.work))
            (cap.elim (2 ^ 62) fun x => x - b.2.2.2.2.2.2.1)
        else Native.Signature.stepCore context.field.modulus M.columns.size
            (Array.map (fun x => x.columns) input.reducers)
            (Array.map (fun x => x.coefficients) input.reducers) modes b.2.2.2.2.2.1 b.2.1
            b.2.2.1 b.1 (min (2 ^ 40) (ml.work - b.2.2.2.2.1.work))
            (cap.elim (2 ^ 62) fun x => x - b.2.2.2.2.2.2.1)) = k
      have hk' : kernel context L.nativeRows M.columns.size (input.reducers.map (·.columns))
          (input.reducers.map (·.coefficients)) modes cap (min (2 ^ 40) (ml.work - b.2.2.2.2.1.work))
          b = k := hk
      obtain ⟨sl, ps, pvs, ks, st, q, sb, stp, fl⟩ := b
      unfold under call
      dsimp only at hk' ⊢
      rw [hk']
      dsimp only [record, exceeds]
      split_ifs
      all_goals first
        | rfl
        | (simp only [Std.Legacy.Range.forIn_eq_forIn_range', hr, List.forIn_pure_yield_eq_foldl,
            run_bind]
           rfl)
    have h1 : s.statistics.work + (R₀.2.2.2.2.1.work + 2 ^ 40) ≤ L.work := hfit.work
    have h2 : s.statistics.allocatedBytes + s.table.bytes +
        (R₀.2.2.2.2.1.packedBytes - input.inputBytes) ≤ L.packedBytes := hfit.packedBytes
    have h3 : s.statistics.matrixEntries + (R₀.2.2.2.2.1.outputEntries + input.entries) ≤
        L.matrixEntries := hfit.matrixEntries
    have e1 : (Thresholds.limitsAt L M.columns.size input.reducers input.entries input.inputBytes
        s).work = L.work - s.statistics.work := rfl
    have e2 : (Thresholds.limitsAt L M.columns.size input.reducers input.entries input.inputBytes
        s).outputEntries = L.matrixEntries - s.statistics.matrixEntries - input.entries := rfl
    have e3 : (Thresholds.limitsAt L M.columns.size input.reducers input.entries input.inputBytes
        s).packedBytes = L.packedBytes - s.statistics.allocatedBytes - s.table.bytes +
          input.inputBytes := rfl
    have g1 : R₀.2.2.2.2.1.work + 2 ^ 40 ≤ (Thresholds.limitsAt L M.columns.size input.reducers
        input.entries input.inputBytes s).work := by
      rw [e1]; generalize (2 : Nat) ^ 40 = W at h1 ⊢; omega
    have g2 : R₀.2.2.2.2.1.outputEntries ≤ (Thresholds.limitsAt L M.columns.size input.reducers
        input.entries input.inputBytes s).outputEntries := by rw [e2]; omega
    have g3 : R₀.2.2.2.2.1.packedBytes ≤ (Thresholds.limitsAt L M.columns.size input.reducers
        input.entries input.inputBytes s).packedBytes := by rw [e3]; omega
    rw [hR₀] at g1 g2 g3
    rw [hn, under_eq _ _ _ _ _ _ _ _ _ _ g1 g2 g3, ← hR₀]
  · have hE := canon_ends context f.nativeRows M modes input.reducers cap hp3 hcol32
      (hms.trans hsz.symm) (fun j hj => hmode j (hsz ▸ hj)) hval
      (List.range' 0 ((input.reducers.map (·.columns)).size + 1))
      ({ data := Array.replicate (4 * M.columns.size) 0 }, #[], #[], ∅,
        { inputEntries := input.entries, packedBytes := input.inputBytes }, 0, 0, false, none)
      ⟨rfl, global_start _ rfl, fun _ => by simp⟩
    rw [← hR₀] at hE
    clear hR₀
    obtain ⟨sl, ps, pvs, ks, st, q, sb, stp, fl⟩ := R₀
    obtain ⟨rfl, hG, hq⟩ := hE
    dsimp only
    refine Stable.congr (y := fun L => ((MonadState.get : Hex.Groebner.Computation Workspace) >>=
        fun s => set (recorded st input.inputBytes input.reducers.size 0 s) :
          Hex.Groebner.Computation PUnit) >>= fun _ =>
        if stp = true then Pure.pure (none, sb) else do
          spend L ks.size
          let __s ← forIn [:ks.size] ((#[] : Array (Nat × Nat × Option Hex.Groebner.Polynomial)), 0)
            fun r __s =>
              if (ks[r]! != Native.Signature.installedKind &&
                  ks[r]! != Native.Signature.reducedKind) = true then
                Pure.pure (ForInStep.yield (__s.1, __s.2))
              else
                match M.columns[(Packed.read Width.u32 ps[__s.2]! 0).toNat]? with
                | some lead =>
                  if keep r lead (ks[r]! == Native.Signature.reducedKind) = true then do
                    let __do_lift ← SymbolicMatrix.decode context L M.columns
                      { columns := ps[__s.2]!, coefficients := pvs[__s.2]! } 1 r
                    let p ← Pure.pure (some __do_lift.polynomial)
                    Pure.pure (ForInStep.yield (__s.1.push (r, lead, p), __s.2 + 1))
                  else do
                    let p ← Pure.pure none
                    Pure.pure (ForInStep.yield (__s.1.push (r, lead, p), __s.2 + 1))
                | _ => do
                  throw (ComputeError.matrix MatrixError.dimensions)
                  Pure.pure (ForInStep.yield (__s.1, __s.2 + 1))
          Pure.pure (some __s.1, sb)) ?_ fun L _ => rfl
    refine Stable.bind (record_stable (fun s st h => hP s _ rfl rfl h) _ _ _ _) fun _ => ?_
    refine Stable.ite (fun _ => Stable.pure _ fun _ h => h) fun hst => ?_
    have hqs : q = input.reducers.size := by
      have := hq (by simpa using hst); simpa [base] using this
    refine Stable.bind (Q := fun _ s => P s) (Stable.spend _ fun s h => hP s _ rfl rfl h)
      fun _ => ?_
    refine Stable.bind (Q := fun _ s => P s) ((Stable.forIn_range (init := (#[], 0))
      (Nat.zero_le _) (fun r (acc : Array (Nat × Nat × Option Hex.Groebner.Polynomial) × Nat) w =>
        P w ∧ acc.2 = rank ks r) (fun _ w => P w) (fun r _ hr acc => ?_)
        fun _ _ h => h.1).weaken (fun _ h => ⟨h, rfl⟩) fun _ _ h => h)
      fun _ => Stable.pure _ fun _ h => h
    obtain ⟨out, piv⟩ := acc
    refine Grow.assume fun (hpiv : piv = rank ks r) => ?_
    subst hpiv
    have hrq : r < q := by rw [← hG.size]; exact hr
    rw [cond_eq]
    by_cases hp : isPivot ks[r]! = true
    · have hP' := hG.pivot r hrq hp
      have hc : col ps[rank ks r]! 0 < M.columns.size := hP'.canon.col_lt 0 hP'.pos
      simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [head_get hc]
      dsimp only
      have hrank : rank ks (r + 1) = rank ks r + 1 := rank_succ_pivot hp
      refine Stable.ite (fun _ => ?_) fun _ => Stable.bind (Stable.pure _ fun _ h => h)
        fun _ => Stable.pure _ fun _ h => ⟨h, hrank.symm⟩
      exact Stable.bind (decode_stable context f M.columns _ 1 r true hP) fun _ =>
        Stable.bind (Stable.pure _ fun _ h => h) fun _ => Stable.pure _ fun _ h => ⟨h, hrank.symm⟩
    · simp only [Bool.not_eq_true] at hp
      simp only [hp, Bool.not_false, ite_true]
      exact Stable.pure _ fun _ h => ⟨h, by simp [rank, hp]⟩

end HexGroebnerTheory.Refines.Settle.Ordered