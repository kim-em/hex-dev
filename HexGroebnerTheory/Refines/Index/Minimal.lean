/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Reducer
import all HexGroebner.Monomial
import all HexGroebner.Native
public import HexGroebnerTheory.Refines.Index.Basic
public import Std.Do
meta import Std.Tactic.Do

public section

/-! Correctness of `Computation.minimal` on a basis.

On success the result is a subsequence of the basis (`minimal_spec`); every
basis element has a retained element whose leading monomial divides its own;
retained leading monomials are pairwise incomparable for divisibility, hence
pairwise distinct (`minimal_distinct`). `minimal` changes only the work counter
(`minimal_charges`). Elements are compared through the identifier
`monomial 0`, which a zero polynomial also reads (as identifier `0`), so the
statements assume every element has a valid leading identifier; for an
all-nonzero basis this is `Leads` (`valid_of_nonzero`).

The divisibility test is exact on a coherent table (`divides_iff`). -/

namespace HexGroebnerTheory.Refines.Index
open Hex.Groebner Hex.Groebner.Computation
open Hex.Groebner.Native.Leads (redundantPortable)

private def scan {α : Type} [Inhabited α] (table : MonomialTable) (basis : Array α) (leads : Array Nat)
    (charge maxWork start : Nat) : Except ComputeError (Array α) × Nat := Id.run do
  let mut work := start
  let mut minimal := #[]
  for i in [:basis.size] do
    match redundantPortable table leads i charge maxWork 0 work with
    | (none, charged) => return (.error (.exhausted .work), charged)
    | (some found, charged) =>
      work := charged
      if !found then minimal := minimal.push basis[i]!
  return (.ok minimal,work)

private theorem run_minimal {α : Type} [Inhabited α] (context : Context) (limits : Limits)
    (basis : Array α) (polynomial : α → Polynomial) (s : Workspace) :
    (minimal context limits basis polynomial).run s =
      let charge := context.variables+1
      let affordable := (limits.work - s.statistics.work) / charge
      if affordable < basis.size then
        (.error (.exhausted .work), { s with statistics.work := s.statistics.work + affordable * charge })
      else
        let r := scan s.table basis (basis.map fun g => (polynomial g).monomial 0) charge limits.work s.statistics.work
        (r.1, { s with statistics.work := r.2 }) := by
  rfl


private theorem or_shift {x k : Nat} (hx : x < 2 ^ k) (y : Nat) : x ||| y <<< k = x + y * 2 ^ k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]; omega

private theorem byte_lt (b : UInt8) : b.toNat < 256 := b.toNat_lt

/-- A packed scalar read is the little-endian byte read at its byte offset. -/
private theorem read_toNat (w : Width) (d : ByteArray) (i : Nat) :
    (Packed.read w d i).toNat = Native.read d w.bytes (i * w.bytes) := by
  have h0 := byte_lt d[i * w.bytes]!
  have h1 := byte_lt d[i * w.bytes + 1]!
  have h2 := byte_lt d[i * w.bytes + 2]!
  have h3 := byte_lt d[i * w.bytes + 3]!
  cases w <;> simp only [Packed.read, Native.read, Width.bytes, UInt64.toNat_or,
    UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64] at * <;> norm_num
  · rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), or_shift (k := 8) (by omega)]; omega
  · simp only [show i * 4 + 1 + 1 = i * 4 + 2 by omega,
      show i * 4 + 1 + 1 + 1 = i * 4 + 3 by omega]
    rw [Nat.mod_eq_of_lt (a := _ <<< 8) (by rw [Nat.shiftLeft_eq]; omega),
      Nat.mod_eq_of_lt (a := _ <<< 16) (by rw [Nat.shiftLeft_eq]; omega),
      Nat.mod_eq_of_lt (a := _ <<< 24) (by rw [Nat.shiftLeft_eq]; omega),
      or_shift (k := 8) (by omega), or_shift (k := 16) (by omega), or_shift (k := 24) (by omega)]
    omega

private theorem mem_range (n i : Nat) : i ∈ [:n].toList ↔ i < n := by
  simp [Std.Legacy.Range.toList, List.mem_range']

set_option linter.deprecated.syntax false in
open Std.Do in
private theorem compare_spec (w : UInt8) (arity l r : Nat) (arena : ByteArray) :
    Triple (m := Id) (Native.Monomial.comparePortable 2 w arity l r arena) ⌜True⌝
      (PostCond.noThrow fun code => ⌜code = 3 ∨ (code = 1 ∧ ∀ i < arity,
        Native.read arena w.toNat ((l*arity+i)*w.toNat) ≤ Native.read arena w.toNat ((r*arity+i)*w.toNat)) ∨
        (code = 0 ∧ ¬ ∀ i < arity,
        Native.read arena w.toNat ((l*arity+i)*w.toNat) ≤ Native.read arena w.toNat ((r*arity+i)*w.toNat))⌝) := by
  unfold Native.Monomial.comparePortable
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun code _ => ⌜code = 0 ∧ ¬ ∀ i < arity,
        Native.read arena w.toNat ((l*arity+i)*w.toNat) ≤ Native.read arena w.toNat ((r*arity+i)*w.toNat)⌝)
      (onContinue := fun cursor _ => ⌜∀ i ∈ cursor.prefix,
        Native.read arena w.toNat ((l*arity+i)*w.toNat) ≤ Native.read arena w.toNat ((r*arity+i)*w.toNat)⌝)
  all_goals simp_all
  · rename_i _ cur _ _ _ _ _ hl hlt _
    exact ⟨cur, (mem_range _ _).mp (by rw [hl]; simp), hlt⟩
  · rename_i hcur hinv
    rintro i (hi | rfl)
    · exact hinv.2 i hi
    · exact hcur
  · rename_i hinv
    intro i hi
    exact hinv i ((mem_range _ _).mpr hi)

private theorem native_divides (w : UInt8) (arity a b : Nat) (arena : ByteArray) (res : Bool)
    (h : Native.Monomial.divides w arity a b arena = some res) :
    res = true ↔ ∀ i < arity,
      Native.read arena w.toNat ((a*arity+i)*w.toNat) ≤ Native.read arena w.toNat ((b*arity+i)*w.toNat) := by
  simp only [Native.Monomial.divides, Native.Monomial.compareCode_eq] at h
  have spec := compare_spec w arity a b arena True.intro
  simp only [Std.Do.PostCond.noThrow] at spec
  generalize Native.Monomial.comparePortable 2 w arity a b arena = code at h spec
  split at h
  · cases h
    rcases spec with h3 | ⟨h1, hP⟩ | ⟨h0, hP⟩
    · subst h3; contradiction
    · subst h1; simpa using hP
    · subst h0; simpa using hP
  · cases h

private theorem bytes_toNat (w : Width) : w.bytes.toUInt8.toNat = w.bytes := by
  cases w <;> rfl

set_option linter.deprecated.syntax false in
open Std.Do in
private theorem divides_spec (T : MonomialTable) (a b : Nat) (ha : a < T.count) (hb : b < T.count)
    (hfilter : (∀ i < T.arity, (T.exponent a i).toNat ≤ (T.exponent b i).toNat) →
      ¬ (T.degree a > T.degree b || T.mask a &&& T.mask b != T.mask a) = true) :
    Triple (m := Id) (T.divides a b) ⌜True⌝
      (PostCond.noThrow fun r => ⌜r = true ↔
        ∀ i < T.arity, (T.exponent a i).toNat ≤ (T.exponent b i).toNat⌝) := by
  have hread : ∀ id i, Native.read T.exponents (T.width.bytes % 256)
      ((id * T.arity + i) * (T.width.bytes % 256)) = (T.exponent id i).toNat := by
    intro id i
    have : T.width.bytes % 256 = T.width.bytes := by cases T.width <;> rfl
    rw [this, MonomialTable.exponent, read_toNat]
  unfold MonomialTable.divides
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜r = false ∧ ¬ ∀ i < T.arity,
        (T.exponent a i).toNat ≤ (T.exponent b i).toNat⌝)
      (onContinue := fun cursor _ => ⌜∀ i ∈ cursor.prefix,
        (T.exponent a i).toNat ≤ (T.exponent b i).toNat⌝)
  all_goals simp_all
  · omega
  · rename_i h
    have := native_divides _ _ _ _ _ _ h
    simpa [hread] using this
  · rename_i _ _ cur _ _ _ _ _ hl hlt _
    exact ⟨cur, (mem_range _ _).mp (by rw [hl]; simp), UInt64.lt_iff_toNat_lt.mp hlt⟩
  · rename_i hcur hinv
    rintro i (hi | rfl)
    · exact hinv.2 i hi
    · exact UInt64.le_iff_toNat_le.mp hcur
  · rename_i hinv
    intro i hi
    exact hinv i ((mem_range _ _).mpr hi)

/-- Exact divisibility of arena monomials in a coherent table: the cached
degree and mask filters, the native comparison and the portable loop all agree
with coordinatewise comparison of exponent vectors. -/
theorem divides_iff {T : MonomialTable} {n : Nat} (hT : Coherent T n) {a b : Nat}
    (ha : a < T.count) (hb : b < T.count) :
    T.divides a b = true ↔ mono T n a ≤ mono T n b := by
  have spec := divides_spec T a b ha hb (by
    intro h
    have hle : mono T n a ≤ mono T n b := (mono_le_iff T n a b).mpr (hT.arity ▸ h)
    simp [degree_le hT ha hb hle, mask_sub hT ha hb hle]) True.intro
  simp only [Std.Do.PostCond.noThrow] at spec
  change (T.divides a b = true ↔ _) at spec
  rw [spec, mono_le_iff, hT.arity]

/-- `leads[i]` has a divisor at some position `k ≥ j` other than `i` that is an
earlier or proper divisor. -/
private def Dominated (table : MonomialTable) (leads : Array Nat) (i j : Nat) : Prop :=
  ∃ k, j ≤ k ∧ k < leads.size ∧ k ≠ i ∧ table.divides leads[k]! leads[i]! = true ∧
    (leads[k]! ≠ leads[i]! ∨ k < i)

private theorem redundant_spec (table : MonomialTable) (leads : Array Nat) (i charge maxWork j work : Nat) :
    work ≤ (redundantPortable table leads i charge maxWork j work).2 ∧
      ∀ b, (redundantPortable table leads i charge maxWork j work).1 = some b →
        (b = true ↔ Dominated table leads i j) := by
  fun_induction redundantPortable table leads i charge maxWork j work with
  | case1 => simp
  | case2 j work hj next hnext other leading h =>
    refine ⟨Nat.le_add_right _ _, fun b hb => ?_⟩
    cases hb
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨fun _ => ⟨j, Nat.le_refl _, hj, h.1.1, h.1.2, h.2⟩, fun _ => rfl⟩
  | case3 j work hj next hnext other leading h ih =>
    refine ⟨Nat.le_trans (Nat.le_add_right _ _) ih.1, fun b hb => (ih.2 b hb).trans ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq] at h
    constructor
    · rintro ⟨k, hk, rest⟩
      exact ⟨k, by omega, rest⟩
    · rintro ⟨k, hk, hks, hki, hdiv, hor⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hk
      · exact absurd ⟨⟨hki, hdiv⟩, hor⟩ h
      · exact ⟨k, hk, hks, hki, hdiv, hor⟩
  | case4 j work hj =>
    refine ⟨Nat.le_refl _, fun b hb => ?_⟩
    cases hb
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨k, hk, hks, _⟩
    omega

set_option linter.deprecated.syntax false in
open Std.Do in
private theorem scan_triple {α : Type} [Inhabited α] (table : MonomialTable) (basis : Array α)
    (leads : Array Nat) (charge maxWork start : Nat) :
    Triple (m := Id) (scan table basis leads charge maxWork start) ⌜True⌝
      (PostCond.noThrow fun r => ⌜start ≤ r.2 ∧ ∀ out, r.1 = .ok out → ∃ L : List Nat,
        L.Sublist [:basis.size].toList ∧ (∀ i, i ∈ L ↔ i < basis.size ∧ ¬ Dominated table leads i 0) ∧
        out.toList = L.map (fun i => basis[i]!)⌝) := by
  unfold scan
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜start ≤ r.2 ∧ r.1 = .error (.exhausted .work)⌝)
      (onContinue := fun cursor st => ⌜start ≤ st.1 ∧ ∃ L : List Nat,
        L.Sublist cursor.prefix ∧ (∀ i, i ∈ L ↔ i ∈ cursor.prefix ∧ ¬ Dominated table leads i 0) ∧
        st.2.toList = L.map (fun i => basis[i]!)⌝)
  all_goals simp_all
  · rename_i cur _ _ st charged hr hinv
    have := (redundant_spec table leads cur charge maxWork 0 st.2.1).1
    rw [hr] at this
    exact Nat.le_trans hinv.2.1 this
  · rename_i cur _ _ st _ charged hr _ hinv
    have spec := redundant_spec table leads cur charge maxWork 0 st.2.1
    rw [hr] at spec
    obtain ⟨_, hw, L, hsub, hmem, hout⟩ := hinv
    refine ⟨Nat.le_trans hw spec.1, L ++ [cur], hsub.append (List.Sublist.refl _), ?_, by simp [hout]⟩
    have hcur : ¬ Dominated table leads cur 0 := by
      intro hd
      exact Bool.false_ne_true ((spec.2 false rfl).mpr hd)
    intro i
    simp only [List.mem_append, List.mem_singleton, hmem]
    constructor
    · rintro (h | rfl)
      · exact ⟨Or.inl h.1, h.2⟩
      · exact ⟨Or.inr rfl, hcur⟩
    · rintro ⟨h | rfl, hd⟩
      · exact Or.inl ⟨h, hd⟩
      · exact Or.inr rfl
  · rename_i cur _ _ st _ charged hr _ hinv
    have spec := redundant_spec table leads cur charge maxWork 0 st.2.1
    rw [hr] at spec
    obtain ⟨_, hw, L, hsub, hmem, hout⟩ := hinv
    refine ⟨Nat.le_trans hw spec.1, L, hsub.trans (List.sublist_append_left _ _), ?_, hout⟩
    have hcur : Dominated table leads cur 0 := (spec.2 true rfl).mp rfl
    intro i
    rw [hmem]
    constructor
    · rintro ⟨h, hd⟩
      exact ⟨Or.inl h, hd⟩
    · rintro ⟨h | rfl, hd⟩
      · exact ⟨h, hd⟩
      · exact absurd hcur hd
  · rename_i hinv
    obtain ⟨_, L, hsub, hmem, hout⟩ := hinv
    exact ⟨L, hsub, fun i => by rw [hmem, mem_range], hout⟩

private theorem scan_spec {α : Type} [Inhabited α] (table : MonomialTable) (basis : Array α)
    (leads : Array Nat) (charge maxWork start : Nat) :
    start ≤ (scan table basis leads charge maxWork start).2 ∧
      ∀ out, (scan table basis leads charge maxWork start).1 = .ok out → ∃ L : List Nat,
        L.Sublist [:basis.size].toList ∧
        (∀ i, i ∈ L ↔ i < basis.size ∧ ¬ Dominated table leads i 0) ∧
        out.toList = L.map (fun i => basis[i]!) :=
  scan_triple table basis leads charge maxWork start True.intro

private theorem map_range {α : Type} [Inhabited α] (basis : Array α) :
    [:basis.size].toList.map (fun i => basis[i]!) = basis.toList := by
  apply List.ext_getElem
  · simp [Std.Legacy.Range.toList]
  · intro j h1 h2
    simp [Std.Legacy.Range.toList] at h1 ⊢
    rw [getElem!_pos basis j (by simpa using h2)]

/-- `minimal` changes only the work counter, on success and on exhaustion. -/
theorem minimal_charges {α : Type} [Inhabited α] (context : Context) (limits : Limits)
    (basis : Array α) (polynomial : α → Polynomial) (s : Workspace) :
    Charges s ((minimal context limits basis polynomial).run s).2 := by
  rw [run_minimal]
  dsimp only
  split
  · exact ⟨rfl, rfl, Nat.le_add_right _ _, Nat.le_refl _, rfl⟩
  · exact ⟨rfl, rfl, (scan_spec _ _ _ _ _ _).1, Nat.le_refl _, rfl⟩

variable {T : MonomialTable} {n : Nat}

private theorem mono_ne (hT : Coherent T n) {a b : Nat} (ha : a < T.count) (hb : b < T.count)
    (hab : a ≠ b) : mono T n a ≠ mono T n b := by
  intro h
  exact hab (hT.injective a ha b hb (HexMvPolyTheory.monoEquiv.injective h))

private theorem degree_lt (hT : Coherent T n) {a b : Nat} (ha : a < T.count) (hb : b < T.count)
    (hle : mono T n a ≤ mono T n b) (hne : mono T n a ≠ mono T n b) : T.degree a < T.degree b := by
  rw [hT.degree a ha, hT.degree b hb]
  have hc := (mono_le_iff T n a b).mp hle
  apply Finset.sum_lt_sum
  · intro i _
    simpa [Fin.getElem_fin, getElem_vec T n _ i.val i.isLt] using hc i.val i.isLt
  · by_contra hall
    simp only [not_exists, not_and, not_lt] at hall
    apply hne
    apply mono_eq_of
    intro i hi
    have := hall ⟨i, hi⟩ (Finset.mem_univ _)
    simp only [Fin.getElem_fin, getElem_vec T n _ i hi] at this
    exact Nat.le_antisymm (hc i hi) this

/-- The basis subsequence retained by `minimal`: every element has a retained
element whose leading monomial divides its own, and retained leading
monomials are pairwise incomparable for divisibility. Elements are compared
by the identifier `monomial 0`, so every element (zero or not) must have a
valid leading identifier; for nonzero bases this is `Leads`. -/
theorem minimal_spec (context : Context) (limits : Limits) (basis : Array BasisElement)
    (s s' : Workspace) (out : Array BasisElement)
    (hT : Coherent s.table context.variables)
    (hleads : ∀ r < basis.size, lead basis r < s.table.count)
    (h : (minimal context limits basis (·.polynomial)).run s = (.ok out, s')) :
    out.toList.Sublist basis.toList ∧
    (∀ g ∈ basis, ∃ m ∈ out, mono s.table context.variables (m.polynomial.monomial 0) ≤
      mono s.table context.variables (g.polynomial.monomial 0)) ∧
    out.toList.Pairwise (fun a b =>
      ¬ mono s.table context.variables (a.polynomial.monomial 0) ≤
          mono s.table context.variables (b.polynomial.monomial 0) ∧
      ¬ mono s.table context.variables (b.polynomial.monomial 0) ≤
          mono s.table context.variables (a.polynomial.monomial 0)) := by
  set T := s.table
  set n := context.variables
  rw [run_minimal] at h
  dsimp only at h
  split at h
  · cases h
  set leads := basis.map fun g => g.polynomial.monomial 0
  obtain ⟨_, hscan⟩ := scan_spec T basis leads (n+1) limits.work s.statistics.work
  have hout := congrArg Prod.fst h
  simp only at hout
  obtain ⟨L, hsub, hmem, hlist⟩ := hscan out hout
  have hlead : ∀ k < basis.size, leads[k]! = lead basis k := by
    intro k hk
    simp [leads, lead, hk]
  have hdom : ∀ i < basis.size, Dominated T leads i 0 ↔ ∃ k < basis.size, k ≠ i ∧
      mono T n (lead basis k) ≤ mono T n (lead basis i) ∧ (lead basis k ≠ lead basis i ∨ k < i) := by
    intro i hi
    have hsize : leads.size = basis.size := by simp [leads]
    simp only [Dominated, hsize]
    constructor
    · rintro ⟨k, _, hk, hki, hdiv, hor⟩
      rw [hlead k hk, hlead i hi, divides_iff hT (hleads k hk) (hleads i hi)] at hdiv
      rw [hlead k hk, hlead i hi] at hor
      exact ⟨k, hk, hki, hdiv, hor⟩
    · rintro ⟨k, hk, hki, hdiv, hor⟩
      refine ⟨k, Nat.zero_le _, hk, hki, ?_⟩
      rw [hlead k hk, hlead i hi, divides_iff hT (hleads k hk) (hleads i hi)]
      exact ⟨hdiv, hor⟩
  have helem : ∀ i, (basis[i]!).polynomial.monomial 0 = lead basis i := fun _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hlist, ← map_range]
    exact hsub.map _
  · -- descent on degree, then position
    have descent : ∀ m i, i < basis.size → T.degree (lead basis i) * basis.size + i = m →
        ∃ k ∈ L, mono T n (lead basis k) ≤ mono T n (lead basis i) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro i hi hm
        by_cases hd : Dominated T leads i 0
        · obtain ⟨k, hk, hki, hle, hor⟩ := (hdom i hi).mp hd
          have hlt : T.degree (lead basis k) * basis.size + k < m := by
            subst hm
            rcases hor with hne | hki'
            · have := degree_lt hT (hleads k hk) (hleads i hi) hle
                (mono_ne hT (hleads k hk) (hleads i hi) hne)
              have := Nat.mul_le_mul_right basis.size this
              rw [Nat.succ_mul] at this
              omega
            · have := degree_le hT (hleads k hk) (hleads i hi) hle
              have := Nat.mul_le_mul_right basis.size this
              omega
          obtain ⟨k', hk', hle'⟩ := ih _ hlt k hk rfl
          exact ⟨k', hk', le_trans hle' hle⟩
        · exact ⟨i, (hmem i).mpr ⟨hi, hd⟩, le_refl _⟩
    intro g hg
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hg
    obtain ⟨k, hk, hle⟩ := descent _ i hi rfl
    refine ⟨basis[k]!, ?_, ?_⟩
    · rw [← Array.mem_toList_iff, hlist]
      exact List.mem_map_of_mem hk
    · rw [helem]
      have : (basis[i]).polynomial.monomial 0 = lead basis i := by
        simp [lead, getElem!_pos basis i hi]
      rw [this]
      exact hle
  · rw [hlist, List.pairwise_map]
    have hsorted : L.Pairwise (· < ·) := by
      have : [:basis.size].toList.Pairwise (· < ·) := by
        simp only [Std.Legacy.Range.toList]
        exact List.pairwise_lt_range'
      exact this.sublist hsub
    refine hsorted.imp_of_mem ?_
    intro i k hi hk hik
    obtain ⟨hi', hdi⟩ := (hmem i).mp hi
    obtain ⟨hk', hdk⟩ := (hmem k).mp hk
    simp only [helem]
    have first : ¬ mono T n (lead basis i) ≤ mono T n (lead basis k) := fun hle =>
      hdk ((hdom k hk').mpr ⟨i, hi', by omega, hle, Or.inr hik⟩)
    refine ⟨first, fun hle => ?_⟩
    by_cases heq : lead basis k = lead basis i
    · exact first (heq ▸ le_refl _)
    · exact hdi ((hdom i hi').mpr ⟨k, hk', by omega, hle, Or.inl heq⟩)

/-- Retained leading monomials of `minimal` are pairwise distinct. -/
theorem minimal_distinct (context : Context) (limits : Limits) (basis : Array BasisElement)
    (s s' : Workspace) (out : Array BasisElement)
    (hT : Coherent s.table context.variables)
    (hleads : ∀ r < basis.size, lead basis r < s.table.count)
    (h : (minimal context limits basis (·.polynomial)).run s = (.ok out, s')) :
    out.toList.Pairwise (fun a b => mono s.table context.variables (a.polynomial.monomial 0) ≠
      mono s.table context.variables (b.polynomial.monomial 0)) :=
  (minimal_spec context limits basis s s' out hT hleads h).2.2.imp
    fun {_ _} hab heq => hab.1 (le_of_eq heq)

/-- In an all-nonzero basis, `Leads` gives every element a valid leading identifier. -/
theorem valid_of_nonzero {T : MonomialTable} {basis : Array BasisElement} (hL : Leads T basis)
    (hz : ∀ r < basis.size, basis[r]!.polynomial.size ≠ 0) :
    ∀ r < basis.size, lead basis r < T.count :=
  fun r hr => hL r ⟨hr, hz r hr⟩

/-- `minimal` on an all-nonzero basis with valid leading identifiers, the F4
setting: a subsequence of the basis whose leading monomials divide every basis
leading monomial and are pairwise incomparable for divisibility. -/
theorem minimal_nonzero (context : Context) (limits : Limits) (basis : Array BasisElement)
    (s s' : Workspace) (out : Array BasisElement)
    (hT : Coherent s.table context.variables) (hL : Leads s.table basis)
    (hz : ∀ r < basis.size, Nonzero basis r)
    (h : (minimal context limits basis (·.polynomial)).run s = (.ok out, s')) :
    out.toList.Sublist basis.toList ∧
    (∀ g ∈ basis, ∃ m ∈ out, mono s.table context.variables (m.polynomial.monomial 0) ≤
      mono s.table context.variables (g.polynomial.monomial 0)) ∧
    out.toList.Pairwise (fun a b =>
      ¬ mono s.table context.variables (a.polynomial.monomial 0) ≤
          mono s.table context.variables (b.polynomial.monomial 0) ∧
      ¬ mono s.table context.variables (b.polynomial.monomial 0) ≤
          mono s.table context.variables (a.polynomial.monomial 0)) :=
  minimal_spec context limits basis s s' out hT (fun r hr => hL r (hz r hr)) h

/-- info: 'HexGroebnerTheory.Refines.Index.minimal_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms minimal_nonzero

/-- info: 'HexGroebnerTheory.Refines.Index.divides_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms divides_iff

/-- info: 'HexGroebnerTheory.Refines.Index.minimal_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms minimal_spec

/-- info: 'HexGroebnerTheory.Refines.Index.minimal_charges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms minimal_charges

end HexGroebnerTheory.Refines.Index
