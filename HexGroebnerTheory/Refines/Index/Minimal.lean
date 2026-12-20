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

private theorem run_minimal {α : Type} [Inhabited α] (context : Context) (limits : Limits)
    (basis : Array α) (polynomial : α → Polynomial) (s : Workspace) :
    (minimal context limits basis polynomial).run s =
      let charge := context.variables+1
      let affordable := (limits.work - s.statistics.work) / charge
      if affordable < basis.size then
        (.error (.exhausted .work), { s with statistics.work := s.statistics.work + affordable * charge })
      else
        let leads := basis.map fun g => (polynomial g).monomial 0
        match retain s.table leads charge limits.work (degreeOrder s.table leads) #[]
            (Array.replicate basis.size false) (s.statistics.work + basis.size) with
        | (none, work) => (.error (.exhausted .work), { s with statistics.work := work })
        | (some keep, work) =>
          (.ok ((Array.range basis.size).filterMap fun i => if keep[i]! then some basis[i]! else none),
            { s with statistics.work := work }) := by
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

private theorem retain_work (table : MonomialTable) (leads : Array Nat) (charge maxWork : Nat)
    (order : List Nat) (kept : Array Nat) (keep : Array Bool) (work : Nat) :
    work ≤ (retain table leads charge maxWork order kept keep work).2 := by
  induction order generalizing kept keep work with
  | nil => simp [retain]
  | cons p order ih =>
    have := (redundant_spec table (kept.push leads[p]!) ((kept.push leads[p]!).size - 1) charge
      maxWork 0 work).1
    simp only [retain, Native.Leads.redundant]
    split
    · next charged h => rw [h] at this; exact this
    · next charged h => rw [h] at this; exact Nat.le_trans this (ih _ _ _)
    · next charged h => rw [h] at this; exact Nat.le_trans this (ih _ _ _)

/-- `minimal` changes only the work counter, on success and on exhaustion. -/
theorem minimal_charges {α : Type} [Inhabited α] (context : Context) (limits : Limits)
    (basis : Array α) (polynomial : α → Polynomial) (s : Workspace) :
    Charges s ((minimal context limits basis polynomial).run s).2 := by
  rw [run_minimal]
  dsimp only
  split
  · exact ⟨rfl, rfl, Nat.le_add_right _ _, Nat.le_refl _, rfl⟩
  · split
    all_goals
      rename_i h
      have := retain_work s.table (basis.map fun g => (polynomial g).monomial 0) (context.variables+1)
        limits.work (degreeOrder s.table (basis.map fun g => (polynomial g).monomial 0)) #[]
        (Array.replicate basis.size false) (s.statistics.work + basis.size)
      rw [h] at this
      exact ⟨rfl, rfl, by simp only at this ⊢; omega, Nat.le_refl _, rfl⟩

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

/-- The sort key of `degreeOrder`: cached degree, then position. -/
private def key (T : MonomialTable) (leads : Array Nat) (i : Nat) : Nat :=
  T.degree leads[i]! * leads.size + i

private theorem order_mem (T : MonomialTable) (leads : Array Nat) (i : Nat) :
    i ∈ degreeOrder T leads ↔ i < leads.size := by
  unfold degreeOrder
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_range]

private theorem order_nodup (T : MonomialTable) (leads : Array Nat) : (degreeOrder T leads).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr List.nodup_range

private theorem order_sorted (T : MonomialTable) (leads : Array Nat) :
    (degreeOrder T leads).Pairwise fun a b =>
      (T.degree leads[a]! < T.degree leads[b]! ||
        (T.degree leads[a]! == T.degree leads[b]! && a ≤ b)) = true := by
  unfold degreeOrder
  apply List.pairwise_mergeSort
  · intro a b c h1 h2
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    omega
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
    omega

/-- A position of smaller key precedes `p` in `degreeOrder`. -/
private theorem order_before (T : MonomialTable) (leads : Array Nat) {pre rest : List Nat} {p m : Nat}
    (h : degreeOrder T leads = pre ++ p :: rest) (hm : m < leads.size) (hp : p < leads.size)
    (hk : key T leads m < key T leads p) : m ∈ pre := by
  have hmem : m ∈ pre ++ p :: rest := h ▸ (order_mem T leads m).mpr hm
  have hs := order_sorted T leads
  rw [h, List.pairwise_append, List.pairwise_cons] at hs
  simp only [List.mem_append, List.mem_cons] at hmem
  rcases hmem with hm' | rfl | hm'
  · exact hm'
  · unfold key at hk; omega
  · have hle := hs.2.1.1 m hm'
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hle
    unfold key at hk
    rcases hle with hlt | ⟨heq, hle⟩
    · have := Nat.mul_le_mul_right leads.size hlt
      rw [Nat.succ_mul] at this
      omega
    · rw [heq] at hk; omega

/-- Every element has an undominated element of no larger key whose leading
monomial divides its own, of strictly smaller key when it is dominated. -/
private theorem descent (hT : Coherent T n) (leads : Array Nat)
    (hv : ∀ i < leads.size, leads[i]! < T.count) :
    ∀ m i, i < leads.size → key T leads i = m → ∃ k < leads.size, ¬ Dominated T leads k 0 ∧
      mono T n leads[k]! ≤ mono T n leads[i]! ∧ key T leads k ≤ key T leads i ∧
      (Dominated T leads i 0 → key T leads k < key T leads i) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi hm
    by_cases hd : Dominated T leads i 0
    · obtain ⟨k, _, hk, hki, hdiv, hor⟩ := hd
      rw [divides_iff hT (hv k hk) (hv i hi)] at hdiv
      have hlt : key T leads k < key T leads i := by
        unfold key
        rcases hor with hne | hki'
        · have := degree_lt hT (hv k hk) (hv i hi) hdiv (mono_ne hT (hv k hk) (hv i hi) hne)
          have := Nat.mul_le_mul_right leads.size this
          rw [Nat.succ_mul] at this
          omega
        · have := degree_le hT (hv k hk) (hv i hi) hdiv
          have := Nat.mul_le_mul_right leads.size this
          omega
      obtain ⟨k', hk', hd', hle', hkey, -⟩ := ih _ (hm ▸ hlt) k hk rfl
      exact ⟨k', hk', hd', le_trans hle' hdiv, by omega, fun _ => by omega⟩
    · exact ⟨i, hi, hd, le_refl _, le_refl _, fun h => absurd h hd⟩

/-- Some retained leading identifier, one of an undominated position before
`p` in `degreeOrder`, divides `leads[p]` exactly when `p` is dominated. -/
private theorem step_iff (hT : Coherent T n) (leads : Array Nat)
    (hv : ∀ i < leads.size, leads[i]! < T.count) {pre rest : List Nat} {p : Nat}
    (h : degreeOrder T leads = pre ++ p :: rest) :
    (∃ q ∈ pre, ¬ Dominated T leads q 0 ∧ T.divides leads[q]! leads[p]! = true) ↔
      Dominated T leads p 0 := by
  have hp : p < leads.size := (order_mem T leads p).mp (h ▸ by simp)
  constructor
  · rintro ⟨q, hq, -, hdiv⟩
    have hql : q < leads.size := (order_mem T leads q).mp (h ▸ List.mem_append_left _ hq)
    have hnd := order_nodup T leads
    rw [h, List.nodup_append] at hnd
    have hqp : q ≠ p := fun e => hnd.2.2 q hq p (by simp) e
    refine ⟨q, Nat.zero_le _, hql, hqp, hdiv, ?_⟩
    by_cases he : leads[q]! = leads[p]!
    · right
      have hs := order_sorted T leads
      rw [h, List.pairwise_append] at hs
      have hle := hs.2.2 q hq p (by simp)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, he] at hle
      omega
    · exact Or.inl he
  · intro hd
    obtain ⟨k, hk, hdk, hle, -, hlt⟩ := descent hT leads hv _ p hp rfl
    exact ⟨k, order_before T leads h hk hp (hlt hd), hdk, (divides_iff hT (hv k hk) (hv p hp)).mpr hle⟩

/-- The redundancy test of `retain`: the scan of `kept.push x` from its last
position finds a divisor exactly when some identifier of `kept` divides `x`. -/
private theorem pushed_iff (T : MonomialTable) (kept : Array Nat) (x : Nat) :
    Dominated T (kept.push x) kept.size 0 ↔ ∃ y ∈ kept, T.divides y x = true := by
  have hx : (kept.push x)[kept.size]! = x := by simp
  constructor
  · rintro ⟨k, -, hk, hki, hdiv, -⟩
    simp only [Array.size_push] at hk
    have hk' : k < kept.size := by omega
    have : (kept.push x)[k]! = kept[k] := by
      rw [getElem!_pos _ k (by simp; omega)]; simp [Array.getElem_push, hk']
    rw [this, hx] at hdiv
    exact ⟨kept[k], Array.getElem_mem hk', hdiv⟩
  · rintro ⟨y, hy, hdiv⟩
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp hy
    have : (kept.push x)[k]! = kept[k] := by
      rw [getElem!_pos _ k (by simp; omega)]; simp [Array.getElem_push, hk]
    exact ⟨k, Nat.zero_le _, by simp; omega, by omega, by rw [this, hx]; exact hdiv, Or.inr hk⟩

/-- On a coherent table with valid leading identifiers, `retain` flags exactly
the undominated positions. -/
private theorem retain_spec (hT : Coherent T n) (leads : Array Nat)
    (hv : ∀ i < leads.size, leads[i]! < T.count) (charge maxWork : Nat) :
    ∀ rest pre kept keep work, degreeOrder T leads = pre ++ rest →
      (∀ x, x ∈ kept ↔ ∃ q ∈ pre, ¬ Dominated T leads q 0 ∧ leads[q]! = x) →
      keep.size = leads.size →
      (∀ i < leads.size, keep[i]! = true ↔ i ∈ pre ∧ ¬ Dominated T leads i 0) →
      ∀ keep', (retain T leads charge maxWork rest kept keep work).1 = some keep' →
        ∀ i < leads.size, keep'[i]! = true ↔ ¬ Dominated T leads i 0 := by
  intro rest
  induction rest with
  | nil =>
    intro pre kept keep work h _ _ hkeep keep' hr i hi
    simp only [retain, Option.some.injEq] at hr
    subst hr
    rw [hkeep i hi, List.append_nil] at *
    rw [← h]
    exact ⟨fun h => h.2, fun hd => ⟨(order_mem T leads i).mpr hi, hd⟩⟩
  | cons p rest ih =>
    intro pre kept keep work h hkept hsize hkeep keep' hr
    have hp : p < leads.size := (order_mem T leads p).mp (h ▸ by simp)
    have h' : degreeOrder T leads = (pre ++ [p]) ++ rest := by simp [h]
    have hstep := step_iff hT leads hv h
    have htest : (∃ y ∈ kept, T.divides y leads[p]! = true) ↔ Dominated T leads p 0 := by
      rw [← hstep]
      constructor
      · rintro ⟨y, hy, hdiv⟩
        obtain ⟨q, hq, hdq, rfl⟩ := (hkept y).mp hy
        exact ⟨q, hq, hdq, hdiv⟩
      · rintro ⟨q, hq, hdq, hdiv⟩
        exact ⟨_, (hkept _).mpr ⟨q, hq, hdq, rfl⟩, hdiv⟩
    have spec := (redundant_spec T (kept.push leads[p]!) ((kept.push leads[p]!).size - 1) charge
      maxWork 0 work).2
    simp only [Array.size_push, Nat.add_sub_cancel] at spec
    simp only [retain, Native.Leads.redundant] at hr
    split at hr
    · cases hr
    · next charged hres =>
      rw [Array.size_push, Nat.add_sub_cancel] at hres
      have hd : Dominated T leads p 0 :=
        htest.mp ((pushed_iff T kept leads[p]!).mp ((spec true (by rw [hres])).mp rfl))
      refine ih (pre ++ [p]) _ keep charged h' ?_ hsize ?_ keep' hr
      · intro x
        rw [Array.pop_push, hkept]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨q, hq, rest⟩; exact ⟨q, Or.inl hq, rest⟩
        · rintro ⟨q, hq | rfl, hdq, e⟩
          · exact ⟨q, hq, hdq, e⟩
          · exact absurd hd hdq
      · intro i hi
        rw [hkeep i hi]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨hq, hdq⟩; exact ⟨Or.inl hq, hdq⟩
        · rintro ⟨hq | rfl, hdq⟩
          · exact ⟨hq, hdq⟩
          · exact absurd hd hdq
    · next charged hres =>
      rw [Array.size_push, Nat.add_sub_cancel] at hres
      have hd : ¬ Dominated T leads p 0 := fun hd =>
        Bool.false_ne_true ((spec false (by rw [hres])).mpr ((pushed_iff T kept leads[p]!).mpr (htest.mpr hd)))
      refine ih (pre ++ [p]) _ _ charged h' ?_ (by simp [hsize]) ?_ keep' hr
      · intro x
        simp only [Array.mem_push, hkept, List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨q, hq, hdq, e⟩ | rfl)
          · exact ⟨q, Or.inl hq, hdq, e⟩
          · exact ⟨p, Or.inr rfl, hd, rfl⟩
        · rintro ⟨q, hq | rfl, hdq, e⟩
          · exact Or.inl ⟨q, hq, hdq, e⟩
          · exact Or.inr e.symm
      · intro i hi
        simp only [List.mem_append, List.mem_singleton]
        by_cases hpi : p = i
        · subst hpi
          rw [Array.getElem!_set!_self keep p true (hsize ▸ hi)]
          simp [hd]
        · rw [Array.getElem!_set!_ne keep p i true hpi, hkeep i hi]
          constructor
          · rintro ⟨hq, hdq⟩; exact ⟨Or.inl hq, hdq⟩
          · rintro ⟨hq | rfl, hdq⟩
            · exact ⟨hq, hdq⟩
            · exact absurd rfl hpi

private theorem filterMap_ite {α β : Type} (l : List α) (c : α → Bool) (f : α → β) :
    (l.filterMap fun i => if c i then some (f i) else none) = (l.filter c).map f := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : c a <;> simp [h, ih]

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
  have hlead : ∀ k < basis.size, leads[k]! = lead basis k := by
    intro k hk
    simp [leads, lead, hk]
  have hsize : leads.size = basis.size := by simp [leads]
  have hv : ∀ i < leads.size, leads[i]! < T.count := fun i hi =>
    hlead i (hsize ▸ hi) ▸ hleads i (hsize ▸ hi)
  split at h
  · cases h
  next keep work hr =>
  have hout := congrArg Prod.fst h
  simp only [Except.ok.injEq] at hout
  have hkeep := retain_spec hT leads hv (n+1) limits.work (degreeOrder T leads) [] #[]
    (Array.replicate basis.size false) (s.statistics.work + basis.size) rfl (by simp) (by simp [hsize])
    (fun i hi => by rw [getElem!_pos _ i (by simp; omega)]; simp) keep (by rw [hr])
  set L := (List.range basis.size).filter fun i => keep[i]!
  have hsub : L.Sublist (List.range basis.size) := List.filter_sublist
  have hmem : ∀ i, i ∈ L ↔ i < basis.size ∧ ¬ Dominated T leads i 0 := by
    intro i
    simp only [L, List.mem_filter, List.mem_range]
    exact ⟨fun h => ⟨h.1, (hkeep i (hsize ▸ h.1)).mp h.2⟩,
      fun h => ⟨h.1, (hkeep i (hsize ▸ h.1)).mpr h.2⟩⟩
  have hlist : out.toList = L.map (fun i => basis[i]!) := by
    rw [← hout, Array.toList_filterMap, Array.toList_range, filterMap_ite]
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
  · rw [hlist]
    have : (List.range basis.size).map (fun i => basis[i]!) = basis.toList := by
      apply List.ext_getElem
      · simp
      · intro j h1 h2
        simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
        exact getElem!_pos basis j (by simpa using h2)
    rw [← this]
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
      exact List.pairwise_lt_range.sublist hsub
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
