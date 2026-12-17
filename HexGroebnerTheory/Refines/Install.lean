/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Install.Groups

@[expose] public section

/-! Soundness of the Gebauer–Möller installation plan on exponent vectors.

For one installation (`Input`: arena geometry and metadata, the new leading
monomial `b`, the considered active leading monomials `a_p` and their basis
indices `ids[p]`), with `lcm_p = max(a_p, b)`:

* `flag_bits`: bit 0 is the product test `product` (disjoint support masks or
  coprime exponent vectors), bit 1 the scan's duplicate count `dup`, bit 2 is
  `divided` (`b ∣ a_p`, the removal of `a_p` from the eligible set in UPDATE)
  and bit 3 is `divisor` (`a_p ∣ b`).
* `row_spec`, `products_spec`: the product row has bit `ids[p]` for exactly the
  product positions `p`, and the product count.
* `duplicates_spec`, `retire_spec`, `redundant_spec`: the duplicate count and
  the first positions with `b ∣ a_p` and with `a_p ∣ b`.
* `groups_read`, `rep_spec`, `rep_congr`, `exists_group`, `dom_iff`: one group
  per distinct non-product LCM, in strictly increasing term order, with its
  representative (its first position), the tested-divisor count, and flags
  (bit 1: another considered non-product LCM properly divides this one).
* `cover`: every considered position is (a) a product pair, (b) a queued
  representative, (c) a representative dominated by a properly dividing
  non-product LCM `lcm_q`, or (d) a non-representative member of an equal-LCM
  group. `middle` gives `a_q ∣ lcm_p` and `lcm(a_p, a_q) ∣ lcm_p`; `lcm_lt` gives
  `lcm_q < lcm_p`; `retire_dvd` gives `b ∣ lcm(a_p, c)` for a retired `a_p`.
* `MaskSound`: when every nonzero exponent sets its bit of the support mask
  and only a monomial with a nonzero exponent has a nonzero mask,
  `product_coprime`, `divided_iff` and `divisor_iff` give the exact tests. -/

open Hex.Groebner.Native.Install

namespace HexGroebnerTheory.Refines.Install

/-! The plan of one installation. -/

/-- The inputs of one installation plan: arena geometry and metadata, the new
leading monomial's identifier, the considered active leading monomials and
their basis indices. -/
structure Input where
  width : Nat
  arity : Nat
  count : Nat
  new : Nat
  arena : ByteArray
  metadata : ByteArray
  leads : Array Nat
  ids : Array Nat

namespace Input
variable (F : Input) (less : Array Nat → Array Nat → Bool)

/-- The reference plan. -/
def plan : Plan := planWith less F.width F.arity F.count F.new F.arena F.metadata F.leads F.ids

/-- Valid geometry. -/
def Valid : Prop := valid F.width F.arity F.count F.new F.arena F.metadata F.leads F.ids = true

/-- Leading exponent vector `a_p` at position `p`. -/
def lead (p : Nat) : Array Nat := row F.arena F.width F.arity F.leads[p]!

/-- The new leading exponent vector `b`. -/
def newLead : Array Nat := row F.arena F.width F.arity F.new

/-- Pair LCM `lcm_p = max(a_p, b)`. -/
def lcm (p : Nat) : Array Nat := lcmVec F.arity (F.lead p) F.newLead

/-- The support masks of `a_p` and `b` are disjoint. -/
def disjoint (p : Nat) : Bool := mask F.metadata F.leads[p]! &&& mask F.metadata F.new == 0

/-- Product test: disjoint support masks, or coprime exponent vectors. -/
def product (p : Nat) : Bool := F.disjoint p || coprime F.arity (F.lead p) F.newLead

/-- `b` divides `a_p`, tested only when the masks intersect or `b`'s mask is zero. -/
def divided (p : Nat) : Bool := (!F.disjoint p || mask F.metadata F.new == 0) && F.lcm p == F.lead p

/-- `a_p` divides `b`, tested only when the masks intersect or `a_p`'s mask is zero. -/
def divisor (p : Nat) : Bool :=
  (!F.disjoint p || mask F.metadata F.leads[p]! == 0) && F.lcm p == F.newLead

/-- The scan fold. -/
def scan : Scan := (List.range F.leads.size).foldl
  (fun s p => scanStep F.leads.size p F.ids[p]! (F.lcm p) (F.product p) (F.divided p) (F.divisor p) s)
  (Scan.init F.leads.size)

/-- First positions of the distinct non-product LCMs, in position order. -/
def firsts : List Nat := Install.firsts F.lcm F.product F.leads.size

/-- Distinct non-product LCMs, in first-occurrence order. -/
def vectors : Array (Array Nat) := (F.firsts.map F.lcm).toArray

/-- Group representatives, in first-occurrence order. -/
def reps : Array Nat := F.firsts.toArray

/-- Group indices in increasing LCM order. -/
def order : List Nat := sortGroups less F.vectors

/-- The group words: three per group in increasing LCM order. -/
def words : List Nat :=
  (List.range F.firsts.length).flatMap (entry F.vectors F.reps (F.order less))

/-- Every nonzero exponent of an arena identifier sets bit `i % 64` of its
support mask, and a nonzero support mask has a nonzero exponent. -/
def MaskSound : Prop :=
  (∀ id < F.count, ∀ i < F.arity, exponent F.arena F.width F.arity id i ≠ 0 →
    (mask F.metadata id).testBit (i % 64) = true) ∧
  ∀ id < F.count, mask F.metadata id ≠ 0 → ∃ i < F.arity, exponent F.arena F.width F.arity id i ≠ 0

theorem plan_eq_scan (hv : F.Valid) :
    F.plan less =
      { flags := F.scan.flags,
        groups := (((List.range F.scan.reps.size).mergeSort fun g h =>
            !less F.scan.vectors[h]! F.scan.vectors[g]!).foldl
          (fun t g => groupStep F.scan.vectors F.scan.reps g t) (#[], ByteArray.empty)).2,
        row := F.scan.row,
        degrees := ((List.range F.scan.reps.size).mergeSort fun g h =>
            !less F.scan.vectors[h]! F.scan.vectors[g]!).foldl (fun d g =>
          let e := F.scan.vectors[g]!.foldl (·+·) 0
          push32 (push32 d (e % 4294967296)) (e / 4294967296)) ByteArray.empty,
        products := F.scan.products, duplicates := F.scan.duplicates,
        retire := F.scan.retire, redundant := F.scan.redundant } := by
  unfold Valid at hv
  unfold plan planWith
  rw [hv]
  rfl

/-- A complete plan comes from valid geometry. -/
theorem valid_of_status (h : (F.plan less).status = 1) : F.Valid := by
  unfold Valid
  cases hv : valid F.width F.arity F.count F.new F.arena F.metadata F.leads F.ids
  · unfold plan planWith at h
    rw [hv] at h
    cases h
  · rfl

theorem scanInv : ScanInv F.leads.size F.lcm F.product F.divided F.divisor (fun p => F.ids[p]!)
    F.leads.size F.scan :=
  scanInv_fold _ _ _ _ _ _ (Nat.le_refl _)

theorem size_lcm (p : Nat) : (F.lcm p).size = F.arity := by simp [lcm, lcmVec]

theorem distinct : Distinct F.arity F.vectors where
  size g hg := by
    simp only [vectors, List.size_toArray, List.length_map] at hg
    rw [getElem!_pos _ g (by simpa [vectors] using hg)]
    simp [vectors, size_lcm]
  nodup := by
    simp only [vectors, List.toList_toArray]
    exact (firsts_nodup F.lcm F.product _).map_on fun f hf g hg he =>
      firsts_inj F.lcm F.product hf hg he

theorem scan_vectors : F.scan.vectors = F.vectors := by
  apply Array.toList_inj.1; rw [F.scanInv.vectors]; rfl

theorem scan_reps : F.scan.reps = F.reps := by
  apply Array.toList_inj.1; rw [F.scanInv.reps]; rfl

theorem length_order : (F.order less).length = F.firsts.length := by
  rw [order, (sortGroups_perm).length_eq]; simp [vectors]

/-- A valid plan is complete. -/
theorem status_spec (hv : F.Valid) : (F.plan less).status = 1 := by
  rw [F.plan_eq_scan less hv]

/-- **Flags.** One byte per position. -/
theorem flags_spec (hv : F.Valid) :
    (F.plan less).flags.size = F.leads.size ∧
      ∀ p < F.leads.size,
        (F.plan less).flags[p]! = (flagOf F.lcm F.product F.divided F.divisor p).toUInt8 := by
  rw [F.plan_eq_scan less hv]
  have h := F.scanInv.flags
  refine ⟨?_, fun p hp => ?_⟩
  · have := congrArg List.length h
    simp only [List.length_map, List.length_range, Array.length_toList] at this
    exact this
  · rw [getElem!_data, ← Array.getElem!_toList, h, getElem!_pos _ p (by simpa using hp),
      List.getElem_map, List.getElem_range]

variable {cmp : Hex.Mono F.arity → Hex.Mono F.arity → Ordering} [Hex.IsMonomialOrder cmp] in
/-- **Groups.** Three words per distinct non-product LCM, in increasing term order. -/
theorem groups_spec (hv : F.Valid) (hless : Agrees less F.arity cmp) :
    (F.plan less).groups = encode (F.words less) := by
  rw [F.plan_eq_scan less hv, scan_vectors, scan_reps]
  have hsz : F.reps.size = F.vectors.size := by simp [reps, vectors]
  rw [hsz]
  change ((sortGroups less F.vectors).foldl (fun t g => groupStep F.vectors F.reps g t)
    (#[], ByteArray.empty)).2 = _
  have := groupFold hless F.distinct F.reps (Nat.le_refl (sortGroups less F.vectors).length)
  rw [List.take_length] at this
  rw [this]
  simp only [words, order]
  rw [show (sortGroups less F.vectors).length = F.firsts.length from F.length_order less]

/-- **Product row.** Bit `i` is set exactly for the basis indices of product positions. -/
theorem row_spec (hv : F.Valid) (i : Nat) :
    bit (F.plan less).row i = true ↔ ∃ p < F.leads.size, F.product p = true ∧ F.ids[p]! = i := by
  rw [F.plan_eq_scan less hv]; exact F.scanInv.row i

/-- **Products.** The number of product positions. -/
theorem products_spec (hv : F.Valid) :
    (F.plan less).products = ((List.range F.leads.size).filter F.product).length := by
  rw [F.plan_eq_scan less hv]; exact F.scanInv.products

/-- **Duplicates.** The number of positions counted as equal-LCM duplicates. -/
theorem duplicates_spec (hv : F.Valid) :
    (F.plan less).duplicates = ((List.range F.leads.size).filter (dup F.lcm F.product)).length := by
  rw [F.plan_eq_scan less hv]; exact F.scanInv.duplicates

/-- **Retirement.** The first position whose leading monomial `b` divides. -/
theorem retire_spec (hv : F.Valid) :
    (F.plan less).retire = ((List.range F.leads.size).find? F.divided).getD F.leads.size := by
  rw [F.plan_eq_scan less hv]; exact F.scanInv.retire

/-- **Redundancy.** The first position whose leading monomial divides `b`. -/
theorem redundant_spec (hv : F.Valid) :
    (F.plan less).redundant = ((List.range F.leads.size).find? F.divisor).getD F.leads.size := by
  rw [F.plan_eq_scan less hv]; exact F.scanInv.redundant

end Input

/-! Positions and groups. -/

theorem flatMap_getElem (f : Nat → List Nat) (hf : ∀ j, (f j).length = 3) :
    ∀ m, ((List.range m).flatMap f).length = 3 * m ∧
      ∀ j < m, ∀ i < 3, ((List.range m).flatMap f)[3 * j + i]! = (f j)[i]!
  | 0 => by simp
  | m + 1 => by
    obtain ⟨hl, hg⟩ := flatMap_getElem f hf m
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨by simp [hl, hf]; omega, fun j hj i hi => ?_⟩
    rcases Nat.lt_or_ge j m with h | h
    · rw [getElem!_pos _ _ (by simp [hl, hf]; omega), List.getElem_append_left (by omega),
        ← getElem!_pos _ _ (by omega), hg j h i hi]
    · have : j = m := by omega
      subst this
      rw [getElem!_pos _ _ (by simp [hl, hf]; omega), List.getElem_append_right (by omega)]
      rw [getElem!_pos _ _ (by rw [hf]; omega)]
      congr 1
      omega

namespace Input
variable (F : Input) (less : Array Nat → Array Nat → Bool)

/-- Group index of the `j`th distinct LCM in increasing order. -/
def group (j : Nat) : Nat := (F.order less)[j]!

/-- Representative position of the `j`th distinct LCM in increasing order. -/
def rep (j : Nat) : Nat := F.reps[F.group less j]!

/-- Tested-divisor word of the `j`th distinct LCM: the index, among the earlier
non-dominated LCMs in increasing order, of the first that divides it, or their
number if none does (`testedIn_eq`). -/
def tested (j : Nat) : Nat :=
  testedIn F.vectors (((F.order less).take j).filter fun h => !dom F.vectors h) (F.group less j)

/-- Flags of the `j`th distinct LCM: bit 1 dominated. -/
def groupFlags (j : Nat) : Nat := if dom F.vectors (F.group less j) = true then 2 else 0

theorem groupFlags_le (j : Nat) : F.groupFlags less j ≤ 3 := by
  unfold groupFlags; split <;> omega

theorem length_firsts_le : F.firsts.length ≤ F.leads.size := by
  have := List.length_filter_le (fun p => !F.product p && !seen F.lcm F.product p)
    (List.range F.leads.size)
  simpa [firsts, Install.firsts] using this

theorem group_lt {j : Nat} (hj : j < F.firsts.length) : F.group less j < F.firsts.length := by
  have hj' : j < (F.order less).length := by rw [length_order]; exact hj
  have := (sortGroups_perm (less := less) (V := F.vectors)).subset (List.getElem_mem hj')
  rw [group, getElem!_pos (F.order less) j hj']
  simpa [vectors] using List.mem_range.1 this

theorem getElem_firsts {g : Nat} (hg : g < F.firsts.length) : F.firsts[g]! = F.firsts[g] :=
  getElem!_pos F.firsts g hg

theorem vectors_get {g : Nat} (hg : g < F.firsts.length) : F.vectors[g]! = F.lcm F.firsts[g]! := by
  rw [getElem!_pos _ _ (by simpa [vectors] using hg), getElem_firsts _ hg]; simp [vectors]

theorem reps_get {g : Nat} (hg : g < F.firsts.length) : F.reps[g]! = F.firsts[g]! := by
  rw [getElem!_pos _ _ (by simpa [reps] using hg), getElem_firsts _ hg]; simp [reps]

theorem firsts_spec {g : Nat} (hg : g < F.firsts.length) :
    F.firsts[g]! < F.leads.size ∧ F.product F.firsts[g]! = false ∧
      seen F.lcm F.product F.firsts[g]! = false := by
  rw [getElem_firsts _ hg]
  exact (mem_firsts F.lcm F.product).1 (List.getElem_mem hg)

theorem rep_mem {j : Nat} (hj : j < F.firsts.length) : F.rep less j ∈ F.firsts := by
  rw [rep, reps_get _ (F.group_lt less hj), getElem_firsts _ (F.group_lt less hj)]
  exact List.getElem_mem _

theorem lcm_rep {j : Nat} (hj : j < F.firsts.length) :
    F.lcm (F.rep less j) = F.vectors[F.group less j]! := by
  rw [vectors_get _ (F.group_lt less hj), rep, reps_get _ (F.group_lt less hj)]

/-- The representative of a group is its first position: a non-product
position with the group's LCM, before every other non-product position with
that LCM. -/
theorem rep_spec {j : Nat} (hj : j < F.firsts.length) :
    F.rep less j < F.leads.size ∧ F.product (F.rep less j) = false ∧
      ∀ q < F.rep less j, F.product q = false → F.lcm q ≠ F.lcm (F.rep less j) := by
  obtain ⟨hf, hP, hs⟩ := (mem_firsts F.lcm F.product).1 (F.rep_mem less hj)
  refine ⟨hf, hP, fun q hq hq' he => ?_⟩
  have := (seen_eq_true F.lcm F.product).2 ⟨q, hq, hq', he⟩
  rw [hs] at this; cases this

/-- Representatives of LCM groups with equal LCM coincide. -/
theorem rep_congr {j j' : Nat} (hj : j < F.firsts.length) (hj' : j' < F.firsts.length)
    (h : F.lcm (F.rep less j) = F.lcm (F.rep less j')) : F.rep less j = F.rep less j' :=
  firsts_inj F.lcm F.product (F.rep_mem less hj) (F.rep_mem less hj') h

/-- Every non-product considered position's LCM is the LCM of some group. -/
theorem exists_group {p : Nat} (hp : p < F.leads.size) (hP : F.product p = false) :
    ∃ j < F.firsts.length, F.lcm (F.rep less j) = F.lcm p := by
  obtain ⟨f, hf, he⟩ := exists_first F.lcm F.product hp hP
  change f ∈ F.firsts at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_iff_getElem.1 hf
  have hmem : g ∈ F.order less := (sortGroups_perm (less := less) (V := F.vectors)).symm.subset
    (List.mem_range.2 (by simpa [vectors] using hg))
  obtain ⟨j, hj, hjg⟩ := List.mem_iff_getElem.1 hmem
  have hj' : j < F.firsts.length := by rw [← F.length_order less]; exact hj
  refine ⟨j, hj', ?_⟩
  rw [rep, reps_get _ (F.group_lt less hj')]
  simp only [group, getElem!_pos (F.order less) j hj, hjg, getElem_firsts _ hg]
  exact he

/-- A group is dominated exactly when the LCM of some non-product considered
position properly divides its LCM. -/
theorem dom_iff {g : Nat} (hg : g < F.firsts.length) :
    dom F.vectors g = true ↔
      ∃ q < F.leads.size, F.product q = false ∧ F.lcm q ≠ F.lcm F.firsts[g]! ∧
        Hex.Groebner.Native.Install.divides (F.lcm q) (F.lcm F.firsts[g]!) = true := by
  rw [dom_eq_true, ← vectors_get _ hg]
  have hvs : F.vectors.size = F.firsts.length := by simp [vectors]
  constructor
  · rintro ⟨h, hh, hne, hd⟩
    rw [hvs] at hh
    obtain ⟨hf, hP, -⟩ := F.firsts_spec hh
    refine ⟨F.firsts[h]!, hf, hP, ?_, ?_⟩
    · rw [← vectors_get _ hh]; exact F.distinct.ne (by omega) (by omega) hne
    · rw [← vectors_get _ hh]; exact hd
  · rintro ⟨q, hq, hP, hne, hd⟩
    obtain ⟨f, hf, he⟩ := exists_first F.lcm F.product hq hP
    change f ∈ F.firsts at hf
    obtain ⟨h, hh, rfl⟩ := List.mem_iff_getElem.1 hf
    refine ⟨h, by omega, ?_, ?_⟩
    · rintro rfl; rw [vectors_get _ hh, getElem_firsts _ hh, he] at hne; exact hne rfl
    · rw [vectors_get _ hh, getElem_firsts _ hh, he]; exact hd

theorem words_spec (j : Nat) (hj : j < F.firsts.length) :
    (F.words less).length = 3 * F.firsts.length ∧ (F.words less)[3 * j]! = F.rep less j ∧
      (F.words less)[3 * j + 1]! = F.tested less j ∧ (F.words less)[3 * j + 2]! = F.groupFlags less j := by
  obtain ⟨hl, hg⟩ := flatMap_getElem (entry F.vectors F.reps (F.order less))
    (fun _ => rfl) F.firsts.length
  refine ⟨hl, ?_, ?_, ?_⟩
  · have := hg j hj 0 (by omega); rw [Nat.add_zero] at this; exact this
  · exact hg j hj 1 (by omega)
  · exact hg j hj 2 (by omega)

theorem tested_le (j : Nat) : F.tested less j ≤ j := by
  have h1 : F.tested less j ≤ (((F.order less).take j).filter fun h => !dom F.vectors h).length := by
    unfold tested testedIn
    cases hf : List.findIdx? _ _ with
    | none => simp
    | some i => exact Nat.le_of_lt (List.findIdx?_eq_some_iff_getElem.1 hf).1
  have h2 := List.length_filter_le (fun h => !dom F.vectors h) ((F.order less).take j)
  have h3 : ((F.order less).take j).length ≤ j := by simp
  omega

variable {cmp : Hex.Mono F.arity → Hex.Mono F.arity → Ordering} [Hex.IsMonomialOrder cmp]

/-- Groups are visited in strictly increasing LCM order. -/
theorem rep_increasing (hless : Agrees less F.arity cmp) {j j' : Nat} (hjj : j < j')
    (hj' : j' < F.firsts.length) :
    less (F.lcm (F.rep less j)) (F.lcm (F.rep less j')) = true := by
  have hj : j < F.firsts.length := by omega
  rw [F.lcm_rep less hj, F.lcm_rep less hj']
  have hlen := F.length_order less
  have hj1 : j < (F.order less).length := by rw [hlen]; exact hj
  have hj2 : j' < (F.order less).length := by rw [hlen]; exact hj'
  have := List.pairwise_iff_getElem.1 (sortGroups_sorted hless F.distinct) j j' hj1 hj2 hjj
  simp only [group, getElem!_pos (F.order less) j hj1, getElem!_pos (F.order less) j' hj2]
  exact this

/-- **Group words**, as `PairQueue.install` reads them. -/
theorem groups_read (hv : F.Valid) (hless : Agrees less F.arity cmp)
    (hn : F.leads.size ≤ 2 ^ 32) :
    (F.plan less).groups.size = 12 * F.firsts.length ∧
      ∀ j < F.firsts.length,
        (Hex.Groebner.Packed.read .u32 (F.plan less).groups (3 * j)).toNat = F.rep less j ∧
        (Hex.Groebner.Packed.read .u32 (F.plan less).groups (3 * j + 1)).toNat = F.tested less j ∧
        (Hex.Groebner.Packed.read .u32 (F.plan less).groups (3 * j + 2)).toNat = F.groupFlags less j := by
  rw [F.groups_spec less hv hless]
  have hbound : ∀ v ∈ F.words less, v < 2 ^ 32 := by
    intro v hv'
    simp only [words, List.mem_flatMap, List.mem_range] at hv'
    obtain ⟨j, hj, hvj⟩ := hv'
    simp only [entry, List.mem_cons, List.not_mem_nil, or_false] at hvj
    rcases hvj with rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le (F.rep_spec less hj).1 hn
    · have := F.tested_le less j; have := F.length_firsts_le
      change F.tested less j < _; omega
    · have := F.groupFlags_le less j; change F.groupFlags less j < _; omega
  have hlen : (F.words less).length = 3 * F.firsts.length :=
    (flatMap_getElem (entry F.vectors F.reps (F.order less)) (fun _ => rfl) _).1
  refine ⟨by rw [size_encode, hlen]; omega, fun j hj => ?_⟩
  obtain ⟨-, h0, h1, h2⟩ := F.words_spec less j hj
  rw [read_encode _ hbound _ (by omega), read_encode _ hbound _ (by omega),
    read_encode _ hbound _ (by omega), ← getElem!_pos _ _ (by omega), ← getElem!_pos _ _ (by omega),
    ← getElem!_pos _ _ (by omega), h0, h1, h2]
  exact ⟨rfl, rfl, rfl⟩

/-- Flag bits: bit 0 the product test, bit 1 a counted duplicate, bit 2 `b ∣ a_p`
(as `divided`), bit 3 `a_p ∣ b` (as `divisor`). -/
theorem flag_bits (hv : F.Valid) {p : Nat} (hp : p < F.leads.size) :
    ((F.plan less).flags[p]! &&& 1 != 0) = F.product p ∧
      ((F.plan less).flags[p]! &&& 2 != 0) = dup F.lcm F.product p ∧
      ((F.plan less).flags[p]! &&& 4 == 0) = !F.divided p ∧
      ((F.plan less).flags[p]! &&& 8 != 0) = F.divisor p := by
  rw [(F.flags_spec less hv).2 p hp, flagOf]
  cases F.product p <;> cases F.divided p <;> cases F.divisor p <;> cases dup F.lcm F.product p <;> decide

/-! Exponent facts. -/

theorem size_lead (p : Nat) : (F.lead p).size = F.arity := by simp [lead, row]

theorem size_newLead : F.newLead.size = F.arity := by simp [newLead, row]

theorem lcm_get (p : Nat) {i : Nat} (hi : i < F.arity) :
    (F.lcm p)[i]! = max (F.lead p)[i]! F.newLead[i]! := by
  rw [getElem!_pos _ i (by rw [size_lcm]; exact hi)]
  simp [lcm, lcmVec]

theorem lead_dvd_lcm (p : Nat) : Hex.Groebner.Native.Install.divides (F.lead p) (F.lcm p) = true := by
  rw [divides_eq_true]
  intro i hi
  rw [size_lead] at hi
  rw [lcm_get _ _ hi]; omega

theorem newLead_dvd_lcm (p : Nat) : Hex.Groebner.Native.Install.divides F.newLead (F.lcm p) = true := by
  rw [divides_eq_true]
  intro i hi
  rw [size_newLead] at hi
  rw [lcm_get _ _ hi]; omega

theorem lcmVec_dvd {x y z : Array Nat} (hx : Hex.Groebner.Native.Install.divides x z = true)
    (hy : Hex.Groebner.Native.Install.divides y z = true) (hxs : x.size = F.arity) (hys : y.size = F.arity) :
    Hex.Groebner.Native.Install.divides (lcmVec F.arity x y) z = true := by
  rw [divides_eq_true] at *
  intro i hi
  have hi' : i < F.arity := by simpa [lcmVec] using hi
  rw [getElem!_pos _ i hi]
  simp only [lcmVec, Array.getElem_map, Array.getElem_range]
  have := hx i (by omega); have := hy i (by omega)
  omega

/-- **Middle member.** A position `q` whose LCM divides `lcm_p` has its leading
monomial dividing `lcm_p`, and so does the LCM of the old pair `(a_p, a_q)`. -/
theorem middle {p q : Nat} (h : Hex.Groebner.Native.Install.divides (F.lcm q) (F.lcm p) = true) :
    Hex.Groebner.Native.Install.divides (F.lead q) (F.lcm p) = true ∧
      Hex.Groebner.Native.Install.divides (lcmVec F.arity (F.lead p) (F.lead q)) (F.lcm p) = true := by
  have hq := divides_trans (by rw [size_lead, size_lcm]) (F.lead_dvd_lcm q) h
  exact ⟨hq, F.lcmVec_dvd (F.lead_dvd_lcm p) hq (F.size_lead p) (F.size_lead q)⟩

/-- A properly dividing LCM is strictly smaller in the term order. -/
theorem lcm_lt {p q : Nat} (h : Hex.Groebner.Native.Install.divides (F.lcm q) (F.lcm p) = true) (hne : F.lcm q ≠ F.lcm p) :
    cmp (monoOf F.arity (F.lcm q)) (monoOf F.arity (F.lcm p)) = .lt :=
  cmp_lt_of_divides cmp (F.size_lcm q) (F.size_lcm p) h hne

/-- **Retirement.** If `b` divides `a_p`, it divides the LCM of every later pair with `a_p`. -/
theorem retire_dvd {p : Nat} (hb : Hex.Groebner.Native.Install.divides F.newLead (F.lead p) = true)
    (c : Array Nat) :
    Hex.Groebner.Native.Install.divides F.newLead (lcmVec F.arity (F.lead p) c) = true := by
  rw [divides_eq_true] at hb ⊢
  intro i hi
  rw [size_newLead] at hi
  have := hb i (by rw [size_newLead]; exact hi)
  rw [getElem!_pos (lcmVec F.arity (F.lead p) c) i (by simpa [lcmVec] using hi)]
  simp only [lcmVec, Array.getElem_map, Array.getElem_range]
  omega

theorem lead_lt (hv : F.Valid) {p : Nat} (hp : p < F.leads.size) : F.leads[p]! < F.count := by
  have h : F.leads.any (· ≥ F.count) = false := by
    cases hx : F.leads.any (· ≥ F.count)
    · rfl
    · simp [Valid, valid, hx] at hv
  refine Nat.lt_of_not_le fun hge => ?_
  have : F.leads.any (· ≥ F.count) = true :=
    Array.any_eq_true.2 ⟨p, hp, by rw [getElem!_pos F.leads p hp] at hge; simpa using hge⟩
  rw [h] at this; cases this

theorem new_lt (hv : F.Valid) : F.new < F.count := by
  refine Nat.lt_of_not_le fun hge => ?_
  simp [Valid, valid, Nat.not_lt.2 hge] at hv

theorem lead_get (p : Nat) {i : Nat} (hi : i < F.arity) :
    (F.lead p)[i]! = exponent F.arena F.width F.arity F.leads[p]! i := by
  rw [getElem!_pos _ i (by rw [size_lead]; exact hi)]
  simp [lead, row]

theorem newLead_get {i : Nat} (hi : i < F.arity) :
    F.newLead[i]! = exponent F.arena F.width F.arity F.new i := by
  rw [getElem!_pos _ i (by rw [size_newLead]; exact hi)]
  simp [newLead, row]

theorem and_ne_zero {x y j : Nat} (hx : x.testBit j = true) (hy : y.testBit j = true) :
    x &&& y ≠ 0 := by
  intro h
  have := Nat.testBit_and x y j
  rw [h, Nat.zero_testBit, hx, hy] at this
  cases this

/-- With sound masks, a shared nonzero exponent makes the masks intersect. -/
theorem disjoint_false (hv : F.Valid) (hm : F.MaskSound) {p : Nat} (hp : p < F.leads.size)
    {i : Nat} (hi : i < F.arity) (ha : (F.lead p)[i]! ≠ 0) (hb : F.newLead[i]! ≠ 0) :
    F.disjoint p = false := by
  have h1 := hm.1 _ (F.lead_lt hv hp) i hi (by rwa [← F.lead_get p hi])
  have h2 := hm.1 _ (F.new_lt hv) i hi (by rwa [← F.newLead_get hi])
  unfold disjoint
  simpa using and_ne_zero h1 h2

/-- **Mask soundness.** With sound masks, a product position has coprime
leading monomials. -/
theorem product_coprime (hv : F.Valid) (hm : F.MaskSound) {p : Nat} (hp : p < F.leads.size)
    (h : F.product p = true) : coprime F.arity (F.lead p) F.newLead = true := by
  cases hd : F.disjoint p
  · simpa [product, hd] using h
  · rw [coprime, Array.all_eq_true]
    intro i hi
    simp only [Array.size_range] at hi
    simp only [Array.getElem_range]
    cases ha : (F.lead p)[i]! == 0
    · cases hb : F.newLead[i]! == 0
      · have := F.disjoint_false hv hm hp hi (by simpa using ha) (by simpa using hb)
        rw [hd] at this; cases this
      · rfl
    · rfl

theorem lcm_eq_lead {p : Nat} :
    F.lcm p = F.lead p ↔ Hex.Groebner.Native.Install.divides F.newLead (F.lead p) = true := by
  constructor
  · intro h; rw [← h]; exact F.newLead_dvd_lcm p
  · intro h
    rw [divides_eq_true] at h
    apply Array.ext (by rw [size_lcm, size_lead])
    intro i h1 h2
    rw [size_lcm] at h1
    have := h i (by rw [size_newLead]; exact h1)
    rw [← getElem!_pos _ i (by rw [size_lcm]; exact h1), ← getElem!_pos _ i h2, lcm_get _ _ h1]
    omega

theorem lcm_eq_newLead {p : Nat} :
    F.lcm p = F.newLead ↔ Hex.Groebner.Native.Install.divides (F.lead p) F.newLead = true := by
  constructor
  · intro h; rw [← h]; exact F.lead_dvd_lcm p
  · intro h
    rw [divides_eq_true] at h
    apply Array.ext (by rw [size_lcm, size_newLead])
    intro i h1 h2
    rw [size_lcm] at h1
    have := h i (by rw [size_lead]; exact h1)
    rw [← getElem!_pos _ i (by rw [size_lcm]; exact h1), ← getElem!_pos _ i h2, lcm_get _ _ h1]
    omega

/-- With sound masks and a zero mask for an all-zero `b`, `divided p` means `b`
divides `a_p`. -/
theorem divided_iff_of (hv : F.Valid) (hm : F.MaskSound) {p : Nat} (hp : p < F.leads.size)
    (hz : mask F.metadata F.new ≠ 0 → ∃ i < F.arity, F.newLead[i]! ≠ 0) :
    F.divided p = true ↔ Hex.Groebner.Native.Install.divides F.newLead (F.lead p) = true := by
  rw [← F.lcm_eq_lead]
  constructor
  · intro h; simp only [divided, Bool.and_eq_true, beq_iff_eq] at h; exact h.2
  · intro h
    have hd := F.lcm_eq_lead.1 h
    rw [divides_eq_true] at hd
    unfold divided
    rw [h, beq_self_eq_true, Bool.and_true]
    cases hmb : mask F.metadata F.new == 0
    · obtain ⟨i, hi, hb⟩ := hz (by simpa using hmb)
      have := hd i (by rw [size_newLead]; exact hi)
      rw [F.disjoint_false hv hm hp hi (by omega) hb]; rfl
    · simp

/-- With sound masks and a zero mask for an all-zero `a_p`, `divisor p` means
`a_p` divides `b`. -/
theorem divisor_iff_of (hv : F.Valid) (hm : F.MaskSound) {p : Nat} (hp : p < F.leads.size)
    (hz : mask F.metadata F.leads[p]! ≠ 0 → ∃ i < F.arity, (F.lead p)[i]! ≠ 0) :
    F.divisor p = true ↔ Hex.Groebner.Native.Install.divides (F.lead p) F.newLead = true := by
  rw [← F.lcm_eq_newLead]
  constructor
  · intro h; simp only [divisor, Bool.and_eq_true, beq_iff_eq] at h; exact h.2
  · intro h
    have hd := F.lcm_eq_newLead.1 h
    rw [divides_eq_true] at hd
    unfold divisor
    rw [h, beq_self_eq_true, Bool.and_true]
    cases hma : mask F.metadata F.leads[p]! == 0
    · obtain ⟨i, hi, ha⟩ := hz (by simpa using hma)
      have := hd i (by rw [size_lead]; exact hi)
      rw [F.disjoint_false hv hm hp hi ha (by omega)]; rfl
    · simp

/-- With sound masks, `divided p` means `b` divides `a_p`. -/
theorem divided_iff (hv : F.Valid) (hm : F.MaskSound) {p : Nat} (hp : p < F.leads.size) :
    F.divided p = true ↔ Hex.Groebner.Native.Install.divides F.newLead (F.lead p) = true :=
  F.divided_iff_of hv hm hp fun h => by
    obtain ⟨i, hi, he⟩ := hm.2 _ (F.new_lt hv) h
    exact ⟨i, hi, by rwa [F.newLead_get hi]⟩

/-- With sound masks, `divisor p` means `a_p` divides `b`. -/
theorem divisor_iff (hv : F.Valid) (hm : F.MaskSound) {p : Nat} (hp : p < F.leads.size) :
    F.divisor p = true ↔ Hex.Groebner.Native.Install.divides (F.lead p) F.newLead = true :=
  F.divisor_iff_of hv hm hp fun h => by
    obtain ⟨i, hi, he⟩ := hm.2 _ (F.lead_lt hv hp) h
    exact ⟨i, hi, by rwa [F.lead_get p hi]⟩

/-- The omission contract at one considered position `p`, for the pair of
`leads[p]` with the new index. -/
inductive Cover (F : Input) (less : Array Nat → Array Nat → Bool) (p : Nat) : Prop
  /-- (a) A product pair. -/
  | product : F.product p = true → Cover F less p
  /-- (b) The representative of a non-dominated LCM group; this is the pair
  `PairQueue.install` queues. -/
  | minimal (j : Nat) : j < F.firsts.length → F.rep less j = p → F.product p = false →
      F.groupFlags less j = 0 → Cover F less p
  /-- (c) The representative of an LCM group dominated by the LCM of another
  non-product considered position `q`. -/
  | dominated (j q : Nat) : j < F.firsts.length → F.rep less j = p → F.product p = false →
      F.groupFlags less j = 2 → q < F.leads.size → F.product q = false → F.lcm q ≠ F.lcm p →
      Hex.Groebner.Native.Install.divides (F.lcm q) (F.lcm p) = true → Cover F less p
  /-- (d) A non-product, non-representative member of the equal-LCM group with
  representative `rep j`. -/
  | member (j : Nat) : j < F.firsts.length → F.rep less j ≠ p → F.product p = false →
      F.lcm (F.rep less j) = F.lcm p → Cover F less p

/-- **Omission contract.** Every considered position is a product pair, a
queued representative, a dominated representative, or a non-representative
member of an equal-LCM group. -/
theorem cover {p : Nat} (hp : p < F.leads.size) : Cover F less p := by
  cases hP : F.product p
  · obtain ⟨j, hj, hl⟩ := F.exists_group less hp hP
    by_cases hr : F.rep less j = p
    · have hg := F.group_lt less hj
      have hlg : F.lcm (F.rep less j) = F.lcm F.firsts[F.group less j]! := by
        rw [rep, reps_get _ hg]
      cases hd : dom F.vectors (F.group less j)
      · exact .minimal j hj hr hP (by simp [groupFlags, hd])
      · obtain ⟨q, hq, hPq, hne, hdiv⟩ := (F.dom_iff hg).1 hd
        rw [← hlg, hl] at hne hdiv
        exact .dominated j q hj hr hP (by simp [groupFlags, hd]) hq hPq hne hdiv
    · exact .member j hj hr hP hl
  · exact .product hP

end Input

/-- info: 'HexGroebnerTheory.Refines.Install.Input.flags_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.flags_spec
/-- info: 'HexGroebnerTheory.Refines.Install.Input.flag_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.flag_bits
/-- info: 'HexGroebnerTheory.Refines.Install.Input.row_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.row_spec
/-- info: 'HexGroebnerTheory.Refines.Install.Input.products_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.products_spec
/-- info: 'HexGroebnerTheory.Refines.Install.Input.duplicates_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.duplicates_spec
/-- info: 'HexGroebnerTheory.Refines.Install.Input.retire_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.retire_spec
/-- info: 'HexGroebnerTheory.Refines.Install.Input.redundant_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.redundant_spec
/-- info: 'HexGroebnerTheory.Refines.Install.Input.groups_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.groups_read
/-- info: 'HexGroebnerTheory.Refines.Install.Input.rep_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.rep_spec
/-- info: 'HexGroebnerTheory.Refines.Install.Input.rep_increasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.rep_increasing
/-- info: 'HexGroebnerTheory.Refines.Install.Input.exists_group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.exists_group
/-- info: 'HexGroebnerTheory.Refines.Install.Input.dom_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.dom_iff
/-- info: 'HexGroebnerTheory.Refines.Install.Input.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.cover
/-- info: 'HexGroebnerTheory.Refines.Install.Input.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.middle
/-- info: 'HexGroebnerTheory.Refines.Install.Input.lcm_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.lcm_lt
/-- info: 'HexGroebnerTheory.Refines.Install.Input.retire_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.retire_dvd
/-- info: 'HexGroebnerTheory.Refines.Install.Input.product_coprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.product_coprime
/-- info: 'HexGroebnerTheory.Refines.Install.Input.divided_iff_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.divided_iff_of
/-- info: 'HexGroebnerTheory.Refines.Install.Input.divisor_iff_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.divisor_iff_of
/-- info: 'HexGroebnerTheory.Refines.Install.Input.divided_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.divided_iff
/-- info: 'HexGroebnerTheory.Refines.Install.Input.divisor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.divisor_iff
/-- info: 'HexGroebnerTheory.Refines.Install.Input.valid_of_status' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.valid_of_status
/-- info: 'HexGroebnerTheory.Refines.Install.plan_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms plan_eq
/-- info: 'HexGroebnerTheory.Refines.Install.less_eq_cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms less_eq_cmp

end HexGroebnerTheory.Refines.Install
