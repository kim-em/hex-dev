/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Install.Groups

@[expose] public section

/-! Soundness of the Gebauer–Möller installation plan on exponent vectors.

For one installation (`Input`: arena geometry, the new leading monomial `b`, and
the considered active leading monomials `a_p`), with `lcm_p = max(a_p, b)`:

* `flags_spec`, `flag_bits`: bit 0 is the product criterion (`a_p`, `b` coprime),
  bit 2 is `b ∣ a_p` (`divided_iff`, the removal of `a_p` from the eligible set in
  UPDATE), bit 1 is the scan's duplicate count `dup`.
* `products_read`: the increasing product positions.
* `duplicates_spec`, `retire_spec`: the duplicate count and the first position
  with `b ∣ a_p`.
* `groups_read`, `rep_spec`, `rep_increasing`, `exists_group`, `dom_iff`: one
  group per distinct LCM, in strictly increasing term order, with its
  representative (first product pair, else first position), the tested-divisor
  count, and flags (bit 0 product representative, bit 1 another considered LCM
  properly divides this one).
* `cover`: every considered position is (a) a product pair, (b) a queued
  representative, (c) a representative dominated by a properly dividing LCM
  `lcm_q`, or (d) a non-representative member of an equal-LCM group.
  `middle` gives `a_q ∣ lcm_p` and `lcm(a_p, a_q) ∣ lcm_p`; `lcm_lt` gives
  `lcm_q < lcm_p`; `retire_dvd` gives `b ∣ lcm(a_p, c)` for a retired `a_p`. -/

open Hex.Groebner.Native.Install

namespace HexGroebnerTheory.Refines.Install

/-! The plan of one installation. -/

/-- The inputs of one installation plan: arena geometry, the new leading
monomial's identifier and the considered active leading monomials. -/
structure Input where
  width : Nat
  arity : Nat
  count : Nat
  new : Nat
  arena : ByteArray
  leads : Array Nat

namespace Input
variable (F : Input) (less : Array Nat → Array Nat → Bool)

/-- The reference plan. -/
def plan : Plan := planWith less F.width F.arity F.count F.new F.arena F.leads

/-- Valid geometry. -/
def Valid : Prop := Install.Valid F.width F.arity F.count F.new F.arena F.leads

/-- Leading exponent vector `a_p` at position `p`. -/
def lead (p : Nat) : Array Nat := row F.arena F.width F.arity F.leads[p]!

/-- The new leading exponent vector `b`. -/
def newLead : Array Nat := row F.arena F.width F.arity F.new

/-- Pair LCM `lcm_p = max(a_p, b)`. -/
def lcm (p : Nat) : Array Nat := lcmVec F.arity (F.lead p) F.newLead

/-- Product criterion: `a_p` and `b` have disjoint supports. -/
def product (p : Nat) : Bool := coprime F.arity (F.lead p) F.newLead

/-- `b` divides `a_p`. -/
def divided (p : Nat) : Bool := F.lcm p == F.lead p

/-- The scan fold. -/
def scan : Scan := (List.range F.leads.size).foldl
  (fun s p => scanStep F.leads.size p (F.lcm p) (F.product p) (F.divided p) s) (scanInit F.leads.size)

/-- First positions of the distinct LCMs, in position order. -/
def firsts : List Nat := Install.firsts F.lcm F.leads.size

/-- Distinct LCMs, in first-occurrence order. -/
def vectors : Array (Array Nat) := (F.firsts.map F.lcm).toArray

/-- Group representatives, in first-occurrence order. -/
def reps : Array Nat := (F.firsts.map (repOf F.lcm F.product F.leads.size)).toArray

/-- Whether a group has a product pair, in first-occurrence order. -/
def repProducts : Array Bool := (F.firsts.map (productIn F.lcm F.product F.leads.size)).toArray

/-- Group indices in increasing LCM order. -/
def order : List Nat := sortGroups less F.vectors

/-- The group words: three per group in increasing LCM order. -/
def words : List Nat :=
  (List.range F.firsts.length).flatMap (entry F.vectors F.reps F.repProducts (F.order less))

theorem plan_eq_scan (hv : F.Valid) :
    F.plan less =
      { flags := F.scan.1,
        groups := (((List.range F.scan.2.2.2.2.1.size).mergeSort fun g h =>
            !less F.scan.2.2.2.1[h]! F.scan.2.2.2.1[g]!).foldl
          (fun t g => groupStep F.scan.2.2.2.1 F.scan.2.2.2.2.1 F.scan.2.2.2.2.2.1 g t)
          (#[], ByteArray.empty)).2,
        products := F.scan.2.1, duplicates := F.scan.2.2.2.2.2.2.1,
        retire := F.scan.2.2.2.2.2.2.2 } := by
  rw [plan, planWith_eq _ _ _ _ _ _ _ hv]
  rfl

theorem scanInv : ScanInv F.leads.size F.lcm F.product F.divided F.leads.size F.scan :=
  scanInv_fold _ _ _ _ (Nat.le_refl _)

theorem size_lcm (p : Nat) : (F.lcm p).size = F.arity := by simp [lcm, lcmVec]

theorem distinct : Distinct F.arity F.vectors where
  size g hg := by
    simp only [vectors, List.size_toArray, List.length_map] at hg
    rw [getElem!_pos _ g (by simpa [vectors] using hg)]
    simp [vectors, size_lcm]
  nodup := by
    simp only [vectors, List.toList_toArray]
    exact (firsts_nodup F.lcm _).map_on fun f hf g hg he => firsts_inj F.lcm hf hg he

theorem scan_vectors : F.scan.2.2.2.1 = F.vectors := by
  apply Array.toList_inj.1; rw [F.scanInv.vectors]; rfl

theorem scan_reps : F.scan.2.2.2.2.1 = F.reps := by
  apply Array.toList_inj.1; rw [F.scanInv.reps]; rfl

theorem scan_repProducts : F.scan.2.2.2.2.2.1 = F.repProducts := by
  apply Array.toList_inj.1; rw [F.scanInv.repProduct]; rfl

theorem length_order : (F.order less).length = F.firsts.length := by
  rw [order, (sortGroups_perm).length_eq]; simp [vectors]

/-- A valid plan is complete. -/
theorem status_spec (hv : F.Valid) : (F.plan less).status = 1 := by
  rw [F.plan_eq_scan less hv]

/-- **Flags.** One byte per position. -/
theorem flags_spec (hv : F.Valid) :
    (F.plan less).flags.size = F.leads.size ∧
      ∀ p < F.leads.size, (F.plan less).flags[p]! = (flagOf F.lcm F.product F.divided p).toUInt8 := by
  rw [F.plan_eq_scan less hv]
  have h := F.scanInv.flags
  refine ⟨?_, fun p hp => ?_⟩
  · have := congrArg List.length h
    simp only [List.length_map, List.length_range, Array.length_toList] at this
    exact this
  · rw [getElem!_data, ← Array.getElem!_toList, h, getElem!_pos _ p (by simpa using hp),
      List.getElem_map, List.getElem_range]

/-- **Products.** The increasing product positions. -/
theorem products_spec (hv : F.Valid) :
    (F.plan less).products = encode ((List.range F.leads.size).filter F.product) := by
  rw [F.plan_eq_scan less hv]; exact F.scanInv.products

/-- **Duplicates.** The number of positions counted as equal-LCM duplicates. -/
theorem duplicates_spec (hv : F.Valid) :
    (F.plan less).duplicates = ((List.range F.leads.size).filter (dup F.lcm F.product)).length := by
  rw [F.plan_eq_scan less hv]; exact F.scanInv.duplicates

/-- **Retirement.** The first position whose leading monomial `b` divides. -/
theorem retire_spec (hv : F.Valid) :
    (F.plan less).retire = ((List.range F.leads.size).find? F.divided).getD F.leads.size := by
  rw [F.plan_eq_scan less hv]; exact F.scanInv.retire

variable {cmp : Hex.Mono F.arity → Hex.Mono F.arity → Ordering} [Hex.IsMonomialOrder cmp]

/-- **Groups.** Three words per distinct LCM, in increasing term order. -/
theorem groups_spec (hv : F.Valid) (hless : Agrees less F.arity cmp) :
    (F.plan less).groups = encode (F.words less) := by
  rw [F.plan_eq_scan less hv, scan_vectors, scan_reps, scan_repProducts]
  have hsz : F.reps.size = F.vectors.size := by simp [reps, vectors]
  rw [hsz]
  change ((sortGroups less F.vectors).foldl (fun t g => groupStep F.vectors F.reps F.repProducts g t)
    (#[], ByteArray.empty)).2 = _
  have := groupFold hless F.distinct F.reps F.repProducts (Nat.le_refl (sortGroups less F.vectors).length)
  rw [List.take_length] at this
  rw [this]
  simp only [words, order]
  rw [show (sortGroups less F.vectors).length = F.firsts.length from F.length_order less]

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

/-- Flags of the `j`th distinct LCM: bit 0 a product representative, bit 1 dominated. -/
def groupFlags (j : Nat) : Nat :=
  (if F.repProducts[F.group less j]! = true then 1 else 0) +
    if dom F.vectors (F.group less j) = true then 2 else 0

theorem length_firsts_le : F.firsts.length ≤ F.leads.size := by
  have := List.length_filter_le (fun p => !seen F.lcm p) (List.range F.leads.size)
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

theorem reps_get {g : Nat} (hg : g < F.firsts.length) :
    F.reps[g]! = repOf F.lcm F.product F.leads.size F.firsts[g]! := by
  rw [getElem!_pos _ _ (by simpa [reps] using hg), getElem_firsts _ hg]; simp [reps]

theorem repProducts_get {g : Nat} (hg : g < F.firsts.length) :
    F.repProducts[g]! = productIn F.lcm F.product F.leads.size F.firsts[g]! := by
  rw [getElem!_pos _ _ (by simpa [repProducts] using hg), getElem_firsts _ hg]; simp [repProducts]

theorem firsts_spec {g : Nat} (hg : g < F.firsts.length) :
    F.firsts[g]! < F.leads.size ∧ seen F.lcm F.firsts[g]! = false := by
  rw [getElem_firsts _ hg]
  exact (mem_firsts F.lcm).1 (List.getElem_mem hg)

/-- The representative of a group is a position with the group's LCM; it is
the group's first product pair if one exists, and otherwise the group's first
position. -/
theorem rep_spec {j : Nat} (hj : j < F.firsts.length) :
    F.rep less j < F.leads.size ∧ F.lcm (F.rep less j) = F.lcm F.firsts[F.group less j]! ∧
      F.product (F.rep less j) = F.repProducts[F.group less j]! ∧
      (F.product (F.rep less j) = true →
        ∀ q < F.rep less j, F.lcm q = F.lcm (F.rep less j) → F.product q = false) ∧
      (F.product (F.rep less j) = false →
        (∀ q < F.leads.size, F.lcm q = F.lcm (F.rep less j) → F.product q = false) ∧
        ∀ q < F.rep less j, F.lcm q ≠ F.lcm (F.rep less j)) := by
  have hg := F.group_lt less hj
  obtain ⟨hf, hfs⟩ := F.firsts_spec hg
  rw [rep, reps_get _ hg, repProducts_get _ hg]
  rcases repOf_spec F.lcm F.product F.leads.size F.firsts[F.group less j]! with
    ⟨hp, hlt, hl, hP, hmin⟩ | ⟨hp, he, hall⟩
  · refine ⟨hlt, hl, by rw [hP, hp], fun _ q hq he => hmin q hq (he.trans hl), fun h => ?_⟩
    rw [hP] at h; cases h
  · rw [he]
    have hP : F.product F.firsts[F.group less j]! = false := hall _ hf rfl
    refine ⟨hf, rfl, ?_, ?_, ?_⟩
    · rw [hP, hp]
    · intro h; rw [hP] at h; cases h
    refine fun _ => ⟨hall, ?_⟩
    intro q hq he'
    have := (seen_eq_true F.lcm).2 ⟨q, hq, he'⟩
    rw [hfs] at this; cases this

/-- Groups are visited in strictly increasing LCM order. -/
theorem rep_increasing {cmp : Hex.Mono F.arity → Hex.Mono F.arity → Ordering}
    [Hex.IsMonomialOrder cmp] (hless : Agrees less F.arity cmp) {j j' : Nat} (hjj : j < j')
    (hj' : j' < F.firsts.length) :
    less (F.lcm (F.rep less j)) (F.lcm (F.rep less j')) = true := by
  have hj : j < F.firsts.length := by omega
  rw [(F.rep_spec less hj).2.1, (F.rep_spec less hj').2.1, ← vectors_get _ (F.group_lt less hj),
    ← vectors_get _ (F.group_lt less hj')]
  have hlen := F.length_order less
  have hj1 : j < (F.order less).length := by rw [hlen]; exact hj
  have hj2 : j' < (F.order less).length := by rw [hlen]; exact hj'
  have := List.pairwise_iff_getElem.1 (sortGroups_sorted hless F.distinct) j j' hj1 hj2 hjj
  simp only [group, getElem!_pos (F.order less) j hj1, getElem!_pos (F.order less) j' hj2]
  exact this

/-- Every considered position's LCM is the LCM of some group. -/
theorem exists_group {p : Nat} (hp : p < F.leads.size) :
    ∃ j < F.firsts.length, F.lcm (F.rep less j) = F.lcm p := by
  obtain ⟨f, hf, he⟩ := exists_first F.lcm hp
  change f ∈ F.firsts at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_iff_getElem.1 hf
  have hmem : g ∈ F.order less := (sortGroups_perm (less := less) (V := F.vectors)).symm.subset
    (List.mem_range.2 (by simpa [vectors] using hg))
  obtain ⟨j, hj, hjg⟩ := List.mem_iff_getElem.1 hmem
  have hj' : j < F.firsts.length := by rw [← F.length_order less]; exact hj
  refine ⟨j, hj', ?_⟩
  rw [(F.rep_spec less hj').2.1]
  simp only [group, getElem!_pos (F.order less) j hj, hjg, getElem_firsts _ hg]
  exact he

/-- A group is dominated exactly when some considered LCM properly divides its LCM. -/
theorem dom_iff {g : Nat} (hg : g < F.firsts.length) :
    dom F.vectors g = true ↔
      ∃ q < F.leads.size, F.lcm q ≠ F.lcm F.firsts[g]! ∧
        divides (F.lcm q) (F.lcm F.firsts[g]!) = true := by
  rw [dom_eq_true, ← vectors_get _ hg]
  have hvs : F.vectors.size = F.firsts.length := by simp [vectors]
  constructor
  · rintro ⟨h, hh, hne, hd⟩
    rw [hvs] at hh
    refine ⟨F.firsts[h]!, (F.firsts_spec hh).1, ?_, ?_⟩
    · rw [← vectors_get _ hh]; exact F.distinct.ne (by omega) (by omega) hne
    · rw [← vectors_get _ hh]; exact hd
  · rintro ⟨q, hq, hne, hd⟩
    obtain ⟨f, hf, he⟩ := exists_first F.lcm hq
    change f ∈ F.firsts at hf
    obtain ⟨h, hh, rfl⟩ := List.mem_iff_getElem.1 hf
    refine ⟨h, by omega, ?_, ?_⟩
    · rintro rfl; rw [vectors_get _ hh, getElem_firsts _ hh, he] at hne; exact hne rfl
    · rw [vectors_get _ hh, getElem_firsts _ hh, he]; exact hd

theorem words_spec (j : Nat) (hj : j < F.firsts.length) :
    (F.words less).length = 3 * F.firsts.length ∧ (F.words less)[3 * j]! = F.rep less j ∧
      (F.words less)[3 * j + 1]! = F.tested less j ∧ (F.words less)[3 * j + 2]! = F.groupFlags less j := by
  obtain ⟨hl, hg⟩ := flatMap_getElem (entry F.vectors F.reps F.repProducts (F.order less))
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

theorem groupFlags_le (j : Nat) : F.groupFlags less j ≤ 3 := by
  unfold groupFlags; split <;> split <;> omega

variable {cmp : Hex.Mono F.arity → Hex.Mono F.arity → Ordering} [Hex.IsMonomialOrder cmp]

/-- **Group words**, as `PairQueue.install` reads them. -/
theorem groups_read (hv : F.Valid) (hless : Agrees less F.arity cmp)
    (hn : F.leads.size ≤ 2 ^ 32) :
    (F.plan less).groups.size = 12 * F.firsts.length ∧
      ∀ j < F.firsts.length,
        (Hex.Groebner.Packed.read .u32 (F.plan less).groups (3 * j)).toNat = F.rep less j ∧
        (Hex.Groebner.Packed.read .u32 (F.plan less).groups (3 * j + 1)).toNat = F.tested less j ∧
        (Hex.Groebner.Packed.read .u32 (F.plan less).groups (3 * j + 2)).toNat = F.groupFlags less j := by
  rw [F.groups_spec less hv hless]
  have hm := F.length_firsts_le
  have hl := (F.words_spec less 0)
  have hbound : ∀ v ∈ F.words less, v < 2 ^ 32 := by
    intro v hv'
    simp only [words, List.mem_flatMap, List.mem_range] at hv'
    obtain ⟨j, hj, hvj⟩ := hv'
    simp only [entry, List.mem_cons, List.not_mem_nil, or_false] at hvj
    rcases hvj with rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le (F.rep_spec less hj).1 hn
    · have := F.tested_le less j; change F.tested less j < _; omega
    · have := F.groupFlags_le less j; change F.groupFlags less j < _; omega
  have hlen : (F.words less).length = 3 * F.firsts.length :=
    (flatMap_getElem (entry F.vectors F.reps F.repProducts (F.order less)) (fun _ => rfl) _).1
  refine ⟨by rw [size_encode, hlen]; omega, fun j hj => ?_⟩
  obtain ⟨-, h0, h1, h2⟩ := F.words_spec less j hj
  rw [read_encode _ hbound _ (by omega), read_encode _ hbound _ (by omega),
    read_encode _ hbound _ (by omega), ← getElem!_pos _ _ (by omega), ← getElem!_pos _ _ (by omega),
    ← getElem!_pos _ _ (by omega), h0, h1, h2]
  exact ⟨rfl, rfl, rfl⟩

/-- **Product words**, as `PairQueue.install` reads them. -/
theorem products_read (hv : F.Valid) (hn : F.leads.size ≤ 2 ^ 32) :
    (F.plan less).products.size = 4 * ((List.range F.leads.size).filter F.product).length ∧
      ∀ k (hk : k < ((List.range F.leads.size).filter F.product).length),
        (Hex.Groebner.Packed.read .u32 (F.plan less).products k).toNat =
          ((List.range F.leads.size).filter F.product)[k] := by
  rw [F.products_spec less hv]
  have hbound : ∀ v ∈ (List.range F.leads.size).filter F.product, v < 2 ^ 32 := by
    intro v hv'
    exact Nat.lt_of_lt_of_le (List.mem_range.1 (List.mem_filter.1 hv').1) hn
  exact ⟨size_encode _, fun k hk => read_encode _ hbound k hk⟩

/-- Flag bits: bit 0 the product criterion, bit 1 a counted duplicate, bit 2
the new leading monomial divides `a_p`. -/
theorem flag_bits (hv : F.Valid) {p : Nat} (hp : p < F.leads.size) :
    ((F.plan less).flags[p]! &&& 1 != 0) = F.product p ∧
      ((F.plan less).flags[p]! &&& 2 != 0) = dup F.lcm F.product p ∧
      ((F.plan less).flags[p]! &&& 4 == 0) = !F.divided p := by
  rw [(F.flags_spec less hv).2 p hp, flagOf]
  cases F.product p <;> cases F.divided p <;> cases dup F.lcm F.product p <;> decide

/-! Exponent facts. -/

theorem size_lead (p : Nat) : (F.lead p).size = F.arity := by simp [lead, row]

theorem size_newLead : F.newLead.size = F.arity := by simp [newLead, row]

theorem lcm_get (p : Nat) {i : Nat} (hi : i < F.arity) :
    (F.lcm p)[i]! = max (F.lead p)[i]! F.newLead[i]! := by
  rw [getElem!_pos _ i (by rw [size_lcm]; exact hi)]
  simp [lcm, lcmVec]

theorem product_iff (p : Nat) :
    F.product p = true ↔ ∀ i < F.arity, (F.lead p)[i]! = 0 ∨ F.newLead[i]! = 0 := by
  rw [product, coprime, Array.all_eq_true]
  simp

theorem lead_dvd_lcm (p : Nat) : divides (F.lead p) (F.lcm p) = true := by
  rw [divides_eq_true]
  intro i hi
  rw [size_lead] at hi
  rw [lcm_get _ _ hi]; omega

theorem newLead_dvd_lcm (p : Nat) : divides F.newLead (F.lcm p) = true := by
  rw [divides_eq_true]
  intro i hi
  rw [size_newLead] at hi
  rw [lcm_get _ _ hi]; omega

/-- `divided p` means `b` divides `a_p`. -/
theorem divided_iff (p : Nat) : F.divided p = true ↔ divides F.newLead (F.lead p) = true := by
  constructor
  · intro h
    have : F.lcm p = F.lead p := by simpa [divided] using h
    rw [← this]; exact F.newLead_dvd_lcm p
  · intro h
    rw [divides_eq_true] at h
    have : F.lcm p = F.lead p := by
      apply Array.ext (by rw [size_lcm, size_lead])
      intro i h1 h2
      rw [size_lcm] at h1
      have := h i (by rw [size_newLead]; exact h1)
      rw [← getElem!_pos _ i (by rw [size_lcm]; exact h1), ← getElem!_pos _ i h2, lcm_get _ _ h1]
      omega
    simp [divided, this]

theorem lcmVec_dvd {x y z : Array Nat} (hx : divides x z = true)
    (hy : divides y z = true) (hxs : x.size = F.arity) (hys : y.size = F.arity) :
    divides (lcmVec F.arity x y) z = true := by
  rw [divides_eq_true] at *
  intro i hi
  have hi' : i < F.arity := by simpa [lcmVec] using hi
  rw [getElem!_pos _ i hi]
  simp only [lcmVec, Array.getElem_map, Array.getElem_range]
  have := hx i (by omega); have := hy i (by omega)
  omega

/-- **Middle member.** A position `q` whose LCM divides `lcm_p` has its leading
monomial dividing `lcm_p`, and so does the LCM of the old pair `(a_p, a_q)`. -/
theorem middle {p q : Nat} (h : divides (F.lcm q) (F.lcm p) = true) :
    divides (F.lead q) (F.lcm p) = true ∧
      divides (lcmVec F.arity (F.lead p) (F.lead q)) (F.lcm p) = true := by
  have hq := divides_trans (by rw [size_lead, size_lcm]) (F.lead_dvd_lcm q) h
  exact ⟨hq, F.lcmVec_dvd (F.lead_dvd_lcm p) hq (F.size_lead p) (F.size_lead q)⟩

/-- A properly dividing LCM is strictly smaller in the term order. -/
theorem lcm_lt {p q : Nat} (h : divides (F.lcm q) (F.lcm p) = true) (hne : F.lcm q ≠ F.lcm p) :
    cmp (monoOf F.arity (F.lcm q)) (monoOf F.arity (F.lcm p)) = .lt :=
  cmp_lt_of_divides cmp (F.size_lcm q) (F.size_lcm p) h hne

/-- **Retirement.** If `b` divides `a_p`, it divides the LCM of every later pair with `a_p`. -/
theorem retire_dvd {p : Nat} (h : F.divided p = true) (c : Array Nat) :
    divides F.newLead (lcmVec F.arity (F.lead p) c) = true := by
  have hb := (F.divided_iff p).1 h
  rw [divides_eq_true] at hb ⊢
  intro i hi
  rw [size_newLead] at hi
  have := hb i (by rw [size_newLead]; exact hi)
  rw [getElem!_pos (lcmVec F.arity (F.lead p) c) i (by simpa [lcmVec] using hi)]
  simp only [lcmVec, Array.getElem_map, Array.getElem_range]
  omega

/-- The omission contract at one considered position `p`, for the pair of
`leads[p]` with the new index. -/
inductive Cover (F : Input) (less : Array Nat → Array Nat → Bool) (p : Nat) : Prop
  /-- (a) A product pair: `a_p` and `b` have disjoint supports. -/
  | product : F.product p = true → Cover F less p
  /-- (b) The representative of a non-product, non-dominated LCM group; this is
  the pair `PairQueue.install` queues. -/
  | minimal (j : Nat) : j < F.firsts.length → F.rep less j = p → F.product p = false →
      F.groupFlags less j = 0 → Cover F less p
  /-- (c) The representative of a non-product LCM group dominated by the LCM of
  another considered position `q`. -/
  | dominated (j q : Nat) : j < F.firsts.length → F.rep less j = p → F.product p = false →
      F.groupFlags less j = 2 → q < F.leads.size → F.lcm q ≠ F.lcm p →
      divides (F.lcm q) (F.lcm p) = true → Cover F less p
  /-- (d) A non-product, non-representative member of the equal-LCM group with
  representative `rep j`. -/
  | member (j : Nat) : j < F.firsts.length → F.rep less j ≠ p → F.product p = false →
      F.lcm (F.rep less j) = F.lcm p → Cover F less p

/-- **Omission contract.** Every considered position is a product pair, a
queued representative, a dominated representative, or a non-representative
member of an equal-LCM group. -/
theorem cover {p : Nat} (hp : p < F.leads.size) :
    Cover F less p := by
  cases hP : F.product p
  · obtain ⟨j, hj, hl⟩ := F.exists_group less hp
    by_cases hr : F.rep less j = p
    · obtain ⟨-, hlg, hprod, -⟩ := F.rep_spec less hj
      have hg := F.group_lt less hj
      have hrp : F.repProducts[F.group less j]! = false := by rw [← hprod, hr, hP]
      cases hd : dom F.vectors (F.group less j)
      · exact .minimal j hj hr hP (by simp [groupFlags, hrp, hd])
      · obtain ⟨q, hq, hne, hdiv⟩ := (F.dom_iff hg).1 hd
        rw [← hlg, hl] at hne hdiv
        exact .dominated j q hj hr hP (by simp [groupFlags, hrp, hd]) hq hne hdiv
    · exact .member j hj hr hP hl
  · exact .product hP

end Input

/-- info: 'HexGroebnerTheory.Refines.Install.Input.flags_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.flags_spec
/-- info: 'HexGroebnerTheory.Refines.Install.Input.flag_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.flag_bits
/-- info: 'HexGroebnerTheory.Refines.Install.Input.products_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.products_read
/-- info: 'HexGroebnerTheory.Refines.Install.Input.duplicates_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.duplicates_spec
/-- info: 'HexGroebnerTheory.Refines.Install.Input.retire_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Input.retire_spec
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
/-- info: 'HexGroebnerTheory.Refines.Install.plan_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms plan_eq
/-- info: 'HexGroebnerTheory.Refines.Install.less_eq_cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms less_eq_cmp

end HexGroebnerTheory.Refines.Install
