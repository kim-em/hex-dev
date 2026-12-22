/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Grow
public import HexGroebnerTheory.Refines.Settle.Close.Step
public import HexGroebnerTheory.Refines.Settle.Fuel.Basic
public import HexGroebnerTheory.Refines.Signature.Reducers
public import HexGroebnerTheory.Refines.Signature.Prepare.Rewrite
public import HexGroebnerTheory.Refines.Signature.Prepare.Steps
import all HexGroebner.Signature.Symbolic
import all HexGroebner.Runtime
import all HexGroebnerTheory.Refines.Signature.Prepare.Steps
import all HexGroebner.NativeSignature
import all HexGroebnerTheory.Refines.Signature.Reducers
import all HexGroebnerTheory.Refines.Settle.Queue.Basic

@[expose] public section

/-! Stability of signature symbolic preprocessing (`Signature.prepare`).

* `build_stable`: the reducer lookup of a labelled basis whose leading monomials
  lie in the arena is built without a matrix error; more than `2^24` distinct
  leading monomials is the index cap.
* `rewriter_stable`, `findPacked_stable`, `find_stable`: the rewriter scan and
  the reducer lookups are stable.
* `waves`: a loop over `[:limits.monomials + 1]` whose invariant bounds the
  iteration index is stable and ends by `done`.
* `prepare_stable`: symbolic preprocessing of a selection is stable on a
  labelled state whose leading monomials and rewriters lie in the arena and
  whose elements are canonical and nonzero. Its requirement includes
  `limits.monomials ≥ H.card`, for `H` the closure (`Reducers.hull_spec`) of the
  queued monomials under the reducer supports of the basis denotations: every
  wave then covers the rest of the queue and the queue never outgrows `H`.
-/

namespace HexGroebnerTheory.Refines.Settle.Symbolic
open Hex.Groebner Computation Grow
open HexGroebnerTheory.Refines.Signature.Lookup

variable {context : Context} {f : Flags}

/-- The leading monomials of the first `n` elements lie in the arena. -/
def Leads (state : Signature.State) (s : Workspace) : Prop :=
  ∀ k < state.basis.size, state.leadingAt k < s.table.count

theorem width_cases (T : MonomialTable) :
    T.width.bytes.toUInt8.toNat = 1 ∨ T.width.bytes.toUInt8.toNat = 2 ∨
      T.width.bytes.toUInt8.toNat = 4 := by
  cases h : T.width <;> simp [Width.bytes]

theorem width_toNat (T : MonomialTable) : T.width.bytes.toUInt8.toNat = T.width.bytes := by
  cases h : T.width <;> simp [Width.bytes]

theorem leads_size (state : Signature.State) (elements : Array Nat) :
    (elements.foldl (fun b k => Native.Signature.push32 b (state.leadingAt k)) {}).size =
      4 * elements.size := by
  have := (read_foldl_push32 (elements.toList.map state.leadingAt) ByteArray.empty).1
  rw [List.foldl_map] at this
  rw [← Array.foldl_toList]
  simpa using this

/-- The lead table of the leading monomials of listed elements of the arena. -/
theorem leadTable_some {s : Workspace} {state : Signature.State} (hT : TableValid s.table context.variables)
    (hl : Leads state s) {elements : Array Nat} (he : ∀ d ∈ elements, d < state.basis.size)
    (hs : (elements.foldl (fun b k => Native.Signature.push32 b (state.leadingAt k)) {}).size ≤
      4 * 16777216) :
    ∃ t, Native.Signature.leadTableCore s.table.width.bytes.toUInt8 context.variables
      s.table.exponents (elements.foldl (fun b k => Native.Signature.push32 b (state.leadingAt k)) {}) =
        some t := by
  have hsz := leads_size state elements
  have hrd : ∀ k < elements.size, Native.read (elements.foldl (fun b k =>
      Native.Signature.push32 b (state.leadingAt k)) {}) 4 (4 * k) = state.leadingAt elements[k]! := by
    intro k hk
    have := (read_foldl_push32 (elements.toList.map state.leadingAt) ByteArray.empty).2.2 k
      (by simpa using hk)
    rw [List.foldl_map] at this
    rw [← Array.foldl_toList, ← Nat.mod_eq_of_lt (leadingAt_lt state elements[k]!)]
    simpa [hk] using this
  have hw := width_toNat s.table
  have hb : 0 < s.table.width.bytes := by cases s.table.width <;> simp [Width.bytes]
  refine leadTableCore_some (width_cases _) ?_ (by omega) (by omega) fun ha k hk => ?_
  · rw [hT.exponents, hw, Nat.mul_assoc]; exact Nat.mul_mod_left _ _
  · rw [hT.exponents, hw, Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.mul_pos ha hb)]
    have hk' : k < elements.size := by omega
    rw [hrd k hk', getElem!_pos elements k hk']
    exact hl _ (he _ (Array.getElem_mem hk'))

theorem leadTable_eq (b : Bool) (w : UInt8) (a : Nat) (e l : ByteArray) :
    (if (b && decide (0 < a) && decide (a ≤ Native.Signature.maxArity)) = true then
      Native.Signature.leadTable w a e l else Native.Signature.leadTableCore w a e l) =
      Native.Signature.leadTableCore w a e l := by
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Native.Signature.leadTable, Native.Signature.leadTablePortable]
    rw [ite_eq_right (by simp only [Bool.or_eq_true, beq_iff_eq, gt_iff_lt, decide_eq_true_eq]; omega)]
  · rfl

/-- A branch that raises the index cap before its continuation. -/
theorem cap_ite {α : Type} {P : Workspace → Prop} {Q : α → Workspace → Prop} {c : Prop}
    [Decidable c] {k y : Limits → Hex.Groebner.Computation α}
    (hy : ¬ c → Stable f P y Q) :
    Stable f P (fun L => if c then (throw (.representation .index) : Hex.Groebner.Computation Unit) >>= (fun _ => k L)
      else y L) Q :=
  Stable.ite (fun _ => Stable.bind (Q := fun _ _ => False) (Stable.throw trivial)
    fun _ => Stable.of_false) hy

/-- A lookup table of at most `2^24` leads: its identifiers, vectors and masks. -/
def Shaped (arity : Nat) (R : Signature.Reducers) : Prop :=
  R.leads.size % 4 = 0 ∧ R.leads.size ≤ 4 * 16777216 ∧ R.table.ids = R.leads ∧
    R.table.vectors.size = 4 * arity * (R.leads.size / 4) ∧
    R.table.masks.size = 8 * (R.leads.size / 4)

/-- The reducer lookup of a labelled basis whose leading monomials lie in the
arena is built without a matrix error. -/
theorem build_stable (state : Signature.State) :
    Stable f (fun s => ArenaValid context s ∧ Leads state s)
      (fun L => Signature.Reducers.build context L state)
      (fun R s => (ArenaValid context s ∧ Leads state s) ∧ Shaped context.variables R) := by
  unfold Signature.Reducers.build
  dsimp only
  refine Stable.bind (Q := fun _ s => ArenaValid context s ∧ Leads state s)
    (Stable.spend _ fun _ h => h) fun _ => ?_
  refine Stable.bind (Q := fun (b : Std.HashMap Nat Nat) s =>
      (ArenaValid context s ∧ Leads state s) ∧ Best state state.basis.size b)
    ((Stable.forIn_range (Nat.zero_le _) (fun i (b : Std.HashMap Nat Nat) s =>
      (ArenaValid context s ∧ Leads state s) ∧ Best state i b)
      (fun (b : Std.HashMap Nat Nat) s => (ArenaValid context s ∧ Leads state s) ∧
        Best state state.basis.size b) (fun i _ _ b => ?_) fun _ _ h => h).weaken
      (fun _ h => ⟨h, fun lead d hd => by simp at hd, fun e he => absurd he (Nat.not_lt_zero _)⟩)
      fun _ _ h => h) fun best => ?_
  · refine Grow.assume fun hb => ?_
    have hb' := hb.step
    split
    · rename_i heq
      simp only [heq] at hb'
      exact Stable.pure _ fun _ h => ⟨h, hb'⟩
    · rename_i old heq
      simp only [heq] at hb'
      split
      · rename_i hbef
        simp only [hbef, ite_true] at hb'
        exact Stable.pure _ fun _ h => ⟨h, hb'⟩
      · rename_i hbef
        simp only [hbef, Bool.false_eq_true, ite_false] at hb'
        exact Stable.pure _ fun _ h => ⟨h, hb'⟩
  refine Grow.assume fun hAB => ?_
  obtain ⟨hA, -⟩ := hAB
  refine cap_ite fun hsz => ?_
  refine Stable.bind (Q := fun _ s => ArenaValid context s ∧ Leads state s)
    (Stable.allocate _ fun _ h => h) fun _ => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ h₀ => ?_
  · rw [table_of_values hv]
  obtain ⟨⟨hT, -⟩, hl⟩ := h₀
  simp only [leadTable_eq]
  have he : ∀ d ∈ (best.toArray.map (·.2)).qsort (Signature.Reducers.before state),
      d < state.basis.size := by
    intro d hd
    simp only [Array.mem_qsort, Array.mem_map, Std.HashMap.mem_toArray_iff_getElem?_eq_some,
      Prod.exists] at hd
    obtain ⟨lead, d', hd', rfl⟩ := hd
    exact (hA lead d' hd').1
  have h4 := leads_size state ((best.toArray.map (·.2)).qsort (Signature.Reducers.before state))
  obtain ⟨t, ht⟩ := leadTable_some hT hl he (by omega)
  rw [ht]
  obtain ⟨hid, -, -, ⟨hv, hm, -⟩, -⟩ := leadTableCore_spec ht
  exact Stable.pure _ fun _ h => ⟨h.1, by dsimp only; omega, by dsimp only; omega, hid, hv, hm⟩

theorem divides_work (T : MonomialTable) (w : Nat) :
    MonomialTable.divides { T with work := w } = MonomialTable.divides T := by
  funext a b; unfold MonomialTable.divides; rfl

theorem scan_work (T : MonomialTable) (w : Nat) :
    Native.Rewrite.scan { T with work := w } = Native.Rewrite.scan T := by
  funext o members schreyer rank target
  unfold Native.Rewrite.scan Native.Rewrite.scanPortable Native.Rewrite.step
  rw [divides_work, compare_work]

/-- The rewriter of a signature some member of whose index divides it. -/
theorem rewriter_stable (state : Signature.State) (a : Signature.Sig) :
    Stable f (fun s => ArenaValid context s ∧ ∃ members, state.members[a.index]? = some members ∧
        ∃ x ∈ members, s.table.divides (state.labels.schreyerAt x) a.schreyer = true)
      (fun L => Signature.rewriter context L state a) (fun _ s => ArenaValid context s) := by
  unfold Signature.rewriter
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ h₀ => ?_
  · rw [table_of_values hv]; simp only [scan_work]
  obtain ⟨-, members, hm, x, hx, hd⟩ := h₀
  dsimp only
  split
  rotate_left
  · rename_i hn; exact absurd hm (by simp_all)
  rename_i members' hm'
  rw [hm] at hm'
  cases hm'
  refine Stable.bind (Q := fun _ s => ArenaValid context s ∧ values s = values s₀)
    ((Stable.spend _ fun _ h => h).weaken (fun _ h => ⟨h.1.1, h.2⟩) fun _ _ h => h) fun _ => ?_
  obtain ⟨k, hk⟩ := HexGroebnerTheory.Refines.Signature.scan_some (order := context.order)
    (rank := state.rank) ⟨x, hx, hd⟩
  rw [hk]
  exact Stable.pure _ fun _ h => h.1

theorem reducersOn_eq (b : Bool) (w : UInt8) (a : Nat) (e : ByteArray)
    (t : Native.Signature.LeadTable) (l q : ByteArray) :
    (if (b && decide (0 < a) && decide (a ≤ Native.Signature.maxArity)) = true then
      Native.Signature.reducersOn w a e t l q else Native.Signature.reducersOnCore w a e t l q) =
      Native.Signature.reducersOnCore w a e t l q := by
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Native.Signature.reducersOn, Native.Signature.reducersOnPortable]
    rw [ite_eq_right (by simp only [Bool.or_eq_true, beq_iff_eq, gt_iff_lt, decide_eq_true_eq]; omega)]
  · rfl

/-- A packed lookup of at most `2^24` arena monomials in a shaped table raises no
matrix error. -/
theorem findPacked_stable (R : Signature.Reducers) (hR : Shaped context.variables R)
    (queries : ByteArray) (hq : queries.size % 4 = 0) (hqs : queries.size ≤ 4 * 16777216) :
    Stable f (fun s => ArenaValid context s ∧
        ∀ j < queries.size / 4, Native.read queries 4 (4 * j) < s.table.count)
      (fun L => Signature.Reducers.findPacked context L R queries)
      (fun _ s => ArenaValid context s) := by
  obtain ⟨hl, hls, hids, hv, hm⟩ := hR
  unfold Signature.Reducers.findPacked
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ h₀ => ?_
  · rw [table_of_values hv]
  obtain ⟨⟨hT, -⟩, hid⟩ := h₀
  simp only [reducersOn_eq]
  have hw := width_toNat s₀.table
  have hb : 0 < s₀.table.width.bytes := by cases s₀.table.width <;> simp [Width.bytes]
  obtain ⟨⟨found, work⟩, hr⟩ := reducersOnCore_some (width_cases s₀.table)
    (by rw [hT.exponents, hw, Nat.mul_assoc]; exact Nat.mul_mod_left _ _) hl hq hls (by omega)
    hids hv hm fun ha j hj => by
      rw [hT.exponents, hw, Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.mul_pos ha hb)]
      exact hid j hj
  rw [hr]
  dsimp only
  refine Stable.bind (Q := fun _ s => ArenaValid context s)
    ((Stable.spend _ fun _ h => h).weaken (fun _ h => h.1.1) fun _ _ h => h) fun _ => ?_
  exact Stable.pure _ fun _ h => h

/-- The work a failed arena operation reports. -/
def failWork : Except MonomialFailure Nat → Nat
  | .ok _ => 0
  | .error e => e.work

/-- The outcome of `product?` from that of the arena operation. -/
private def caught (tab : MonomialTable) (support : SupportWorkspace) :
    Except MonomialFailure Nat → Except ComputeError (Option Nat × Values)
  | .ok id => .ok (some id, ⟨{ tab with work := 0 }, support⟩)
  | .error e => match e.error with
    | .exponent | .degree => .ok (none, ⟨{ tab with work := 0 }, support⟩)
    | err => .error (Computation.tableError err)

/-- The guarded product `product?` is stable: an exponent or degree the arena
cannot represent is the result `none`, with the arena it left. -/
private theorem product?_stable (n q sc : Nat) (v₀ : Values) :
    Stable f (fun s => values s = v₀ ∧ TableValid s.table n)
      (fun L => Signature.product? L q sc)
      (fun o s => TableValid s.table n ∧ Extends v₀.table s.table ∧ s.support = v₀.support ∧
        ∀ id, o = some id → id < s.table.count ∧
          vec s.table n id = combineVec .product (vec v₀.table n q) (vec v₀.table n sc)) := by
  intro v
  generalize hr : MonomialTable.combineOwned (Arena.zero v₀.table) .product q sc (v₀.table.count + 1)
    (Arena.packedPeak v₀.table + v₀.table.bytes) (Arena.combineWork v₀.table) f.nativeMonomials = r₀
  obtain ⟨res, tab⟩ := r₀
  refine ⟨({ work := max (Arena.combineWork v₀.table) (max tab.work (failWork res)),
             packedBytes := Arena.packedPeak v₀.table + tab.bytes,
             monomials := v₀.table.count + 1 } : Need), caught tab v₀.support res, ?_⟩
  rintro s hv ⟨hv₀, hT⟩ L hL hc
  subst hv₀
  have hsame : Table.Same { s.table with work := 0 } s.table := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hT0 : TableValid (values s).table n := (Table.same_work s.table 0).valid hT
  have hA : (values s).table.arity = n := hT0.arity
  have hT1 : TableValid (values s).table (values s).table.arity := hA ▸ hT0
  have hbytes : s.table.bytes = (values s).table.bytes := (Arena.bytes_work s.table 0).symm
  have hnat : L.nativeMonomials = f.nativeMonomials := by rw [← hL]; rfl
  have hcw := hc.work
  have hcb := hc.packedBytes
  have hcm := hc.monomials
  simp only [packedUsage] at hcw hcb hcm
  obtain ⟨hrun, hsr⟩ := Arena.combine_shift hT1 .product q sc f.nativeMonomials (W := s.statistics.work)
    (mc := L.monomials) (mb := L.packedBytes - s.statistics.allocatedBytes) (mw := L.work)
    (mc' := (values s).table.count + 1) (mb' := Arena.packedPeak (values s).table + (values s).table.bytes)
    (mw' := Arena.combineWork (values s).table)
    ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
  rw [hr] at hrun hsr
  have hpost := Table.run_combine hT L .product q sc
  show Returns _ _ _ _ ((Signature.product? L q sc).run.run s)
  unfold Signature.product?
  rw [HexGroebnerTheory.Refines.Signature.run_tryCatch, HexGroebnerTheory.Refines.Signature.run_map]
  revert hpost
  simp only [Computation.combine, Computation.tableResult, ExceptT.run, ExceptT.mk, StateT.run, hnat]
  have e : { s.table with work := s.statistics.work } = { (values s).table with work := s.statistics.work } :=
    rfl
  rw [e, hrun]
  intro hpost
  have hv : vec (values s).table n = vec s.table n := (hsame.vec n).symm
  have hb2 := Arena.bytes_work tab (tab.work + s.statistics.work)
  cases res with
  | ok id =>
    simp only [Arena.shift, Except.mapError] at hpost ⊢
    obtain ⟨hv1, hx1, hs1, -, hid⟩ := hpost
    obtain ⟨-, -, h3, h4, -⟩ := hid id rfl
    simp only [failWork] at hcw
    refine ⟨rfl, rfl, ?_, hv1, hsame.extends.trans hx1, rfl, fun id' h => ?_⟩
    · constructor <;> simp only [packedUsage] <;> omega
    · cases h
      rw [hv]
      exact ⟨h3, h4⟩
  | error err =>
    simp only [Arena.Settled] at hsr
    simp only [Arena.shift, Except.mapError] at hpost ⊢
    obtain ⟨hv1, hx1, hs1, -, -⟩ := hpost
    simp only [failWork] at hcw
    rcases hsr with h | h | h | h <;> simp only [h, caught, Computation.tableError, Returns]
    all_goals first
      | exact ⟨rfl, trivial⟩
      | refine ⟨rfl, rfl, ?_, hv1, hsame.extends.trans hx1, rfl, fun id' h => by cases h⟩
        constructor <;> simp only [packedUsage, failWork, Pure.pure, ExceptT.pure, ExceptT.mk,
          StateT.pure] <;> omega

/-- Combined quotient and guarded product: the quotient of the arena
identifiers `m` and `l` is interned with every coordinate admitted. -/
private theorem candidate_stable (n m l sc : Nat) (v₀ : Values) :
    Stable f (fun s => values s = v₀ ∧ TableValid s.table n)
      (fun L => Signature.candidate L m l sc)
      (fun r s => TableValid s.table n ∧ Extends v₀.table s.table ∧ s.support = v₀.support ∧
        r.1 < s.table.count ∧
        vec s.table n r.1 = combineVec .quotient (vec v₀.table n m) (vec v₀.table n l) ∧
        ∀ i : Fin n, Admits .quotient (vec v₀.table n m)[i] (vec v₀.table n l)[i]) := by
  refine Stable.guard (fun _ => {}) (y := fun L => do
      let q ← Computation.combine L .quotient m l
      return (q, ← Signature.product? L q sc)) ?_
    fun s L _ _ _ => HexGroebnerTheory.Refines.Signature.candidate_eq L m l sc s
  refine Stable.bind (Stable.combine f n .quotient m l v₀) fun q => ?_
  refine Stable.of_values fun v₁ => ?_
  by_cases hex : ∃ s₁, CombinePost v₀.table v₀.support n .quotient m l q s₁ ∧ values s₁ = v₁
  swap
  · exact Stable.of_false.weaken (fun s h => hex ⟨s, h⟩) fun _ _ h => h
  obtain ⟨s₁, hc, rfl⟩ := hex
  refine Stable.bind ((product?_stable n q sc (values s₁)).weaken
    (fun s h => ⟨h.2, h.1.valid⟩) fun _ _ h => h) fun o => Stable.pure _ fun s h => ?_
  obtain ⟨hT, hx, hs, -⟩ := h
  have hx' : Extends s₁.table s.table := ⟨hx.arity, hx.count, hx.exponent⟩
  have hA : s₁.table.arity = n := hc.valid.arity
  refine ⟨hT, hc.extends.trans hx', hs.trans hc.support, Nat.lt_of_lt_of_le hc.lt hx'.count,
    ?_, hc.admits⟩
  show vec s.table n q = _
  rw [Table.Extends.vec hA hx' hc.lt]
  exact hc.eq

/-- The lookup of one arena monomial raises no matrix error. -/
theorem find_stable (R : Signature.Reducers) (hR : Shaped context.variables R) (monomial : Nat) :
    Stable f (fun s => ArenaValid context s ∧ monomial < s.table.count)
      (fun L => Signature.Reducers.find context L R monomial) (fun _ s => ArenaValid context s) := by
  unfold Signature.Reducers.find Signature.Reducers.findAll
  have hsz : (Native.Signature.push32 ∅ monomial).size = 4 := by simp
  refine Stable.bind (Stable.bind ((findPacked_stable R hR _ (by rw [hsz]) (by rw [hsz]; omega)).weaken
    (fun s h => ⟨h.1, fun j hj => ?_⟩) fun _ _ h => h) fun _ => Stable.pure _ fun _ h => h)
    fun _ => Stable.pure _ fun _ h => h
  rw [hsz] at hj
  obtain rfl : j = 0 := by omega
  have : Native.read (Native.Signature.push32 ∅ monomial) 4 0 = monomial % 2 ^ 32 :=
    read_push32_self (∅ : ByteArray) monomial
  simp only [Nat.mul_zero]
  rw [this, Nat.mod_eq_of_lt (by have := h.1.1.count; omega)]
  exact h.2

/-- A multiple through the reducer cache. -/
private theorem multiple_stable (state : Signature.State) (cache : ReducerCache)
    (source u : Nat) (v₀ : Values) :
    Stable f (fun s => values s = v₀ ∧ TableValid s.table context.variables ∧
        Cache.Valid s.table context.variables cache ∧
        Canonical context s.table state.basis[source]!.polynomial ∧ u < s.table.count)
      (fun L => Signature.multiple context L state cache source u)
      (fun r s => TableValid s.table context.variables ∧ Extends v₀.table s.table ∧
        s.support = v₀.support ∧ Cache.Valid s.table context.variables r.2 ∧
        Canonical context s.table r.1 ∧
        denotePoly context s.table r.1 = MvPolynomial.monomial (mono s.table context.variables u) 1 *
          denotePoly context s.table state.basis[source]!.polynomial) := by
  unfold Signature.multiple
  exact Stable.cachedMultiply f context cache _ u v₀

/-- A statistics update keeps every property of the arena and scratch. -/
theorem count_stable {R : MonomialTable → SupportWorkspace → Prop}
    (g : SignatureStatistics → SignatureStatistics) :
    Stable f (fun s => R s.table s.support)
      (fun _ => (modify fun s : Workspace => { s with statistics :=
        { s.statistics with signature := g s.statistics.signature } } : Hex.Groebner.Computation Unit))
      (fun _ s => R s.table s.support) :=
  Stable.modify _ id (fun _ => {}) (fun _ _ => rfl)
    (fun s _ => ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩)
    fun _ h => h

theorem count_eq {s : Workspace} {v : Values} (h : values s = v) : s.table.count = v.table.count := by
  rw [← h]; rfl

theorem extends_eq {s : Workspace} {v : Values} (h : values s = v) : Extends v.table s.table := by
  subst h; exact ⟨rfl, Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem extends_of_values {s : Workspace} {v : Values} (h : values s = v) :
    Extends s.table v.table := by
  subst h; exact ⟨rfl, Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem values_charged {s s' : Workspace} (h : Signature.Lookup.Charged s s') : values s' = values s := by
  rw [h]; rfl

/-- The facts about the labelled state over the starting arena that symbolic
preprocessing reads. -/
structure Ready (context : Context) (state : Signature.State) (selected : Array Signature.Sig)
    (T : MonomialTable) : Prop where
  leads : ∀ k < state.basis.size, state.leadingAt k < T.count
  canonical : ∀ k < state.basis.size, Canonical context T state.basis[k]!.polynomial
  nonzero : ∀ k < state.basis.size, 0 < state.basis[k]!.polynomial.size
  rewrite : ∀ a ∈ selected, ∃ members, state.members[a.index]? = some members ∧
    (∀ x ∈ members, x < state.basis.size) ∧ a.schreyer < T.count ∧ ∃ x ∈ members,
      state.labels.schreyerAt x < T.count ∧
      mono T context.variables (state.labels.schreyerAt x) ≤ mono T context.variables a.schreyer

/-- Facts of the starting workspace carried to the result of a step stated for
its values. -/
theorem lift {α : Type} {n : Nat} {P : Workspace → Prop} {Q : Workspace → α → Workspace → Prop}
    {x : Limits → Hex.Groebner.Computation α} (hP : ∀ s, P s → TableValid s.table n)
    (h : ∀ s₁, P s₁ → Stable f (fun s => values s = values s₁ ∧ TableValid s.table n) x (Q s₁)) :
    Stable f P x (fun a s => ∃ s₁, P s₁ ∧ Q s₁ a s) := by
  refine Stable.of_values fun v₁ => ?_
  by_cases hex : ∃ s₁, P s₁ ∧ values s₁ = v₁
  · obtain ⟨s₁, hp, rfl⟩ := hex
    exact (h s₁ hp).weaken (fun s hs => ⟨hs.2, hP s hs.1⟩) fun a s hq => ⟨s₁, hp, hq⟩
  · exact Stable.of_false.weaken (fun s hs => hex ⟨s, hs⟩) fun _ _ h => h

/-- The arena, scratch and cache of symbolic preprocessing over an extension of
the starting arena `T`. -/
def Sel (context : Context) (T : MonomialTable) (cache : ReducerCache) (s : Workspace) : Prop :=
  ArenaValid context s ∧ Cache.Valid s.table context.variables cache ∧ Extends T s.table

theorem Sel.extend {T : MonomialTable} {cache : ReducerCache} {s s' : Workspace}
    (h : Sel context T cache s) (hT : TableValid s'.table context.variables)
    (hx : Extends s.table s'.table) (hs : s'.support = s.support) : Sel context T cache s' :=
  ⟨⟨hT, hs ▸ h.1.2⟩, h.2.1.extend h.1.1.arity hx, h.2.2.trans hx⟩

theorem extends_values (s : Workspace) {T : MonomialTable} (h : Extends (values s).table T) :
    Extends s.table T := ⟨h.arity, h.count, h.exponent⟩

/-- Combining keeps the preprocessing invariant and interns the combination of
two arena identifiers, every coordinate admitted. -/
theorem combine_sel (T : MonomialTable) (cache : ReducerCache) (op : MonomialTable.Operation)
    (a b : Nat) :
    Stable f (Sel context T cache) (fun L => Computation.combine L op a b)
      (fun id s => Sel context T cache s ∧ a < s.table.count ∧ b < s.table.count ∧
        id < s.table.count ∧
        vec s.table context.variables id =
          combineVec op (vec s.table context.variables a) (vec s.table context.variables b) ∧
        ∀ i : Fin context.variables, Admits op (vec s.table context.variables a)[i]
          (vec s.table context.variables b)[i]) := by
  refine (lift (n := context.variables) (fun s h => h.1.1) fun s₁ _ =>
    Stable.combine f context.variables op a b (values s₁)).weaken (fun _ h => h) ?_
  rintro id s ⟨s₁, hs₁, hc⟩
  have hx := extends_values s₁ hc.extends
  have hA : s₁.table.arity = context.variables := hs₁.1.1.arity
  have ea : vec s.table context.variables a = vec s₁.table context.variables a :=
    Table.Extends.vec hA hx hc.left
  have eb : vec s.table context.variables b = vec s₁.table context.variables b :=
    Table.Extends.vec hA hx hc.right
  refine ⟨hs₁.extend hc.valid hx hc.support, Nat.lt_of_lt_of_le hc.left hx.count,
    Nat.lt_of_lt_of_le hc.right hx.count, hc.lt, ?_, ?_⟩
  · rw [ea, eb]; exact hc.eq
  · rw [ea, eb]; exact hc.admits

theorem sel_workOnly {T : MonomialTable} {cache : ReducerCache} {s s' : Workspace}
    (h : Sel context T cache s) (hw : HexGroebnerTheory.Refines.Queue.WorkOnly s s') :
    Sel context T cache s' := by
  rw [hw]; exact h

/-- The rewriter of a selected signature is a member of its index. -/
theorem rewriter_sel {T : MonomialTable} {state : Signature.State} {selected : Array Signature.Sig}
    (hr : Ready context state selected T) (cache : ReducerCache) {a : Signature.Sig}
    (ha : a ∈ selected) :
    Stable f (Sel context T cache) (fun L => Signature.rewriter context L state a)
      (fun k s => Sel context T cache s ∧ k < state.basis.size) := by
  obtain ⟨members, hm, hmem, hsa, x, hx, hsx, hdiv⟩ := hr.rewrite a ha
  refine (Stable.and_post (R := fun k s' => Sel context T cache s' ∧ k < state.basis.size)
    ((rewriter_stable state a).weaken (fun s h => ⟨h.1, members, hm, x, hx, ?_⟩)
      fun _ _ h => h) fun s L k s' h _ hrun => ?_).weaken (fun _ h => h) fun _ _ h => h.2
  · have hA := h.1.1.arity
    have hc : T.arity = context.variables := h.2.2.arity ▸ hA
    rw [HexGroebnerTheory.Refines.divides_iff h.1.1.coherent (Nat.lt_of_lt_of_le hsx h.2.2.count)
      (Nat.lt_of_lt_of_le hsa h.2.2.count), Preprocess.mono_ext hc h.2.2 hsx,
      Preprocess.mono_ext hc h.2.2 hsa]
    exact hdiv
  · obtain ⟨hw, members', hm', hk, -⟩ := HexGroebnerTheory.Refines.Signature.rewriter_spec hrun
    rw [hm] at hm'
    cases hm'
    exact ⟨sel_workOnly h hw, hmem k hk⟩

/-- The lookup of a monomial that the leading monomial of an element divides
names an element. -/
theorem find_sel {T : MonomialTable} {state : Signature.State} {cache : ReducerCache}
    {R : Signature.Reducers} {L₀ : Limits} {s₀ s₁ : Workspace}
    (hb : (Signature.Reducers.build context L₀ state).run.run s₀ = (.ok R, s₁))
    (hT0 : TableValid s₀.table context.variables) (hx₀ : Extends s₀.table T)
    (hsh : Shaped context.variables R) (lead k : Nat) (hk : k < state.basis.size)
    (extra : MonomialTable → Prop) :
    Stable f (fun s => (Sel context T cache s ∧ extra s.table) ∧ lead < s.table.count ∧
        mono s.table context.variables (state.leadingAt k) ≤ mono s.table context.variables lead)
      (fun L => Signature.Reducers.find context L R lead)
      (fun r s => (Sel context T cache s ∧ extra s.table) ∧ ∃ d, r = some d ∧
        d < state.basis.size) := by
  refine (Stable.and_post (R := fun r s' => (Sel context T cache s' ∧ extra s'.table) ∧ ∃ d,
      r = some d ∧ d < state.basis.size) ((find_stable R hsh lead).weaken
      (fun s h => ⟨h.1.1.1, h.2.1⟩) fun _ _ h => h) fun s L r s' h _ hrun => ?_).weaken
    (fun _ h => h) fun _ _ h => h.2
  have hrun' : (Signature.Reducers.find context L R lead).run.run s = (.ok r, s') := hrun
  have hm : lead < 2 ^ 32 := by have := h.1.1.1.1.count; omega
  have hx : Extends s₀.table s.table := hx₀.trans h.1.1.2.2
  obtain ⟨hw, hl⟩ := HexGroebnerTheory.Refines.Signature.Lookup.find_least hb h.1.1.1.1.arity
    hT0.exponents hx hm hrun'
  refine ⟨⟨sel_workOnly h.1.1 hw, by rw [hw]; exact h.1.2⟩, ?_⟩
  rcases r with _ | d
  · exact absurd h.2.2 (hl k hk)
  · exact ⟨d, rfl, hl.1⟩

/-- A loop over `[:limits.monomials + 1]` is stable when each iteration is and
the invariant bounds the iteration index by `M`: with `limits.monomials ≥ M`
the range bound is never reached, so the loop ends by `done`. -/
theorem waves {β : Type} {init : β} {B : Limits → Nat → β → Hex.Groebner.Computation (ForInStep β)}
    (M : Nat) (I : Nat → β → Workspace → Prop) (Q : β → Workspace → Prop)
    (hI : ∀ i b s, I i b s → i ≤ M)
    (step : ∀ i b, Stable f (I i b) (fun L => B L i b) (fun r s => match r with
      | .yield b => I (i + 1) b s
      | .done b => Q b s)) :
    Stable f (I 0 init) (fun L => forIn [:L.monomials + 1] init (B L)) Q := by
  suffices h : ∀ n i b, M + 1 - i = n →
      Stable f (I i b) (fun L => forIn (List.range' i (L.monomials + 1 - i)) b (B L)) Q from
    Stable.congr (h _ 0 init rfl) fun L _ => by
      rw [Std.Legacy.Range.forIn_eq_forIn_range']; simp
  intro n
  induction n with
  | zero =>
    intro i b hn
    exact Stable.of_false.weaken (fun s h => by have := hI _ _ _ h; omega) fun _ _ h => h
  | succ n ih =>
    intro i b hn
    refine Stable.guard (fun _ => { monomials := M })
      (y := fun L => forIn (i :: List.range' (i + 1) (L.monomials + 1 - (i + 1))) b (B L)) ?_ ?_
    · simp only [List.forIn_cons]
      refine Stable.bind (step i b) fun r => ?_
      cases r with
      | done b => exact Stable.pure b fun _ h => h
      | yield b => exact ih (i + 1) b (by omega)
    · intro s L hs _ hfit
      have hm : M ≤ L.monomials := hfit.monomials
      have := hI _ _ _ hs
      rw [show L.monomials + 1 - i = (L.monomials + 1 - (i + 1)) + 1 by omega, List.range'_succ]

private theorem compareSig_work (T : MonomialTable) (w : Nat) :
    Signature.compareSig { T with work := w } = Signature.compareSig T := by
  funext o a b; unfold Signature.compareSig; rw [compare_work]

private theorem compareSigValues_work (T : MonomialTable) (w : Nat) :
    Signature.compareSigValues { T with work := w } = Signature.compareSigValues T := rfl

private theorem values_work (T : MonomialTable) (w : Nat) :
    Signature.values { T with work := w } = Signature.values T := rfl

private theorem sortPositions_work (T : MonomialTable) (w : Nat) :
    Native.Vectors.sortPositions { T with work := w } = Native.Vectors.sortPositions T := by
  funext o sigs
  unfold Native.Vectors.sortPositions Native.Vectors.sortPositionsPortable
  rw [compareSig_work]

/-- A statistics update keeps every property that ignores the statistics. -/
theorem stat_stable {P : Workspace → Prop} (hP : ∀ s st, P s → P { s with statistics := st })
    (g : SignatureStatistics → SignatureStatistics) :
    Stable f P
      (fun _ => (modify fun s : Workspace => { s with statistics :=
        { s.statistics with signature := g s.statistics.signature } } : Hex.Groebner.Computation Unit))
      (fun _ => P) :=
  Stable.modify _ id (fun _ => {}) (fun _ _ => rfl)
    (fun s _ => ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩)
    fun s h => hP s _ h

/-- A step stated for its values keeps every property that survives arena
extension with unchanged scratch. -/
theorem framed {α : Type} {n : Nat} {X Y : Workspace → Prop}
    {x : Limits → Hex.Groebner.Computation α}
    {Q : α → Workspace → Prop} (hX : ∀ s, X s → TableValid s.table n)
    (hg : ∀ s s', X s → TableValid s'.table n → Extends s.table s'.table →
      s'.support = s.support → X s')
    (h : ∀ s₁, X s₁ → Y s₁ → Stable f (fun s => values s = values s₁ ∧ TableValid s.table n) x
      (fun a s => TableValid s.table n ∧ Extends (values s₁).table s.table ∧
        s.support = (values s₁).support ∧ Q a s)) :
    Stable f (fun s => X s ∧ Y s) x (fun a s => X s ∧ Q a s) :=
  (lift (fun s h => hX s h.1) fun s₁ h₁ => h s₁ h₁.1 h₁.2).weaken (fun _ h => h)
    fun _ s ⟨s₁, h₁, hT, hx, hs, hq⟩ => ⟨hg s₁ s h₁.1 hT (extends_values s₁ hx) hs, hq⟩

variable (context) in
/-- The wave-loop frame: valid arena and scratch over extensions of `T` and
`T₂`, queued identifiers in the arena whose monomials lie in `H`, and at least
`size₀` of them. -/
def Frame (T T₂ : MonomialTable) (H : Finset (Fin context.variables →₀ ℕ)) (size₀ : Nat)
    (s : Workspace) : Prop :=
  ArenaValid context s ∧ Extends T s.table ∧ Extends T₂ s.table ∧ Fuel.Hulled H s ∧
    (∀ id ∈ s.support.queue, id < s.table.count) ∧ size₀ ≤ s.support.queue.size

theorem Frame.grow {T T₂ : MonomialTable} {H : Finset (Fin context.variables →₀ ℕ)} {size₀ : Nat}
    {s s' : Workspace} (h : Frame context T T₂ H size₀ s)
    (hT : TableValid s'.table context.variables) (hx : Extends s.table s'.table)
    (hs : s'.support = s.support) : Frame context T T₂ H size₀ s' := by
  obtain ⟨⟨hv, hS⟩, h1, h2, hH, hlt, hsz⟩ := h
  refine ⟨⟨hT, hs ▸ hS⟩, h1.trans hx, h2.trans hx, ?_, ?_, by rw [hs]; exact hsz⟩
  · exact hH.step hv.arity hx hlt fun id hid => .inl (by rw [hs] at hid; exact hid)
  · intro id hid; rw [hs] at hid; exact Nat.lt_of_lt_of_le (hlt id hid) hx.count

variable (context) in
/-- The invariant of a wave: the frame, an extension of the wave's starting
arena `T₃`, and a valid cache. -/
def Wave (T T₂ T₃ : MonomialTable) (H : Finset (Fin context.variables →₀ ℕ)) (size₀ : Nat)
    (cache : ReducerCache) (w : Workspace) : Prop :=
  Frame context T T₂ H size₀ w ∧ Extends T₃ w.table ∧ Cache.Valid w.table context.variables cache

theorem Wave.grow {T T₂ T₃ : MonomialTable} {H : Finset (Fin context.variables →₀ ℕ)}
    {size₀ : Nat} {cache : ReducerCache} {s s' : Workspace}
    (h : Wave context T T₂ T₃ H size₀ cache s) (hT : TableValid s'.table context.variables)
    (hx : Extends s.table s'.table) (hs : s'.support = s.support) :
    Wave context T T₂ T₃ H size₀ cache s' :=
  ⟨h.1.grow hT hx hs, h.2.1.trans hx, h.2.2.extend h.1.1.1.arity hx⟩

theorem mono_values {s s' : Workspace} (h : values s = values s') (n id : Nat) :
    mono s.table n id = mono s'.table n id := by
  rw [table_of_values h]; rfl

theorem to_values {T : MonomialTable} {s : Workspace} (h : Extends T s.table) :
    Extends T (values s).table := ⟨h.arity, h.count, h.exponent⟩

/-- The packed wave names arena identifiers below any bound of its entries. -/
theorem wave_reads (wave : Array Nat) {c : Nat} (hc : c ≤ 2 ^ 32)
    (h : ∀ j < wave.size, wave[j]! < c) :
    (wave.foldl Native.Signature.push32 ∅).size % 4 = 0 ∧
      (∀ j < (wave.foldl Native.Signature.push32 ∅).size / 4,
        Native.read (wave.foldl Native.Signature.push32 ∅) 4 (4 * j) < c) ∧
      (wave.foldl Native.Signature.push32 ∅).size = 4 * wave.size := by
  have hp := read_foldl_push32 wave.toList ByteArray.empty
  rw [Array.foldl_toList] at hp
  obtain ⟨hsz, -, hread⟩ := hp
  have hsz' : (wave.foldl Native.Signature.push32 ∅).size = 4 * wave.size := by
    change (wave.foldl Native.Signature.push32 ByteArray.empty).size = _
    rw [hsz]; simp
  refine ⟨by omega, fun j hj => ?_, hsz'⟩
  rw [hsz'] at hj
  have hj' : j < wave.size := by omega
  have := hread j (by simpa using hj')
  simp only [ByteArray.size_empty, Nat.zero_add, Array.getElem!_toList] at this
  change Native.read (wave.foldl Native.Signature.push32 ByteArray.empty) 4 (4 * j) < c
  rw [this, Nat.mod_eq_of_lt (by have := h j hj'; omega)]
  exact h j hj'

/-- A row multiple of an element canonical over the starting arena keeps the
preprocessing invariant with the new cache. -/
private theorem multiple_sel {T : MonomialTable} (state : Signature.State) (cache : ReducerCache)
    (k u : Nat) (hA : T.arity = context.variables)
    (hcan : Canonical context T state.basis[k]!.polynomial) :
    Stable f (fun s => Sel context T cache s ∧ u < s.table.count)
      (fun L => Signature.multiple context L state cache k u)
      (fun r s => Sel context T r.2 s ∧ Canonical context s.table r.1 ∧
        denotePoly context s.table r.1 = MvPolynomial.monomial (mono s.table context.variables u) 1 *
          denotePoly context s.table state.basis[k]!.polynomial) := by
  refine (lift (n := context.variables) (fun s h => h.1.1.1) fun s₁ h₁ =>
    (multiple_stable state cache k u (values s₁)).weaken (fun s h => ?_) fun _ _ h => h).weaken
    (fun _ h => h) ?_
  · have hx : Extends s₁.table s.table := (extends_of_values rfl).trans (extends_eq h.1)
    have hA₁ : s₁.table.arity = context.variables := h₁.1.1.1.arity
    refine ⟨h.1, h.2, h₁.1.2.1.extend hA₁ hx, (hcan.extend hA h₁.1.2.2).extend hA₁ hx, ?_⟩
    rw [count_eq h.1]; exact h₁.2
  · rintro r s ⟨s₁, h₁, hT, hx, hsup, hc, hcan', hden⟩
    exact ⟨⟨⟨hT, hsup ▸ h₁.1.1.2⟩, hc, h₁.1.2.2.trans (extends_values s₁ hx)⟩, hcan', hden⟩

/-- **Symbolic preprocessing is stable** on a labelled state that is `Ready`
over the starting arena, and keeps the arena and scratch valid. -/
theorem prepare_stable (state : Signature.State) (cache : ReducerCache)
    (selected : Array Signature.Sig) (v : Values) (hr : Ready context state selected v.table) :
    Stable f (fun s => values s = v ∧ ArenaValid context s ∧
        Cache.Valid s.table context.variables cache)
      (fun L => Signature.prepare context L state cache selected)
      (fun _ s => ArenaValid context s) := by
  unfold Signature.prepare
  refine Stable.bind (Q := fun R s => values s = v ∧ ArenaValid context s ∧
      Cache.Valid s.table context.variables cache ∧ Shaped context.variables R ∧
      ∃ L s₀, (Signature.Reducers.build context L state).run.run s₀ = (.ok R, s) ∧ values s₀ = v ∧
        ArenaValid context s₀)
    ((Stable.and_post (R := fun R s' => ∃ L s₀, (Signature.Reducers.build context L state).run.run
        s₀ = (.ok R, s') ∧ values s₀ = v ∧ Cache.Valid s₀.table context.variables cache ∧
        ArenaValid context s₀)
      ((build_stable (f := f) (context := context) state).weaken
      (fun s h => ⟨h.2.1, fun k hk => by rw [count_eq h.1]; exact hr.leads k hk⟩)
      fun _ _ h => h) fun s L R s' h _ hrun => ⟨L, s, hrun, h.1, h.2.2, h.2.1⟩).weaken
      (fun _ h => h) fun R s' h => ?_)
    fun R => ?_
  · obtain ⟨⟨⟨hA, -⟩, hsh⟩, L, s₀, hrun, hv, hc, hA₀⟩ := h
    have hch := (HexGroebnerTheory.Refines.Signature.Lookup.build_spec hrun).1
    have ht : s'.table = s₀.table := by rw [hch]
    refine ⟨by rw [values_charged hch, hv], hA, by rw [ht]; exact hc, hsh, L, s₀, hrun, hv, hA₀⟩
  refine (Grow.assume (P := Sel context v.table cache) (C := Shaped context.variables R ∧
      ∃ L s₀ s₁, (Signature.Reducers.build context L state).run.run s₀ = (.ok R, s₁) ∧
        values s₀ = v ∧ ArenaValid context s₀) fun hC => ?_).weaken
    (fun s h => ⟨⟨h.2.1, h.2.2.1, extends_eq h.1⟩, h.2.2.2.1,
      let ⟨L, s₀, hb, hv, hA⟩ := h.2.2.2.2; ⟨L, s₀, s, hb, hv, hA⟩⟩) fun _ _ h => h
  obtain ⟨hsh, L₀, s₀, s₁, hb, hv₀, hA₀⟩ := hC
  have hx₀ : Extends s₀.table v.table := extends_of_values hv₀
  refine Stable.bind (Q := fun (acc : ReducerCache × Array Signature.Row) s =>
      Sel context v.table acc.1 s)
    ((Stable.forIn_array (fun _ (acc : ReducerCache × Array Signature.Row) s =>
        Sel context v.table acc.1 s)
      (fun (acc : ReducerCache × Array Signature.Row) s => Sel context v.table acc.1 s)
      (fun pre a suf hxs acc => ?_) fun _ _ h => h).weaken (fun _ h => h) fun _ _ h => h)
    fun acc => ?_
  · have ha : a ∈ selected := by rw [← Array.mem_toList_iff, hxs]; simp
    refine Stable.bind (rewriter_sel hr acc.1 ha) fun k => ?_
    refine Grow.assume fun hk => ?_
    refine Stable.bind (combine_sel v.table acc.1 .quotient a.schreyer
      (state.labels.schreyerAt k)) fun q => ?_
    refine Stable.bind (Q := fun lead s => (Sel context v.table acc.1 s ∧ q < s.table.count) ∧
        lead < s.table.count ∧
        mono s.table context.variables (state.leadingAt k) ≤ mono s.table context.variables lead)
      ((combine_sel v.table acc.1 .product q (state.leadingAt k)).weaken (fun s h => h.1)
        fun lead s h => ⟨⟨h.1, h.2.1⟩, h.2.2.2.1, by
          rw [Multiply.mono_product h.2.2.2.2.1]; exact le_add_self⟩) fun lead => ?_
    refine Stable.bind (find_sel hb hA₀.1 (hx₀.trans (Extends.refl _)) hsh lead k hk
      (fun T => q < T.count)) fun r => ?_
    refine Grow.assume fun hr' => ?_
    obtain ⟨d, rfl, hd⟩ := hr'
    dsimp only
    split
    · exact Stable.bind (Q := fun _ s => Sel context v.table acc.1 s)
        ((count_stable (R := fun T S => (TableValid T context.variables ∧
          Support.SupportValid S) ∧ Cache.Valid T context.variables acc.1 ∧ Extends v.table T)
          fun g => { g with singular := g.singular + 1 }).weaken
        (fun s (h : Sel context v.table acc.1 s ∧ q < s.table.count) => h.1) fun _ _ h => h)
        fun _ => Stable.pure _ fun _ h => h
    · have hAv : v.table.arity = context.variables := by
        have := hx₀.arity; have := hA₀.1.arity; omega
      exact Stable.bind (multiple_sel state acc.1 k q hAv (hr.canonical k hk))
        fun ⟨p, next⟩ => Stable.pure _ fun _ h => h.1
  dsimp only
  split
  · rename_i largest _
    refine Stable.bind (Q := fun _ s => Sel context v.table acc.1 s ∧ s.support.queue = #[])
      ((resetSupport_stable (P := Sel context v.table acc.1)).weaken (fun _ h => h)
        fun _ s' ⟨s, hs, h⟩ => ?_) fun _ => ?_
    · obtain ⟨hS, hq, -, -, ht, -⟩ := h hs.1.2
      exact ⟨⟨⟨by rw [ht]; exact hs.1.1, hS⟩, by rw [ht]; exact hs.2.1, by rw [ht]; exact hs.2.2⟩, hq⟩
    refine Stable.bind (Q := fun _ s => Sel context v.table acc.1 s ∧
        ∀ id ∈ s.support.queue, id < s.table.count)
      ((Stable.forIn_array (fun _ _ s => Sel context v.table acc.1 s ∧
          ∀ id ∈ s.support.queue, id < s.table.count) (fun _ s => Sel context v.table acc.1 s ∧
          ∀ id ∈ s.support.queue, id < s.table.count) (fun pre r suf _ _ => ?_)
          fun _ _ h => h).weaken (fun s h => ⟨h.1, by simp [h.2]⟩) fun _ _ h => h) fun _ => ?_
    · refine Stable.bind (Stable.spend (Q := fun _ s => Sel context v.table acc.1 s ∧
          ∀ id ∈ s.support.queue, id < s.table.count) _ fun _ h => h) fun _ => ?_
      refine Stable.bind (Q := fun _ s => Sel context v.table acc.1 s ∧
          ∀ id ∈ s.support.queue, id < s.table.count)
        ((queueSupport_stable (P := fun s => Sel context v.table acc.1 s ∧
          ∀ id ∈ s.support.queue, id < s.table.count) r.polynomial.support).weaken (fun _ h => h)
          fun _ s' ⟨s, hs, h⟩ => ?_) fun _ => Stable.pure _ fun _ h => h
      obtain ⟨hS, hq, hids, ht, -⟩ := h hs.1.1.2
      refine ⟨⟨⟨by rw [ht]; exact hs.1.1.1, hS⟩, by rw [ht]; exact hs.1.2.1, by rw [ht]; exact hs.1.2.2⟩,
        fun id hid => ?_⟩
      rw [Array.mem_def, hq, Support.mem_enqueue] at hid
      rw [ht]
      rcases hid with hid | hid
      · exact hs.2 id (Array.mem_def.mpr hid)
      · exact hids id hid
    refine Close.of_witness fun s₂ h₂ => ?_
    have hspec := Reducers.hull_spec (m := order context)
      ((List.range state.basis.size).map fun k =>
        denotePoly context v.table state.basis[k]!.polynomial).toFinset
      (s₂.support.queue.toList.map (mono s₂.table context.variables)).toFinset
    generalize Hull.hull _ _ = H at hspec
    obtain ⟨hseed, hclosed⟩ := hspec
    refine Stable.bind (Q := fun (b : ReducerCache × Array Signature.Row × Nat × Nat) w =>
        ArenaValid context w ∧ (∀ id ∈ w.support.queue, id < w.table.count) ∧
        w.support.queue.size ≤ b.2.2.1)
      ((waves H.card (fun i (b : ReducerCache × Array Signature.Row × Nat × Nat) w =>
          Frame context v.table s₂.table H 0 w ∧ Cache.Valid w.table context.variables b.1 ∧
          b.2.2.2 = b.2.2.1 ∧ i ≤ b.2.2.1 ∧ b.2.2.1 ≤ w.support.queue.size) _
        (fun i b w h => ?_) fun i b => ?_).weaken (fun s h => ?_) fun _ _ h => h) fun b => ?_
    · obtain ⟨⟨⟨hT, hS⟩, -, -, hH, hlt, -⟩, -, -, hi, hc⟩ := h
      have := hH.card hT.coherent hS hlt
      omega
    · obtain ⟨cache, rows, cursor, visited⟩ := b
      dsimp only
      refine Stable.get_bind (fun L s s' _ _ _ hv => by rw [support_of_values hv])
        fun s₃ h₃ => ?_
      obtain ⟨hF₃, hC₃, hvis, hi, hcur⟩ := h₃
      have hq3 : s₃.support.queue.size ≤ H.card :=
        hF₃.2.2.2.1.card hF₃.1.1.coherent hF₃.1.2 hF₃.2.2.2.2.1
      by_cases hc : s₃.support.queue.size ≤ cursor
      · have e : ∀ L : Limits, (decide (cursor ≥ s₃.support.queue.size) ||
            decide (visited ≥ L.monomials)) = true := by simp [hc]
        simp only [e, ↓reduceIte]
        exact Stable.pure _ fun s ⟨h, hv⟩ =>
          ⟨h.1.1, h.1.2.2.2.2.1, by rw [support_of_values hv]; exact hc⟩
      apply Stable.guard (fun _ => { monomials := H.card })
      case e =>
        intro s L hs _ hfit
        have hm : H.card ≤ L.monomials := hfit.monomials
        have h1 : (decide (cursor ≥ s₃.support.queue.size) ||
            decide (visited ≥ L.monomials)) = false := by simp; omega
        have h2 : min s₃.support.queue.size (cursor + min 16777216 (L.monomials - visited)) =
            min s₃.support.queue.size (cursor + 16777216) := by omega
        rw [h1, h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hA₃ : s₃.table.arity = context.variables := hF₃.1.1.arity
      have hAv : v.table.arity = context.variables := by
        have := hx₀.arity; have := hA₀.1.arity; omega
      generalize hwave : s₃.support.queue.extract cursor
        (min s₃.support.queue.size (cursor + 16777216)) = wave
      have hsize : wave.size = min s₃.support.queue.size (cursor + 16777216) - cursor := by
        rw [← hwave]; simp
      have hmem : ∀ j < wave.size, wave[j]! ∈ s₃.support.queue := fun j hj => by
        rw [getElem!_pos wave j hj]
        subst hwave
        obtain ⟨m, hm, hx⟩ := Array.mem_extract_iff_getElem.mp (Array.getElem_mem hj)
        rw [← hx]; exact Array.getElem_mem _
      have hlt3 : ∀ j < wave.size, wave[j]! < s₃.table.count := fun j hj =>
        hF₃.2.2.2.2.1 _ (hmem j hj)
      have hH3 : ∀ j < wave.size, mono s₃.table context.variables wave[j]! ∈ H := fun j hj =>
        hF₃.2.2.2.1 _ (hmem j hj)
      obtain ⟨hq4, hreads, hqsz⟩ := wave_reads wave (c := s₃.table.count)
        (by have := hF₃.1.1.count; omega) hlt3
      -- the lookup of the wave
      refine Stable.bind (Q := fun found w => (Frame context v.table s₂.table H
          s₃.support.queue.size w ∧ Extends s₃.table w.table ∧
          Cache.Valid w.table context.variables cache) ∧
          ∀ j < wave.size, ∀ d, R.entry found j = some d → d < state.basis.size ∧
            mono s₃.table context.variables (state.leadingAt d) ≤
              mono s₃.table context.variables wave[j]!)
        ((Stable.and_post (R := fun found w => (Frame context v.table s₂.table H
            s₃.support.queue.size w ∧ Extends s₃.table w.table ∧
            Cache.Valid w.table context.variables cache) ∧
            ∀ j < wave.size, ∀ d, R.entry found j = some d → d < state.basis.size ∧
              mono s₃.table context.variables (state.leadingAt d) ≤
                mono s₃.table context.variables wave[j]!)
          ((findPacked_stable R hsh _ hq4 (by omega)).weaken (fun s h => ⟨h.1.1.1, fun j hj => by
            rw [count_eq h.2]; exact hreads j hj⟩) fun _ _ h => h)
          fun s L found s' h _ hrun => ?_).weaken (fun _ h => h) fun _ _ h => h.2) fun found => ?_
      · obtain ⟨⟨hF, hC, -, -, -⟩, hv⟩ := h
        have hx₃ : Extends s₃.table s.table := (extends_of_values rfl).trans (extends_eq hv)
        have hrun' : (Signature.Reducers.findPacked context L R
            (wave.foldl Native.Signature.push32 ∅)).run.run s = (.ok found, s') := hrun
        obtain ⟨hw, hl⟩ := findPacked_wave hb hF.1.1.arity hA₀.1.exponents
          (hx₀.trans hF.2.1) (fun j hj => by have := hlt3 j hj; have := hF₃.1.1.count; omega) hrun'
        rw [hw]
        refine ⟨⟨?_, hx₃, hC⟩, fun j hj d hd => ?_⟩
        · obtain ⟨hA, h1, h2, h3, h4, -⟩ := hF
          exact ⟨hA, h1, h2, h3, h4, by
            show _ ≤ s.support.queue.size; rw [support_of_values hv]⟩
        · have := hl j hj
          rw [hd] at this
          exact ⟨this.1, by rw [← mono_values hv, ← mono_values hv]; exact this.2.1⟩
      refine Grow.assume fun hC => ?_
      refine Stable.bind (Q := fun (acc : ReducerCache × Array Signature.Row) w =>
          Frame context v.table s₂.table H s₃.support.queue.size w ∧ Extends s₃.table w.table ∧
          Cache.Valid w.table context.variables acc.1)
        ?loop fun ⟨c', r'⟩ => Stable.pure _ fun w h =>
          ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1, Nat.zero_le _⟩, h.2.2,
            by dsimp only; omega, by dsimp only; omega,
            le_trans (by dsimp only; omega) h.1.2.2.2.2.2⟩
      case loop =>
      unfold Signature.addReducers
      refine Stable.bind (Q := fun (acc : ReducerCache × Array Signature.Row) w =>
          Frame context v.table s₂.table H s₃.support.queue.size w ∧ Extends s₃.table w.table ∧
          Cache.Valid w.table context.variables acc.1) ?inner fun ⟨c', r'⟩ => Stable.pure _ fun _ h => h
      case inner =>
      refine Stable.forIn_range (init := (cache, rows)) (Nat.zero_le _)
        (fun _ (acc : ReducerCache × Array Signature.Row) w =>
          Frame context v.table s₂.table H s₃.support.queue.size w ∧ Extends s₃.table w.table ∧
          Cache.Valid w.table context.variables acc.1)
        (fun (acc : ReducerCache × Array Signature.Row) w =>
          Frame context v.table s₂.table H s₃.support.queue.size w ∧ Extends s₃.table w.table ∧
          Cache.Valid w.table context.variables acc.1) (fun j _ hj acc => ?_) fun _ _ h => h
      have hjm : wave[j]! < s₃.table.count := hlt3 j hj
      split
      rotate_left
      · exact Stable.pure _ fun _ h => h
      rename_i d hd
      obtain ⟨hdN, hdiv⟩ := hC j hj d hd
      have hlead : state.leadingAt d < v.table.count := hr.leads d hdN
      have hlead3 : state.leadingAt d < s₃.table.count := Nat.lt_of_lt_of_le hlead hF₃.2.1.count
      obtain ⟨xq, hxq⟩ : ∃ xq, xq = mono s₃.table context.variables wave[j]! -
          mono s₃.table context.variables (state.leadingAt d) := ⟨_, rfl⟩
      refine Stable.bind (Q := fun r w => Wave context v.table s₂.table s₃.table H
          s₃.support.queue.size acc.1 w ∧ r.1 < w.table.count ∧ mono w.table context.variables r.1 = xq)
        ((framed (Y := fun _ => True) (fun s h => h.1.1.1) (fun s s' h hT hx hs => Wave.grow h hT hx hs)
          fun s₁ h₁ _ => ?_).weaken (fun s h => ⟨h, trivial⟩) fun _ _ h => h) fun r => ?_
      · refine (candidate_stable context.variables wave[j]! (state.leadingAt d)
          (state.labels.schreyerAt d) (values s₁)).weaken (fun s h => h)
          fun r s ⟨hT, hx, hs, hq, hvec, hadm⟩ => ⟨hT, hx, hs, hq, ?_⟩
        have e := Preprocess.mono_quotient hvec hadm
        have hx₁ : Extends s₃.table (values s₁).table := to_values h₁.2.1
        rw [Preprocess.mono_ext hA₃ hx₁ hlead3, Preprocess.mono_ext hA₃ hx₁ hjm] at e
        rw [hxq]; exact eq_tsub_of_add_eq e
      obtain ⟨q, sc?⟩ := r
      dsimp only
      have gP : ∀ s s', (Wave context v.table s₂.table s₃.table H s₃.support.queue.size acc.1 s ∧
          q < s.table.count ∧ mono s.table context.variables q = xq) →
          TableValid s'.table context.variables → Extends s.table s'.table →
          s'.support = s.support → (Wave context v.table s₂.table s₃.table H
            s₃.support.queue.size acc.1 s' ∧ q < s'.table.count ∧
            mono s'.table context.variables q = xq) := fun s s' h hT hx hs =>
        ⟨h.1.grow hT hx hs, Nat.lt_of_lt_of_le h.2.1 hx.count, by
          rw [Preprocess.mono_ext h.1.1.1.1.arity hx h.2.1]; exact h.2.2⟩
      have hjp : ∀ sc, Stable f (fun w => Wave context v.table s₂.table s₃.table H
            s₃.support.queue.size acc.1 w ∧ q < w.table.count ∧
            mono w.table context.variables q = xq)
          (fun L => (do
            let x ← Signature.multiple context L state acc.1 d q
            spend L x.1.size
            queueSupport L x.1.support
            Pure.pure (ForInStep.yield (x.2, acc.2.push
              { sig := { index := state.labels.indexAt d, schreyer := sc }, polynomial := x.1,
                selected := false, source := d, multiplier := q })) :
              Hex.Groebner.Computation (ForInStep (ReducerCache × Array Signature.Row))))
          (fun r w => match r with
            | .yield b => Wave context v.table s₂.table s₃.table H s₃.support.queue.size b.1 w
            | .done b => Wave context v.table s₂.table s₃.table H s₃.support.queue.size b.1 w) := by
        intro sc
        refine Stable.bind (Q := fun r w => ((Frame context v.table s₂.table H
            s₃.support.queue.size w ∧ Extends s₃.table w.table) ∧ q < w.table.count ∧
            mono w.table context.variables q = xq) ∧
            Cache.Valid w.table context.variables r.2 ∧ Canonical context w.table r.1 ∧
            denotePoly context w.table r.1 = MvPolynomial.monomial
              (mono w.table context.variables q) 1 *
                denotePoly context w.table state.basis[d]!.polynomial)
          ((framed (X := fun w => (Frame context v.table s₂.table H s₃.support.queue.size w ∧
              Extends s₃.table w.table) ∧ q < w.table.count ∧
              mono w.table context.variables q = xq)
            (Y := fun w => Cache.Valid w.table context.variables acc.1)
            (fun s h => h.1.1.1.1) (fun s s' h hT hx hs =>
              ⟨⟨h.1.1.grow hT hx hs, h.1.2.trans hx⟩, Nat.lt_of_lt_of_le h.2.1 hx.count, by
                rw [Preprocess.mono_ext h.1.1.1.1.arity hx h.2.1]; exact h.2.2⟩)
            fun s₁ h₁ hY => ?_).weaken (fun s h => ⟨⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, h.1.2.2⟩)
            fun _ _ h => h) fun r => ?_
        · have hx1 : ∀ s, values s = values s₁ → Extends s₁.table s.table := fun s hv =>
            extends_values s₁ (extends_eq hv)
          exact (multiple_stable state acc.1 d q (values s₁)).weaken (fun s hs => ⟨hs.1, hs.2,
            hY.extend h₁.1.1.1.1.arity (hx1 s hs.1),
            (hr.canonical d hdN).extend hAv (h₁.1.1.2.1.trans (hx1 s hs.1)),
            by rw [count_eq hs.1]; exact h₁.2.1⟩) fun r s h => h
        refine Stable.bind (Stable.spend (Q := fun _ w => ((Frame context v.table s₂.table H
            s₃.support.queue.size w ∧ Extends s₃.table w.table) ∧ q < w.table.count ∧
            mono w.table context.variables q = xq) ∧
            Cache.Valid w.table context.variables r.2 ∧ Canonical context w.table r.1 ∧
            denotePoly context w.table r.1 = MvPolynomial.monomial
              (mono w.table context.variables q) 1 *
                denotePoly context w.table state.basis[d]!.polynomial) _ fun _ h => h) fun _ => ?_
        refine Stable.bind (Q := fun _ w => Wave context v.table s₂.table s₃.table H
            s₃.support.queue.size r.2 w)
          ((queueSupport_stable r.1.support).weaken (fun _ h => h) fun _ s' ⟨s, hs, h⟩ => ?_)
          fun _ => Stable.pure _ fun _ h => h
        obtain ⟨⟨⟨hF, hx3⟩, hqc, hqm⟩, hc, hcan, hden⟩ := hs
        obtain ⟨hS, hq, hids, ht, -⟩ := h hF.1.2
        have hA : s.table.arity = context.variables := hF.1.1.arity
        refine ⟨⟨⟨by rw [ht]; exact hF.1.1, hS⟩, by rw [ht]; exact hF.2.1, by rw [ht]; exact hF.2.2.1,
          fun id hid => ?_, fun id hid => ?_, ?_⟩, by rw [ht]; exact hx3, by rw [ht]; exact hc⟩
        · rw [Array.mem_def, hq, Support.mem_enqueue] at hid
          rw [ht]
          rcases hid with hid | hid
          · exact hF.2.2.2.1 id (Array.mem_def.mpr hid)
          · have hm := Fuel.mem_support hcan hA hid
            rw [hden, hqm, denotePoly_extend context hAv hF.2.1 (hr.canonical d hdN).ids] at hm
            have hdeg : (order context).degree
                (denotePoly context v.table state.basis[d]!.polynomial) =
                  mono s₃.table context.variables (state.leadingAt d) := by
              rw [(hr.canonical d hdN).degree hAv (hr.nonzero d hdN)]
              exact (Preprocess.mono_ext hAv hF₃.2.1 hlead).symm
            rw [hxq, ← hdeg] at hm
            rw [← hdeg] at hdiv
            exact hclosed _ (hH3 j hj) _ (List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨d, List.mem_range.mpr hdN, rfl⟩)) hdiv hm
        · rw [Array.mem_def, hq, Support.mem_enqueue] at hid
          rw [ht]
          rcases hid with hid | hid
          · exact hF.2.2.2.2.1 id (Array.mem_def.mpr hid)
          · exact hids id hid
        · have := (Support.prefix_enqueue s.support.queue.toList
            (Support.ids r.1.support)).length_le
          rw [← hq] at this
          simp only [Array.length_toList] at this
          exact hF.2.2.2.2.2.trans this
      refine Stable.bind (Stable.spend (Q := fun _ w => Wave context v.table s₂.table s₃.table H
          s₃.support.queue.size acc.1 w ∧ q < w.table.count ∧
          mono w.table context.variables q = xq) _ fun _ h => h) fun _ => ?_
      refine Stable.get_bind (fun L s s' _ _ _ hv => by
        rw [table_of_values hv]; simp only [compareSig_work, compareSigValues_work, values_work])
        fun s₄ h₄ => ?_
      refine Stable.ite (fun _ => ?_) fun _ => ?_
      · exact Stable.bind (stat_stable (fun s st h => h)
          fun g => { g with droppedReducers := g.droppedReducers + 1 })
          fun _ => Stable.pure _ fun _ h => h.1.1
      cases sc? with
      | some sc =>
        exact Stable.bind (Stable.pure (Q := fun _ w => Wave context v.table s₂.table s₃.table H
          s₃.support.queue.size acc.1 w ∧ q < w.table.count ∧
          mono w.table context.variables q = xq) sc fun _ h => h.1) fun sc =>
          (hjp sc).weaken (fun _ h => h) fun r _ h => by cases r <;> exact h
      | none =>
        exact Stable.bind (Q := fun _ w => Wave context v.table s₂.table s₃.table H
            s₃.support.queue.size acc.1 w ∧ q < w.table.count ∧
            mono w.table context.variables q = xq)
          ((lift (n := context.variables) (fun s h => h.1.1.1.1.1) fun s₁ _ =>
            Stable.combine f context.variables .product q (state.labels.schreyerAt d)
              (values s₁)).weaken (fun _ h => h) fun _ s ⟨s₁, h₁, hc⟩ =>
            gP s₁ s h₁.1 hc.valid (extends_values s₁ hc.extends) hc.support) fun sc =>
          (hjp sc).weaken (fun _ h => h) fun r _ h => by cases r <;> exact h
    · obtain ⟨⟨hsel, hlt⟩, hv⟩ := h
      have hx₂ : Extends s₂.table s.table := (extends_of_values rfl).trans (extends_eq hv)
      have hsup : s.support = s₂.support := support_of_values hv
      refine ⟨⟨hsel.1, hsel.2.2, hx₂, fun id hid => ?_, hlt, Nat.zero_le _⟩, hsel.2.1, rfl,
        Nat.le_refl _, Nat.zero_le _⟩
      rw [hsup] at hid
      rw [Preprocess.mono_ext h₂.1.1.1.arity hx₂ (h₂.2 id hid)]
      exact hseed (List.mem_toFinset.mpr (List.mem_map_of_mem (Array.mem_toList_iff.mpr hid)))
    · refine Stable.get_bind (fun L s s' _ _ _ hv => by rw [support_of_values hv])
        fun s₅ _ => ?_
      refine Stable.ite (fun hlt => Stable.of_false.weaken (fun s h => by
        have := h.1.2.2; rw [support_of_values h.2] at this; omega) fun _ _ h => h) fun _ => ?_
      refine Stable.bind (Q := fun _ s => ArenaValid context s)
        ((sortSupport_stable (P := fun s => (ArenaValid context s ∧
            (∀ id ∈ s.support.queue, id < s.table.count) ∧ s.support.queue.size ≤ b.2.2.1) ∧
            values s = values s₅) context).weaken (fun _ h => h)
          fun _ s' ⟨s, hs, h⟩ => ?_) fun _ => ?_
      · obtain ⟨-, -, -, hS, -, ht⟩ := h hs.1.1.1.coherent hs.1.1.2 hs.1.2.1
        exact ⟨by rw [ht]; exact hs.1.1.1, hS⟩
      refine Stable.bind (Stable.spend (Q := fun _ s => ArenaValid context s) _ fun _ h => h)
        fun _ => ?_
      refine Stable.get_bind (fun L s s' _ _ _ hv => by rw [table_of_values hv, sortPositions_work])
        fun s₆ _ => ?_
      refine Stable.bind (Q := fun _ s => ArenaValid context s)
        ((Stable.forIn_array (fun _ _ s => ArenaValid context s) (fun _ s => ArenaValid context s)
          (fun pre i suf _ acc => ?_) fun _ _ h => h).weaken (fun s h => h.1) fun _ _ h => h)
        fun _ => Stable.pure _ fun _ h => h
      split
      · split
        · exact Stable.bind (stat_stable (fun s st h => h)
            fun g => { g with duplicates := g.duplicates + 1 }) fun _ => Stable.pure _ fun _ h => h
        · exact Stable.pure _ fun _ h => h
      · exact Stable.pure _ fun _ h => h
  · exact Stable.pure _ fun _ h => h.1

end HexGroebnerTheory.Refines.Settle.Symbolic
