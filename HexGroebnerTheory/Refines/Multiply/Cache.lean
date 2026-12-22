/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Multiply.Run
public import HexGroebnerTheory.Refines.Compare
public import HexGroebner.ReducerCache
import all HexGroebner.ReducerCache
import all HexGroebner.Polynomial
import all HexGroebner.Runtime
import all HexGroebner.Native

public section

/-! Soundness of `ReducerCache.multiply`.

`Cache.Valid T n cache` says that every cached entry is the monomial
multiple (`Multiply.Multiple`) of its base polynomial by the multiplier stored in
the low 32 bits of its key, over `T`. The invariant holds for the empty cache,
holds in both generations, survives every extension of the table
(`Valid.extend`), and is preserved by a successful `ReducerCache.multiply` (`multiply_ok`). From a valid cache, every
success, hit or miss, returns the monomial multiple of the base. A hit leaves
the table unchanged, so by `Multiple.eq_of_extends` it is the exact packed
polynomial that a successful `Polynomial.multiply` from the same workspace
returns. For canonical bases the
result is canonical and denotes `monomial (mono T u) 1 * ⟦p⟧`
(`multiply_spec`). -/

namespace HexGroebnerTheory.Refines.Cache
open Hex.Groebner Multiply

/-- A successful bounded byte comparison certifies equal bytes on its slice. -/
theorem equal_sound {l r : ByteArray} {start count : Nat}
    (h : Native.Bytes.equalPortable l r start count = true) :
    ∀ i < count, l[start + i]! = r[start + i]! := by
  unfold Native.Bytes.equalPortable at h
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at h
  split at h
  · cases h
  rw [Scan.forIn_find (List.range' 0 count) (fun i => (l[start + i]! != r[start + i]!) = true) (fun _ => false)] at h
  intro i hi
  cases hf : (List.range' 0 count).find? (fun k => decide ((l[start + k]! != r[start + k]!) = true)) with
  | some k => rw [hf] at h; cases h
  | none =>
    have := List.find?_eq_none.mp hf i (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simpa using this

/-- The chunk loop of `ReducerCache.sameBytes`: when no chunk differs, the
processed prefix agrees. -/
theorem chunks_sound {l r : ByteArray} (f : Nat → Option Bool × Nat → Id (ForInStep (Option Bool × Nat)))
    (hf : ∀ x st, f x st = if (!Native.Bytes.equal l r st.2 (min 4096 (l.size - st.2))) = true then
      pure (.done (some false, st.2)) else pure (.yield (none, st.2 + min 4096 (l.size - st.2)))) :
    ∀ (L : List Nat) (st0 : Nat), st0 ≤ l.size → (∀ i < st0, l[i]! = r[i]!) →
      let res := Id.run (forIn L (none, st0) f)
      (res.1 = none → res.2 = min l.size (st0 + 4096 * L.length) ∧ ∀ i < res.2, l[i]! = r[i]!) ∧
        (∀ b, res.1 = some b → b = false) := by
  intro L
  induction L with
  | nil =>
    intro st0 hst heq
    simp only [List.forIn_nil, Id.run, List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact ⟨fun _ => ⟨(Nat.min_eq_right hst).symm, heq⟩, fun b hb => by cases hb⟩
  | cons x L ih =>
    intro st0 hst heq
    simp only [List.forIn_cons, hf]
    split
    · refine ⟨fun h => ?_, fun b hb => ?_⟩
      · cases h
      · change some false = some b at hb
        cases hb; rfl
    · rename_i hc
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hc
      have hc' := equal_sound (by simpa [Native.Bytes.equal] using hc)
      have := ih (st0 + min 4096 (l.size - st0)) (by omega) (fun i hi => by
        rcases Nat.lt_or_ge i st0 with e | e
        · exact heq i e
        · have := hc' (i - st0) (by omega); rwa [Nat.add_sub_cancel' e] at this)
      simp only [Id.run, pure_bind] at this ⊢
      refine ⟨fun h0 => ?_, this.2⟩
      obtain ⟨e1, e2⟩ := this.1 h0
      refine ⟨by rw [e1, List.length_cons]; omega, e2⟩

/-- `ReducerCache.sameBytes` decides byte-array equality soundly. -/
private theorem sameBytes_sound {l r : ByteArray} (h : ReducerCache.sameBytes l r = true) : l = r := by
  unfold ReducerCache.sameBytes at h
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one] at h
  split at h
  · cases h
  rename_i hs
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hs
  split at h
  · have e := equal_sound (l := l) (r := r) (start := 0) (count := l.size) h
    apply ByteArray.ext
    apply Array.ext hs
    intro i hi hi'
    have := e i hi
    rwa [Nat.zero_add, getElem!_pos l i hi, getElem!_pos r i hi'] at this
  have := chunks_sound (l := l) (r := r) _ (fun x st => rfl) (List.range' 0 ((l.size + 4095) / 4096)) 0
    (Nat.zero_le _) (fun i hi => absurd hi (Nat.not_lt_zero _))
  simp only [Id.run] at this
  generalize forIn (m := Id) (List.range' 0 ((l.size + 4095) / 4096)) ((none : Option Bool), 0) _ = res at h this
  obtain ⟨o, st⟩ := res
  cases o with
  | some b => cases this.2 b rfl; cases h
  | none =>
    obtain ⟨e1, e2⟩ := this.1 rfl
    simp only [List.length_range', Nat.zero_add] at e1
    have e3 : st = l.size := by
      rw [e1]; apply Nat.min_eq_left
      have := Nat.div_add_mod (l.size + 4095) 4096
      have := Nat.mod_lt (l.size + 4095) (by decide : 0 < 4096)
      omega
    apply ByteArray.ext
    apply Array.ext hs
    intro i hi hi'
    have := e2 i (by rw [e3]; exact hi)
    rwa [getElem!_pos l i hi, getElem!_pos r i hi'] at this

/-- The multiplier is the low half of a cache key. -/
theorem key_low {leading u : Nat} (hl : leading < 2 ^ 32) (hu : u < 2 ^ 32) :
    (leading.toUInt64 <<< 32 ||| u.toUInt64).toNat % 2 ^ 32 = u := by
  have hl64 := Table.toNat_toUInt64 (show leading < 2 ^ 64 by omega)
  have hu64 := Table.toNat_toUInt64 (show u < 2 ^ 64 by omega)
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, hl64, hu64, Nat.or_comm,
    show UInt64.toNat 32 % 64 = 32 from rfl]
  have hdvd : 2 ^ 32 ∣ (leading <<< 32) % 2 ^ 64 := by
    rw [Nat.shiftLeft_eq]
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (by decide))).mpr (Dvd.intro_left _ rfl)
  rw [Bytes.or_eq_add 32 hu hdvd, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero,
    Nat.mod_mod, Nat.mod_eq_of_lt hu]

/-- The reducer-cache invariant over a table: every entry of either generation
is the monomial multiple, over `T`, of its base by the multiplier in the low 32
bits of its key. -/
def Valid (T : MonomialTable) (n : Nat) (cache : ReducerCache) : Prop :=
  ∀ entry, (entry ∈ cache.rows.entries ∨ entry ∈ cache.old.entries) →
    Multiple T n entry.base (entry.key.toNat % 2 ^ 32) entry.product

theorem Valid.empty (T : MonomialTable) (n : Nat) : Valid T n .empty := by
  intro entry h
  simp [ReducerCache.empty, ReducerCache.ofBudget] at h

/-- A found entry is an entry of its generation stored under the key asked for. -/
private theorem find?_mem {g : Generation} {native : Bool} {key : UInt64} {entry : ReducerProduct}
    (h : g.find? native key = some entry) : entry ∈ g.entries ∧ entry.key = key := by
  unfold Generation.find? at h
  generalize (if native then cacheProbe g.slots key else cacheProbePortable g.slots key).toNat = v at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i hv
    split at h
    · rename_i hk
      cases h
      exact ⟨Array.getElem_mem hv, by simpa using hk⟩
    · cases h
  · cases h

/-- An insertion appends exactly its entry. -/
private theorem insert_entries (g : Generation) (native : Bool) (entry : ReducerProduct) :
    (g.insert native entry).entries = g.entries.push entry := by
  unfold Generation.insert
  dsimp only
  split <;> rfl

/-- The invariant survives every extension of the table. -/
theorem Valid.extend {T T' : MonomialTable} {n : Nat} {cache : ReducerCache} (hT : T.arity = n)
    (hx : Extends T T') (h : Valid T n cache) : Valid T' n cache :=
  fun entry he => (h entry he).extend hT hx

/-- Remembering a reducer for a monomial keeps the invariant. -/
theorem Valid.remember {T : MonomialTable} {n : Nat} {cache : ReducerCache} (h : Valid T n cache)
    (m v : Nat) : Valid T n (cache.remember m v) := by
  intro entry he
  apply h entry
  unfold ReducerCache.remember at he
  split at he
  · exact he
  split at he
  · exact he
  split at he
  · exact he
  · exact he

/-- Trimming keeps the invariant: it keeps both generations or drops them. -/
theorem Valid.trim {T : MonomialTable} {n : Nat} {cache : ReducerCache} (h : Valid T n cache) :
    Valid T n cache.trim := by
  unfold ReducerCache.trim
  split
  · rintro e (hm | hm) <;> simp at hm
  · exact h

/-- Keeping a valid entry, possibly aging the young generation, keeps the invariant. -/
private theorem Valid.keep {T : MonomialTable} {n : Nat} {cache : ReducerCache} {native : Bool}
    {key : UInt64} {entry : ReducerProduct} (h : Valid T n cache)
    (he : Multiple T n entry.base (key.toNat % 2 ^ 32) entry.product) :
    Valid T n (cache.keep native key entry) := by
  have new : ∀ g : Generation, ∀ e ∈ (g.insert native { entry with key }).entries,
      e ∈ g.entries ∨ Multiple T n e.base (e.key.toNat % 2 ^ 32) e.product := by
    intro g e hm
    rw [insert_entries, Array.mem_push] at hm
    rcases hm with hm | rfl
    · exact .inl hm
    · exact .inr he
  unfold ReducerCache.keep
  dsimp only
  split
  · split
    · rintro e (hm | hm)
      · rcases new _ e hm with hm | hm
        · simp [Generation.withSlots] at hm
        · exact hm
      · simp at hm
    · rintro e (hm | hm)
      · rcases new _ e hm with hm | hm
        · simp [Generation.withSlots] at hm
        · exact hm
      · exact h e (.inl hm)
  · rintro e (hm | hm)
    · rcases new _ e hm with hm | hm
      · exact h e (.inl hm)
      · exact hm
    · exact h e (.inr hm)

/-- Counting hit bytes keeps the invariant: both generations are unchanged. -/
private theorem Valid.hit {T : MonomialTable} {n : Nat} {cache : ReducerCache} (h : Valid T n cache)
    (bytes : Nat) : Valid T n (cache.hit bytes) := h

private theorem Valid.bind {T : MonomialTable} {n : Nat} {cache : ReducerCache} (context : Context)
    (h : Valid T n cache) : Valid T n (cache.bind context) := by
  unfold ReducerCache.bind
  split
  · split
    · exact h
    · exact Valid.empty T n
  · exact Valid.empty T n

private theorem run_bind {α β : Type} (x : Computation α) (f : α → Computation β) (s : Workspace) :
    (x >>= f).run.run s = match x.run.run s with
      | (.ok a, s') => (f a).run.run s'
      | (.error e, s') => (.error e, s') := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases x.run.run s with ⟨_ | _, _⟩ <;> rfl

private theorem run_get (s : Workspace) : (get : Computation Workspace).run.run s = (.ok s, s) := rfl

private theorem run_pure {α : Type} (a : α) (s : Workspace) :
    (pure a : Computation α).run.run s = (.ok a, s) := rfl

/-- Storing a valid entry leaves the table and support scratch unchanged and
the cache valid. -/
private theorem store_ok {limits : Limits} {cache cache' : ReducerCache} {key : UInt64}
    {entry : ReducerProduct} {s s' : Workspace} {n : Nat} (hc : Valid s.table n cache)
    (he : Multiple s.table n entry.base (key.toNat % 2 ^ 32) entry.product)
    (hrun : (cache.store limits key entry).run.run s = (.ok cache', s')) :
    s'.table = s.table ∧ s'.support = s.support ∧ Valid s.table n cache' := by
  unfold ReducerCache.store at hrun
  rw [run_bind, run_get] at hrun
  dsimp only at hrun
  split at hrun
  · rw [run_bind] at hrun
    revert hrun
    rcases ha : (Computation.allocate limits 8).run.run s with ⟨_ | x, s₁⟩
    · intro hrun; cases hrun
    obtain ⟨ht₁, hs₁, -⟩ := Columns.allocate_charges ha
    intro hrun
    dsimp only at hrun
    rw [run_pure] at hrun
    injection hrun with h1 h2
    injection h1 with h1
    subst h1 h2
    exact ⟨ht₁, hs₁, hc.keep he⟩
  · rw [run_pure] at hrun
    injection hrun with h1 h2
    injection h1 with h1
    subst h1 h2
    exact ⟨rfl, rfl, hc⟩

/-- The cache-miss continuation: multiply, then possibly record the entry. -/
private theorem miss_ok {context : Context} {limits : Limits} {cache cache' : ReducerCache}
    {p r : Hex.Groebner.Polynomial} {u : Nat} {key : UInt64} {s s' : Workspace} {n : Nat}
    (h : TableValid s.table n) (hc : Valid s.table n cache) (hs : p.support.size = 4 * p.size)
    (hids : ∀ i < p.size, p.monomial i < s.table.count) (hu : u < s.table.count)
    (hkey : key.toNat % 2 ^ 32 = u)
    (hrun : (do
      let product ← Polynomial.multiply context limits p u
      let c ← cache.store limits key ⟨p, product, key⟩
      pure (product, c) : Computation _).run.run s = (.ok (r, cache'), s')) :
    TableValid s'.table n ∧ Extends s.table s'.table ∧ s'.support = s.support ∧
      Valid s'.table n cache' ∧ Multiple s'.table n p u r := by
  rw [run_bind] at hrun
  revert hrun
  rcases hm : (Polynomial.multiply context limits p u).run.run s with ⟨_ | product, s₁⟩
  · intro hrun; cases hrun
  obtain ⟨hv, hx, hsup, hprod⟩ := multiply_ok h hs hids hu hm
  intro hrun
  dsimp only at hrun
  rw [run_bind] at hrun
  revert hrun
  rcases hst : (cache.store limits key ⟨p, product, key⟩).run.run s₁ with ⟨_ | c, s₂⟩
  · intro hrun; cases hrun
  obtain ⟨ht₂, hs₂, hc₂⟩ := store_ok (hc.extend h.arity hx) (by rw [hkey]; exact hprod) hst
  intro hrun
  dsimp only at hrun
  rw [run_pure] at hrun
  injection hrun with h1 h2
  injection h1 with h1
  injection h1 with h1 h3
  subst h1 h2 h3
  rw [ht₂, hs₂]
  exact ⟨hv, hx, hsup, hc₂, hprod⟩

/-- A successful `ReducerCache.multiply cache p u` from a valid cache and table,
with `u` and the identifiers of `p` in the arena, leaves a valid extension of the
table and the support scratch and a valid cache, and returns the monomial
multiple of `p` by `u`, on a hit or a miss. With `Multiple.eq_of_extends` this
is the exact packed product. -/
theorem multiply_ok {context : Context} {limits : Limits} {cache cache' : ReducerCache}
    {p r : Hex.Groebner.Polynomial} {u : Nat} {s s' : Workspace} {n : Nat} {store : Bool}
    (h : TableValid s.table n) (hc : Valid s.table n cache) (hs : p.support.size = 4 * p.size)
    (hids : ∀ i < p.size, p.monomial i < s.table.count) (hu : u < s.table.count)
    (hrun : (ReducerCache.multiply context limits cache p u store).run.run s =
      (.ok (r, cache'), s')) :
    TableValid s'.table n ∧ Extends s.table s'.table ∧ s'.support = s.support ∧
      Valid s'.table n cache' ∧ Multiple s'.table n p u r := by
  have hb := hc.bind context
  unfold ReducerCache.multiply at hrun
  generalize cache.bind context = cb at hrun hb
  rw [run_bind, run_get] at hrun
  dsimp only at hrun
  split at hrun
  · rename_i hdeg
    rw [run_pure] at hrun
    injection hrun with h1 h2
    injection h1 with h1
    injection h1 with h1 h3
    subst h1 h2 h3
    simp only [beq_iff_eq] at hdeg
    exact ⟨h, Extends.refl _, rfl, hb, product_self h hs hids hu hdeg⟩
  rw [run_bind] at hrun
  revert hrun
  rcases hsp : (Computation.spend limits 1).run.run s with ⟨_ | x, s₁⟩
  · intro hrun; cases hrun
  obtain ⟨ht₁, hs₁, -⟩ := Columns.spend_charges hsp
  intro hrun
  dsimp only at hrun
  rw [← ht₁, ← hs₁] at ⊢
  rw [← ht₁] at h hb hids hu
  clear hsp
  split at hrun
  · rw [run_bind] at hrun
    revert hrun
    rcases hm : (Polynomial.multiply context limits p u).run.run s₁ with ⟨_ | product, s₂⟩
    · intro hrun; cases hrun
    obtain ⟨hv, hx, hsup, hprod⟩ := Multiply.multiply_ok h hs hids hu hm
    intro hrun
    dsimp only at hrun
    rw [run_pure] at hrun
    injection hrun with h1 h2
    injection h1 with h1
    injection h1 with h1 h3
    subst h1 h2 h3
    exact ⟨hv, hx, hsup, hb.extend h.arity hx, hprod⟩
  rename_i hwide
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hwide
  have hkey := key_low (leading := p.monomial 0) (u := u) (by omega) (by omega)
  generalize (p.monomial 0).toUInt64 <<< 32 ||| u.toUInt64 = key at hrun hkey
  have miss : ∀ t, t.table = s₁.table → t.support = s₁.support → (do
      let product ← Polynomial.multiply context limits p u
      if !store then return (product, cb)
      let c ← cb.store limits key ⟨p, product, key⟩
      pure (product, c) : Computation _).run.run t = (.ok (r, cache'), s') →
      TableValid s'.table n ∧ Extends s₁.table s'.table ∧ s'.support = s₁.support ∧
        Valid s'.table n cache' ∧ Multiple s'.table n p u r := by
    intro t ht hts hm
    rw [← ht] at h hb hids hu ⊢
    rw [← hts]
    cases store
    · rw [run_bind] at hm
      revert hm
      rcases hp : (Polynomial.multiply context limits p u).run.run t with ⟨_ | product, t₂⟩
      · intro hm; cases hm
      obtain ⟨hv, hx, hsup, hprod⟩ := Multiply.multiply_ok h hs hids hu hp
      intro hm
      dsimp only at hm
      simp only [Bool.not_false, ↓reduceIte] at hm
      rw [run_pure] at hm
      injection hm with h1 h2
      injection h1 with h1
      injection h1 with h1 h3
      subst h1 h2 h3
      exact ⟨hv, hx, hsup, hb.extend h.arity hx, hprod⟩
    · exact miss_ok h hb hs hids hu hkey hm
  have base : ∀ entry : ReducerProduct, (ReducerCache.sameBytes entry.base.support p.support &&
      ReducerCache.sameBytes entry.base.coefficients p.coefficients) = true → entry.base = p := by
    intro entry hsame
    simp only [Bool.and_eq_true] at hsame
    have ext : ∀ a b : Hex.Groebner.Polynomial, a.support = b.support →
        a.coefficients = b.coefficients → a = b := by
      rintro ⟨⟩ ⟨⟩ h1 h2; subst h1 h2; rfl
    exact ext _ _ (sameBytes_sound hsame.1) (sameBytes_sound hsame.2)
  split at hrun
  · rename_i entry he
    rw [run_bind] at hrun
    revert hrun
    rcases hsp : (Computation.spend limits (p.support.size + p.coefficients.size)).run.run s₁ with
      ⟨_ | x, s₂⟩
    · intro hrun; cases hrun
    obtain ⟨ht₂, hs₂, -⟩ := Columns.spend_charges hsp
    intro hrun
    dsimp only at hrun
    split at hrun
    · rename_i hsame
      rw [run_pure] at hrun
      injection hrun with h1 h2
      injection h1 with h1
      injection h1 with h1 h3
      subst h1 h2 h3
      obtain ⟨hm, hk⟩ := find?_mem he
      have hprod := hb entry (.inl hm)
      rw [base entry hsame, hk, hkey] at hprod
      rw [ht₂, hs₂]
      exact ⟨h, Extends.refl _, rfl, hb.hit _, hprod⟩
    · exact miss s₂ ht₂ hs₂ hrun
  split at hrun
  · rename_i entry he
    rw [run_bind] at hrun
    revert hrun
    rcases hsp : (Computation.spend limits (p.support.size + p.coefficients.size)).run.run s₁ with
      ⟨_ | x, s₂⟩
    · intro hrun; cases hrun
    obtain ⟨ht₂, hs₂, -⟩ := Columns.spend_charges hsp
    intro hrun
    dsimp only at hrun
    split at hrun
    · rename_i hsame
      obtain ⟨hm, hk⟩ := find?_mem he
      have hprod := hb entry (.inr hm)
      rw [base entry hsame, hk, hkey] at hprod
      rw [run_bind] at hrun
      revert hrun
      rcases hst : ((cb.hit (p.support.size + p.coefficients.size)).store
          limits key entry).run.run s₂ with ⟨_ | c, s₃⟩
      · intro hrun; cases hrun
      obtain ⟨ht₃, hs₃, hc₃⟩ := store_ok (ht₂ ▸ hb.hit _)
        (ht₂ ▸ by rw [base entry hsame, hkey]; exact hprod) hst
      intro hrun
      dsimp only at hrun
      rw [run_pure] at hrun
      injection hrun with h1 h2
      injection h1 with h1
      injection h1 with h1 h3
      subst h1 h2 h3
      rw [ht₃, hs₃, ht₂, hs₂]
      exact ⟨h, Extends.refl _, rfl, ht₂ ▸ hc₃, hprod⟩
    · exact miss s₂ ht₂ hs₂ hrun
  · exact miss s₁ rfl rfl hrun

/-- The product contract of the reducer cache for a canonical polynomial: the
result is canonical in the extended table and denotes
`monomial (mono T u) 1 * ⟦p⟧`, and the cache stays valid. -/
theorem multiply_spec {context : Context} {limits : Limits} {cache cache' : ReducerCache}
    {p r : Hex.Groebner.Polynomial} {u : Nat} {s s' : Workspace}
    (h : TableValid s.table context.variables) (hc : Valid s.table context.variables cache)
    (hp : Canonical context s.table p) (hu : u < s.table.count) {store : Bool}
    (hrun : (ReducerCache.multiply context limits cache p u store).run.run s =
      (.ok (r, cache'), s')) :
    TableValid s'.table context.variables ∧ Extends s.table s'.table ∧ s'.support = s.support ∧
      Valid s'.table context.variables cache' ∧ Canonical context s'.table r ∧
      denotePoly context s'.table r =
        MvPolynomial.monomial (mono s.table context.variables u) 1 * denotePoly context s.table p := by
  obtain ⟨hv, hx, hsup, hc', hprod⟩ := multiply_ok h hc hp.support hp.ids hu hrun
  refine ⟨hv, hx, hsup, hc', hprod.canonical (hp.extend h.arity hx), ?_⟩
  rw [hprod.denote hv.arity, denotePoly_extend context h.arity hx hp.ids, mono,
    Table.Extends.vec h.arity hx hu, ← mono]

/-- info: 'HexGroebnerTheory.Refines.Cache.multiply_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms multiply_ok

/-- info: 'HexGroebnerTheory.Refines.Cache.multiply_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms multiply_spec

end HexGroebnerTheory.Refines.Cache
