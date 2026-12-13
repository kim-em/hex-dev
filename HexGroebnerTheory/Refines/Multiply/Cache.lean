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
survives every extension of the table (`Valid.extend`) and entering a pair
batch (`Valid.enter`), and is preserved by a
successful `ReducerCache.multiply` (`multiply_ok`). From a valid cache, every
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

/-- The reducer-cache invariant over a table: every cached entry is the
monomial multiple, over `T`, of its base by the multiplier in the low 32 bits of
its key. -/
def Valid (T : MonomialTable) (n : Nat) (cache : ReducerCache) : Prop :=
  ∀ (key : UInt64) entry, cache.rows[key]? = some entry →
    Multiple T n entry.base (key.toNat % 2 ^ 32) entry.product

theorem Valid.empty (T : MonomialTable) (n : Nat) : Valid T n .empty := by
  intro key entry h
  simp [ReducerCache.empty] at h

/-- The invariant survives every extension of the table. -/
theorem Valid.extend {T T' : MonomialTable} {n : Nat} {cache : ReducerCache} (hT : T.arity = n)
    (hx : Extends T T') (h : Valid T n cache) : Valid T' n cache :=
  fun key entry he => (h key entry he).extend hT hx

/-- Entering a batch keeps the invariant. -/
theorem Valid.enter {T : MonomialTable} {n : Nat} {cache : ReducerCache} (same more : Bool)
    (h : Valid T n cache) : Valid T n (cache.enter same more) := by
  unfold ReducerCache.enter
  split
  · exact h
  · split
    · exact Valid.empty T n
    · split
      · exact Valid.empty T n
      · exact h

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

/-- The cache-miss continuation: multiply, then possibly record the entry. -/
private theorem miss_ok {context : Context} {limits : Limits} {cache cache' : ReducerCache}
    {p r : Hex.Groebner.Polynomial} {u : Nat} {key : UInt64} {s s' : Workspace} {n : Nat}
    (h : TableValid s.table n) (hc : Valid s.table n cache) (hs : p.support.size = 4 * p.size)
    (hids : ∀ i < p.size, p.monomial i < s.table.count) (hu : u < s.table.count)
    (hkey : key.toNat % 2 ^ 32 = u)
    (hrun : (do
      let product ← Polynomial.multiply context limits p u
      let state ← get
      if ((decide (cache.rows.size < cache.capacity) || cache.rows.contains key) &&
          decide (state.statistics.allocatedBytes + state.table.bytes + 8 ≤ limits.packedBytes)) = true then do
        Computation.allocate limits 8
        pure (product, ({ context := some context, rows := cache.rows.insert key ⟨p, product⟩, wide := cache.wide } : ReducerCache))
      else pure (product, cache) : Computation _).run.run s = (.ok (r, cache'), s')) :
    TableValid s'.table n ∧ Extends s.table s'.table ∧ s'.support = s.support ∧
      Valid s'.table n cache' ∧ Multiple s'.table n p u r := by
  rw [run_bind] at hrun
  revert hrun
  rcases hm : (Polynomial.multiply context limits p u).run.run s with ⟨_ | product, s₁⟩
  · intro hrun; cases hrun
  obtain ⟨hv, hx, hsup, hprod⟩ := multiply_ok h hs hids hu hm
  intro hrun
  dsimp only at hrun
  rw [run_bind, run_get] at hrun
  dsimp only at hrun
  split at hrun
  · rw [run_bind] at hrun
    revert hrun
    rcases ha : (Computation.allocate limits 8).run.run s₁ with ⟨_ | x, s₂⟩
    · intro hrun; cases hrun
    obtain ⟨ht₂, hs₂, -⟩ := Columns.allocate_charges ha
    intro hrun
    dsimp only at hrun
    rw [run_pure] at hrun
    injection hrun with h1 h2
    injection h1 with h1
    injection h1 with h1 h3
    subst h1 h2 h3
    rw [ht₂, hs₂]
    refine ⟨hv, hx, hsup, fun key' entry he => ?_, hprod⟩
    rw [Std.HashMap.getElem?_insert] at he
    split at he
    · rename_i hk
      simp only [beq_iff_eq] at hk
      subst hk
      cases he
      rw [hkey]
      exact hprod
    · exact (hc.extend h.arity hx) key' entry he
  · rw [run_pure] at hrun
    injection hrun with h1 h2
    injection h1 with h1
    injection h1 with h1 h3
    subst h1 h2 h3
    exact ⟨hv, hx, hsup, hc.extend h.arity hx, hprod⟩

/-- A successful `ReducerCache.multiply cache p u` from a valid cache and table,
with `u` and the identifiers of `p` in the arena, leaves a valid extension of the
table and the support scratch and a valid cache, and returns the monomial
multiple of `p` by `u`, on a hit or a miss. With `Multiple.eq_of_extends` this
is the exact packed product. -/
theorem multiply_ok {context : Context} {limits : Limits} {cache cache' : ReducerCache}
    {p r : Hex.Groebner.Polynomial} {u : Nat} {s s' : Workspace} {n : Nat}
    (h : TableValid s.table n) (hc : Valid s.table n cache) (hs : p.support.size = 4 * p.size)
    (hids : ∀ i < p.size, p.monomial i < s.table.count) (hu : u < s.table.count)
    (hrun : (ReducerCache.multiply context limits cache p u).run.run s = (.ok (r, cache'), s')) :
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
      let state ← get
      if ((decide (cb.rows.size < cb.capacity) || cb.rows.contains key) &&
          decide (state.statistics.allocatedBytes + state.table.bytes + 8 ≤ limits.packedBytes)) = true then do
        Computation.allocate limits 8
        pure (product, ({ context := some context, rows := cb.rows.insert key ⟨p, product⟩, wide := cb.wide } : ReducerCache))
      else pure (product, cb) : Computation _).run.run t = (.ok (r, cache'), s') →
      TableValid s'.table n ∧ Extends s₁.table s'.table ∧ s'.support = s₁.support ∧
        Valid s'.table n cache' ∧ Multiple s'.table n p u r := by
    intro t ht hts hm
    rw [← ht] at h hb hids hu ⊢
    rw [← hts]
    exact miss_ok h hb hs hids hu hkey hm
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
      simp only [Bool.and_eq_true] at hsame
      rw [run_bind, run_get] at hrun
      dsimp only at hrun
      rw [run_bind] at hrun
      revert hrun
      rcases hsp' : (Computation.spend limits (p.size * s₂.table.arity)).run.run s₂ with
        ⟨_ | x, s₃⟩
      · intro hrun; cases hrun
      obtain ⟨ht₃, hs₃, -⟩ := Columns.spend_charges hsp'
      intro hrun
      dsimp only at hrun
      split at hrun
      · rw [run_pure] at hrun
        injection hrun with h1 h2
        injection h1 with h1
        injection h1 with h1 h3
        subst h1 h2 h3
        have hbase : entry.base = p := by
          have ext : ∀ a b : Hex.Groebner.Polynomial, a.support = b.support →
              a.coefficients = b.coefficients → a = b := by
            rintro ⟨⟩ ⟨⟩ h1 h2; subst h1 h2; rfl
          exact ext _ _ (sameBytes_sound hsame.1) (sameBytes_sound hsame.2)
        have hprod := hb key entry he
        rw [hbase, hkey] at hprod
        rw [ht₃, ht₂, hs₃, hs₂]
        exact ⟨h, Extends.refl _, rfl, hb, hprod⟩
      · exact miss s₃ (ht₃.trans ht₂) (hs₃.trans hs₂) hrun
    · exact miss s₂ ht₂ hs₂ hrun
  · exact miss s₁ rfl rfl hrun

/-- The product contract of the reducer cache for a canonical polynomial: the
result is canonical in the extended table and denotes
`monomial (mono T u) 1 * ⟦p⟧`, and the cache stays valid. -/
theorem multiply_spec {context : Context} {limits : Limits} {cache cache' : ReducerCache}
    {p r : Hex.Groebner.Polynomial} {u : Nat} {s s' : Workspace}
    (h : TableValid s.table context.variables) (hc : Valid s.table context.variables cache)
    (hp : Canonical context s.table p) (hu : u < s.table.count)
    (hrun : (ReducerCache.multiply context limits cache p u).run.run s = (.ok (r, cache'), s')) :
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
