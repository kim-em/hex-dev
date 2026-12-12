/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Table
public import Std.Do
meta import Std.Tactic.Do
import all HexGroebner.Monomial
import all HexGroebner.MonomialIndex

@[expose] public section

/-!
# Failure modes of interning

On a valid table, `MonomialTable.internOwned` applied to a request of the table's arity
whose coordinates fit in 32 bits fails only by allowance exhaustion (work, packed bytes,
monomials) or by the degree, identifier or address caps (`intern_failure`). The arity,
storage and exponent checks never fire: the request has the right size, a valid table passes
the shape check, every occupied bucket stores a valid identifier, and a valid index keeps an
empty bucket on every probe sequence, so the probe walk ends within the bucket count.
-/

namespace HexGroebnerTheory.Refines.Normalize
open Hex.Groebner

/-- Errors `internOwned` reports for a request of the table's arity whose coordinates fit in
32 bits: allowance exhaustion and the degree, identifier and address caps. -/
def InternFailure : MonomialError → Prop
  | .work | .packedBytes | .monomials | .degree | .index | .address => True
  | _ => False

private theorem append_failure (T : MonomialTable) (w : Width) (d m h : UInt64) (coord : Nat → UInt64)
    (work maxCount maxBytes maxWork : Nat) {f : MonomialFailure}
    (hr : (T.append w d m h coord work maxCount maxBytes maxWork).result = .error f) :
    InternFailure f.error := by
  unfold MonomialTable.append at hr
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    List.forIn_pure_yield_eq_foldl, pure_bind, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at hr
  repeat' split at hr
  all_goals (first | (injection hr with hr; subst hr; trivial) | cases hr)

private theorem shape_ok {T : MonomialTable} {n : Nat} (h : TableValid T n) : T.shape = true := by
  unfold MonomialTable.shape
  simp only [h.exponents, h.metadata, h.arity, h.index.shape, beq_self_eq_true, Bool.and_self]

/-- The failure-analysis probe invariant after `t` probes: either an empty bucket ended
the walk once every loop step was spent, or the bucket array is nonempty, the cursor is the
`t`-th probe position of some key, and every earlier probe position of that key is
occupied. -/
def Probed (T : MonomialTable) (t bucket : Nat) (absent : Bool) : Prop :=
  absent = true ∧ T.index.capacity ≤ t ∨
    absent = false ∧ 0 < T.index.capacity ∧ ∃ K, bucket = Index.pos K T.index.capacity t ∧
      ∀ s < t, T.index.entry (Index.pos K T.index.capacity s) ≠ 0

private theorem probed_init (T : MonomialTable) (key : UInt64) :
    Probed T 0 (T.index.slot key) (T.index.capacity == 0) := by
  by_cases c : T.index.capacity = 0
  · exact Or.inl ⟨by simp [c], by omega⟩
  · refine Or.inr ⟨by simp [c], by omega, key, ?_, fun s hs => by omega⟩
    rw [Index.slot_eq, Index.pos_zero _ (by omega)]

private theorem probed_live {T : MonomialTable} {t bucket : Nat} {absent : Bool}
    (h : Probed T t bucket absent) (ht : t < T.index.capacity) :
    absent = false ∧ 0 < T.index.capacity ∧ ∃ K, bucket = Index.pos K T.index.capacity t ∧
      ∀ s < t, T.index.entry (Index.pos K T.index.capacity s) ≠ 0 := by
  rcases h with ⟨-, h⟩ | h
  · omega
  · exact h

/-- A probed occupied bucket stores a valid identifier. -/
private theorem probed_id {T : MonomialTable} {n : Nat} (h : TableValid T n)
    {t bucket : Nat} {absent : Bool} (hp : Probed T t bucket absent)
    (ht : t < T.index.capacity) (h0 : ¬ (T.index.entry bucket == 0) = true) :
    ¬ T.index.entry bucket - 1 ≥ T.count := by
  obtain ⟨-, hc, K, rfl, -⟩ := probed_live hp ht
  have h0' : T.index.entry (Index.pos K T.index.capacity t) ≠ 0 := by simpa using h0
  have := h.index.entry_le _ (Index.pos_lt K hc t)
  omega

private theorem count_pos {T : MonomialTable} {n : Nat} (h : TableValid T n)
    (hc : 0 < T.index.capacity) : 0 < T.count := by
  rcases Nat.eq_zero_or_pos T.count with e | e
  · have := h.index.empty e; omega
  · exact e

/-- One probe past an occupied bucket. -/
private theorem probed_step {T : MonomialTable} {n : Nat} (h : TableValid T n)
    {t bucket : Nat} {absent : Bool} (hp : Probed T t bucket absent)
    (ht : t < T.index.capacity) (h0 : ¬ (T.index.entry bucket == 0) = true) :
    Probed T (t + 1) ((bucket + 1) &&& (T.index.capacity - 1)) absent := by
  obtain ⟨ha, hc, K, rfl, ho⟩ := probed_live hp ht
  have h0' : T.index.entry (Index.pos K T.index.capacity t) ≠ 0 := by simpa using h0
  obtain ⟨-, hpow⟩ := h.index.capacity (count_pos h hc)
  refine Or.inr ⟨ha, hc, K, Index.pos_succ K hpow t, fun s hs => ?_⟩
  rcases Nat.lt_or_ge s t with e | e
  · exact ho s e
  · obtain rfl : s = t := by omega
    exact h0'

/-- Probing every bucket without reaching an empty one is impossible: a valid index keeps
an empty bucket on every probe sequence. -/
private theorem probed_final {T : MonomialTable} {n : Nat} (h : TableValid T n) {bucket : Nat}
    {absent : Bool} (hp : Probed T [:T.index.capacity].toList.length bucket absent)
    (ha : (!absent) = true) : False := by
  rw [Table.cursor_full] at hp
  rcases hp with ⟨e, -⟩ | ⟨-, hc, K, -, ho⟩
  · simp [e] at ha
  · obtain ⟨hle, -⟩ := h.index.capacity (count_pos h hc)
    obtain ⟨t, ht, he⟩ := h.index.exists_empty (by omega) K
    exact ho t ht he

private theorem probed_inv {α : Type} {P : α → Prop} {o : Option α} {Q : Prop} {cur : Nat}
    {suff : List Nat}
    (h : o = none ∧ Q ∨ ∃ a, o = some a ∧ cur :: suff = [] ∧ P a) : Q := by
  rcases h with ⟨-, h⟩ | ⟨_, _, h, _⟩
  · exact h
  · cases h

private theorem post_some {α : Type} {P : α → Prop} {Q : Prop} {o : Option α} {a : α} (ho : o = some a)
    (h : o = none ∧ Q ∨ ∃ a, o = some a ∧ True ∧ P a) : P a := by
  rcases h with ⟨hn, -⟩ | ⟨a', ha, -, hp⟩
  · rw [ho] at hn; cases hn
  · rw [ho] at ha; cases ha; exact hp

private theorem post_some' {α : Type} {P : α → Prop} {o : Option α} {a : α} (ho : o = some a)
    (h : o = none ∨ ∃ a, o = some a ∧ True ∧ P a) : P a := by
  rcases h with hn | ⟨a', ha, -, hp⟩
  · rw [ho] at hn; cases hn
  · rw [ho] at ha; cases ha; exact hp

open Std.Do in
set_option linter.deprecated.syntax false in
set_option maxHeartbeats 1000000 in
private theorem failure_triple (T : MonomialTable) (n : Nat) (values : Array UInt64)
    (hs : values.size = n) (hv : ∀ i < values.size, values[i]! ≤ 4294967295)
    (maxCount maxBytes maxWork : Nat) :
    Std.Do.Triple (m := Id) (T.internOwned values maxCount maxBytes maxWork) ⌜TableValid T n⌝
      (PostCond.noThrow fun r => ⌜∀ f, r.result = .error f → InternFailure f.error⌝) := by
  unfold MonomialTable.internOwned
  dsimp only [Id.run]
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜∀ f, r.result = .error f → InternFailure f.error⌝)
      (onContinue := fun _ _ => ⌜True⌝)
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜∀ f, r.result = .error f → InternFailure f.error⌝)
      (onContinue := fun cursor b => ⌜Probed T cursor.prefix.length b.2.1 b.2.2⌝)
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜∀ f, r.result = .error f → InternFailure f.error⌝)
      (onContinue := fun cursor b => ⌜Probed T cursor.prefix.length b.2.1 b.2.2⌝)
  case vc1 =>
    rename_i h hT
    exact absurd h (by simp [hs, hT.arity])
  case vc2 =>
    rename_i h hT
    exact absurd h (by simp [shape_ok hT])
  case vc5 =>
    rename_i hl _ hx _
    obtain ⟨hc, hlt⟩ := Table.cursor_cur hl
    exact absurd (hv _ (hc ▸ hlt)) (UInt64.not_le.mpr hx)
  case vc13 =>
    rename_i _ hr h
    exact post_some' hr h
  case vc23 | vc34 =>
    rename_i _ hr _ h
    exact post_some hr h
  case vc16 | vc27 =>
    exact Or.inl ⟨trivial, Or.inl ⟨rfl, by rw [Table.cursor_full]⟩⟩
  case vc17 | vc28 =>
    rename_i hl _ _ h0 hge hinv _
    exact absurd hge (probed_id ‹TableValid T n› (probed_inv hinv) (Table.cursor_cur hl).2 h0)
  case vc18 | vc29 =>
    rename_i hl _ _ h0 _ _ hinv _
    refine Or.inl ⟨trivial, ?_⟩
    rw [List.length_append, List.length_singleton]
    exact probed_step ‹TableValid T n› (probed_inv hinv) (Table.cursor_cur hl).2 h0
  case vc21 | vc32 =>
    rename_i hl _ _ h0 _ _ _ _ hinv _
    refine Or.inl ⟨trivial, ?_⟩
    rw [List.length_append, List.length_singleton]
    exact probed_step ‹TableValid T n› (probed_inv hinv) (Table.cursor_cur hl).2 h0
  case vc22 | vc33 =>
    exact Or.inl ⟨trivial, probed_init T _⟩
  case vc24 | vc35 =>
    rename_i hn ha _ h
    rcases h with ⟨-, hp⟩ | ⟨a, ha', -⟩
    · exact (probed_final ‹TableValid T n› hp ha).elim
    · simp [hn] at ha'
  case vc25 | vc36 =>
    intro f hf
    exact append_failure _ _ _ _ _ _ _ _ _ _ hf
  all_goals first
    | (exact Or.inr ⟨_, rfl, trivial, fun f hf => by cases hf; trivial⟩)
    | (exact Or.inr ⟨_, rfl, trivial, fun f hf => by cases hf⟩)
    | (intro f hf; cases hf; trivial)
    | (exact Or.inl trivial)

/-- On a valid table, interning a request of the table's arity whose coordinates fit in 32
bits fails only by allowance exhaustion or the degree, identifier or address caps; never by
an arity, storage or exponent error. -/
theorem intern_failure {T : MonomialTable} {n : Nat} (h : TableValid T n) {values : Array UInt64}
    (hs : values.size = n) (hv : ∀ i < values.size, values[i]! ≤ 4294967295)
    (maxCount maxBytes maxWork : Nat) {f : MonomialFailure}
    (hr : (T.internOwned values maxCount maxBytes maxWork).result = .error f) :
    InternFailure f.error :=
  (failure_triple T n values hs hv maxCount maxBytes maxWork h) f hr

/-- info: 'HexGroebnerTheory.Refines.Normalize.intern_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms intern_failure

end HexGroebnerTheory.Refines.Normalize
