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
the shape check, and every bucket chain link is a valid identifier that strictly decreases,
so the chain scan never runs past its bound.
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

theorem head_le {T : MonomialTable} {n : Nat} (h : TableValid T n) (key : UInt64) :
    T.index.head key ≤ T.count := by
  rw [h.index.head_eq key]; exact Index.top_le _ _

/-- One step down a bucket chain decreases the link, so the chain bound survives. -/
private theorem link_step {T : MonomialTable} {n : Nat} (h : TableValid T n) {link len : Nat}
    (hz : ¬ (link == 0) = true) (hinv : link = 0 ∨ link + len ≤ T.count) :
    ¬ link - 1 ≥ T.count ∧ (T.index.next (link - 1) = 0 ∨
      T.index.next (link - 1) + (len + 1) ≤ T.count) := by
  have hz' : link ≠ 0 := by simpa using hz
  have hle : link + len ≤ T.count := hinv.resolve_left hz'
  refine ⟨by omega, Or.inr ?_⟩
  rw [h.index.next_eq (by omega : link - 1 < T.count)]
  have := Index.top_le (fun j => Index.bucket (T.hashAt j) T.index.capacity ==
    Index.bucket (T.hashAt (link - 1)) T.index.capacity) (link - 1)
  omega

private theorem link_inv {α : Type} {P : α → Prop} {o : Option α} {link len count cur : Nat}
    {suff : List Nat}
    (h : o = none ∧ (link = 0 ∨ link + len ≤ count) ∨ ∃ a, o = some a ∧ cur :: suff = [] ∧ P a) :
    link = 0 ∨ link + len ≤ count := by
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

private theorem link_final {α : Type} {P : α → Prop} {o : Option α} {link count : Nat}
    (ho : o = none) (h : o = none ∧ (link = 0 ∨ link + [:count].toList.length ≤ count) ∨
      ∃ a, o = some a ∧ True ∧ P a) : link = 0 := by
  rcases h with ⟨-, h⟩ | ⟨_, ha, -⟩
  · rw [Table.cursor_full] at h; omega
  · rw [ho] at ha; cases ha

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
      (onContinue := fun cursor b => ⌜b.2 = 0 ∨ b.2 + cursor.prefix.length ≤ T.count⌝)
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜∀ f, r.result = .error f → InternFailure f.error⌝)
      (onContinue := fun cursor b => ⌜b.2 = 0 ∨ b.2 + cursor.prefix.length ≤ T.count⌝)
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
  case vc24 | vc36 =>
    rename_i _ hr _ h
    exact post_some hr h
  case vc15 | vc27 =>
    rename_i hz _ _
    exact Or.inl ⟨trivial, Or.inl (by simpa using hz)⟩
  case vc17 | vc29 =>
    rename_i hT _ _ _ _ _ _ _ _ _ hz _ hge hinv _
    exact absurd hge (link_step hT hz (link_inv hinv)).1
  case vc18 | vc30 =>
    rename_i hT _ _ _ _ _ _ _ _ _ hz _ _ _ hinv _
    refine Or.inl ⟨trivial, ?_⟩
    rw [List.length_append, List.length_singleton]
    exact (link_step hT hz (link_inv hinv)).2
  case vc22 | vc34 =>
    rename_i hT _ _ _ _ _ _ _ _ _ hz _ _ _ _ _ _ hinv _
    refine Or.inl ⟨trivial, ?_⟩
    rw [List.length_append, List.length_singleton]
    exact (link_step hT hz (link_inv hinv)).2
  case vc23 | vc35 =>
    rename_i hT _ _ _ _ _
    exact Or.inl ⟨trivial, Or.inr (by simpa using head_le hT _)⟩
  case vc25 | vc37 =>
    rename_i _ _ _ _ hr hz _ h
    exact absurd (link_final hr h) (by simpa using hz)
  case vc26 | vc38 =>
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
