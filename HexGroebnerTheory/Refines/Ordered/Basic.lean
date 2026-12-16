/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixBytes
public import HexGroebner.NativeSignature
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Std.Do
meta import Std.Tactic.Do

@[expose] public section

/-! Vectors and scalar helpers of ordered elimination.

Ordered elimination (`Native.Signature.stepCore`) works over `ZMod p` on three
row shapes: packed rows of u32 columns and width-`w` residues (`packedVec`),
dense rows of residues (`denseVec`), and lists of column-value entries
(`entriesVec`). This module fixes their vectors, unpacks the kernel's row check
`canonical` (`canonical_iff`), and shows that the kernel's Fermat `inverse`
inverts every nonzero residue of a prime below `2^64` (`mul_inverse`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Ordered
open Hex.Groebner Native Std.Do

variable (p : Nat)

/-- The vector of a list of column-value entries. -/
def entriesVec (l : List (Nat × Nat)) : ℕ →₀ ZMod p :=
  (l.map fun x => Finsupp.single x.1 (x.2 : ZMod p)).sum

/-- The vector of a dense row: residue `j` at column `j`. -/
def denseVec (d : Array Nat) : ℕ →₀ ZMod p :=
  ∑ j ∈ Finset.range d.size, Finsupp.single j (d[j]! : ZMod p)

/-- The vector of a packed row: u32 columns `cs` and width-`w` residues `vs`. -/
def packedVec (w : Nat) (cs vs : ByteArray) : ℕ →₀ ZMod p :=
  ∑ i ∈ Finset.range (cs.size / 4), Finsupp.single (read cs 4 (4 * i)) (read vs w (w * i) : ZMod p)

variable {p}

@[simp] theorem entriesVec_nil : entriesVec p [] = 0 := rfl

@[simp] theorem entriesVec_append (l l' : List (Nat × Nat)) :
    entriesVec p (l ++ l') = entriesVec p l + entriesVec p l' := by
  simp [entriesVec]

@[simp] theorem entriesVec_cons (x : Nat × Nat) (l : List (Nat × Nat)) :
    entriesVec p (x :: l) = Finsupp.single x.1 (x.2 : ZMod p) + entriesVec p l := by
  simp [entriesVec]

theorem entriesVec_singleton (x : Nat × Nat) :
    entriesVec p [x] = Finsupp.single x.1 (x.2 : ZMod p) := by
  simp

theorem entriesVec_apply_eq_zero {l : List (Nat × Nat)} {c : Nat} (h : ∀ x ∈ l, x.1 ≠ c) :
    entriesVec p l c = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [entriesVec_cons, Finsupp.add_apply, Finsupp.single_apply, ih (fun y hy => h y (by simp [hy]))]
    simp [(h x (by simp)).symm]

theorem denseVec_apply (d : Array Nat) (j : Nat) :
    denseVec p d j = if j < d.size then (d[j]! : ZMod p) else 0 := by
  simp only [denseVec, Finsupp.finsetSum_apply, Finsupp.single_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb])
      (fun hj => absurd (Finset.mem_range.mpr h) hj)]
    simp
  · refine Finset.sum_eq_zero fun b hb => ?_
    have := Finset.mem_range.mp hb
    have : j ≠ b := by omega
    simp [this]

/-- Setting one cell of a dense row adds the difference at its column. -/
theorem denseVec_set (d : Array Nat) {j : Nat} (hj : j < d.size) (x : Nat) :
    denseVec p (d.set! j x) = denseVec p d + Finsupp.single j ((x : ZMod p) - (d[j]! : ZMod p)) := by
  ext i
  simp only [denseVec_apply, Finsupp.add_apply, Finsupp.single_apply, Array.size_set!]
  by_cases hij : j = i
  · subst hij
    simp [hj]
  · simp only [Ne.symm hij, ite_false, add_zero]
    split_ifs with hi
    · simp [hi, hij]
    · rfl

/-- A dense row that is zero everywhere has the zero vector. -/
theorem denseVec_eq_zero {d : Array Nat} (h : ∀ j < d.size, (d[j]! : ZMod p) = 0) :
    denseVec p d = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [h j (Finset.mem_range.mp hj), Finsupp.single_zero]

/-- Subtraction of a product as the kernel writes it. -/
theorem sub_cast (v x y : Nat) (hv : v < p) :
    (((v + p - x * y % p) % p : Nat) : ZMod p) = (v : ZMod p) - (x : ZMod p) * (y : ZMod p) := by
  have h1 : x * y % p ≤ v + p := by
    have := Nat.mod_lt (x * y) (show p > 0 by omega)
    omega
  rw [ZMod.natCast_mod, Nat.cast_sub h1, Nat.cast_add, ZMod.natCast_self, add_zero,
    ZMod.natCast_mod, Nat.cast_mul]

/-- The tail update of a pivot application. -/
theorem update_cast (d v x : Nat) (hv : v ≤ p) :
    (((d + (p - v) * x) % p : Nat) : ZMod p) = (d : ZMod p) - (v : ZMod p) * (x : ZMod p) := by
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hv, ZMod.natCast_self]
  ring

/-! Fermat inversion. -/

private theorem pow_split {Z : Type} [CommMonoid Z] (b : Z) (e : Nat) :
    b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
  rw [← pow_two, ← pow_mul, ← pow_add]
  congr 1
  omega

private theorem halve {e n m : Nat} (h : e = 0 ∨ e * 2 ^ n ≤ m) :
    e / 2 = 0 ∨ e / 2 * 2 ^ (n + (0 + 1)) ≤ m := by
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · right
    calc e / 2 * 2 ^ (n + (0 + 1)) = e / 2 * 2 * 2 ^ n := by ring
      _ ≤ e * 2 ^ n := Nat.mul_le_mul_right _ (Nat.div_mul_le_self e 2)
      _ ≤ m := h

private theorem odd_step {r b e : Nat} {t : ZMod p} (h : (r : ZMod p) * (b : ZMod p) ^ e = t)
    (hodd : e % 2 = 1) :
    ((r * b % p : Nat) : ZMod p) * ((b * b % p : Nat) : ZMod p) ^ (e / 2) = t := by
  rw [← h]
  conv_rhs => rw [pow_split, hodd]
  push_cast [ZMod.natCast_mod]
  ring

private theorem even_step {r b e : Nat} {t : ZMod p} (h : (r : ZMod p) * (b : ZMod p) ^ e = t)
    (heven : ¬e % 2 = 1) :
    (r : ZMod p) * ((b * b % p : Nat) : ZMod p) ^ (e / 2) = t := by
  rw [← h]
  conv_rhs => rw [pow_split, show e % 2 = 0 by omega]
  push_cast [ZMod.natCast_mod]
  ring

private theorem final {r b e : Nat} {t : ZMod p} (h : (r : ZMod p) * (b : ZMod p) ^ e = t)
    (hp64 : p < 2 ^ 64) (he : e = 0 ∨ e * 2 ^ 64 ≤ p - 2) : (r : ZMod p) = t := by
  have : e = 0 := by
    rcases he with he | he
    · exact he
    · rcases Nat.eq_zero_or_pos e with h | h
      · exact h
      · have := Nat.le_mul_of_pos_left (2 ^ 64) h
        omega
  rw [this, pow_zero, mul_one] at h
  exact h

set_option linter.deprecated.syntax false in
private theorem inverse_pow (a : Nat) (hp64 : p < 2 ^ 64) :
    (Native.Signature.inverse p a : ZMod p) = (a : ZMod p) ^ (p - 2) := by
  generalize h : Native.Signature.inverse p a = r
  apply Id.of_wp_run_eq h
  mvcgen invariants
  · ⇓⟨cursor, result, base, e⟩ => ⌜(result : ZMod p) * (base : ZMod p) ^ e = (a : ZMod p) ^ (p - 2) ∧
      (e = 0 ∨ e * 2 ^ cursor.prefix.length ≤ p - 2)⌝
  all_goals try simp +zetaDelta only [beq_iff_eq, List.length_append, List.length_cons, List.length_nil] at *
  case vc1.step.isTrue =>
    obtain ⟨h1, -⟩ := ‹_ ∧ _›
    exact ⟨h1, Or.inl ‹_›⟩
  case vc2.step.isFalse.isTrue =>
    obtain ⟨h1, h2⟩ := ‹_ ∧ _›
    exact ⟨odd_step h1 ‹_›, halve h2⟩
  case vc3.step.isFalse.isFalse =>
    obtain ⟨h1, h2⟩ := ‹_ ∧ _›
    exact ⟨even_step h1 ‹_›, halve h2⟩
  case vc4.pre =>
    refine ⟨?_, Or.inr (by simp)⟩
    push_cast [ZMod.natCast_mod]
    ring
  case vc5.post.success =>
    obtain ⟨h1, h2⟩ := ‹_ ∧ _›
    have hlen : ([:64].toList).length = 64 := by simp [Std.Legacy.Range.toList]
    rw [hlen] at h2
    exact final h1 hp64 h2

/-- The kernel's inverse of a nonzero residue of a prime below `2^64`. -/
theorem mul_inverse (hp : p.Prime) (hp64 : p < 2 ^ 64) {a : Nat} (ha : 0 < a) (hap : a < p) :
    a * Native.Signature.inverse p a % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => absurd (Nat.le_of_dvd ha hd) (by omega)
  have key : ((a * Native.Signature.inverse p a : Nat) : ZMod p) = 1 := by
    rw [Nat.cast_mul, inverse_pow a hp64, ← pow_succ',
      show p - 2 + 1 = p - 1 by have := hp.two_le; omega]
    exact ZMod.pow_card_sub_one_eq_one ha0
  have := congrArg ZMod.val key
  rwa [ZMod.val_natCast, ZMod.val_one] at this

/-! Loop cursors. -/

theorem range_toList (a b : Nat) : [a:b].toList = List.range' a (b - a) := by
  simp [Std.Legacy.Range.toList]

/-- The current element of a loop over `[a:b]` is `a` plus the length of the prefix. -/
theorem cursor_eq {a b cur : Nat} {pref suff : List Nat} (h : [a:b].toList = pref ++ cur :: suff) :
    cur = a + pref.length ∧ a + pref.length < b := by
  rw [range_toList] at h
  have hl := congrArg List.length h
  simp only [List.length_range', List.length_append, List.length_cons] at hl
  have hg : (List.range' a (b - a))[pref.length]'(by simp only [List.length_range']; omega) = cur := by
    simp only [h, List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
  rw [List.getElem_range'] at hg
  omega

theorem prefix_length {a b : Nat} : ([a:b].toList).length = b - a := by
  rw [range_toList, List.length_range']

/-! The row check. -/

/-- Column `i` of a packed row. -/
abbrev col (cs : ByteArray) (i : Nat) : Nat := read cs 4 (4 * i)

/-- Residue `i` of a packed row of width `w`. -/
abbrev val (w : Nat) (vs : ByteArray) (i : Nat) : Nat := read vs w (w * i)

/-- A canonical packed row: whole u32 columns, one width-`w` residue per
column, strictly increasing columns below `columns`, nonzero residues below `p`. -/
structure Canon (p w columns : Nat) (cs vs : ByteArray) : Prop where
  mod : cs.size % 4 = 0
  size : vs.size = cs.size / 4 * w
  col_lt : ∀ i < cs.size / 4, col cs i < columns
  val_pos : ∀ i < cs.size / 4, 0 < val w vs i
  val_lt : ∀ i < cs.size / 4, val w vs i < p
  increasing : ∀ i j, i < j → j < cs.size / 4 → col cs i < col cs j

private theorem increasing_of_succ {n : Nat} {c : Nat → Nat} (h : ∀ i, 0 < i → i < n → c (i - 1) < c i) :
    ∀ i j, i < j → j < n → c i < c j := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    have := h (j + 1) (by omega) hj
    simp only [Nat.add_sub_cancel] at this
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h' | h'
    · exact lt_trans (ih h' (by omega)) this
    · subst h'; exact this

set_option linter.deprecated.syntax false in
private theorem canonical_loop {p w columns : Nat} {cs vs : ByteArray}
    (h : Signature.canonical p w columns cs vs = true) :
    ∀ i < cs.size / 4, col cs i < columns ∧ 0 < val w vs i ∧ val w vs i < p ∧
      (0 < i → col cs (i - 1) < col cs i) := by
  generalize hr : Signature.canonical p w columns cs vs = r at h
  revert h
  apply Id.of_wp_run_eq hr
  mvcgen invariants
  · Invariant.withEarlyReturnNewDo
      (onReturn := fun r _ => ⌜r = false⌝)
      (onContinue := fun cursor previous => ⌜(∀ i ∈ cursor.prefix, col cs i < columns ∧
          0 < val w vs i ∧ val w vs i < p ∧ (0 < i → col cs (i - 1) < col cs i)) ∧
        (cursor.prefix = [] ∨ previous = col cs (cursor.prefix.length - 1))⌝)
  all_goals simp +zetaDelta only [List.length_append, List.length_cons, List.length_nil] at *
  case vc1.isTrue => intro h; exact absurd h (by simp)
  case vc2.step.isTrue => exact Or.inr ⟨false, rfl, trivial, rfl⟩
  case vc3.step.isFalse =>
    rename_i hl st _ _ _ hc hinv
    obtain ⟨rfl, -⟩ := cursor_eq hl
    rcases hinv with ⟨-, hall, hprev⟩ | ⟨_, _, h, _⟩
    · left
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or, not_and,
        not_le] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      refine ⟨trivial, ?_, Or.inr (by simp [col])⟩
      intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact hall i hi
      · rw [List.mem_singleton.mp hi]
        refine ⟨by simpa using h1, Nat.pos_of_ne_zero (by simpa using h3), by simpa using h4,
          fun hpos => ?_⟩
        rcases hprev with hp | hp
        · simp [hp] at hpos
        · have := h2 (by simpa using hpos)
          rw [hp] at this
          simpa [col] using this
    · exact absurd h (by simp)
  case vc4.isFalse.pre => simp
  case vc5.isFalse.post.success.h_1 =>
    rename_i _ _ a hsome hinv
    rcases hinv with ⟨h, -⟩ | ⟨a', h, -, rfl⟩
    · rw [hsome] at h; exact absurd h (by simp)
    · rw [hsome] at h
      cases h
      intro h; exact absurd h (by simp)
  case vc6.isFalse.post.success.h_2 =>
    rename_i _ _ _ hinv
    rcases hinv with ⟨-, hall, -⟩ | ⟨a', h, -, -⟩
    · intro i hi
      exact hall i (by simp [range_toList, List.mem_range'] ; omega)
    · rename_i hnone; rw [hnone] at h; exact absurd h (by simp)

theorem canonical_spec {p w columns : Nat} {cs vs : ByteArray}
    (h : Signature.canonical p w columns cs vs = true) : Canon p w columns cs vs := by
  have hsz : cs.size % 4 = 0 ∧ vs.size = cs.size / 4 * w := by
    unfold Signature.canonical at h
    simp only [Id.run] at h
    split at h
    · simp at h
    · rename_i hn
      simpa using hn
  have hl := canonical_loop h
  exact ⟨hsz.1, hsz.2, fun i hi => (hl i hi).1, fun i hi => (hl i hi).2.1, fun i hi => (hl i hi).2.2.1,
    increasing_of_succ fun i h0 hi => (hl i hi).2.2.2 h0⟩

end HexGroebnerTheory.Refines.Ordered
