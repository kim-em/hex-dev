/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Packed
public import HexGroebnerTheory.Refines.Compare
public import HexGroebnerTheory.Refines.ColumnIndex
import all HexGroebner.Polynomial
import all HexGroebner.Runtime
import all HexGroebnerTheory.Refines.Packed

@[expose] public section

/-! Soundness of `Polynomial.subtract`.

`Polynomial.subtract p q` merges two canonical supports in the context order.
On a coherent table, a successful run on canonical `p` and `q` changes only the
work and allocation counters and returns a canonical polynomial denoting
`⟦p⟧ - ⟦q⟧` (`subtract_spec`). Equal leading identifiers are merged with the
exact modular difference and dropped when it vanishes; a term of `q` alone
contributes its negated residue `p - b`. -/

namespace HexGroebnerTheory.Refines.Subtract
open Hex.Groebner

/-- The sum of the first `k` terms of a packed polynomial. -/
private noncomputable def part (context : Context) (T : MonomialTable) (p : Hex.Groebner.Polynomial) (k : Nat) :
    MvPolynomial (Fin context.variables) (ZMod context.field.modulus.toNat) :=
  ((List.range k).map fun i =>
    MvPolynomial.monomial (mono T context.variables (p.monomial i))
      ((p.coefficient context.field i).toNat : ZMod context.field.modulus.toNat)).sum

private theorem part_succ (context : Context) (T : MonomialTable) (p : Hex.Groebner.Polynomial) (k : Nat) :
    part context T p (k + 1) = part context T p k +
      MvPolynomial.monomial (mono T context.variables (p.monomial k))
        ((p.coefficient context.field k).toNat : ZMod context.field.modulus.toNat) := by
  simp [part, List.range_succ]

private theorem part_size (context : Context) {T : MonomialTable} (hT : T.arity = context.variables)
    (p : Hex.Groebner.Polynomial) : part context T p p.size = denotePoly context T p :=
  (denotePoly_eq_list context hT p).symm

/-- The negated residue `p - b` of a nonzero canonical residue. -/
theorem neg_residue (field : PrimeField) {b : UInt64} (h0 : b ≠ 0) (hb : b < field.modulus) :
    field.modulus - b ≠ 0 ∧ field.modulus - b < field.modulus ∧
      ((field.modulus - b).toNat : ZMod field.modulus.toNat) = -(b.toNat : ZMod field.modulus.toNat) := by
  have hb' := UInt64.lt_iff_toNat_lt.mp hb
  have h0' : b.toNat ≠ 0 := fun h => h0 (UInt64.toNat_inj.mp (by simpa using h))
  have hs : (field.modulus - b).toNat = field.modulus.toNat - b.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  refine ⟨fun h => ?_, UInt64.lt_iff_toNat_lt.mpr (by omega), ?_⟩
  · have := congrArg UInt64.toNat h; rw [hs] at this; simp at this; omega
  · rw [hs, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]

/-- The exact modular difference of two canonical residues. -/
theorem sub_residue (field : PrimeField) {a b : UInt64} (ha : a < field.modulus)
    (hb : b < field.modulus) :
    let c := if a ≥ b then a - b else a + field.modulus - b
    c < field.modulus ∧ (c = 0 ↔ a = b) ∧
      (c.toNat : ZMod field.modulus.toNat) = (a.toNat : ZMod field.modulus.toNat) - b.toNat := by
  intro c
  have ha' := UInt64.lt_iff_toNat_lt.mp ha
  have hb' := UInt64.lt_iff_toNat_lt.mp hb
  have hm := field.bound
  by_cases hab : b ≤ a
  · have hc : c = a - b := ite_eq_left hab
    have hs : c.toNat = a.toNat - b.toNat := by
      rw [hc]; exact UInt64.toNat_sub_of_le _ _ hab
    have hab' := UInt64.le_iff_toNat_le.mp hab
    refine ⟨UInt64.lt_iff_toNat_lt.mpr (by omega), ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · have := congrArg UInt64.toNat h; rw [hs] at this; simp at this
      exact UInt64.toNat_inj.mp (by omega)
    · apply UInt64.toNat_inj.mp; rw [hs, h]; simp
    · rw [hs, Nat.cast_sub hab']
  · have hc : c = a + field.modulus - b := ite_eq_right hab
    have hab' : a.toNat < b.toNat := by have := UInt64.le_iff_toNat_le.not.mp hab; omega
    have hadd : (a + field.modulus).toNat = a.toNat + field.modulus.toNat := by
      rw [UInt64.toNat_add]; omega
    have hs : c.toNat = a.toNat + field.modulus.toNat - b.toNat := by
      rw [hc, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
    refine ⟨UInt64.lt_iff_toNat_lt.mpr (by omega), ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · have := congrArg UInt64.toNat h; rw [hs] at this; simp at this; omega
    · exact absurd (h ▸ Nat.le_refl _) (Nat.not_le.mpr hab')
    · rw [hs, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Merge invariant of `Polynomial.subtract` after `k` steps at positions `i`
of `p` and `j` of `q`: `result` is canonical, every stored monomial lies above
every remaining monomial of `p` and `q`, and it denotes the difference of the
consumed prefixes. -/
private structure Merged (context : Context) (T : MonomialTable) (p q : Hex.Groebner.Polynomial)
    (k : Nat) (result : Hex.Groebner.Polynomial) (i j : Nat) : Prop where
  left : i ≤ p.size
  right : j ≤ q.size
  count : k ≤ i + j
  canonical : Canonical context T result
  above_left : ∀ a < result.size, ∀ i', i ≤ i' → i' < p.size →
    (order context).toSyn (mono T context.variables (p.monomial i')) <
      (order context).toSyn (mono T context.variables (result.monomial a))
  above_right : ∀ a < result.size, ∀ j', j ≤ j' → j' < q.size →
    (order context).toSyn (mono T context.variables (q.monomial j')) <
      (order context).toSyn (mono T context.variables (result.monomial a))
  denote : denotePoly context T result = part context T p i - part context T q j

variable {context : Context} {T : MonomialTable} {p q result : Hex.Groebner.Polynomial}
  {k i j : Nat}

private theorem not_lt_empty (a : Nat) : ¬ a < (({} : Hex.Groebner.Polynomial)).size := by
  rw [size_empty]; omega

private theorem Merged.start : Merged context T p q 0 {} 0 0 where
  left := Nat.zero_le _
  right := Nat.zero_le _
  count := Nat.le_refl _
  canonical := ⟨rfl, rfl, fun a h => absurd h (not_lt_empty a), fun a h => absurd h (not_lt_empty a),
    fun a h => absurd h (not_lt_empty a), fun _ a _ h => absurd h (not_lt_empty a)⟩
  above_left a h := absurd h (not_lt_empty a)
  above_right a h := absurd h (not_lt_empty a)
  denote := by rw [denotePoly_empty]; simp [part]

/-- Monomials of a canonical polynomial from position `i` on lie at or below
the one at `i`. -/
private theorem mono_le (h : Canonical context T p) {i i' : Nat} (hi : i ≤ i')
    (hi' : i' < p.size) :
    (order context).toSyn (mono T context.variables (p.monomial i')) ≤
      (order context).toSyn (mono T context.variables (p.monomial i)) := by
  rcases Nat.eq_or_lt_of_le hi with rfl | hlt
  · exact le_refl _
  · exact le_of_lt (h.decreasing i i' hlt hi')

/-- Appending a term at monomial `id`, above all remaining terms, keeps the
merge invariant. -/
private theorem Merged.append (hT : Coherent T context.variables) (h : Merged context T p q k result i j)
    {i₁ j₁ : Nat} {id : Nat} {c : UInt64} (hid : id < T.count) (h0 : c ≠ 0)
    (hc : c < context.field.modulus)
    (hlt : ∀ a < result.size, (order context).toSyn (mono T context.variables id) <
      (order context).toSyn (mono T context.variables (result.monomial a)))
    (hl : i ≤ i₁) (hr : j ≤ j₁) (hl₁ : i₁ ≤ p.size) (hr₁ : j₁ ≤ q.size) (hk : k + 1 ≤ i₁ + j₁)
    (hal : ∀ i', i₁ ≤ i' → i' < p.size →
      (order context).toSyn (mono T context.variables (p.monomial i')) <
        (order context).toSyn (mono T context.variables id))
    (har : ∀ j', j₁ ≤ j' → j' < q.size →
      (order context).toSyn (mono T context.variables (q.monomial j')) <
        (order context).toSyn (mono T context.variables id))
    (hd : part context T p i₁ - part context T q j₁ = part context T p i - part context T q j +
      MvPolynomial.monomial (mono T context.variables id)
        (c.toNat : ZMod context.field.modulus.toNat)) :
    Merged context T p q (k + 1) (Refines.append context.field result id c) i₁ j₁ := by
  have hs := h.canonical.shape
  have hid32 : id < 2 ^ 32 := by have := hT.count; omega
  have mono_at : ∀ a < result.size + 1, (Refines.append context.field result id c).monomial a =
      if a < result.size then result.monomial a else id := fun a ha => by
    split
    · exact monomial_append_lt _ _ _ _ ‹_›
    · rw [show a = result.size by omega]; exact monomial_append_self _ c hs.support hid32
  refine ⟨hl₁, hr₁, hk, h.canonical.append hid hid32 h0 hc hlt, fun a ha i' hi' hi'p => ?_,
    fun a ha j' hj' hj'q => ?_, ?_⟩
  · rw [size_append] at ha
    rw [mono_at a ha]
    split
    · exact h.above_left a ‹_› i' (by omega) hi'p
    · exact hal i' hi' hi'p
  · rw [size_append] at ha
    rw [mono_at a ha]
    split
    · exact h.above_right a ‹_› j' (by omega) hj'q
    · exact har j' hj' hj'q
  · rw [denotePoly_append context hT.arity hs hid32 hc, h.denote, hd]

/-- Advancing both positions past equal monomials whose residues cancel keeps
the merge invariant. -/
private theorem Merged.skip (h : Merged context T p q k result i j) (hi : i < p.size) (hj : j < q.size)
    (hpq : p.monomial i = q.monomial j)
    (hc : p.coefficient context.field i = q.coefficient context.field j) :
    Merged context T p q (k + 1) result (i + 1) (j + 1) where
  left := hi
  right := hj
  count := by have := h.count; omega
  canonical := h.canonical
  above_left a ha i' hi' := h.above_left a ha i' (by omega)
  above_right a ha j' hj' := h.above_right a ha j' (by omega)
  denote := by rw [h.denote, part_succ, part_succ, hpq, hc]; abel

/-- A term of `p` above the remaining terms of `q` is copied. -/
private theorem Merged.left_step (hT : Coherent T context.variables) (hp : Canonical context T p)
    (hq : Canonical context T q) (h : Merged context T p q k result i j) (hi : i < p.size)
    (hgt : q.size ≤ j ∨ (order context).toSyn (mono T context.variables (q.monomial j)) <
      (order context).toSyn (mono T context.variables (p.monomial i))) :
    Merged context T p q (k + 1)
      (Refines.append context.field result (p.monomial i) (p.coefficient context.field i))
      (i + 1) j := by
  have hc := h.count
  refine h.append hT (hp.ids i hi) (hp.nonzero i hi) (hp.residue i hi)
    (fun a ha => h.above_left a ha i (Nat.le_refl _) hi) (by omega) (Nat.le_refl _) hi h.right
    (by omega) (fun i' hi' hi'p => hp.decreasing i i' (by omega) hi'p) (fun j' hj' hj'q => ?_) ?_
  · rcases hgt with hgt | hgt
    · omega
    · exact lt_of_le_of_lt (mono_le hq hj' hj'q) hgt
  · rw [part_succ]; abel

/-- A term of `q` above the remaining terms of `p` is copied negated. -/
private theorem Merged.right_step (hT : Coherent T context.variables) (hp : Canonical context T p)
    (hq : Canonical context T q) (h : Merged context T p q k result i j) (hj : j < q.size)
    (hlt : p.size ≤ i ∨ (order context).toSyn (mono T context.variables (p.monomial i)) <
      (order context).toSyn (mono T context.variables (q.monomial j))) :
    Merged context T p q (k + 1)
      (Refines.append context.field result (q.monomial j)
        (context.field.modulus - q.coefficient context.field j)) i (j + 1) := by
  have hc := h.count
  obtain ⟨n0, nlt, ncast⟩ := neg_residue context.field (hq.nonzero j hj) (hq.residue j hj)
  refine h.append hT (hq.ids j hj) n0 nlt
    (fun a ha => h.above_right a ha j (Nat.le_refl _) hj) (Nat.le_refl _) (by omega) h.left hj
    (by omega) (fun i' hi' hi'p => ?_) (fun j' hj' hj'q => hq.decreasing j j' (by omega) hj'q) ?_
  · rcases hlt with hlt | hlt
    · omega
    · exact lt_of_le_of_lt (mono_le hp hi' hi'p) hlt
  · rw [part_succ, ncast, map_neg]; abel

/-- Equal monomials are merged with the exact modular difference. -/
private theorem Merged.both_step (hT : Coherent T context.variables) (hp : Canonical context T p)
    (hq : Canonical context T q) (h : Merged context T p q k result i j) (hi : i < p.size)
    (hj : j < q.size) (hpq : p.monomial i = q.monomial j) {c : UInt64}
    (hcdef : c = if p.coefficient context.field i ≥ q.coefficient context.field j then
      p.coefficient context.field i - q.coefficient context.field j else
      p.coefficient context.field i + context.field.modulus - q.coefficient context.field j)
    (h0 : c ≠ 0) :
    Merged context T p q (k + 1) (Refines.append context.field result (p.monomial i) c)
      (i + 1) (j + 1) := by
  have hc := h.count
  obtain ⟨clt, -, ccast⟩ := sub_residue context.field (hp.residue i hi) (hq.residue j hj)
  rw [← hcdef] at clt ccast
  refine h.append hT (hp.ids i hi) h0 clt
    (fun a ha => h.above_left a ha i (Nat.le_refl _) hi) (by omega) (by omega) hi hj
    (by omega) (fun i' hi' hi'p => hp.decreasing i i' (by omega) hi'p)
    (fun j' hj' hj'q => hpq ▸ hq.decreasing j j' (by omega) hj'q) ?_
  rw [part_succ, part_succ, ccast, ← hpq, map_sub]; abel

private theorem run_bind {α β : Type} (x : Computation α) (f : α → Computation β) (s : Workspace) :
    (x >>= f).run.run s = match x.run.run s with
      | (.ok a, s') => (f a).run.run s'
      | (.error e, s') => (.error e, s') := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases x.run.run s with ⟨_ | _, _⟩ <;> rfl

private theorem run_get (s : Workspace) : (get : Computation Workspace).run.run s = (.ok s, s) := rfl

private theorem run_pure {α : Type} (a : α) (s : Workspace) :
    (pure a : Computation α).run.run s = (.ok a, s) := rfl

/-- Postcondition of one loop step: `I` after a continuing step, `D` after an
early exit. -/
private def After {β : Type} (I : β → Prop) (D : β → Prop) : ForInStep β → Prop
  | .yield b => I b
  | .done b => D b

/-- Invariant rule for a successful `for` loop over `List.range' a t` in
`Computation` whose steps are pure: a continuing step re-establishes `I` at the
next index, an early exit establishes `D`. -/
private theorem loop_pure {β : Type} (N : Nat) (f : Nat → β → Computation (ForInStep β))
    (I : Nat → β → Prop) (D : β → Prop)
    (step : ∀ j b s x s', j < N → I j b → (f j b).run.run s = (.ok x, s') → s' = s ∧
      After (I (j + 1)) D x) :
    ∀ (t a : Nat) (b : β) (s : Workspace) (r : β) (s' : Workspace), a + t ≤ N → I a b →
      (forIn (List.range' a t) b f).run.run s = (.ok r, s') → s' = s ∧ (I (a + t) r ∨ D r) := by
  intro t
  induction t with
  | zero => intro a b s r s' _ hI h; cases h; exact ⟨rfl, .inl hI⟩
  | succ t ih =>
    intro a b s r s' hN hI h
    rw [List.range'_succ, List.forIn_cons, run_bind] at h
    revert h
    rcases hf : (f a b).run.run s with ⟨_ | x, s₁⟩
    · intro h; cases h
    · obtain ⟨rfl, hx⟩ := step _ _ _ _ _ (by omega) hI hf
      cases x with
      | done b' =>
        intro h; dsimp only at h; rw [run_pure] at h; cases h; exact ⟨rfl, .inr hx⟩
      | yield b' =>
        intro h
        obtain ⟨e, h'⟩ := ih (a + 1) b' _ r s' (by omega) hx h
        refine ⟨e, ?_⟩
        rwa [show a + 1 + t = a + (t + 1) by omega] at h'

/-- A successful `Polynomial.subtract p q` of canonical polynomials over a
coherent table changes only the work and allocation counters and returns a
canonical polynomial denoting `⟦p⟧ - ⟦q⟧`. -/
theorem subtract_spec {limits : Limits} {s s' : Workspace} {r : Hex.Groebner.Polynomial}
    (hT : Coherent s.table context.variables) (hp : Canonical context s.table p)
    (hq : Canonical context s.table q)
    (hrun : (Polynomial.subtract context limits p q).run.run s = (.ok r, s')) :
    s'.table = s.table ∧ s'.support = s.support ∧ Canonical context s.table r ∧
      denotePoly context s.table r = denotePoly context s.table p - denotePoly context s.table q := by
  unfold Polynomial.subtract at hrun
  simp only [run_bind, run_get, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at hrun
  split at hrun
  rotate_left
  · cases hrun
  rename_i _ u₁ s₁ hs₁
  split at hrun
  rotate_left
  · cases hrun
  rename_i _ u₂ s₂ hs₂
  split at hrun
  rotate_left
  · cases hrun
  rename_i _ st s₃ hl
  rw [run_pure] at hrun
  injection hrun with h1 h2
  injection h1 with h1
  subst h1 h2
  obtain ⟨c₁, c₁', -⟩ := Columns.spend_charges hs₁
  obtain ⟨c₂, c₂', -⟩ := Columns.allocate_charges hs₂
  have key := loop_pure (p.size + q.size) _
    (fun k st => Merged context s.table p q k st.1 st.2.1 st.2.2)
    (fun st => st.2.1 = p.size ∧ st.2.2 = q.size ∧ ∃ k, Merged context s.table p q k st.1 st.2.1 st.2.2)
    (fun j b t x t' hj hI hf => ?_) (p.size + q.size) 0 _ s₂ st s₃ (by omega) Merged.start hl
  · obtain ⟨e₃, hI⟩ := key
    subst e₃
    have hM : Merged context s.table p q 0 st.1 p.size q.size := by
      rcases hI with hI | ⟨e1, e2, k, hI⟩
      · have := hI.count; have := hI.left; have := hI.right
        rw [← show st.2.1 = p.size by omega, ← show st.2.2 = q.size by omega]
        exact ⟨hI.left, hI.right, Nat.zero_le _, hI.canonical, hI.above_left, hI.above_right,
          hI.denote⟩
      · rw [← e1, ← e2]
        exact ⟨hI.left, hI.right, Nat.zero_le _, hI.canonical, hI.above_left, hI.above_right,
          hI.denote⟩
    refine ⟨c₂.trans c₁, c₂'.trans c₁', hM.canonical, ?_⟩
    rw [hM.denote, part_size context hT.arity, part_size context hT.arity]
  obtain ⟨res, i, jj⟩ := b
  try dsimp only at hI hf
  split at hf
  · rename_i hdone
    rw [run_pure] at hf
    injection hf with h1 h2
    injection h1 with h1
    subst h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hdone
    try dsimp only at hdone
    have hl : i ≤ p.size := hI.left
    have hr : jj ≤ q.size := hI.right
    exact ⟨rfl, show i = p.size by omega, show jj = q.size by omega, _, hI⟩
  · rename_i hnot
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hnot
    generalize ho : (if i ≥ p.size then Ordering.lt else if jj ≥ q.size then Ordering.gt else
      s.table.compare context.order (p.monomial i) (q.monomial jj)) = o at hf
    have yield_ok : ∀ b', (pure (ForInStep.yield b') : Computation _).run.run t = (.ok x, t') →
        Merged context s.table p q (j + 1) b'.1 b'.2.1 b'.2.2 →
        t' = t ∧ After (fun b => Merged context s.table p q (j + 1) b.1 b.2.1 b.2.2)
          (fun b => b.2.1 = p.size ∧ b.2.2 = q.size ∧
            ∃ k, Merged context s.table p q k b.1 b.2.1 b.2.2) x := by
      intro b' hf hM
      rw [run_pure] at hf
      injection hf with h1 h2
      injection h1 with h1
      subst h1 h2
      exact ⟨rfl, hM⟩
    cases o with
    | gt =>
      refine yield_ok _ hf ?_
      have hi : i < p.size := by
        by_contra hc; rw [ite_eq_left (by omega)] at ho; cases ho
      rw [ite_eq_right (by omega)] at ho
      rw [append_eq]
      refine hI.left_step hT hp hq hi ?_
      by_cases hjq : jj ≥ q.size
      · exact .inl hjq
      · rw [ite_eq_right hjq] at ho
        exact .inr ((compare_gt hT _ _).mp ho)
    | lt =>
      refine yield_ok _ hf ?_
      have hjq : jj < q.size := by
        by_contra hc
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] at ho; cases ho
      rw [append_eq]
      refine hI.right_step hT hp hq hjq ?_
      by_cases hi : i ≥ p.size
      · exact .inl hi
      · rw [ite_eq_right hi, ite_eq_right (by omega)] at ho
        exact .inr ((compare_lt hT _ _).mp ho)
    | eq =>
      have hi : i < p.size := by
        by_contra hc; rw [ite_eq_left (by omega)] at ho; cases ho
      have hjq : jj < q.size := by
        by_contra hc; rw [ite_eq_right (by omega), ite_eq_left (by omega)] at ho; cases ho
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at ho
      have hpq := (compare_eq_iff_id hT context.order (hp.ids i hi) (hq.ids jj hjq)).mp ho
      dsimp only at hf
      generalize hcdef : (if p.coefficient context.field i ≥ q.coefficient context.field jj then
        p.coefficient context.field i - q.coefficient context.field jj else
        p.coefficient context.field i + context.field.modulus - q.coefficient context.field jj) = c at hf
      split at hf
      · rename_i hc
        refine yield_ok _ hf ?_
        rw [append_eq]
        exact hI.both_step hT hp hq hi hjq hpq hcdef.symm (by simpa using hc)
      · rename_i hc
        refine yield_ok _ hf ?_
        obtain ⟨-, hiff, -⟩ := sub_residue context.field (hp.residue i hi) (hq.residue jj hjq)
        exact hI.skip hi hjq hpq (hiff.mp (by rw [hcdef]; simpa using hc))

/-- info: 'HexGroebnerTheory.Refines.Subtract.subtract_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms subtract_spec

end HexGroebnerTheory.Refines.Subtract
