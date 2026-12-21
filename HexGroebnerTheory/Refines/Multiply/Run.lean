/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Multiply.Multiple
public import HexGroebnerTheory.Refines.TableRuntime
public import HexGroebnerTheory.Refines.ColumnIndex
import all HexGroebner.Polynomial
import all HexGroebner.Runtime

@[expose] public section

/-! Soundness of `Polynomial.multiply`.

On a workspace whose table is valid, a successful `Polynomial.multiply p u`
with `u` and the identifiers of `p` in the arena leaves a valid extension of
the table and returns the monomial multiple `Multiply.Multiple` of `p` by `u`,
through either the per-term `combine` route or the batched `products` route
(`multiply_ok`). For canonical `p` the result is canonical in the new table and
denotes `monomial (mono T u) 1 * ⟦p⟧` (`multiply_spec`). -/

namespace HexGroebnerTheory.Refines.Multiply
open Hex.Groebner Table

private theorem run_bind {α β : Type} (x : Computation α) (f : α → Computation β) (s : Workspace) :
    (x >>= f).run.run s = match x.run.run s with
      | (.ok a, s') => (f a).run.run s'
      | (.error e, s') => (.error e, s') := by
  simp only [ExceptT.run_bind, StateT.run_bind]
  rcases x.run.run s with ⟨_ | _, _⟩ <;> rfl

private theorem run_get (s : Workspace) : (get : Computation Workspace).run.run s = (.ok s, s) := rfl

private theorem run_pure {α : Type} (a : α) (s : Workspace) :
    (pure a : Computation α).run.run s = (.ok a, s) := rfl

private theorem run_ite' {α : Type} (c : Prop) [Decidable c] (x y : Computation α) (s : Workspace) :
    (if c then x else y).run.run s = if c then x.run.run s else y.run.run s := by
  split <;> rfl

/-- Invariant rule for a successful `for` loop over `List.range' a t` in
`Computation` whose steps always continue. -/
private theorem loop_ok {β : Type} (N : Nat) (f : Nat → β → Computation (ForInStep β))
    (I : Nat → β → Workspace → Prop)
    (step : ∀ j b s x s', j < N → I j b s → (f j b).run.run s = (.ok x, s') →
      ∃ b', x = .yield b' ∧ I (j + 1) b' s') :
    ∀ (t a : Nat) (b : β) (s : Workspace) (r : β) (s' : Workspace), a + t ≤ N → I a b s →
      (forIn (List.range' a t) b f).run.run s = (.ok r, s') → I (a + t) r s' := by
  intro t
  induction t with
  | zero => intro a b s r s' _ hI h; cases h; exact hI
  | succ t ih =>
    intro a b s r s' hN hI h
    rw [List.range'_succ, List.forIn_cons, run_bind] at h
    revert h
    rcases hf : (f a b).run.run s with ⟨_ | x, s₁⟩
    · intro h; cases h
    · obtain ⟨b', rfl, hI'⟩ := step _ _ _ _ _ (by omega) hI hf
      intro h
      have := ih (a + 1) b' s₁ r s' (by omega) hI' h
      rwa [show a + 1 + t = a + (t + 1) by omega] at this

/-- Loop invariant of both routes of `Polynomial.multiply`: the first `k`
product identifiers are listed in `out`, read against the initial table `T₀`,
and the workspace table is a valid extension of `T₀`. -/
private def Listed (T₀ : MonomialTable) (support : SupportWorkspace) (n : Nat) (p : Hex.Groebner.Polynomial)
    (u k : Nat) (out : ByteArray) (s : Workspace) : Prop :=
  TableValid s.table n ∧ Extends T₀ s.table ∧ s.support = support ∧ out.size = 4 * k ∧
    ∀ i < k, slot out i < s.table.count ∧
      vec s.table n (slot out i) = combineVec .product (vec T₀ n (p.monomial i)) (vec T₀ n u)

private theorem Listed.start {s : Workspace} {n : Nat} (h : TableValid s.table n) (p : Hex.Groebner.Polynomial)
    (u : Nat) (c : Nat) :
    Listed s.table s.support n p u 0 (ByteArray.emptyWithCapacity c) s :=
  ⟨h, Extends.refl _, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- A successful `allocate` keeps the table and support scratch. -/
private theorem allocate_frame {limits : Limits} {amount : Nat} {s s' : Workspace} {x : Unit}
    (h : (Computation.allocate limits amount).run.run s = (.ok x, s')) :
    s'.table = s.table ∧ s'.support = s.support := by
  obtain ⟨h1, h2, -⟩ := Columns.allocate_charges h
  exact ⟨h1, h2⟩

/-- One `combine` step of the per-term route. -/
private theorem combine_step {T₀ : MonomialTable} {support : SupportWorkspace} {n : Nat}
    {p : Hex.Groebner.Polynomial} {u k : Nat} {out : ByteArray} {s s₁ : Workspace} {limits : Limits}
    {id : Nat} (hids : ∀ i < p.size, p.monomial i < T₀.count) (hu : u < T₀.count) (hk : k < p.size)
    (hI : Listed T₀ support n p u k out s)
    (hrun : (Computation.combine limits .product (p.monomial k) u).run.run s = (.ok id, s₁)) :
    Listed T₀ support n p u (k + 1) (Packed.push .u32 out id.toUInt64) s₁ := by
  obtain ⟨hv, hx, hsup, hsize, hlist⟩ := hI
  have hC := run_combine hv limits .product (p.monomial k) u
  rw [hrun] at hC
  obtain ⟨hv₁, hx₁, hsup₁, -, hC⟩ := hC
  obtain ⟨-, -, hid, hvec, -, -⟩ := hC id rfl
  have hid32 : id < 2 ^ 32 := by have := hv₁.count; omega
  refine ⟨hv₁, hx.trans hx₁, hsup₁.trans hsup, by simp [Raw.size_push, hsize, Width.bytes]; omega,
    fun i hi => ?_⟩
  rcases Nat.lt_or_ge i k with e | e
  · rw [slot_push_old _ _ (by omega)]
    obtain ⟨l1, l2⟩ := hlist i e
    exact ⟨Nat.lt_of_lt_of_le l1 hx₁.count, by rw [Extends.vec hv.arity hx₁ l1, l2]⟩
  · rw [show i = k by omega, slot_push_new _ hsize hid32]
    have h₀ : T₀.arity = n := hx.arity.symm.trans hv.arity
    refine ⟨hid, ?_⟩
    rw [hvec, Extends.vec h₀ hx (hids k hk), Extends.vec h₀ hx hu]

/-- One `products` batch of the batched route. -/
private theorem products_step {T₀ : MonomialTable} {support : SupportWorkspace} {n : Nat}
    {p : Hex.Groebner.Polynomial} {u k count : Nat} {out slice : ByteArray} {s s₁ : Workspace}
    {limits : Limits} (hids : ∀ i < p.size, p.monomial i < T₀.count) (hu : u < T₀.count)
    (hk : k ≤ p.size) (hI : Listed T₀ support n p u k out s)
    (hrun : (Computation.products limits p.support u k count).run.run s = (.ok slice, s₁)) :
    Listed T₀ support n p u (min p.size (k + count)) (out ++ slice) s₁ := by
  obtain ⟨hv, hx, hsup, hsize, hlist⟩ := hI
  have hM := run_products hv limits p.support u k count
  rw [hrun] at hM
  obtain ⟨hv₁, hx₁, hsup₁, -, hM⟩ := hM
  obtain ⟨hslice, hat⟩ := hM slice rfl
  change slice.size = 4 * (min p.size (k + count) - k) at hslice
  change ∀ j < min p.size (k + count) - k, ProductAt s₁.table n p.support slice u k j at hat
  have h₀ : T₀.arity = n := hx.arity.symm.trans hv.arity
  refine ⟨hv₁, hx.trans hx₁, hsup₁.trans hsup, by rw [ByteArray.size_append, hsize, hslice]; omega,
    fun i hi => ?_⟩
  rcases Nat.lt_or_ge i k with e | e
  · have hr : slot (out ++ slice) i = slot out i := by
      simp only [slot]; rw [Bytes.read_append_left .u32 slice (by simp [Width.bytes]; omega)]
    obtain ⟨l1, l2⟩ := hlist i e
    rw [hr]
    exact ⟨Nat.lt_of_lt_of_le l1 hx₁.count, by rw [Extends.vec hv.arity hx₁ l1, l2]⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = k + j := ⟨i - k, by omega⟩
    have hr : slot (out ++ slice) (k + j) = slot slice j := by
      simp only [slot]; rw [Bytes.read_append_right .u32 slice (by simp [Width.bytes]; omega)]
    have hm : slot p.support (k + j) < s.table.count :=
      Nat.lt_of_lt_of_le (hids (k + j) (by omega)) hx.count
    obtain ⟨l1, l2, -⟩ := ProductAt.input hv hx₁ (hat j (by omega)) hm
      (Nat.lt_of_lt_of_le hu hx.count)
    rw [hr]
    refine ⟨l1, ?_⟩
    rw [l2]
    change combineVec .product (vec s.table n (p.monomial (k + j))) (vec s.table n u) = _
    rw [Extends.vec h₀ hx (hids _ (by omega)), Extends.vec h₀ hx hu]

/-- The invariant after all `p.size` terms is a monomial multiple. -/
private theorem Listed.product {T₀ : MonomialTable} {support : SupportWorkspace} {n : Nat}
    {p : Hex.Groebner.Polynomial} {u : Nat} {out : ByteArray} {s : Workspace}
    (hids : ∀ i < p.size, p.monomial i < T₀.count) (hu : u < T₀.count)
    (hI : Listed T₀ support n p u p.size out s) :
    Multiple s.table n p u { support := out, coefficients := p.coefficients } := by
  obtain ⟨hv, hx, -, hsize, hlist⟩ := hI
  have h₀ : T₀.arity = n := hx.arity.symm.trans hv.arity
  refine ⟨Nat.lt_of_lt_of_le hu hx.count, fun i hi => Nat.lt_of_lt_of_le (hids i hi) hx.count, rfl,
    hsize, fun i hi => (hlist i hi).1, fun i hi => ?_⟩
  rw [Extends.vec h₀ hx (hids i hi), Extends.vec h₀ hx hu]
  exact (hlist i hi).2

/-- A polynomial is its own product by an identifier of total degree zero. -/
theorem product_self {T : MonomialTable} {n : Nat} {p : Hex.Groebner.Polynomial} {u : Nat}
    (h : TableValid T n) (hs : p.support.size = 4 * p.size)
    (hids : ∀ i < p.size, p.monomial i < T.count) (hu : u < T.count) (hdeg : T.degree u = 0) :
    Multiple T n p u p := by
  refine ⟨hu, hids, rfl, hs, hids, fun i hi => ?_⟩
  have hz : ∀ j : Fin n, (vec T n u)[j] = 0 := by
    have hd := h.degree u hu
    rw [hdeg, eq_comm, Finset.sum_eq_zero_iff] at hd
    exact fun j => hd j (Finset.mem_univ _)
  apply Vector.ext
  intro j hj
  rw [getElem_combineVec _ _ _ _ hj, combineNat, show (vec T n u)[j] = 0 from hz ⟨j, hj⟩,
    Nat.add_zero]

/-- A successful `Polynomial.multiply p u` on a valid table, with `u` and the
identifiers of `p` in the arena, leaves a valid extension of the table and the
support scratch, and returns the monomial multiple of `p` by `u`. Both the
per-term `combine` route and the batched `products` route are covered. -/
theorem multiply_ok {context : Context} {limits : Limits} {p : Hex.Groebner.Polynomial} {u : Nat}
    {s s' : Workspace} {r : Hex.Groebner.Polynomial} {n : Nat} (h : TableValid s.table n)
    (hs : p.support.size = 4 * p.size) (hids : ∀ i < p.size, p.monomial i < s.table.count)
    (hu : u < s.table.count)
    (hrun : (Polynomial.multiply context limits p u).run.run s = (.ok r, s')) :
    TableValid s'.table n ∧ Extends s.table s'.table ∧ s'.support = s.support ∧
      Multiple s'.table n p u r := by
  unfold Polynomial.multiply at hrun
  simp only [run_bind, run_get, run_ite'] at hrun
  split at hrun
  · rename_i hdeg
    rw [run_pure] at hrun
    cases hrun
    simp only [beq_iff_eq] at hdeg
    exact ⟨h, Extends.refl _, rfl, product_self h hs hids hu hdeg⟩
  · rename_i hdeg
    rcases ha : (Computation.allocate limits p.support.size).run.run s with ⟨_ | x, s₀⟩ <;>
      rw [ha] at hrun
    · cases hrun
    obtain ⟨ht₀, hs₀⟩ := allocate_frame ha
    have hstart : Listed s.table s.support n p u 0 (ByteArray.emptyWithCapacity p.support.size) s₀ := by
      have := Listed.start (s := s₀) (ht₀ ▸ h) p u p.support.size
      rwa [ht₀, hs₀] at this
    have hbs : 0 < max 1 (min MonomialTable.productTerms
        (MonomialTable.productQuantum / (3 * s.table.arity + 4))) :=
      Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
    generalize max 1 (min MonomialTable.productTerms
      (MonomialTable.productQuantum / (3 * s.table.arity + 4))) = bs at hrun hbs
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.div_one] at hrun
    have fin : ∀ out s₁, Listed s.table s.support n p u p.size out s₁ →
        r = { support := out, coefficients := p.coefficients } → s' = s₁ →
        TableValid s'.table n ∧ Extends s.table s'.table ∧ s'.support = s.support ∧
          Multiple s'.table n p u r := by
      rintro out s₁ hI rfl rfl
      exact ⟨hI.1, hI.2.1, hI.2.2.1, hI.product hids hu⟩
    split at hrun
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨-, hle⟩ := hc
      revert hrun
      rcases hp : (Computation.products limits p.support u 0 bs).run.run s₀ with ⟨_ | slice, s₁⟩
      · intro hf; cases hf
      intro hf
      dsimp only at hf
      rw [run_pure] at hf
      injection hf with h1 h2
      injection h1 with h1
      refine fin slice s₁ ?_ h1.symm h2.symm
      have := products_step hids hu (Nat.zero_le _) hstart hp
      rwa [Nat.zero_add, Nat.min_eq_left hle,
        show ByteArray.emptyWithCapacity p.support.size = ByteArray.empty from rfl,
        ByteArray.empty_append] at this
    split at hrun
    · split at hrun
      rotate_left
      · cases hrun
      rename_i _ out s₁ hl
      rw [run_pure] at hrun
      injection hrun with h1 h2
      injection h1 with h1
      refine fin out s₁ ?_ h1.symm h2.symm
      have := loop_ok p.size _ (fun k out t => Listed s.table s.support n p u k out t)
        (fun j b t x t' hj hI hf => ?_) p.size 0 _ s₀ out s₁ (by omega) hstart hl
      · simpa using this
      rw [run_bind] at hf
      revert hf
      rcases hc : (Computation.combine limits .product (p.monomial j) u).run.run t with
        ⟨_ | id, t₁⟩
      · intro hf; cases hf
      intro hf
      dsimp only at hf
      rw [run_pure] at hf
      injection hf with h1 h2
      injection h1 with h1
      subst h1 h2
      exact ⟨_, rfl, combine_step hids hu hj hI hc⟩
    · split at hrun
      rotate_left
      · cases hrun
      rename_i _ out s₁ hl
      rw [run_pure] at hrun
      injection hrun with h1 h2
      injection h1 with h1
      refine fin out s₁ ?_ h1.symm h2.symm
      have hend : min p.size ((p.size + bs - 1) / bs * bs) = p.size := by
        have h1 := Nat.div_add_mod (p.size + bs - 1) bs
        have h2 := Nat.mod_lt (p.size + bs - 1) hbs
        have : p.size ≤ (p.size + bs - 1) / bs * bs := by rw [Nat.mul_comm]; omega
        omega
      have := loop_ok ((p.size + bs - 1) / bs) _
        (fun k out t => Listed s.table s.support n p u (min p.size (k * bs)) out t)
        (fun j b t x t' hj hI hf => ?_) ((p.size + bs - 1) / bs) 0 _ s₀ out s₁ (by omega)
        (by simpa using hstart) hl
      · simpa [hend] using this
      rw [run_bind] at hf
      revert hf
      rcases hc : (Computation.products limits p.support u (j * bs) bs).run.run t with
        ⟨_ | slice, t₁⟩
      · intro hf; cases hf
      intro hf
      dsimp only at hf
      rw [run_pure] at hf
      injection hf with h1 h2
      injection h1 with h1
      subst h1 h2
      have hjb : j * bs < p.size := by
        have := (Nat.le_div_iff_mul_le hbs).mp (Nat.succ_le_of_lt hj)
        rw [Nat.succ_mul] at this
        omega
      rw [Nat.min_eq_right (by omega)] at hI
      refine ⟨_, rfl, ?_⟩
      rw [Nat.succ_mul]
      exact products_step hids hu (by omega) hI hc

/-- The product contract for a canonical polynomial: a successful
`Polynomial.multiply p u` from a valid table returns a polynomial that is
canonical in the extended table and denotes `monomial (mono T u) 1 * ⟦p⟧`. -/
theorem multiply_spec {context : Context} {limits : Limits} {p : Hex.Groebner.Polynomial} {u : Nat}
    {s s' : Workspace} {r : Hex.Groebner.Polynomial} (h : TableValid s.table context.variables)
    (hp : Canonical context s.table p) (hu : u < s.table.count)
    (hrun : (Polynomial.multiply context limits p u).run.run s = (.ok r, s')) :
    TableValid s'.table context.variables ∧ Extends s.table s'.table ∧ s'.support = s.support ∧
      Canonical context s'.table r ∧
      denotePoly context s'.table r =
        MvPolynomial.monomial (mono s.table context.variables u) 1 * denotePoly context s.table p := by
  obtain ⟨hv, hx, hsup, hprod⟩ := multiply_ok h hp.support hp.ids hu hrun
  refine ⟨hv, hx, hsup, hprod.canonical (hp.extend h.arity hx), ?_⟩
  rw [hprod.denote hv.arity, denotePoly_extend context h.arity hx hp.ids, mono,
    Extends.vec h.arity hx hu, ← mono]

/-- info: 'HexGroebnerTheory.Refines.Multiply.multiply_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms multiply_spec

/-- info: 'HexGroebnerTheory.Refines.Multiply.multiply_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms multiply_ok

end HexGroebnerTheory.Refines.Multiply
