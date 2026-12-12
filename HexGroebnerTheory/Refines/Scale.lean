/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import all HexGroebner.Runtime
import all HexGroebner.Polynomial
public import HexGroebnerTheory.Refines.Packed
import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! Scalar arithmetic of packed polynomials in the computation monad.

`Computation.inverse` returns the canonical inverse of a nonzero residue (by
Fermat's little theorem and Barrett multiplication), `Polynomial.scale` by a
nonzero residue scales the denotation of a canonical polynomial, and
`Polynomial.monic` makes it monic. Each is stated for every run `action.run s`:
success values satisfy the postcondition, failures are `spend`/`allocate`
resource errors, and the monomial table and support scratch are unchanged in every outcome.
`holds_forIn` is the loop rule used for the `for` loops of the monad. -/

namespace HexGroebnerTheory.Refines
open Hex.Groebner Computation

/-- Outcome of a computation run: `Q` on success, `E` on failure, each with
the final workspace. -/
def Holds {α : Type} (x : Except ComputeError α × Workspace) (Q : α → Workspace → Prop)
    (E : ComputeError → Workspace → Prop) : Prop :=
  match x with
  | (.ok a, s) => Q a s
  | (.error e, s) => E e s

/-- The workspace components an operation leaves unchanged: the monomial table
and the support scratch. Only statistics counters may change. -/
def Frame (s s' : Workspace) : Prop := s'.table = s.table ∧ s'.support = s.support

theorem Frame.refl (s : Workspace) : Frame s s := ⟨rfl, rfl⟩

theorem Frame.trans {a b c : Workspace} (h : Frame b c) (h' : Frame a b) : Frame a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem Holds.ok {α : Type} {x : Except ComputeError α × Workspace}
    {Q : α → Workspace → Prop} {E : ComputeError → Workspace → Prop} (h : Holds x Q E)
    {a : α} {s' : Workspace} (hx : x = (.ok a, s')) : Q a s' := by
  subst hx; exact h

theorem Holds.error {α : Type} {x : Except ComputeError α × Workspace}
    {Q : α → Workspace → Prop} {E : ComputeError → Workspace → Prop} (h : Holds x Q E)
    {e : ComputeError} {s' : Workspace} (hx : x = (.error e, s')) : E e s' := by
  subst hx; exact h

theorem holds_bind {α β : Type} (x : Computation α) (f : α → Computation β) (s : Workspace)
    (Q : β → Workspace → Prop) (E : ComputeError → Workspace → Prop) :
    Holds ((x >>= f).run s) Q E ↔
      Holds (x.run s) (fun a s' => Holds ((f a).run s') Q E) E := by
  simp only [ExceptT.run, bind, ExceptT.bind, ExceptT.mk, ExceptT.bindCont, StateT.bind]
  rcases x s with ⟨_ | a, s'⟩ <;> rfl

@[simp] theorem holds_pure {α : Type} (a : α) (s : Workspace) (Q : α → Workspace → Prop)
    (E : ComputeError → Workspace → Prop) :
    Holds ((pure a : Computation α).run s) Q E ↔ Q a s := Iff.rfl

theorem holds_mono {α : Type} {x : Except ComputeError α × Workspace}
    {Q Q' : α → Workspace → Prop} {E E' : ComputeError → Workspace → Prop}
    (h : Holds x Q E) (hQ : ∀ a s, Q a s → Q' a s) (hE : ∀ e s, E e s → E' e s) :
    Holds x Q' E' := by
  rcases x with ⟨_ | a, s⟩
  · exact hE _ _ h
  · exact hQ _ _ h

/-- Loop invariant for `for` loops of the computation monad, indexed by the
remaining iterations. -/
theorem holds_forIn {β : Type} (l : List Nat) (init : β)
    (f : Nat → β → Computation (ForInStep β)) (I : List Nat → β → Workspace → Prop)
    (Q : β → Workspace → Prop) (E : ComputeError → Workspace → Prop)
    (hstep : ∀ x xs b s, I (x :: xs) b s → Holds ((f x b).run s)
      (fun step s' => match step with
        | .yield b' => I xs b' s'
        | .done b' => Q b' s') E)
    (hnil : ∀ b s, I [] b s → Q b s) (s : Workspace) (h : I l init s) :
    Holds ((forIn l init f).run s) Q E := by
  induction l generalizing init s with
  | nil => exact hnil _ _ h
  | cons x xs ih =>
    rw [List.forIn_cons, holds_bind]
    refine holds_mono (hstep x xs init s h) ?_ (fun _ _ h => h)
    intro step s' hs
    cases step with
    | done b => exact hs
    | yield b => exact ih b s' hs

set_option linter.unusedSimpArgs false in
/-- `spend` succeeds or fails with exhausted work, and leaves the table and
support scratch unchanged. -/
theorem holds_spend (limits : Limits) (amount : Nat) (s : Workspace) :
    Holds ((spend limits amount).run s)
      (fun _ s' => Frame s s')
      (fun e s' => e = .exhausted .work ∧ Frame s s') := by
  by_cases h : limits.work < s.statistics.work + amount <;>
    simp [spend, Holds, Frame, h, ExceptT.run, ExceptT.mk, ExceptT.pure, ExceptT.bind,
      ExceptT.bindCont,
      ExceptT.lift, StateT.bind, StateT.get, StateT.set, StateT.pure, Bind.bind, MonadState.get,
      MonadStateOf.get, MonadStateOf.set, liftM, MonadLiftT.monadLift, MonadLift.monadLift, getThe,
      StateT.map, Functor.map, Pure.pure, set, throw, throwThe, MonadExceptOf.throw]

/-- Continue after a successful `spend`; a failed one reports exhausted work. -/
theorem holds_spend_bind {α : Type} (limits : Limits) (amount : Nat) (f : Unit → Computation α)
    (s : Workspace) {Q : α → Workspace → Prop} {E : ComputeError → Workspace → Prop}
    (hok : ∀ s', Frame s s' → Holds ((f ()).run s') Q E)
    (herr : ∀ s', Frame s s' → E (.exhausted .work) s') :
    Holds ((spend limits amount >>= f).run s) Q E := by
  rw [holds_bind]
  refine holds_mono (holds_spend limits amount s) (fun _ s' h => hok s' h) ?_
  rintro e s' ⟨rfl, h⟩
  exact herr s' h

theorem cast_mulMod (field : PrimeField) {x y : UInt64} (hx : x < field.modulus)
    (hy : y < field.modulus) :
    ((field.barrett.mulMod x y).toNat : ZMod field.modulus.toNat) = x.toNat * y.toNat := by
  rw [BarrettCtx.toNat_mulMod _ _ _ hx hy, ZMod.natCast_mod, Nat.cast_mul]

theorem mulMod_lt (field : PrimeField) {x y : UInt64} (hx : x < field.modulus)
    (hy : y < field.modulus) : field.barrett.mulMod x y < field.modulus :=
  BarrettCtx.mulMod_lt _ _ _ hx hy

/-- Square-and-multiply invariant of `Computation.inverse`. -/
def InverseInv (field : PrimeField) (a : UInt64) (s : Workspace) (rest : List Nat)
    (b : UInt64 × Nat × UInt64) (s' : Workspace) : Prop :=
  b.1 < field.modulus ∧ b.2.2 < field.modulus ∧
    (b.2.2.toNat : ZMod field.modulus.toNat) * (b.1.toNat : ZMod field.modulus.toNat) ^ b.2.1 =
      (a.toNat : ZMod field.modulus.toNat) ^ (field.modulus.toNat - 2) ∧
    b.2.1 < 2 ^ rest.length ∧ Frame s s'

theorem inverse_holds (field : PrimeField) (limits : Limits) {a : UInt64} (h0 : 0 < a)
    (ha : a < field.modulus) (s : Workspace) :
    Holds ((inverse field limits a).run s)
      (fun r s' => r < field.modulus ∧
        (a.toNat : ZMod field.modulus.toNat) * (r.toNat : ZMod field.modulus.toNat) = 1 ∧
        Frame s s')
      (fun e s' => e = .exhausted .work ∧ Frame s s') := by
  have two := field.prime.two_le
  have hp : Fact field.modulus.toNat.Prime := ⟨fieldPrime field⟩
  have one_lt : (1 : UInt64) < field.modulus := UInt64.lt_iff_toNat_lt.mpr (by simp; omega)
  unfold inverse
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  split
  · rename_i h1
    have : a = 1 := by simpa using h1
    subst this
    exact ⟨one_lt, by simp, Frame.refl s⟩
  · rw [holds_bind]
    refine holds_mono (holds_forIn _ _ _ (InverseInv field a s)
      (fun b s' => InverseInv field a s [] b s') _
      ?step ?nil s ?init) ?_ (fun _ _ h => h)
    case init =>
      refine ⟨ha, one_lt, by simp, ?_, Frame.refl s⟩
      simp only [List.length_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
        Nat.div_one]
      have := Nat.lt_log2_self (n := field.modulus.toNat)
      omega
    case nil => exact fun _ _ h => h
    case step =>
      rintro x xs ⟨a', e, r⟩ s' ⟨ha', hr, heq, he, ht⟩
      simp only [List.length_cons] at he
      dsimp only at ha' hr heq ⊢
      split
      · rename_i hz
        have : e = 0 := by simpa using hz
        subst this
        exact ⟨ha', hr, heq, by simp, ht⟩
      · rename_i hz
        have hz : e ≠ 0 := by simpa using hz
        have hpow : 2 ^ (xs.length + 1) = 2 ^ xs.length * 2 := Nat.pow_succ ..
        have herr : ∀ s'' : Workspace, Frame s s'' →
            (ComputeError.exhausted .work = .exhausted .work ∧
            Frame s s'') := fun _ h => ⟨rfl, h⟩
        split
        · rename_i hodd
          have hodd : e % 2 = 1 := by simpa using hodd
          refine holds_spend_bind _ _ _ _ (fun s1 ht1 => ?_) (fun s1 ht1 => herr s1 (ht1.trans ht))
          split
          · refine holds_spend_bind _ _ _ _ (fun s2 ht2 => ?_)
              (fun s2 ht2 => herr s2 (ht2.trans (ht1.trans ht)))
            refine ⟨mulMod_lt field ha' ha', mulMod_lt field hr ha', ?_, by dsimp only; omega,
              ht2.trans (ht1.trans ht)⟩
            dsimp only
            rw [show e = 2 * (e / 2) + 1 by omega] at heq
            rw [cast_mulMod field ha' ha', cast_mulMod field hr ha', ← heq]
            ring
          · refine ⟨ha', mulMod_lt field hr ha', ?_, by dsimp only; omega, ht1.trans ht⟩
            dsimp only
            rw [show e = 1 by omega] at heq ⊢
            rw [cast_mulMod field hr ha', ← heq]
            simp
        · rename_i hodd
          have hodd : e % 2 = 0 := by simp at hodd; omega
          split
          · refine holds_spend_bind _ _ _ _ (fun s2 ht2 => ?_)
              (fun s2 ht2 => herr s2 (ht2.trans ht))
            refine ⟨mulMod_lt field ha' ha', hr, ?_, by dsimp only; omega, ht2.trans ht⟩
            dsimp only
            rw [show e = 2 * (e / 2) by omega] at heq
            rw [cast_mulMod field ha' ha', ← heq]
            ring
          · omega
    · rintro ⟨a', e, r⟩ s' ⟨ha', hr, heq, he, ht⟩
      simp only [List.length_nil, Nat.pow_zero, Nat.lt_one_iff] at he
      subst he
      refine ⟨hr, ?_, ht⟩
      simp only [pow_zero, mul_one] at heq
      rw [heq, ← pow_succ']
      have hne : (a.toNat : ZMod field.modulus.toNat) ≠ 0 :=
        residue_ne_zero field (by rintro rfl; exact absurd h0 (by decide)) ha
      rw [show field.modulus.toNat - 2 + 1 = field.modulus.toNat - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hne

/-- Failures of `spend` and `allocate`. -/
def ResourceError (e : ComputeError) : Prop :=
  e = .exhausted .work ∨ e = .exhausted .packedBytes ∨ e = .representation .address

set_option linter.unusedSimpArgs false in
/-- `allocate` succeeds or fails with a resource error, and leaves the table
and support scratch unchanged. -/
theorem holds_allocate (limits : Limits) (amount : Nat) (s : Workspace) :
    Holds ((allocate limits amount).run s)
      (fun _ s' => Frame s s')
      (fun e s' => ResourceError e ∧ Frame s s') := by
  by_cases h : limits.packedBytes < s.statistics.allocatedBytes + amount + s.table.bytes <;>
  by_cases h' : USize.size ≤ amount <;>
    simp [allocate, Holds, Frame, h, h', ResourceError, ExceptT.run, ExceptT.mk, ExceptT.pure,
      ExceptT.bind,
      ExceptT.bindCont,
      ExceptT.lift, StateT.bind, StateT.get, StateT.set, StateT.pure, Bind.bind, MonadState.get,
      MonadStateOf.get, MonadStateOf.set, liftM, MonadLiftT.monadLift, MonadLift.monadLift, getThe,
      StateT.map, Functor.map, Pure.pure, set, throw, throwThe, MonadExceptOf.throw]

theorem holds_allocate_bind {α : Type} (limits : Limits) (amount : Nat)
    (f : Unit → Computation α) (s : Workspace) {Q : α → Workspace → Prop}
    {E : ComputeError → Workspace → Prop}
    (hok : ∀ s', Frame s s' → Holds ((f ()).run s') Q E)
    (herr : ∀ e s', ResourceError e → Frame s s' → E e s') :
    Holds ((allocate limits amount >>= f).run s) Q E := by
  rw [holds_bind]
  exact holds_mono (holds_allocate limits amount s) (fun _ s' h => hok s' h)
    (fun e s' h => herr e s' h.1 h.2)

/-- Pushing `n` scalars into an empty buffer stores them in order. -/
theorem foldl_push (w : Width) (g : Nat → UInt64) {d : ByteArray} (hd : d.size = 0) (n : Nat)
    (hg : ∀ i < n, (g i).toNat < 2 ^ (8 * w.bytes)) :
    ((List.range n).foldl (fun b a => Packed.push w b (g a)) d).size = w.bytes * n ∧
      ∀ i < n,
        Packed.read w ((List.range n).foldl (fun b a => Packed.push w b (g a)) d) i = g i := by
  induction n with
  | zero => simp [hd]
  | succ n ih =>
    obtain ⟨hs, hr⟩ := ih fun i hi => hg i (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨by rw [Bytes.size_push, hs, Nat.mul_succ], fun i hi => ?_⟩
    rw [Bytes.read_push w hs (hg n (by omega)) (by omega)]
    split
    · exact hr i ‹_›
    · rw [show i = n by omega]

/-- Postcondition of `Polynomial.scale` on a canonical polynomial. -/
structure Scaled (context : Context) (T : MonomialTable) (p : Hex.Groebner.Polynomial)
    (factor : UInt64) (r : Hex.Groebner.Polynomial) : Prop where
  support : r.support = p.support
  coefficient : ∀ i < p.size, r.coefficient context.field i =
    context.field.barrett.mulMod (p.coefficient context.field i) factor
  canonical : Canonical context T r
  denote : denotePoly context T r =
    (factor.toNat : ZMod context.field.modulus.toNat) • denotePoly context T p

theorem Scaled.size {context : Context} {T : MonomialTable} {p : Hex.Groebner.Polynomial}
    {factor : UInt64} {r : Hex.Groebner.Polynomial} (h : Scaled context T p factor r) :
    r.size = p.size := by
  simp only [Hex.Groebner.Polynomial.size, h.support]

theorem Scaled.monomial {context : Context} {T : MonomialTable} {p : Hex.Groebner.Polynomial}
    {factor : UInt64} {r : Hex.Groebner.Polynomial} (h : Scaled context T p factor r) (i : Nat) :
    r.monomial i = p.monomial i := by
  simp only [Hex.Groebner.Polynomial.monomial, h.support]

/-- Scaling by a nonzero residue, with the stored polynomial's support unchanged. -/
theorem scaled_of_coefficients (context : Context) {T : MonomialTable}
    (hT : T.arity = context.variables) {p r : Hex.Groebner.Polynomial}
    (hp : Canonical context T p) {factor : UInt64} (h0 : 0 < factor)
    (hf : factor < context.field.modulus) (hsupp : r.support = p.support)
    (hsize : r.coefficients.size = context.field.width.bytes * p.size)
    (hcoeff : ∀ i < p.size, r.coefficient context.field i =
      context.field.barrett.mulMod (p.coefficient context.field i) factor) :
    Scaled context T p factor r := by
  have hp' : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
  have hrs : r.size = p.size := by simp only [Hex.Groebner.Polynomial.size, hsupp]
  have hrm : ∀ i, r.monomial i = p.monomial i := fun i => by
    simp only [Hex.Groebner.Polynomial.monomial, hsupp]
  have hf0 : (factor.toNat : ZMod context.field.modulus.toNat) ≠ 0 :=
    residue_ne_zero _ (by rintro rfl; exact absurd h0 (by decide)) hf
  refine ⟨hsupp, hcoeff, ⟨by rw [hrs, hsupp, hp.support], by rw [hrs, hsize], ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi; rw [hrm]; exact hp.ids i (hrs ▸ hi)
  · intro i hi hz
    rw [hrs] at hi
    have hc := congrArg (fun x : UInt64 => (x.toNat : ZMod context.field.modulus.toNat)) hz
    simp only [hcoeff i hi, cast_mulMod context.field (hp.residue i hi) hf, UInt64.toNat_zero,
      Nat.cast_zero, mul_eq_zero] at hc
    rcases hc with hc | hc
    · exact residue_ne_zero _ (hp.nonzero i hi) (hp.residue i hi) hc
    · exact hf0 hc
  · intro i hi; rw [hrs] at hi; rw [hcoeff i hi]; exact mulMod_lt _ (hp.residue i hi) hf
  · intro i j hij hj; rw [hrm, hrm]; exact hp.decreasing i j hij (hrs ▸ hj)
  · rw [denotePoly_eq_sum context hT, denotePoly_eq_sum context hT, Finset.smul_sum]
    rw [hrs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hrm, MvPolynomial.smul_monomial, hcoeff i i.isLt,
      cast_mulMod context.field (hp.residue i i.isLt) hf, smul_eq_mul, mul_comm]

/-- `Polynomial.scale` by a nonzero residue: on success the result is the
scalar multiple, canonical, with the same support; failures are resource
errors; the monomial table and support scratch are unchanged in every outcome. -/
theorem scale_holds (context : Context) (limits : Limits) {T : MonomialTable}
    (hT : T.arity = context.variables) {p : Hex.Groebner.Polynomial}
    (hp : Canonical context T p) {factor : UInt64} (h0 : 0 < factor)
    (hf : factor < context.field.modulus) (s : Workspace) :
    Holds ((Hex.Groebner.Polynomial.scale context limits p factor).run s)
      (fun r s' => Scaled context T p factor r ∧ Frame s s')
      (fun e s' => ResourceError e ∧ Frame s s') := by
  have two := context.field.prime.two_le
  unfold Hex.Groebner.Polynomial.scale
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', List.forIn_pure_yield_eq_foldl]
  split
  · rename_i h
    refine ⟨scaled_of_coefficients context hT hp h0 hf rfl hp.coefficients fun i hi => ?_,
      Frame.refl s⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · rw [BarrettCtx.mulMod_one_right _ _ (hp.residue i hi)]
    · omega
  · split
    · rename_i h
      simp only [beq_iff_eq] at h
      subst h; exact absurd h0 (by decide)
    · refine holds_spend_bind _ _ _ _ (fun s1 ht1 => ?_) (fun s1 ht1 => ⟨Or.inl rfl, ht1⟩)
      refine holds_allocate_bind _ _ _ _ (fun s2 ht2 => ?_) (fun e s2 he ht2 => ⟨he, ht2.trans ht1⟩)
      rw [holds_bind, holds_pure, holds_pure]
      have hfold := foldl_push context.field.width
        (fun a => context.field.barrett.mulMod (p.coefficient context.field a) factor)
        (d := ByteArray.emptyWithCapacity p.coefficients.size) rfl p.size
        (fun i hi => residue_fits _ (mulMod_lt _ (hp.residue i hi) hf))
      simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
        ← List.range_eq_range']
      exact ⟨scaled_of_coefficients context hT hp h0 hf rfl hfold.1 hfold.2, ht2.trans ht1⟩

/-- Postcondition of `Polynomial.monic` on a canonical polynomial: a scaling by
a nonzero residue whose stored leading coefficient is one. -/
structure Normalized (context : Context) (T : MonomialTable) (p r : Hex.Groebner.Polynomial) :
    Prop where
  scaled : ∃ u, 0 < u ∧ u < context.field.modulus ∧ Scaled context T p u r
  lead : 0 < p.size → r.coefficient context.field 0 = 1

theorem residue_eq_one (field : PrimeField) {x : UInt64} (hx : x < field.modulus)
    (h : (x.toNat : ZMod field.modulus.toNat) = 1) : x = 1 := by
  have two := field.prime.two_le
  have : Fact (1 < field.modulus.toNat) := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt (UInt64.lt_iff_toNat_lt.mp hx)] at hv
  exact UInt64.toNat_inj.mp (by simpa using hv)

/-- `Polynomial.monic`: on success the result is a canonical nonzero scalar
multiple with the same support and stored leading coefficient one; failures
are resource errors; the monomial table and support scratch are unchanged in every outcome. -/
theorem monic_holds (context : Context) (limits : Limits) {T : MonomialTable}
    (hT : T.arity = context.variables) {p : Hex.Groebner.Polynomial}
    (hp : Canonical context T p) (s : Workspace) :
    Holds ((Hex.Groebner.Polynomial.monic context limits p).run s)
      (fun r s' => Normalized context T p r ∧ Frame s s')
      (fun e s' => ResourceError e ∧ Frame s s') := by
  have two := context.field.prime.two_le
  have hpr : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
  have one_lt : (1 : UInt64) < context.field.modulus :=
    UInt64.lt_iff_toNat_lt.mpr (by simp; omega)
  unfold Hex.Groebner.Polynomial.monic
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    refine ⟨⟨⟨1, by decide, one_lt, scaled_of_coefficients context hT hp (by decide) one_lt rfl
      hp.coefficients fun i hi => (BarrettCtx.mulMod_one_right _ _ (hp.residue i hi)).symm⟩,
      fun hs => h.resolve_left (by omega)⟩, Frame.refl s⟩
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
    obtain ⟨hs, h1⟩ := h
    have hs : 0 < p.size := Nat.pos_of_ne_zero hs
    have hlead0 : 0 < p.coefficient context.field 0 := by
      have := hp.nonzero 0 hs
      exact UInt64.lt_iff_toNat_lt.mpr
        (Nat.pos_of_ne_zero fun h => this (UInt64.toNat_inj.mp (by simpa using h)))
    rw [holds_bind]
    refine holds_mono (inverse_holds context.field limits hlead0 (hp.residue 0 hs) s) ?_
      (fun e s' h => ⟨Or.inl h.1, h.2⟩)
    rintro factor s1 ⟨hf, hinv, ht1⟩
    have hf0 : 0 < factor := by
      refine UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => ?_)
      rw [hz, Nat.cast_zero, mul_zero] at hinv
      exact zero_ne_one hinv
    refine holds_mono (scale_holds context limits hT hp hf0 hf s1) ?_
      (fun e s' h => ⟨h.1, h.2.trans ht1⟩)
    rintro r s2 ⟨hr, ht2⟩
    refine ⟨⟨⟨factor, hf0, hf, hr⟩, fun _ => ?_⟩, ht2.trans ht1⟩
    rw [hr.coefficient 0 hs]
    apply residue_eq_one context.field (mulMod_lt _ (hp.residue 0 hs) hf)
    rw [cast_mulMod _ (hp.residue 0 hs) hf, hinv]

/-- The denotation of a monic result: a nonzero scalar multiple, with leading
coefficient one when nonzero. -/
theorem Normalized.denote {context : Context} {T : MonomialTable} (hT : T.arity = context.variables)
    {p r : Hex.Groebner.Polynomial} (h : Normalized context T p r) :
    Canonical context T r ∧ r.size = p.size ∧
    (∃ u : ZMod context.field.modulus.toNat, u ≠ 0 ∧
      denotePoly context T r = u • denotePoly context T p) ∧
    (0 < r.size → (order context).leadingCoeff (denotePoly context T r) = 1) := by
  obtain ⟨u, hu0, hu, hs⟩ := h.scaled
  refine ⟨hs.canonical, hs.size, ⟨u.toNat, residue_ne_zero _ ?_ hu, hs.denote⟩, fun hpos => ?_⟩
  · rintro rfl; exact absurd hu0 (by decide)
  · rw [hs.canonical.leadingCoeff hT hpos, h.lead (hs.size ▸ hpos)]
    simp

/-- `Computation.inverse` returns the canonical inverse of a nonzero residue
and leaves the monomial table unchanged. -/
theorem inverse_ok (field : PrimeField) (limits : Limits) {a r : UInt64} (h0 : 0 < a)
    (ha : a < field.modulus) {s s' : Workspace}
    (hrun : (inverse field limits a).run s = (.ok r, s')) :
    r < field.modulus ∧
      (a.toNat : ZMod field.modulus.toNat) * (r.toNat : ZMod field.modulus.toNat) = 1 ∧
      Frame s s' :=
  (inverse_holds field limits h0 ha s).ok hrun

theorem inverse_error (field : PrimeField) (limits : Limits) {a : UInt64} (h0 : 0 < a)
    (ha : a < field.modulus) {s s' : Workspace} {e : ComputeError}
    (hrun : (inverse field limits a).run s = (.error e, s')) :
    e = .exhausted .work ∧ Frame s s' :=
  (inverse_holds field limits h0 ha s).error hrun

/-- A successful `Polynomial.scale` by a nonzero residue scales the denotation
and keeps the polynomial canonical and the monomial table unchanged. -/
theorem scale_ok (context : Context) (limits : Limits) {T : MonomialTable}
    (hT : T.arity = context.variables) {p r : Hex.Groebner.Polynomial}
    (hp : Canonical context T p) {factor : UInt64} (h0 : 0 < factor)
    (hf : factor < context.field.modulus) {s s' : Workspace}
    (hrun : (Hex.Groebner.Polynomial.scale context limits p factor).run s = (.ok r, s')) :
    Scaled context T p factor r ∧ Frame s s' :=
  (scale_holds context limits hT hp h0 hf s).ok hrun

theorem scale_error (context : Context) (limits : Limits) {T : MonomialTable}
    (hT : T.arity = context.variables) {p : Hex.Groebner.Polynomial}
    (hp : Canonical context T p) {factor : UInt64} (h0 : 0 < factor)
    (hf : factor < context.field.modulus) {s s' : Workspace} {e : ComputeError}
    (hrun : (Hex.Groebner.Polynomial.scale context limits p factor).run s = (.error e, s')) :
    ResourceError e ∧ Frame s s' :=
  (scale_holds context limits hT hp h0 hf s).error hrun

/-- A successful `Polynomial.monic` of a canonical polynomial is a canonical
nonzero scalar multiple with stored leading coefficient one when nonempty, and leaves the
monomial table and support scratch unchanged. -/
theorem monic_ok (context : Context) (limits : Limits) {T : MonomialTable}
    (hT : T.arity = context.variables) {p r : Hex.Groebner.Polynomial}
    (hp : Canonical context T p) {s s' : Workspace}
    (hrun : (Hex.Groebner.Polynomial.monic context limits p).run s = (.ok r, s')) :
    Normalized context T p r ∧ Frame s s' :=
  (monic_holds context limits hT hp s).ok hrun

theorem monic_error (context : Context) (limits : Limits) {T : MonomialTable}
    (hT : T.arity = context.variables) {p : Hex.Groebner.Polynomial}
    (hp : Canonical context T p) {s s' : Workspace} {e : ComputeError}
    (hrun : (Hex.Groebner.Polynomial.monic context limits p).run s = (.error e, s')) :
    ResourceError e ∧ Frame s s' :=
  (monic_holds context limits hT hp s).error hrun

/-- info: 'HexGroebnerTheory.Refines.inverse_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inverse_ok
/-- info: 'HexGroebnerTheory.Refines.scale_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scale_ok
/-- info: 'HexGroebnerTheory.Refines.monic_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms monic_ok
/-- info: 'HexGroebnerTheory.Refines.Normalized.denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Normalized.denote

end HexGroebnerTheory.Refines
