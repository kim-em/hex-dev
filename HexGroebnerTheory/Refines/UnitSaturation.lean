/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.UnitSaturation
public import HexGroebnerTheory.Refines.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

@[expose] public section

/-! # Unit saturation preserves the ideal

`HexGroebner.UnitSaturation.apply` rewrites the raw generators before
`computeWith` normalizes them. This file proves the two facts the refinement
proof needs: the rewritten generators are valid raw input (`apply_valid`), and
they span the same ideal (`span_apply`).

The argument. Let `b` be the chosen generator and `c` its constant. Every
non-constant term of `b` is divisible by `X z`, so `X z ∣ b − c` with `c ≠ 0`,
and `X z` is a unit modulo every ideal containing `b`. A rewritten generator `u`
of `f` satisfies `f = X z ^ k * u + s * b` with `k ≥ 1`: the rewrite checks that
the constant of `f − s·b` vanishes and that `X z ^ k` divides each remaining
term. Hence `f` lies in the span of the new generators, and `u` lies in the span
of the old ones, because `X z ^ k * u` does and `X z` is a unit there. -/

noncomputable section

namespace HexGroebnerTheory.Refines.UnitSaturation
open Hex.Groebner Hex.Groebner.UnitSaturation MvPolynomial

variable (context : Context)

local notation "P" => context.field.modulus.toNat
local notation "K" => ZMod context.field.modulus.toNat
local notation "R" => MvPolynomial (Fin context.variables) (ZMod context.field.modulus.toNat)

/-- The exponent vector of a raw term, as a finitely supported function. -/
def expD (e : Array Nat) : Fin context.variables →₀ ℕ :=
  HexMvPolyTheory.monoEquiv (Hex.MvPoly.Kernel.mono context.variables e.toList)

/-- Mathlib denotation of one raw term. -/
def termD (t : RawTerm) : R :=
  monomial (expD context t.exponents) (t.coefficient.toNat : K)

theorem denoteRaw_eq_sum (r : RawPolynomial) :
    denoteRaw context r = (r.toList.map (termD context)).sum := by
  have : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
  unfold denoteRaw denote terms
  rcases r with ⟨l⟩
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, Presentation.denote_cons, Presentation.prime_decode]
    rw [← ih]
    rfl

theorem denoteRaw_append (a b : RawPolynomial) :
    denoteRaw context (a ++ b) = denoteRaw context a + denoteRaw context b := by
  simp [denoteRaw_eq_sum]

theorem sum_filter_add (l : List RawTerm) (Q : RawTerm → Bool) :
    ((l.filter Q).map (termD context)).sum + ((l.filter fun t => !Q t).map (termD context)).sum =
      (l.map (termD context)).sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    by_cases h : Q t
    · simp [h, ← ih, add_assoc]
    · simp [h, ← ih, add_left_comm]

theorem denoteRaw_filter_add (r : RawPolynomial) (Q : RawTerm → Bool) :
    denoteRaw context (r.filter Q) + denoteRaw context (r.filter fun t => !Q t) =
      denoteRaw context r := by
  simp only [denoteRaw_eq_sum, Array.toList_filter]
  exact sum_filter_add context r.toList Q

theorem expD_apply (e : Array Nat) (i : Fin context.variables) :
    expD context e i = e.getD i 0 := by
  unfold expD
  rw [HexMvPolyTheory.monoEquiv_apply]
  unfold Hex.MvPoly.Kernel.mono
  change (Hex.Vector.ofFn' _)[i.val] = _
  rw [Hex.Vector.getElem_ofFn' _ i.val i.isLt]
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]

theorem expD_eq_zero {e : Array Nat} (h : (e.all (· == 0)) = true) : expD context e = 0 := by
  ext i
  rw [expD_apply]
  simp only [Array.all_eq_true, beq_iff_eq] at h
  simp only [Array.getD_eq_getD_getElem?, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hi : (i : Nat) < e.size
  · rw [Array.getElem?_eq_getElem hi]
    exact h _ hi
  · rw [Array.getElem?_eq_none (by omega)]
    rfl

theorem termD_constant {t : RawTerm} (h : isConstant t = true) :
    termD context t = C (t.coefficient.toNat : K) := by
  unfold termD
  rw [expD_eq_zero context h, C_apply]

/-- The constant of `f`, cast to the field, is the sum of its constant coefficients. -/
theorem constant_foldl (l : List RawTerm) (a : Nat) :
    ((l.foldl (fun acc t => if isConstant t then (acc + t.coefficient.toNat) % P else acc) a :
        Nat) : K) =
      (a : K) + ((l.filter isConstant).map fun t => (t.coefficient.toNat : K)).sum := by
  induction l generalizing a with
  | nil => simp
  | cons t l ih =>
    by_cases h : isConstant t
    · simp only [List.foldl_cons, h, ↓reduceIte, List.filter_cons, List.map_cons,
        List.sum_cons]
      rw [ih, ZMod.natCast_mod, Nat.cast_add, add_assoc]
    · simp only [List.foldl_cons, h, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      exact ih a

theorem constant_cast (r : RawPolynomial) :
    ((constant P r : Nat) : K) =
      ((r.toList.filter isConstant).map fun t => (t.coefficient.toNat : K)).sum := by
  unfold constant
  rw [← Array.foldl_toList, constant_foldl]
  simp

/-- A raw polynomial is its constant plus its non-constant terms. -/
theorem denoteRaw_split (r : RawPolynomial) :
    denoteRaw context r =
      C ((constant P r : Nat) : K) + denoteRaw context (r.filter fun t => !isConstant t) := by
  rw [← denoteRaw_filter_add context r isConstant, constant_cast]
  congr 1
  rw [denoteRaw_eq_sum, Array.toList_filter]
  induction r.toList with
  | nil => simp
  | cons t l ih =>
    by_cases h : isConstant t
    · simp [h, ih, termD_constant context h]
    · simp [h, ih]

/-- Dividing every term by `X z ^ k`. -/
theorem termD_divide {z k : Nat} (hz : z < context.variables) {t : RawTerm}
    (ht : k ≤ t.exponents.getD z 0) :
    termD context t =
      X ⟨z, hz⟩ ^ k * termD context { t with exponents := t.exponents.modify z (· - k) } := by
  unfold termD
  rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  have he : expD context t.exponents =
      Finsupp.single ⟨z, hz⟩ k + expD context (t.exponents.modify z (· - k)) := by
    ext i
    simp only [Finsupp.coe_add, Pi.add_apply, expD_apply, Finsupp.single_apply]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify] at ht ⊢
    by_cases hi : (i : Nat) = z
    · have : (⟨z, hz⟩ : Fin context.variables) = i := Fin.ext hi.symm
      subst hi
      simp only [this, ↓reduceIte]
      cases hx : t.exponents[(i : Nat)]? with
      | none => simp [hx] at ht ⊢; omega
      | some v => simp [hx] at ht ⊢; omega
    · have : (⟨z, hz⟩ : Fin context.variables) ≠ i := fun e => hi (congrArg Fin.val e).symm
      simp [Ne.symm this, Ne.symm hi]
  rw [he]

theorem denoteRaw_divide {z k : Nat} (hz : z < context.variables) {g : RawPolynomial}
    (hg : ∀ t ∈ g, k ≤ t.exponents.getD z 0) :
    denoteRaw context g = X ⟨z, hz⟩ ^ k * denoteRaw context (divide z k g) := by
  unfold divide
  rw [denoteRaw_eq_sum, denoteRaw_eq_sum, Array.toList_map]
  have hg' : ∀ t ∈ g.toList, k ≤ t.exponents.getD z 0 := fun t ht => hg t (Array.mem_toList_iff.mp ht)
  generalize g.toList = l at hg' ⊢
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, List.map_map, mul_add]
    rw [termD_divide context hz (hg' t List.mem_cons_self)]
    rw [ih (fun s hs => hg' s (List.mem_cons_of_mem _ hs))]
    simp [List.map_map]

theorem coefficient_scale (s c : Nat) (hs : s < P) :
    ((((P - s) * c % P).toUInt64.toNat : Nat) : K) = -(s : K) * (c : K) := by
  have hp : P < UInt64.size := by have := context.field.bound; simp only [UInt64.size]; omega
  have hlt : (P - s) * c % P < UInt64.size :=
    lt_trans (Nat.mod_lt _ (by have := context.field.prime.two_le; omega)) hp
  rw [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hlt, ZMod.natCast_mod, Nat.cast_mul,
    Nat.cast_sub hs.le, ZMod.natCast_self, zero_sub]

theorem denoteRaw_scale (s : Nat) (hs : s < P) (b : RawPolynomial) :
    denoteRaw context (scale P s b) = C (-(s : K)) * denoteRaw context b := by
  unfold scale
  rw [denoteRaw_eq_sum, denoteRaw_eq_sum, Array.toList_map, List.map_map]
  induction b.toList with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ← ih]
    congr 1
    simp only [Function.comp, termD]
    rw [coefficient_scale context s _ hs, C_mul_monomial]

/-- `binomial?` finds an exponent vector shared by every non-constant term. -/
theorem binomial?_spec {b : RawPolynomial} {m : Array Nat} (h : binomial? b = some m) :
    ∀ t ∈ b, isConstant t = true ∨ t.exponents = m := by
  unfold binomial? at h
  split at h
  · cases h
  · rename_i t _
    split at h
    · rename_i hall
      cases h
      intro s hs
      have := Array.all_eq_true.mp hall
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hs
      have := this i hi
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      exact this
    · cases h

/-- **`X z` is a unit modulo an ideal containing a unit binomial.** -/
theorem isUnit_X {I : Ideal R} {b : RawPolynomial} {m : Array Nat} {z : Nat}
    (hz : z < context.variables) (hb : binomial? b = some m) (hm : m.getD z 0 ≠ 0)
    (hc : ((constant P b : Nat) : K) ≠ 0) (hI : denoteRaw context b ∈ I) :
    IsUnit (Ideal.Quotient.mk I (X ⟨z, hz⟩)) := by
  have : Fact context.field.modulus.toNat.Prime := ⟨fieldPrime context.field⟩
  have hspec := binomial?_spec hb
  have hdiv : ∀ t ∈ b.filter (fun t => !isConstant t), 1 ≤ t.exponents.getD z 0 := by
    intro t ht
    obtain ⟨ht, hnc⟩ := Array.mem_filter.mp ht
    rcases hspec t ht with h | h
    · simp [h] at hnc
    · rw [h]; omega
  have hsplit := denoteRaw_split context b
  rw [denoteRaw_divide context hz hdiv, pow_one] at hsplit
  set h := denoteRaw context (divide z 1 (b.filter fun t => !isConstant t))
  set c : K := ((constant P b : Nat) : K)
  have hq : Ideal.Quotient.mk I (denoteRaw context b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hI
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I (C (-c⁻¹) * h)) ?_
  rw [← map_mul]
  have : X ⟨z, hz⟩ * (C (-c⁻¹) * h) = 1 - C c⁻¹ * denoteRaw context b := by
    rw [hsplit, C_neg, mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1]
    ring
  rw [this, map_sub, map_one, map_mul, hq, mul_zero, sub_zero]

/-- What a successful `rewrite` establishes. -/
theorem rewrite_spec {z inv : Nat} (hz : z < context.variables) {b f u : RawPolynomial}
    (h : rewrite P z inv b f = some u) :
    ∃ k s, 0 < k ∧ denoteRaw context f = X ⟨z, hz⟩ ^ k * denoteRaw context u +
      C s * denoteRaw context b := by
  have hp : 0 < P := by have := context.field.prime.two_le; omega
  unfold rewrite at h
  simp only at h
  split at h
  · rename_i hcond
    split at h
    · cases h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Array.all_eq_true] at hcond
      obtain ⟨⟨hk, hall⟩, hconst⟩ := hcond
      set s := constant P f * inv % P with hsdef
      have hs : s < P := Nat.mod_lt _ hp
      set whole := f ++ scale P s b
      set g := whole.filter fun t => !isConstant t
      set k := g.foldl (fun k t => min k (t.exponents.getD z 0)) (2 ^ 16)
      have hg : ∀ t ∈ g, k ≤ t.exponents.getD z 0 := by
        intro t ht
        obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ht
        exact of_decide_eq_true (hall i hi)
      refine ⟨k, (s : K), Nat.pos_of_ne_zero hk, ?_⟩
      have hw := denoteRaw_split context whole
      rw [hconst, Nat.cast_zero, C_0, zero_add, denoteRaw_divide context hz hg,
        denoteRaw_append, denoteRaw_scale context s hs] at hw
      rw [← hw, C_neg]
      ring
    · cases h
  · cases h

theorem valid_scale {s : Nat} {b : RawPolynomial} (hb : RawValid context b) :
    RawValid context (scale P s b) := by
  intro t ht
  unfold scale at ht
  obtain ⟨t', ht', rfl⟩ := Array.mem_map.mp ht
  refine ⟨(hb t' ht').1, ?_⟩
  have hp : P < UInt64.size := by have := context.field.bound; simp only [UInt64.size]; omega
  have h0 : 0 < P := by have := context.field.prime.two_le; omega
  have hlt := Nat.mod_lt ((P - s) * t'.coefficient.toNat) h0
  rw [UInt64.lt_iff_toNat_lt]
  simp only [Nat.toUInt64]
  rw [UInt64.toNat_ofNat_of_lt' (lt_trans hlt hp)]
  exact hlt

theorem rewrite_valid {z inv : Nat} {b f u : RawPolynomial} (hb : RawValid context b)
    (hf : RawValid context f) (h : rewrite P z inv b f = some u) : RawValid context u := by
  unfold rewrite at h
  simp only at h
  split at h
  · split at h
    · cases h
      intro t ht
      unfold divide at ht
      obtain ⟨t', ht', rfl⟩ := Array.mem_map.mp ht
      obtain ⟨ht', -⟩ := Array.mem_filter.mp ht'
      have hv : RawValid context (f ++ scale P (constant P f * inv % P) b) := by
        intro s hs
        rcases Array.mem_append.mp hs with hs | hs
        · exact hf s hs
        · exact valid_scale context hb s hs
      exact ⟨by simp [(hv t' ht').1], (hv t' ht').2⟩
    · cases h
  · cases h

/-- Every entry of `rewriteAll` is the original generator or its rewrite. -/
theorem rewriteAll_getElem {z inv i : Nat} {gens : Array RawPolynomial} {j : Nat}
    (hj : j < (rewriteAll P z inv i gens).size) :
    (rewriteAll P z inv i gens)[j] =
      if j = i then gens[j]'(by simpa [rewriteAll] using hj)
      else (rewrite P z inv gens[i]! (gens[j]'(by simpa [rewriteAll] using hj))).getD
        (gens[j]'(by simpa [rewriteAll] using hj)) := by
  simp [rewriteAll]

theorem size_rewriteAll (z inv i : Nat) (gens : Array RawPolynomial) :
    (rewriteAll P z inv i gens).size = gens.size := by
  simp [rewriteAll]

/-- What `choose` establishes. -/
theorem choose_spec {gens : Array RawPolynomial} {i z inv : Nat}
    (h : choose context gens = some (i, z, inv)) :
    i < gens.size ∧ z < context.variables ∧ (∀ r ∈ gens, RawValid context r) ∧
      ∃ m, binomial? gens[i]! = some m ∧ m.getD z 0 ≠ 0 ∧
        ((constant P gens[i]! : Nat) : K) ≠ 0 := by
  unfold choose at h
  simp only at h
  split at h
  · cases h
  · rename_i hwf
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i m hm
        split at h
        · rename_i hcond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hcond
          obtain ⟨⟨⟨⟨⟨⟨hi, hz⟩, hmz⟩, hc0⟩, hcp⟩, -⟩, -⟩ := hcond
          refine ⟨hi, hz, ?_, m, hm, hmz, ?_⟩
          · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
              not_or, Bool.not_eq_false] at hwf
            intro r hr t ht
            have := Array.all_eq_true.mp hwf.2
            obtain ⟨a, ha, rfl⟩ := Array.mem_iff_getElem.mp hr
            have := Array.all_eq_true.mp (this a ha)
            obtain ⟨b, hb, rfl⟩ := Array.mem_iff_getElem.mp ht
            have := this b hb
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
            exact ⟨this.1.1, UInt64.lt_iff_toNat_lt.mpr this.1.2⟩
          · rw [Ne, ZMod.natCast_eq_zero_iff]
            intro hd
            exact hc0 (Nat.eq_zero_of_dvd_of_lt hd hcp)
        · cases h

theorem apply_cases (gens : Array RawPolynomial) :
    apply context gens = gens ∨ ∃ i z inv, choose context gens = some (i, z, inv) ∧
      apply context gens = rewriteAll P z inv i gens := by
  unfold apply
  split
  · rename_i i z inv h
    exact Or.inr ⟨i, z, inv, h, rfl⟩
  · exact Or.inl rfl

/-- **Validity.** Unit saturation maps valid raw input to valid raw input. -/
theorem apply_valid {gens : Array RawPolynomial} (valid : ∀ r ∈ gens, RawValid context r) :
    ∀ r ∈ apply context gens, RawValid context r := by
  rcases apply_cases context gens with h | ⟨i, z, inv, hc, h⟩
  · rw [h]; exact valid
  · obtain ⟨hi, -, -, -⟩ := choose_spec context hc
    rw [h]
    intro r hr
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hr
    rw [rewriteAll_getElem]
    have hj' : j < gens.size := by simpa [rewriteAll] using hj
    split
    · exact valid _ (Array.getElem_mem hj')
    · cases hr : rewrite P z inv gens[i]! gens[j] with
      | none => exact valid _ (Array.getElem_mem hj')
      | some u =>
        simp only [Option.getD_some]
        have hb : gens[i]! = gens[i] := by simp [hi]
        rw [hb] at hr
        exact rewrite_valid context (valid _ (Array.getElem_mem hi)) (valid _ (Array.getElem_mem hj')) hr

/-- The ideal spanned by the denotations of raw generators. -/
abbrev spanOf (gens : Array RawPolynomial) : Ideal R :=
  Ideal.span {f | f ∈ gens.toList.map (denoteRaw context)}

theorem mem_spanOf {gens : Array RawPolynomial} {j : Nat} (hj : j < gens.size) :
    denoteRaw context gens[j] ∈ spanOf context gens :=
  Ideal.subset_span (List.mem_map.mpr ⟨_, Array.mem_toList_iff.mpr (Array.getElem_mem hj), rfl⟩)

theorem spanOf_le {gens : Array RawPolynomial} {I : Ideal R}
    (h : ∀ j (hj : j < gens.size), denoteRaw context gens[j] ∈ I) : spanOf context gens ≤ I := by
  refine Ideal.span_le.mpr fun f hf => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hr)
  exact h j hj

/-- **Ideal equality.** Unit saturation preserves the ideal of the generators. -/
theorem span_apply (gens : Array RawPolynomial) :
    spanOf context (apply context gens) = spanOf context gens := by
  rcases apply_cases context gens with h | ⟨i, z, inv, hc, h⟩
  · rw [h]
  obtain ⟨hi, hz, -, m, hm, hmz, hc0⟩ := choose_spec context hc
  rw [h]
  have hb : gens[i]! = gens[i] := by simp [hi]
  have hsize := size_rewriteAll context z inv i gens
  have hiR : i < (rewriteAll P z inv i gens).size := hsize ▸ hi
  have hbR : (rewriteAll P z inv i gens)[i] = gens[i] := by
    rw [rewriteAll_getElem]; simp
  apply le_antisymm
  · -- each rewritten generator lies in the old ideal
    refine spanOf_le context fun j hj => ?_
    rw [rewriteAll_getElem]
    have hj' : j < gens.size := hsize ▸ hj
    split
    · exact mem_spanOf context hj'
    · cases hr : rewrite P z inv gens[i]! gens[j] with
      | none => exact mem_spanOf context hj'
      | some u =>
        simp only [Option.getD_some]
        obtain ⟨k, s, -, hf⟩ := rewrite_spec context hz hr
        rw [hb] at hf
        have hbI := mem_spanOf context hi
        have hunit := isUnit_X context hz (hb ▸ hm) hmz (hb ▸ hc0) hbI
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have h0 : Ideal.Quotient.mk (spanOf context gens) (X ⟨z, hz⟩ ^ k * denoteRaw context u) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem]
          have : X ⟨z, hz⟩ ^ k * denoteRaw context u =
              denoteRaw context gens[j] - C s * denoteRaw context gens[i] := by rw [hf]; ring
          rw [this]
          exact Ideal.sub_mem _ (mem_spanOf context hj') (Ideal.mul_mem_left _ _ hbI)
        rw [map_mul, map_pow] at h0
        exact (hunit.pow k).mul_right_eq_zero.mp h0
  · -- each old generator lies in the new ideal
    refine spanOf_le context fun j hj => ?_
    have hjR : j < (rewriteAll P z inv i gens).size := hsize ▸ hj
    have hentry := rewriteAll_getElem context (z := z) (inv := inv) (i := i) (gens := gens) hjR
    by_cases hji : j = i
    · subst hji
      rw [← hbR]
      exact mem_spanOf context hiR
    · simp only [hji, ↓reduceIte] at hentry
      have hmem := mem_spanOf context hjR
      rw [hentry] at hmem
      cases hr : rewrite P z inv gens[i]! gens[j] with
      | none =>
        rw [hr] at hmem
        exact hmem
      | some u =>
        rw [hr, Option.getD_some] at hmem
        obtain ⟨k, s, -, hf⟩ := rewrite_spec context hz hr
        rw [hf, hb]
        have hbI := mem_spanOf context hiR
        rw [hbR] at hbI
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem) (Ideal.mul_mem_left _ _ hbI)

end HexGroebnerTheory.Refines.UnitSaturation
