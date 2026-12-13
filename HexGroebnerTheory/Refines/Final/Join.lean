/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Final.Tails

@[expose] public section

/-! Prepending a leading term to a reduced tail.

`prependLead field p r` is the polynomial `F4.interreduce` assembles from the leading
term of `p` followed by the terms of `r`. When every term of the canonical `r`
lies strictly below the leading monomial of the canonical `p`, it is canonical
(`prependLead_canonical`), denotes the leading term of `p` plus `r` (`prependLead_denote`),
and its terms are the leading term of `p` and the terms of `r`
(`prependLead_monomial`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Final
open Hex.Groebner

variable {context : Context}

/-- Append the first `k` terms of `r` to `q`. -/
def joinN (field : PrimeField) (q r : Hex.Groebner.Polynomial) (k : Nat) : Hex.Groebner.Polynomial :=
  (List.range k).foldl (fun q i => append field q (r.monomial i) (r.coefficient field i)) q

/-- The leading term of `p` followed by the terms of `r`. -/
def prependLead (field : PrimeField) (p r : Hex.Groebner.Polynomial) : Hex.Groebner.Polynomial :=
  joinN field (append field {} (p.monomial 0) (p.coefficient field 0)) r r.size

/-- The byte-pair loop of `F4.interreduce` builds `joinN`. -/
theorem foldl_pairs (field : PrimeField) (r : Hex.Groebner.Polynomial) (l : List Nat)
    (q : Hex.Groebner.Polynomial) :
    l.foldl (fun (a : ByteArray × ByteArray) i => (Packed.push .u32 a.1 (r.monomial i).toUInt64,
        Packed.push field.width a.2 (r.coefficient field i))) (q.support, q.coefficients) =
      ((l.foldl (fun q i => append field q (r.monomial i) (r.coefficient field i)) q).support,
        (l.foldl (fun q i => append field q (r.monomial i) (r.coefficient field i)) q).coefficients) := by
  induction l generalizing q with
  | nil => rfl
  | cons i l ih => exact ih (append field q (r.monomial i) (r.coefficient field i))

/-- The polynomial the reconstruction loop of `F4.interreduce` builds is `prependLead`. -/
theorem prependLead_eq (field : PrimeField) (p r : Hex.Groebner.Polynomial) :
    ({ support := (List.foldl (fun (b : ByteArray × ByteArray) a =>
          (Packed.push Width.u32 b.1 (r.monomial a).toUInt64,
            Packed.push field.width b.2 (r.coefficient field a)))
          (Packed.push Width.u32 ∅ (p.monomial 0).toUInt64,
            Packed.push field.width ∅ (p.coefficient field 0))
          (List.range' 0 [:r.size].size)).1,
        coefficients := (List.foldl (fun (b : ByteArray × ByteArray) a =>
          (Packed.push Width.u32 b.1 (r.monomial a).toUInt64,
            Packed.push field.width b.2 (r.coefficient field a)))
          (Packed.push Width.u32 ∅ (p.monomial 0).toUInt64,
            Packed.push field.width ∅ (p.coefficient field 0))
          (List.range' 0 [:r.size].size)).2 } : Hex.Groebner.Polynomial) = prependLead field p r := by
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    ← List.range_eq_range']
  have := foldl_pairs field r (List.range r.size) (append field {} (p.monomial 0) (p.coefficient field 0))
  exact (congrArg (fun x : ByteArray × ByteArray => ({ support := x.1, coefficients := x.2 } :
    Hex.Groebner.Polynomial)) this).trans rfl

theorem joinN_spec (field : PrimeField) {q r : Hex.Groebner.Polynomial} (hq : Shape field q)
    {k : Nat} (hids : ∀ j < k, r.monomial j < 2 ^ 32)
    (hres : ∀ j < k, r.coefficient field j < field.modulus) :
    Shape field (joinN field q r k) ∧ (joinN field q r k).size = q.size + k ∧
      (∀ i < q.size, (joinN field q r k).monomial i = q.monomial i ∧
        (joinN field q r k).coefficient field i = q.coefficient field i) ∧
      ∀ j < k, (joinN field q r k).monomial (q.size + j) = r.monomial j ∧
        (joinN field q r k).coefficient field (q.size + j) = r.coefficient field j := by
  induction k with
  | zero => exact ⟨hq, rfl, fun i _ => ⟨rfl, rfl⟩, fun j hj => absurd hj (by omega)⟩
  | succ k ih =>
    obtain ⟨hs, hsz, hlow, hhigh⟩ := ih (fun j hj => hids j (by omega)) (fun j hj => hres j (by omega))
    have he : joinN field q r (k + 1) =
        append field (joinN field q r k) (r.monomial k) (r.coefficient field k) := by
      simp only [joinN, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [he]
    refine ⟨hs.append _ _, by rw [size_append, hsz]; omega, fun i hi => ?_, fun j hj => ?_⟩
    · rw [monomial_append_lt _ _ _ _ (by omega), coefficient_append_lt _ _ _ hs.coefficients (by omega)]
      exact hlow i hi
    · rcases Nat.lt_or_ge j k with h | h
      · rw [monomial_append_lt _ _ _ _ (by omega), coefficient_append_lt _ _ _ hs.coefficients (by omega)]
        exact hhigh j h
      · rw [show j = k by omega, ← hsz, monomial_append_self _ _ hs.support (hids k (by omega)),
          coefficient_append_self _ _ hs.coefficients (hres k (by omega))]
        exact ⟨rfl, rfl⟩

variable {T : MonomialTable} {p r : Hex.Groebner.Polynomial}

/-- The terms of `prependLead`: the leading term of `p`, then the terms of `r`. -/
theorem prependLead_spec (hT : TableValid T context.variables) (hp : Canonical context T p)
    (hp0 : 0 < p.size) (hr : Canonical context T r) :
    Shape context.field (prependLead context.field p r) ∧ (prependLead context.field p r).size = r.size + 1 ∧
      (prependLead context.field p r).monomial 0 = p.monomial 0 ∧
      (prependLead context.field p r).coefficient context.field 0 = p.coefficient context.field 0 ∧
      ∀ j < r.size, (prependLead context.field p r).monomial (j + 1) = r.monomial j ∧
        (prependLead context.field p r).coefficient context.field (j + 1) = r.coefficient context.field j := by
  have h32 : ∀ id < T.count, id < 2 ^ 32 := fun id h => by have := hT.count; omega
  have hq : Shape context.field (append context.field {} (p.monomial 0) (p.coefficient context.field 0)) :=
    Shape.append ⟨by rw [size_empty]; rfl, by rw [size_empty]; rfl⟩ _ _
  have hq1 : (append context.field {} (p.monomial 0) (p.coefficient context.field 0)).size = 1 := by
    rw [size_append, size_empty]
  obtain ⟨hs, hsz, hlow, hhigh⟩ := joinN_spec context.field hq
    (fun j hj => h32 _ (hr.ids j hj)) (fun j hj => hr.residue j hj)
  have h0 := hlow 0 (by omega)
  have m0 := monomial_append_self context.field (p.coefficient context.field 0) (p := {})
    (by rw [size_empty]; rfl) (h32 _ (hp.ids 0 hp0))
  have c0 := coefficient_append_self context.field (p.monomial 0) (p := {})
    (by rw [size_empty]; rfl) (hp.residue 0 hp0)
  rw [size_empty] at m0 c0
  rw [m0, c0] at h0
  refine ⟨hs, by rw [prependLead, hsz, hq1]; omega, h0.1, h0.2, fun j hj => ?_⟩
  have := hhigh j hj
  rw [hq1, Nat.add_comm] at this
  exact this

/-- `prependLead` is canonical when every term of `r` lies below the leading monomial of `p`. -/
theorem prependLead_canonical (hT : TableValid T context.variables) (hp : Canonical context T p)
    (hp0 : 0 < p.size) (hr : Canonical context T r)
    (hbelow : ∀ j < r.size, (order context).toSyn (mono T context.variables (r.monomial j)) <
      (order context).toSyn (mono T context.variables (p.monomial 0))) :
    Canonical context T (prependLead context.field p r) := by
  obtain ⟨hs, hsz, hm0, hc0, hj⟩ := prependLead_spec hT hp hp0 hr
  have hm : ∀ i < r.size + 1, (prependLead context.field p r).monomial i =
      if i = 0 then p.monomial 0 else r.monomial (i - 1) := fun i hi => by
    split
    · subst i; exact hm0
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simpa using (hj j (by omega)).1
  have hc : ∀ i < r.size + 1, (prependLead context.field p r).coefficient context.field i =
      if i = 0 then p.coefficient context.field 0 else r.coefficient context.field (i - 1) :=
    fun i hi => by
      split
      · subst i; exact hc0
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simpa using (hj j (by omega)).2
  refine ⟨hs.support, hs.coefficients, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i j hij hjs => ?_⟩
  · rw [hsz] at hi; rw [hm i hi]; split
    · exact hp.ids 0 hp0
    · exact hr.ids _ (by omega)
  · rw [hsz] at hi; rw [hc i hi]; split
    · exact hp.nonzero 0 hp0
    · exact hr.nonzero _ (by omega)
  · rw [hsz] at hi; rw [hc i hi]; split
    · exact hp.residue 0 hp0
    · exact hr.residue _ (by omega)
  · rw [hsz] at hjs
    rw [hm i (by omega), hm j hjs, ite_eq_right_iff.mpr (fun h => absurd h (by omega : j ≠ 0))]
    split
    · exact hbelow _ (by omega)
    · exact hr.decreasing _ _ (by omega) (by omega)

/-- `prependLead` denotes the leading term of `p` plus `r`. -/
theorem prependLead_denote (hT : TableValid T context.variables) (hp : Canonical context T p)
    (hp0 : 0 < p.size) (hr : Canonical context T r) :
    denotePoly context T (prependLead context.field p r) =
      MvPolynomial.monomial (mono T context.variables (p.monomial 0))
        ((p.coefficient context.field 0).toNat : ZMod context.field.modulus.toNat) +
      denotePoly context T r := by
  obtain ⟨-, hsz, hm0, hc0, hj⟩ := prependLead_spec hT hp hp0 hr
  rw [denotePoly_eq_list context hT.arity, denotePoly_eq_list context hT.arity, hsz,
    List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, hm0, hc0]
  congr 1
  congr 1
  refine List.map_congr_left fun j hjr => ?_
  have := hj j (List.mem_range.mp hjr)
  simp only [Function.comp_apply, Nat.succ_eq_add_one, this.1, this.2]

/-- Every monomial of `prependLead` is the leading monomial of `p` or a monomial of `r`. -/
theorem prependLead_monomial (hT : TableValid T context.variables) (hp : Canonical context T p)
    (hp0 : 0 < p.size) (hr : Canonical context T r) {i : Nat}
    (hi : i < (prependLead context.field p r).size) :
    (prependLead context.field p r).monomial i = p.monomial 0 ∨
      ∃ j < r.size, (prependLead context.field p r).monomial i = r.monomial j := by
  obtain ⟨-, hsz, hm0, -, hj⟩ := prependLead_spec hT hp hp0 hr
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact .inl hm0
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    exact .inr ⟨j, by omega, (hj j (by omega)).1⟩

end HexGroebnerTheory.Refines.Final
