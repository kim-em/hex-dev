/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvPoly.Mono

@[expose] public section

/-!
Block (product) monomial orders.

A block order compares the exponents of an ordered sequence of disjoint
variable blocks, one block at a time, each with its own lawful component
order. The first block in which two monomials differ decides the comparison.
Orders that rank a leading block first are elimination orders for the
variables of that block.

A single block is only a monomial *preorder* on the whole monomial, because
it ignores the remaining variables; `IsMonomialPreorder` records the laws
it keeps. Composing a preorder with a monomial order through `compareLex`
gives a monomial order again.
-/

namespace Hex

/-- Laws of a monomial preorder: a transitive comparator that is
multiplication-compatible, has the constant monomial least and has a
well-founded strict part, but may identify distinct monomials. -/
class IsMonomialPreorder {n : Nat} (cmp : Mono n → Mono n → Ordering) : Prop
    extends Std.TransCmp cmp where
  /-- The constant monomial is least. -/
  zero_le : ∀ m, cmp Mono.zero m ≠ .gt
  /-- Multiplying both sides by the same monomial preserves comparison. -/
  mul_mono : ∀ a b c, cmp a b = cmp (Mono.mul a c) (Mono.mul b c)
  /-- Strict comparison is well founded. -/
  wf : WellFounded fun a b => cmp a b = .lt

/-- Every monomial order is a monomial preorder. -/
instance IsMonomialOrder.toIsMonomialPreorder {n : Nat}
    {cmp : Mono n → Mono n → Ordering} [h : IsMonomialOrder cmp] :
    IsMonomialPreorder cmp where
  zero_le := h.zero_le
  mul_mono := h.mul_mono
  wf := h.wf

namespace Mono

variable {n : Nat}

/-- Exponents of the variables `start, …, start + size - 1`. Variables past
the arity read as exponent zero, so every block is defined for every arity. -/
def restrict (start size : Nat) (m : Mono n) : Mono size :=
  Hex.Vector.ofFn' fun i => if h : start + i.val < n then m[start + i.val] else 0

/-- Exponent of one variable of a restricted monomial. -/
theorem getElem_restrict (start size : Nat) (m : Mono n) (i : Nat) (hi : i < size) :
    (restrict start size m)[i] = if h : start + i < n then m[start + i] else 0 := by
  simp [restrict]

/-- Restricting the constant monomial gives the constant monomial. -/
@[simp] theorem restrict_zero (start size : Nat) :
    restrict start size (zero : Mono n) = zero := by
  apply Vector.ext
  intro i hi
  rw [getElem_restrict _ _ _ _ hi]
  split <;> simp [zero]

/-- Restriction to a block is multiplicative. -/
theorem restrict_mul (start size : Nat) (a b : Mono n) :
    restrict start size (mul a b) = mul (restrict start size a) (restrict start size b) := by
  apply Vector.ext
  intro i hi
  have h1 : (mul (restrict start size a) (restrict start size b))[i] =
      (restrict start size a)[i] + (restrict start size b)[i] := getElem_mul _ _ ⟨i, hi⟩
  rw [h1, getElem_restrict _ _ _ _ hi, getElem_restrict _ _ _ _ hi, getElem_restrict _ _ _ _ hi]
  by_cases h : start + i < n
  · simp only [h, dite_true]
    exact getElem_mul a b ⟨start + i, h⟩
  · simp [h]

/-- Compare two monomials by one variable block only. -/
def onBlock (start size : Nat) (cmp : Mono size → Mono size → Ordering)
    (a b : Mono n) : Ordering :=
  cmp (restrict start size a) (restrict start size b)

/-- A lawful order on one block is a monomial preorder on the whole
monomial. -/
instance instOnBlockPreorder (start size : Nat) (cmp : Mono size → Mono size → Ordering)
    [h : IsMonomialOrder cmp] : IsMonomialPreorder (onBlock (n := n) start size cmp) where
  eq_swap {a b} := by
    unfold onBlock
    exact Std.OrientedCmp.eq_swap
  isLE_trans {a b c} := by
    unfold onBlock
    exact Std.TransCmp.isLE_trans
  zero_le m := by
    unfold onBlock
    rw [restrict_zero]
    exact h.zero_le _
  mul_mono a b c := by
    unfold onBlock
    rw [restrict_mul, restrict_mul]
    exact h.mul_mono _ _ _
  wf := InvImage.wf (restrict start size) h.wf

/-- The lexicographic product of a monomial preorder and a monomial order
is a monomial order. -/
instance instCompareLexOrder (first : Mono n → Mono n → Ordering)
    (rest : Mono n → Mono n → Ordering) [h₁ : IsMonomialPreorder first]
    [h₂ : IsMonomialOrder rest] : IsMonomialOrder (compareLex first rest) where
  toTransCmp := inferInstance
  compare_self {a} := by
    simp [compareLex, Std.ReflCmp.compare_self]
  eq_of_compare {a b} h := by
    have hp : first a b = .eq ∧ rest a b = .eq := by
      simpa [compareLex, Ordering.then_eq_eq] using h
    exact Std.LawfulEqCmp.eq_of_compare hp.2
  zero_le m := by
    unfold compareLex
    have hz := h₁.zero_le m
    cases hfirst : first zero m with
    | lt => simp
    | eq =>
        simp only [Ordering.eq_then]
        exact h₂.zero_le m
    | gt => exact absurd hfirst hz
  mul_mono a b c := by
    unfold compareLex
    rw [← h₁.mul_mono, ← h₂.mul_mono]
  wf := by
    -- Within one `first`-class, descend along `rest`; across classes, along `first`.
    have step : ∀ a, (∀ x, first x a = .lt → Acc (fun x y => compareLex first rest x y = .lt) x) →
        Acc (fun x y => compareLex first rest x y = .lt) a := by
      intro a
      induction a using h₂.wf.induction with
      | _ a ih =>
        intro houter
        apply Acc.intro
        intro b hb
        unfold compareLex at hb
        simp only [Ordering.then_eq_lt] at hb
        rcases hb with hlt | ⟨heq, hrest⟩
        · exact houter b hlt
        · apply ih b hrest
          intro x hx
          apply houter x
          exact Std.TransCmp.lt_of_lt_of_eq hx heq
    refine ⟨fun a => ?_⟩
    induction a using h₁.wf.induction with
    | _ a ih => exact step a ih

/-- Exponent-zero test on the first `k` variables. -/
def FreeOf (k : Nat) (m : Mono n) : Prop := ∀ i : Fin n, i.val < k → m[i] = 0

/-- Only the first `n` variables exist, so a leading block may be clipped to
the arity. -/
theorem freeOf_min (k : Nat) (m : Mono n) : FreeOf (min k n) m ↔ FreeOf k m := by
  constructor
  · intro h i hi
    exact h i (by have := i.isLt; omega)
  · intro h i hi
    exact h i (by omega)

/-- A restricted leading block vanishes exactly when the monomial is free of
the block's variables. -/
theorem restrict_eq_zero_iff (k : Nat) (m : Mono n) :
    restrict 0 k m = zero ↔ FreeOf k m := by
  constructor
  · intro h i hi
    have := congrArg (fun v : Mono k => v[i.val]'hi) h
    simpa [getElem_restrict _ _ _ _ hi, i.isLt, zero] using this
  · intro h
    apply Vector.ext
    intro i hi
    rw [getElem_restrict _ _ _ _ hi]
    split
    · rename_i hin
      simpa [zero] using h ⟨i, by omega⟩ (by simpa using hi)
    · simp [zero]

/-- Elimination property of a block order whose leading block is the first
`k` variables: every monomial not above a monomial free of those variables is
itself free of them. -/
theorem FreeOf.of_block_le {k : Nat} {a b : Mono n} (ha : FreeOf k a)
    (cmp : Mono k → Mono k → Ordering) [IsMonomialOrder cmp] (rest : Mono n → Mono n → Ordering)
    (hb : compareLex (onBlock 0 k cmp) rest b a ≠ .gt) : FreeOf k b := by
  rw [← restrict_eq_zero_iff] at ha ⊢
  unfold compareLex onBlock at hb
  rw [ha] at hb
  by_cases hz : restrict 0 k b = zero
  · exact hz
  · exfalso
    have hle := IsMonomialOrder.zero_le (cmp := cmp) (restrict 0 k b)
    have hlt : cmp zero (restrict 0 k b) = .lt := by
      cases hc : cmp zero (restrict 0 k b) with
      | lt => rfl
      | eq => exact absurd (Std.LawfulEqCmp.eq_of_compare hc).symm hz
      | gt => exact absurd hc hle
    have hgt : cmp (restrict 0 k b) zero = .gt := by
      rw [Std.OrientedCmp.eq_swap (cmp := cmp), hlt]; rfl
    exact hb (by rw [hgt]; rfl)

end Mono

end Hex
