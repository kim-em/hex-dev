/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Prims.Products
public import HexGroebnerTheory.Refines.Settle.Prims.Arith
public import HexGroebnerTheory.Refines.Multiply.Run
import all HexGroebner.Polynomial
import all HexGroebner.Runtime
import all HexGroebner.Monomial

/-! Stability of `Polynomial.multiply` on both routes: term by term with
`Computation.combine`, and in native batches of an arity-derived size with
`Computation.products`. The postcondition is that of `Multiply.multiply_spec`. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

/-- A branch on a condition that the flags determine. -/
theorem Stable.ite_flags {α : Type} {f : Flags} {P : Workspace → Prop} {Q : α → Workspace → Prop}
    {c : Limits → Bool} {x y : Limits → Computation α} (b : Bool) (hc : ∀ L, flags L = f → c L = b)
    (hx : b = true → Stable f P x Q) (hy : b = false → Stable f P y Q) :
    Stable f P (fun L => if c L = true then x L else y L) Q := by
  cases b
  · exact Stable.congr (hy rfl) fun L hL => by simp [hc L hL]
  · exact Stable.congr (hx rfl) fun L hL => by simp [hc L hL]

private theorem degree_work (T : MonomialTable) (W : Nat) :
    MonomialTable.degree { T with work := W } = MonomialTable.degree T := by
  funext id; unfold MonomialTable.degree; rfl

private theorem valid_work {T : MonomialTable} {n : Nat} (h : TableValid T n) :
    TableValid { T with work := 0 } n :=
  (Table.same_work T 0).valid h

private theorem multiply_trivial (f : Flags) (context : Context) (p : Hex.Groebner.Polynomial) (u : Nat) :
    Stable f (fun s => TableValid s.table context.variables)
      (fun L => Hex.Groebner.Polynomial.multiply context L p u) (fun _ _ => True) := by
  unfold Hex.Groebner.Polynomial.multiply
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · have hd := congrArg (fun v : Values => v.table.degree u) hv
    simp only [values, degree_work] at hd
    simp only [hd]
  refine Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₁ _ => ?_
  · have ha := congrArg (fun v : Values => v.table.arity) hv
    simp only [values] at ha
    simp only [ha]
  refine Stable.bind (Q := fun _ s => TableValid s.table context.variables)
    (Stable.allocate _ fun s h => h.1.1) fun _ => ?_
  refine Stable.ite_flags (f.nativeMonomials && max 1 (min MonomialTable.productTerms
      (MonomialTable.productQuantum / (3 * s₁.table.arity + 4))) != 1 && decide (0 < p.size) &&
      decide (p.size ≤ max 1 (min MonomialTable.productTerms
        (MonomialTable.productQuantum / (3 * s₁.table.arity + 4)))))
    (fun L hL => by rw [← hL]; rfl) (fun _ => ?_) fun _ => ?_
  · refine Stable.of_values fun v => ?_
    exact Stable.bind (Q := fun _ s => TableValid s.table context.variables)
      (Stable.weaken (Stable.products f context.variables p.support u _ _ v)
        (fun s ⟨h, hv⟩ => ⟨hv, h⟩) fun _ _ h => h.valid)
      fun _ => Stable.pure _ fun _ _ => trivial
  refine Stable.ite_flags (!f.nativeMonomials || max 1 (min MonomialTable.productTerms
      (MonomialTable.productQuantum / (3 * s₁.table.arity + 4))) == 1)
    (fun L hL => by rw [← hL]; rfl) (fun _ => ?_) fun _ => ?_
  · refine Stable.bind (Q := fun _ _ => True) ?_ fun _ => Stable.pure _ fun _ _ => trivial
    refine Stable.forIn_range (Nat.zero_le _) (fun _ _ s => TableValid s.table context.variables)
      (fun _ _ => True) ?_ fun _ _ _ => trivial
    intro i _ _ acc
    refine Stable.of_values fun v => ?_
    exact Stable.bind (Q := fun _ s => TableValid s.table context.variables)
      (Stable.weaken (Stable.combine f context.variables .product (p.monomial i) u v)
        (fun s ⟨h, hv⟩ => ⟨hv, h⟩) fun _ _ h => h.valid)
      fun _ => Stable.pure _ fun _ h => h
  · refine Stable.bind (Q := fun _ _ => True) ?_ fun _ => Stable.pure _ fun _ _ => trivial
    refine Stable.forIn_range (Nat.zero_le _) (fun _ _ s => TableValid s.table context.variables)
      (fun _ _ => True) ?_ fun _ _ _ => trivial
    intro i _ _ acc
    refine Stable.of_values fun v => ?_
    exact Stable.bind (Q := fun _ s => TableValid s.table context.variables)
      (Stable.weaken (Stable.products f context.variables p.support u _ _ v)
        (fun s ⟨h, hv⟩ => ⟨hv, h⟩) fun _ _ h => h.valid)
      fun _ => Stable.pure _ fun _ h => h

/-- **Multiplication by a monomial is stable** on both routes, with the
product contract of `Multiply.multiply_spec` stated in the final arena. -/
theorem Stable.multiply (f : Flags) (context : Context) (p : Hex.Groebner.Polynomial) (u : Nat)
    (v₀ : Values) :
    Stable f (fun s => values s = v₀ ∧ TableValid s.table context.variables ∧
        Canonical context s.table p ∧ u < s.table.count)
      (fun L => Hex.Groebner.Polynomial.multiply context L p u)
      (fun r s => TableValid s.table context.variables ∧ Extends v₀.table s.table ∧
        s.support = v₀.support ∧ Canonical context s.table r ∧
        denotePoly context s.table r =
          MvPolynomial.monomial (mono s.table context.variables u) 1 * denotePoly context s.table p) := by
  refine (Stable.and_post ((multiply_trivial f context p u).weaken (fun _ h => h.2.1) fun _ _ h => h)
    fun s L r s' ⟨hv, hT, hp, hu⟩ _ hrun => ?_).weaken (fun _ h => h) fun _ _ h => h.2
  obtain ⟨h1, h2, h3, h4, h5⟩ := Multiply.multiply_spec hT hp hu hrun
  subst hv
  refine ⟨h1, ⟨h2.arity, h2.count, h2.exponent⟩, h3, h4, ?_⟩
  rw [h5, denotePoly_extend context hT.arity h2 hp.ids, mono, mono, Table.Extends.vec hT.arity h2 hu]

end HexGroebnerTheory.Refines.Settle
