/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Prims.Table
public import HexGroebnerTheory.Refines.Settle.Prims.Arith
public import HexGroebnerTheory.Refines.Settle.Prims.Sort
public import HexGroebnerTheory.Refines.Normalize
import all HexGroebner.Polynomial
import all HexGroebner.Runtime
import all HexGroebner.Monomial

/-! Stability of `Polynomial.normalize` on valid raw input: the arity and
coefficient checks do not fire, an exponent above `2^32 - 1` is a hard cap, and
every term is interned with `Stable.intern`. The postcondition is that of
`normalize_ok`. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

private theorem normalize_valid (f : Flags) (context : Context) (index : Nat) {raw : RawPolynomial}
    (hraw : RawValid context raw) :
    Stable f (fun s => TableValid s.table context.variables)
      (fun L => Hex.Groebner.Polynomial.normalize context L index raw) (fun _ _ => True) := by
  unfold Hex.Groebner.Polynomial.normalize
  refine Stable.bind (Q := fun _ s => TableValid s.table context.variables)
    (Stable.spend _ fun _ h => h) fun _ => ?_
  refine Stable.bind (Q := fun _ s => TableValid s.table context.variables) ?_ fun M => ?_
  · refine Stable.forIn_range (Nat.zero_le _) (fun _ _ s => TableValid s.table context.variables)
      (fun _ s => TableValid s.table context.variables) ?_ fun _ _ h => h
    intro term _ hterm acc
    have ht : raw[term]! ∈ raw := by
      rw [getElem!_pos raw term hterm]; exact Array.getElem_mem hterm
    obtain ⟨hsz, hco⟩ := hraw _ ht
    dsimp only
    refine Stable.ite (fun h => absurd h (by simp [hsz])) fun _ => ?_
    refine Stable.ite (fun h => absurd h (UInt64.not_le.mpr hco)) fun _ => ?_
    refine Stable.ite (fun _ => ?_) fun _ => Stable.pure _ fun _ h => h
    refine Stable.bind (Q := fun exps s => TableValid s.table context.variables ∧
        exps.size = context.variables) ?_ fun exps => ?_
    · refine (Stable.forIn_array (xs := raw[term]!.exponents) (b := Array.emptyWithCapacity context.variables)
          (fun pre (acc : Array UInt64) s => TableValid s.table context.variables ∧
          acc.size = pre.length) (fun (acc : Array UInt64) s => TableValid s.table context.variables ∧
          acc.size = context.variables) (fun pre e suf hl acc => ?_)
          (fun acc s ⟨h, hs⟩ => ⟨h, ?_⟩)).weaken (fun _ h => ⟨h, by simp⟩) fun _ _ h => h
      · refine Stable.ite (fun _ => Stable.bind (Q := fun _ _ => False) (Stable.throw trivial)
          fun _ => Stable.pure _ fun _ h => h.elim) fun _ => ?_
        exact Stable.pure _ fun _ ⟨h, hs⟩ => ⟨h, by simp [hs]⟩
      · rw [hs, ← hsz, ← Array.length_toList]
    · refine Stable.bind (Q := fun _ s => TableValid s.table context.variables) ?_ fun _ =>
        Stable.pure _ fun _ h => h
      exact Stable.of_values fun v => (Stable.intern f context.variables exps v).weaken
        (fun _ ⟨⟨h, hs⟩, hv⟩ => ⟨hv, h, hs⟩) fun _ _ h => h.valid
  · refine Stable.bind (Q := fun _ _ => True) (Stable.of_values fun v =>
      (Stable.sort f context _ v fun _ _ => True).weaken (fun _ h => ⟨h.2, h.1.coherent, trivial⟩)
        fun _ _ _ => trivial) fun ids => ?_
    refine Stable.bind (Q := fun _ _ => True) (Stable.allocate _ fun _ _ => trivial) fun _ => ?_
    refine Stable.bind (Q := fun _ _ => True) ?_ fun _ => Stable.pure _ fun _ _ => trivial
    exact Stable.forIn_array (fun _ _ _ => True) (fun _ _ => True)
      (fun _ _ _ _ _ => Stable.pure _ fun _ _ => trivial) fun _ _ _ => trivial

/-- **Normalization of valid raw input is stable**, with result the canonical
polynomial of `normalize_ok`, stated in the final arena. -/
theorem Stable.normalize (f : Flags) (context : Context) (index : Nat) {raw : RawPolynomial}
    (hraw : RawValid context raw) (v₀ : Values) :
    Stable f (fun s => values s = v₀ ∧ TableValid s.table context.variables)
      (fun L => Hex.Groebner.Polynomial.normalize context L index raw)
      (fun p s => TableValid s.table context.variables ∧ Extends v₀.table s.table ∧
        s.support = v₀.support ∧ Canonical context s.table p ∧
        denotePoly context s.table p = denoteRaw context raw) := by
  refine (Stable.and_post ((normalize_valid f context index hraw).weaken (fun _ h => h.2)
      fun _ _ h => h)
    fun s L r s' ⟨hv, hT⟩ _ hrun => ?_).weaken (fun _ h => h) fun _ _ h => h.2
  obtain ⟨h1, h2, h3, h4, h5⟩ := normalize_ok hT hraw hrun
  subst hv
  exact ⟨h1, ⟨h2.arity, h2.count, h2.exponent⟩, h3, h4, h5⟩

end HexGroebnerTheory.Refines.Settle
