/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Stable
public import HexGroebnerTheory.Refines.Scale
import all HexGroebner.Runtime
import all HexGroebner.Polynomial

/-! Stability of the coefficient operations: the field inverse
`Computation.inverse`, `Polynomial.scale` and `Polynomial.monic`, with the
postconditions of `inverse_ok`, `scale_ok` and `monic_ok`. None of them reads
or changes the arena. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

/-- A stable computation also satisfies every postcondition that holds after
each of its successful runs. -/
theorem Stable.and_post {α : Type} {f : Flags} {P : Workspace → Prop} {x : Limits → Computation α}
    {Q R : α → Workspace → Prop} (h : Stable f P x Q)
    (hR : ∀ s L a s', P s → flags L = f → (x L).run s = (.ok a, s') → R a s') :
    Stable f P x (fun a s => Q a s ∧ R a s) := by
  intro v
  obtain ⟨c, out, h⟩ := h v
  refine ⟨c, out, fun s hv hs L hL hc => ?_⟩
  have h₁ := h s hv hs L hL hc
  rcases out with e | ⟨a, w⟩
  · exact h₁
  · obtain ⟨h1, h2, h3, h4⟩ := h₁
    exact ⟨h1, h2, h3, h4, hR s L a _ hs hL (Prod.ext h1 rfl)⟩

private theorem inverse_trivial (f : Flags) (field : PrimeField) (a : UInt64) :
    Stable f (fun _ => True) (fun L => Computation.inverse field L a) (fun _ _ => True) := by
  unfold Computation.inverse
  refine Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Q := fun _ _ => True) ?_ fun _ => Stable.pure _ fun _ _ => trivial
  refine Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True) ?_ fun _ _ _ => trivial
  intro i _ _ acc
  refine Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => ?_
  refine Stable.ite (fun _ => ?_) fun _ => ?_
  · refine Stable.bind (Q := fun _ _ => True) (Stable.spend 1 fun _ _ => trivial) fun _ => ?_
    refine Stable.ite (fun _ => ?_) fun _ => Stable.pure _ fun _ _ => trivial
    exact Stable.bind (Q := fun _ _ => True) (Stable.spend 1 fun _ _ => trivial)
      fun _ => Stable.pure _ fun _ _ => trivial
  · refine Stable.ite (fun _ => ?_) fun _ => Stable.pure _ fun _ _ => trivial
    exact Stable.bind (Q := fun _ _ => True) (Stable.spend 1 fun _ _ => trivial)
      fun _ => Stable.pure _ fun _ _ => trivial

/-- **The field inverse is stable**, with result the inverse of `a`. The arena
and the support scratch are unchanged, so every property `R` of them is kept. -/
theorem Stable.inverse (f : Flags) (field : PrimeField) {a : UInt64} (h0 : 0 < a)
    (ha : a < field.modulus) (R : MonomialTable → SupportWorkspace → Prop) :
    Stable f (fun s => R s.table s.support) (fun L => Computation.inverse field L a)
      (fun r s => 0 < r ∧ r < field.modulus ∧
        (a.toNat : ZMod field.modulus.toNat) * (r.toNat : ZMod field.modulus.toNat) = 1 ∧
        R s.table s.support) := by
  refine (Stable.and_post ((inverse_trivial f field a).weaken (fun _ _ => trivial) fun _ _ h => h)
    fun s L r s' hR _ hrun => ?_).weaken (fun _ h => h) fun _ _ h => h.2
  obtain ⟨h1, h2, ht, hs⟩ := inverse_ok field L h0 ha hrun
  have two := field.prime.two_le
  have : Fact (1 < field.modulus.toNat) := ⟨by omega⟩
  refine ⟨UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun hz => ?_), h1, h2, ht ▸ hs ▸ hR⟩
  rw [hz, Nat.cast_zero, mul_zero] at h2
  exact zero_ne_one h2

private theorem scale_trivial (f : Flags) (context : Context) (p : Hex.Groebner.Polynomial) (factor : UInt64) :
    Stable f (fun _ => True) (fun L => Hex.Groebner.Polynomial.scale context L p factor) (fun _ _ => True) := by
  unfold Hex.Groebner.Polynomial.scale
  refine Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => ?_
  refine Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Q := fun _ _ => True) (Stable.spend _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Q := fun _ _ => True) (Stable.allocate _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Q := fun _ _ => True) ?_ fun _ => Stable.pure _ fun _ _ => trivial
  exact Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True)
    (fun _ _ _ _ => Stable.pure _ fun _ _ => trivial) fun _ _ _ => trivial

/-- **Scaling is stable**, with result the scalar multiple (`Scaled`); every
property `R` of the unchanged arena and support scratch is kept. -/
theorem Stable.scale (f : Flags) (context : Context) {T : MonomialTable}
    (hT : T.arity = context.variables) {p : Hex.Groebner.Polynomial} (hp : Canonical context T p)
    {factor : UInt64} (h0 : 0 < factor) (hf : factor < context.field.modulus)
    (R : MonomialTable → SupportWorkspace → Prop) :
    Stable f (fun s => R s.table s.support) (fun L => Hex.Groebner.Polynomial.scale context L p factor)
      (fun r s => Scaled context T p factor r ∧ R s.table s.support) :=
  (Stable.and_post ((scale_trivial f context p factor).weaken (fun _ _ => trivial) fun _ _ h => h)
    fun _ L _ _ hR _ hrun => by
      obtain ⟨h1, ht, hs⟩ := scale_ok context L hT hp h0 hf hrun
      exact ⟨h1, ht ▸ hs ▸ hR⟩).weaken (fun _ h => h) fun _ _ h => h.2

/-- **Normalizing to a monic polynomial is stable**, with result the monic
multiple (`Normalized`); every property `R` of the unchanged arena and support
scratch is kept. -/
theorem Stable.monic (f : Flags) (context : Context) {T : MonomialTable}
    (hT : T.arity = context.variables) {p : Hex.Groebner.Polynomial} (hp : Canonical context T p)
    (R : MonomialTable → SupportWorkspace → Prop) :
    Stable f (fun s => R s.table s.support) (fun L => Hex.Groebner.Polynomial.monic context L p)
      (fun r s => Normalized context T p r ∧ R s.table s.support) := by
  have h : Stable f (fun _ => True) (fun L => Hex.Groebner.Polynomial.monic context L p) (fun _ _ => True) := by
    unfold Hex.Groebner.Polynomial.monic
    refine Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => ?_
    exact Stable.bind (Q := fun _ _ => True)
      (inverse_trivial f context.field _) fun _ => scale_trivial f context p _
  exact (Stable.and_post (h.weaken (fun _ _ => trivial) fun _ _ h => h) fun _ L _ _ hR _ hrun => by
    obtain ⟨h1, ht, hs⟩ := monic_ok context L hT hp hrun
    exact ⟨h1, ht ▸ hs ▸ hR⟩).weaken (fun _ h => h) fun _ _ h => h.2

end HexGroebnerTheory.Refines.Settle
