/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Prims.Multiply
public import HexGroebnerTheory.Refines.Multiply.Cache
import all HexGroebner.ReducerCache
import all HexGroebner.Polynomial
import all HexGroebner.Runtime
import all HexGroebner.Monomial

/-! Stability of the reducer cache `ReducerCache.multiply`. A hit compares base
payloads only, which do not depend on the allowances; an insertion, new or
moved from the old generation, is reserved with its 8-byte key charge
(`store`), so the returned cache does not depend on the allowances. The
postcondition is that of `Cache.multiply_spec`. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

private theorem degree_work (T : MonomialTable) (W : Nat) :
    MonomialTable.degree { T with work := W } = MonomialTable.degree T := by
  funext id; unfold MonomialTable.degree; rfl

private def Pre (context : Context) (base : Hex.Groebner.Polynomial) (u : Nat) (s : Workspace) : Prop :=
  TableValid s.table context.variables ∧ Canonical context s.table base ∧ u < s.table.count

private theorem product (f : Flags) (context : Context) (base : Hex.Groebner.Polynomial) (u : Nat) :
    Stable f (Pre context base u) (fun L => Hex.Groebner.Polynomial.multiply context L base u)
      (fun _ _ => True) :=
  Stable.of_values fun v => (Stable.multiply f context base u v).weaken
    (fun _ ⟨h, hv⟩ => ⟨hv, h⟩) fun _ _ _ => trivial

/-- The native and portable index probes are the same function. -/
private theorem find?_native (g : Generation) (native : Bool) (key : UInt64) :
    g.find? native key = g.find? false key := by
  cases native <;> rfl

/-- The native and portable index placements are the same function. -/
private theorem keep_native (cache : ReducerCache) (native : Bool) (key : UInt64)
    (entry : ReducerProduct) : cache.keep native key entry = cache.keep false key entry := by
  cases native <;> rfl

private theorem store {P : Workspace → Prop} (f : Flags) (cache : ReducerCache) (key : UInt64)
    (entry : ReducerProduct) :
    Stable f P (fun L => cache.store L key entry) (fun _ _ => True) := by
  unfold ReducerCache.store
  simp only [keep_native]
  refine Stable.guard (fun _ => { packedBytes := 8 })
    (y := fun L => Computation.allocate L 8 >>= fun _ => pure (cache.keep false key entry)) ?_
    fun s L _ _ hc => ?_
  · exact Stable.bind (Q := fun _ _ => True) (Stable.allocate 8 fun _ _ => trivial)
      fun _ => Stable.pure _ fun _ _ => trivial
  · have hb := hc.packedBytes
    simp only [packedUsage] at hb
    have hd : s.statistics.allocatedBytes + s.table.bytes + 8 ≤ L.packedBytes := by omega
    have e : ∀ g : Workspace → Computation ReducerCache,
        ((MonadState.get : Computation Workspace) >>= g).run s = (g s).run s := fun _ => rfl
    rw [e]
    simp only [hd, ↓reduceIte]

private theorem miss (f : Flags) (context : Context) (cache : ReducerCache)
    (base : Hex.Groebner.Polynomial) (u : Nat) (key : UInt64) (keep : Bool) :
    Stable f (Pre context base u)
      (fun L => Hex.Groebner.Polynomial.multiply context L base u >>= fun product =>
        if !keep then pure (product, cache) else
        cache.store L key ⟨base, product, key⟩ >>= fun c => pure (product, c))
      (fun _ _ => True) :=
  Stable.bind (Q := fun _ _ => True) (product f context base u) fun product =>
    Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ =>
      Stable.bind (Q := fun _ _ => True) (store f cache key _) fun _ => Stable.pure _ fun _ _ => trivial

private theorem cached (f : Flags) (context : Context) (cache : ReducerCache)
    (base : Hex.Groebner.Polynomial) (u : Nat) (keep : Bool) :
    Stable f (Pre context base u) (fun L => ReducerCache.multiply context L cache base u keep)
      (fun _ _ => True) := by
  unfold ReducerCache.multiply
  simp only [find?_native]
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · have hd := congrArg (fun v : Values => v.table.degree u) hv
    simp only [values, degree_work] at hd
    simp only [hd]
  refine Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Q := fun _ s => Pre context base u s) (Stable.spend 1 fun _ h => h.1) fun _ => ?_
  refine Stable.ite (fun _ => Stable.bind (Q := fun _ _ => True) (product f context base u)
    fun _ => Stable.pure _ fun _ _ => trivial) fun _ => ?_
  generalize (cache.bind context).rows.find? false ((base.monomial 0).toUInt64 <<< 32 ||| u.toUInt64) = o
  cases o with
  | some entry =>
    refine Stable.bind (Q := fun _ s => Pre context base u s) (Stable.spend _ fun _ h => h) fun _ => ?_
    exact Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => miss f context _ base u _ keep
  | none =>
  generalize (cache.bind context).old.find? false ((base.monomial 0).toUInt64 <<< 32 ||| u.toUInt64) = o
  cases o with
  | none => exact miss f context _ base u _ keep
  | some entry =>
    refine Stable.bind (Q := fun _ s => Pre context base u s) (Stable.spend _ fun _ h => h) fun _ => ?_
    exact Stable.ite (fun _ => Stable.bind (Q := fun _ _ => True) (store f _ _ entry)
      fun _ => Stable.pure _ fun _ _ => trivial) fun _ => miss f context _ base u _ keep

/-- **The reducer cache is stable**, with the product contract of
`Cache.multiply_spec` stated in the final arena. -/
theorem Stable.cachedMultiply (f : Flags) (context : Context) (cache : ReducerCache)
    (base : Hex.Groebner.Polynomial) (u : Nat) (v₀ : Values) {keep : Bool} :
    Stable f (fun s => values s = v₀ ∧ TableValid s.table context.variables ∧
        Cache.Valid s.table context.variables cache ∧ Canonical context s.table base ∧ u < s.table.count)
      (fun L => ReducerCache.multiply context L cache base u keep)
      (fun r s => TableValid s.table context.variables ∧ Extends v₀.table s.table ∧
        s.support = v₀.support ∧ Cache.Valid s.table context.variables r.2 ∧
        Canonical context s.table r.1 ∧
        denotePoly context s.table r.1 =
          MvPolynomial.monomial (mono s.table context.variables u) 1 * denotePoly context s.table base) := by
  refine (Stable.and_post ((cached f context cache base u keep).weaken
      (fun _ h => ⟨h.2.1, h.2.2.2.1, h.2.2.2.2⟩) fun _ _ h => h)
    fun s L r s' ⟨hv, hT, hc, hp, hu⟩ _ hrun => ?_).weaken (fun _ h => h) fun _ _ h => h.2
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Cache.multiply_spec hT hc hp hu hrun
  subst hv
  refine ⟨h1, ⟨h2.arity, h2.count, h2.exponent⟩, h3, h4, h5, ?_⟩
  rw [h6, denotePoly_extend context hT.arity h2 hp.ids, mono, mono, Table.Extends.vec hT.arity h2 hu]

end HexGroebnerTheory.Refines.Settle
