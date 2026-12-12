/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Queue.Install
import all HexGroebner.Runtime
import all HexGroebner.Monomial
import all HexGroebner.F4

/-! Stability of the private F4 driver helpers `F4.install`, `F4.unit` and
`F4.degree`.

`F4.install` exhausts the basis allowance unless it covers the basis, so it
carries the structural requirement `basis := basis.size`; every installation
then keeps the arena valid (`F4.install_stable`, through `install_stable`). `F4.unit` and `F4.degree` read
the arena only through its values. These statements mention private
definitions of `HexGroebner.F4`, so they are private: a consumer imports this
module with `import all`. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

variable {f : Flags}

/-- `F4.install` is stable under the requirement `basis := basis.size`, and
keeps the arena valid. -/
private theorem f4Install_frame (context : Context) (n : Nat) (basis : Array BasisElement)
    (queue : PairQueue) (start : Nat) :
    Stable f (fun s => TableValid s.table n) (fun L => F4.install context L basis queue start)
      (fun _ s => TableValid s.table n) := by
  refine Stable.structural (y := ?y) { basis := basis.size } ?hy ?he
  case he =>
    intro L _ _ hb
    have : ¬ basis.size > L.basis := by simp only at hb; omega
    unfold F4.install
    simp only [this, ↓reduceIte]
    exact rfl
  by_cases hs : start ≤ basis.size
  · refine Stable.bind (Q := fun _ s => TableValid s.table n)
      (Stable.forIn_range hs (fun _ _ s => TableValid s.table n) (fun _ s => TableValid s.table n)
        (fun i _ _ acc => ?_) fun _ _ h => h) fun _ => Stable.pure _ fun _ h => h
    exact Stable.bind (Q := fun _ s => TableValid s.table n)
      ((install_stable (P := fun _ => True) context n acc basis i).weaken (fun _ h => ⟨trivial, h⟩)
        fun _ _ h => h.1)
      fun _ => Stable.pure _ fun _ h => h
  · refine Stable.congr (Stable.pure queue fun _ h => h) fun L _ => ?_
    simp [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      show basis.size - start = 0 by omega]

/-- `F4.unit` is stable and changes only the work counter. -/
private theorem unit_frame (R : MonomialTable → SupportWorkspace → Prop)
    (basis : Array BasisElement) :
    Stable f (fun s => R s.table s.support) (fun L => F4.unit L basis)
      (fun _ s => R s.table s.support) := by
  unfold F4.unit
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · rw [table_of_values hv]
    simp only [degree_work]
  exact Stable.pure _ fun _ h => h.1

/-- `F4.degree` is stable and changes only the work counter. -/
private theorem degree_frame (R : MonomialTable → SupportWorkspace → Prop)
    (p : Hex.Groebner.Polynomial) :
    Stable f (fun s => R s.table s.support) (fun L => F4.degree L p)
      (fun _ s => R s.table s.support) := by
  unfold F4.degree
  refine Stable.bind (Q := fun _ s => R s.table s.support) (Stable.spend _ fun _ h => h)
    fun _ => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · rw [table_of_values hv]
    simp only [degree_work]
  refine Stable.bind (Q := fun _ s => R s.table s.support)
    ((Stable.forIn_range (Nat.zero_le _) (fun _ _ s => R s.table s.support)
      (fun _ s => R s.table s.support) (fun _ _ _ _ => Stable.pure _ fun _ h => h)
      fun _ _ h => h).weaken (fun _ h => h.1) fun _ _ h => h) fun _ => Stable.pure _ fun _ h => h

/-- **`F4.install` is stable** under the structural requirement
`basis := basis.size` (it exhausts the basis allowance otherwise), and keeps the
arena valid; its run from a workspace satisfying the caller's precondition `P`
(for example `Round.Carry`) gives `Round.install_spec`. -/
private theorem F4.install_stable {P : Workspace → Prop} (context : Context) (n : Nat)
    (basis : Array BasisElement) (queue : PairQueue) (start : Nat) :
    Stable f (fun s => P s ∧ TableValid s.table n) (fun L => F4.install context L basis queue start)
      (fun q s => TableValid s.table n ∧ Ran f (fun s => P s ∧ TableValid s.table n)
        (fun L => F4.install context L basis queue start) q s) :=
  ((f4Install_frame context n basis queue start).weaken (fun _ h => h.2) fun _ _ h => h).ran

/-- **`F4.unit` is stable** and keeps every property of the arena and the
support scratch; its run gives `Round.unit_spec`. -/
private theorem F4.unit_stable {P : Workspace → Prop} (R : MonomialTable → SupportWorkspace → Prop)
    (basis : Array BasisElement) :
    Stable f (fun s => P s ∧ R s.table s.support) (fun L => F4.unit L basis)
      (fun g s => R s.table s.support ∧ Ran f (fun s => P s ∧ R s.table s.support)
        (fun L => F4.unit L basis) g s) :=
  ((unit_frame R basis).weaken (fun _ h => h.2) fun _ _ h => h).ran

/-- **`F4.degree` is stable** and keeps every property of the arena and the
support scratch. -/
private theorem F4.degree_stable {P : Workspace → Prop}
    (R : MonomialTable → SupportWorkspace → Prop) (p : Hex.Groebner.Polynomial) :
    Stable f (fun s => P s ∧ R s.table s.support) (fun L => F4.degree L p)
      (fun d s => R s.table s.support ∧ Ran f (fun s => P s ∧ R s.table s.support)
        (fun L => F4.degree L p) d s) :=
  ((degree_frame R p).weaken (fun _ h => h.2) fun _ _ h => h).ran

end HexGroebnerTheory.Refines.Settle

/--
info: '_private.HexGroebnerTheory.Refines.Settle.Queue.F4.0.HexGroebnerTheory.Refines.Settle.F4.install_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.F4.install_stable
