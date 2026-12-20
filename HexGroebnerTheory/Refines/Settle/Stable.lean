/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Stable.Basic
import all HexGroebner.Runtime

@[expose] public section

/-! Combinators for `Stable` (`Settle.Stable.Basic`).

* Structure: `Stable.pure`, `Stable.bind` (requirements compose with `+`:
  amounts add, structural bounds take the maximum; the second requirement may
  depend on the first output), `Stable.ite`, `Stable.dite`, `Stable.forIn`
  over lists, `Stable.forIn_range` over `[a:b]` and `Stable.forIn_array`
  (each stops on `.done` and propagates hard caps), `Stable.throw` of a hard
  cap.
* Rewriting: `Stable.congr` for a computation that agrees with another on
  every allowance with the given flags (flag branches), `Stable.guard` for one
  whose runs agree once the allowances fit an extra requirement computed from
  the values (structural branches, and counter checks such as the round check
  of `F4.select`, rewritten to a `modify`), `Stable.of_values` to choose
  requirements per projected input, and `Stable.weaken`.
* State: `Stable.get_bind` for a continuation that reads only values,
  `Stable.modify` for an update of values by a function of values.
* Charges: `Stable.spend`, `Stable.spendEach` and `Stable.allocate`, whose
  address cap is a hard cap. -/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

namespace Stable

variable {α β : Type} {f : Flags} {P P' : Workspace → Prop} {Q Q' : α → Workspace → Prop}

/-- Strengthen the precondition and weaken the postcondition. -/
theorem weaken {x : Limits → Computation α} (h : Stable f P x Q) (hP : ∀ s, P' s → P s)
    (hQ : ∀ a s, Q a s → Q' a s) : Stable f P' x Q' := by
  intro v
  obtain ⟨c, out, h⟩ := h v
  exact ⟨c, out, fun s hv hs L hL hc => (h s hv (hP s hs) L hL hc).post hQ⟩

/-- Requirements and outcomes may be chosen separately for every projected
input. -/
theorem of_values {x : Limits → Computation α}
    (h : ∀ v, Stable f (fun s => P s ∧ values s = v) x Q) : Stable f P x Q := by
  intro v
  obtain ⟨c, out, h⟩ := h v v
  exact ⟨c, out, fun s hv hs L hL hc => h s hv ⟨hs, hv⟩ L hL hc⟩

/-- A computation agreeing with a stable one under every allowance with the
given flags is stable. -/
theorem congr {x y : Limits → Computation α} (h : Stable f P y Q)
    (e : ∀ L, flags L = f → x L = y L) : Stable f P x Q := by
  intro v
  obtain ⟨c, out, h⟩ := h v
  exact ⟨c, out, fun s hv hs L hL hc => e L hL ▸ h s hv hs L hL hc⟩

/-- A computation whose runs agree with those of a stable one once the
allowances also fit `q`, a function of the values, is stable with requirement
the maximum of both. This covers branches on structural limits and on
counters checked against the limits. -/
theorem guard {x y : Limits → Computation α} (q : Values → Need) (h : Stable f P y Q)
    (e : ∀ s L, P s → flags L = f → Fits L s (q (values s)) → (x L).run s = (y L).run s) :
    Stable f P x Q := by
  intro v
  obtain ⟨c, out, h⟩ := h v
  refine ⟨max (q v) c, out, fun s hv hs L hL hc => ?_⟩
  rw [e s L hs hL (hv ▸ hc.mono (Need.le_max_left (q v) c))]
  exact (h s hv hs L hL (hc.mono (Need.le_max_right (q v) c))).mono (Need.le_max_right (q v) c)

theorem pure (a : α) (h : ∀ s, P s → Q a s) : Stable f P (fun _ => Pure.pure a) Q := by
  intro v
  refine ⟨{}, .ok (a, v), fun s hv hs L _ _ => ⟨rfl, hv, Within.refl s _, h s hs⟩⟩

/-- A hard cap is stable. -/
theorem throw {e : ComputeError} (h : Cap e) :
    Stable f P (fun _ => (MonadExcept.throw e : Computation α)) Q :=
  fun _ => ⟨{}, .error e, fun _ _ _ _ _ _ => ⟨rfl, h⟩⟩

/-- **Sequential composition.** The second requirement may depend on the
first output; amounts add and structural bounds take the maximum. -/
theorem bind {R : β → Workspace → Prop} {x : Limits → Computation α}
    {g : Limits → α → Computation β} (hx : Stable f P x Q)
    (hg : ∀ a, Stable f (Q a) (fun L => g L a) R) :
    Stable f P (fun L => x L >>= g L) R := by
  intro v
  obtain ⟨c, out, h⟩ := hx v
  rcases out with e | ⟨a, v'⟩
  · refine ⟨c, .error e, fun s hv hs L hL hc => ?_⟩
    obtain ⟨hr, hcap⟩ := h s hv hs L hL hc
    refine ⟨?_, hcap⟩
    rw [run_bind]
    rcases hrun : (x L).run s with ⟨_ | a, s'⟩ <;> rw [hrun] at hr <;> cases hr
    rfl
  · obtain ⟨d, out', h'⟩ := hg a v'
    refine ⟨c + d, out', fun s hv hs L hL hc => ?_⟩
    obtain ⟨hr, hv', hw, hq⟩ := h s hv hs L hL (hc.mono (Need.le_add_left c d))
    rcases hrun : (x L).run s with ⟨r, s'⟩
    rw [hrun] at hr hv' hw hq
    cases hr
    have h2 := h' s' hv' hq L hL (hc.rest hw)
    rw [run_bind, hrun]
    rcases out' with e | ⟨b, w⟩
    · exact h2
    · exact ⟨h2.1, h2.2.1, hw.trans h2.2.2.1, h2.2.2.2⟩

theorem ite {p : Prop} [Decidable p] {x y : Limits → Computation α} (hx : p → Stable f P x Q)
    (hy : ¬ p → Stable f P y Q) : Stable f P (fun L => if p then x L else y L) Q := by
  by_cases hp : p
  · exact congr (hx hp) fun _ _ => by simp [hp]
  · exact congr (hy hp) fun _ _ => by simp [hp]

theorem dite {p : Prop} [Decidable p] {x : p → Limits → Computation α}
    {y : ¬ p → Limits → Computation α} (hx : ∀ h, Stable f P (x h) Q)
    (hy : ∀ h, Stable f P (y h) Q) :
    Stable f P (fun L => if h : p then x h L else y h L) Q := by
  by_cases hp : p
  · exact congr (hx hp) fun _ _ => by simp [hp]
  · exact congr (hy hp) fun _ _ => by simp [hp]

/-- A continuation that reads the workspace only through its values. -/
theorem get_bind {g : Limits → Workspace → Computation α}
    (e : ∀ L s s', flags L = f → P s → P s' → values s = values s' → g L s = g L s')
    (h : ∀ s₀, P s₀ → Stable f (fun s => P s ∧ values s = values s₀) (fun L => g L s₀) Q) :
    Stable f P (fun L => (MonadState.get : Computation Workspace) >>= g L) Q := by
  intro v
  by_cases hv : ∃ s₀, values s₀ = v ∧ P s₀
  · obtain ⟨s₀, hv₀, hs₀⟩ := hv
    obtain ⟨c, out, h⟩ := h s₀ hs₀ v
    refine ⟨c, out, fun s hv hs L hL hc => ?_⟩
    have e₁ : ((MonadState.get : Computation Workspace) >>= g L).run s = (g L s).run s := rfl
    rw [e₁, e L s s₀ hL hs hs₀ (hv.trans hv₀.symm)]
    exact h s hv ⟨hs, hv.trans hv₀.symm⟩ L hL hc
  · exact ⟨{}, .error (.representation .index), fun s hv' hs => absurd ⟨s, hv', hs⟩ hv⟩

/-- An update of the values by a function of the values, with counters within
a requirement that is a function of the values. -/
theorem modify {Q : Unit → Workspace → Prop} (g : Workspace → Workspace) (gv : Values → Values) (c : Values → Need)
    (hv : ∀ s, P s → values (g s) = gv (values s))
    (hc : ∀ s, P s → Within s (g s) (c (values s))) (hQ : ∀ s, P s → Q () (g s)) :
    Stable f P (fun _ => (modify g : Computation Unit)) Q := by
  intro v
  refine ⟨c v, .ok ((), gv v), fun s hv' hs L _ _ => ?_⟩
  subst hv'
  exact ⟨rfl, hv s hs, hc s hs, hQ s hs⟩

/-- **Loops over lists.** The invariant is indexed by the processed prefix;
`.done` exits with the postcondition. -/
theorem forIn {xs : List α} {b : β} {g : Limits → α → β → Computation (ForInStep β)}
    (I : List α → β → Workspace → Prop) (Q : β → Workspace → Prop)
    (step : ∀ pre a suf, xs = pre ++ a :: suf → ∀ b, Stable f (I pre b) (fun L => g L a b)
      (fun r s => match r with
        | .yield b => I (pre ++ [a]) b s
        | .done b => Q b s))
    (last : ∀ b s, I xs b s → Q b s) :
    Stable f (I [] b) (fun L => ForIn.forIn xs b (g L)) Q := by
  suffices ∀ suf pre b, xs = pre ++ suf → Stable f (I pre b) (fun L => ForIn.forIn suf b (g L)) Q from
    this xs [] b rfl
  intro suf
  induction suf with
  | nil =>
    intro pre b e
    rw [List.append_nil] at e
    subst e
    simpa only [List.forIn_nil] using Stable.pure b (last b)
  | cons a suf ih =>
    intro pre b e
    refine congr (y := fun L => g L a b >>= fun r => match r with
      | .done b => Pure.pure b
      | .yield b => ForIn.forIn suf b (g L)) ?_ (fun L _ => List.forIn_cons ..)
    refine bind (step pre a suf e b) fun r => ?_
    cases r with
    | done b' => exact Stable.pure b' fun _ h => h
    | yield b' => exact ih (pre ++ [a]) b' (by rw [e]; simp)

/-- **Monadic folds over lists.** The invariant is indexed by the processed
prefix. -/
theorem foldlM {xs : List α} {b : β} {g : Limits → β → α → Computation β}
    (I : List α → β → Workspace → Prop)
    (step : ∀ pre a suf, xs = pre ++ a :: suf → ∀ b, Stable f (I pre b) (fun L => g L b a)
      (fun r s => I (pre ++ [a]) r s)) :
    Stable f (I [] b) (fun L => xs.foldlM (g L) b) (I xs) := by
  suffices ∀ suf pre b, xs = pre ++ suf →
      Stable f (I pre b) (fun L => suf.foldlM (g L) b) (I xs) from this xs [] b rfl
  intro suf
  induction suf with
  | nil =>
    intro pre b e
    rw [List.append_nil] at e
    subst e
    simpa only [List.foldlM_nil] using Stable.pure b fun _ h => h
  | cons a suf ih =>
    intro pre b e
    refine congr (y := fun L => g L b a >>= fun r => suf.foldlM (g L) r) ?_
      (fun L _ => List.foldlM_cons ..)
    exact bind (step pre a suf e b) fun r => ih (pre ++ [a]) r (by rw [e]; simp)

/-- **Loops over arrays.** -/
theorem forIn_array {xs : Array α} {b : β} {g : Limits → α → β → Computation (ForInStep β)}
    (I : List α → β → Workspace → Prop) (Q : β → Workspace → Prop)
    (step : ∀ pre a suf, xs.toList = pre ++ a :: suf → ∀ b, Stable f (I pre b) (fun L => g L a b)
      (fun r s => match r with
        | .yield b => I (pre ++ [a]) b s
        | .done b => Q b s))
    (last : ∀ b s, I xs.toList b s → Q b s) :
    Stable f (I [] b) (fun L => ForIn.forIn xs b (g L)) Q :=
  congr (forIn I Q step last) fun _ _ => (Array.forIn_toList ..).symm

/-- **Loops over ranges `[a:b]`.** The invariant is indexed by the next
index. -/
theorem forIn_range {a b : Nat} {init : β} {g : Limits → Nat → β → Computation (ForInStep β)}
    (hab : a ≤ b) (I : Nat → β → Workspace → Prop) (Q : β → Workspace → Prop)
    (step : ∀ i, a ≤ i → i < b → ∀ acc, Stable f (I i acc) (fun L => g L i acc)
      (fun r s => match r with
        | .yield acc => I (i + 1) acc s
        | .done acc => Q acc s))
    (last : ∀ acc s, I b acc s → Q acc s) :
    Stable f (I a init) (fun L => ForIn.forIn [a:b] init (g L)) Q := by
  refine congr (y := fun L => ForIn.forIn (List.range' a (b - a)) init (g L)) ?_ fun L _ => by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp
  suffices ∀ n i acc, a ≤ i → i + n = b →
      Stable f (I i acc) (fun L => ForIn.forIn (List.range' i n) acc (g L)) Q from
    this (b - a) a init le_rfl (by omega)
  intro n
  induction n with
  | zero =>
    intro i acc _ e
    simp only [Nat.add_zero] at e
    subst e
    simpa only [List.range'_zero, List.forIn_nil] using Stable.pure acc (last acc)
  | succ n ih =>
    intro i acc hi e
    refine congr (y := fun L => g L i acc >>= fun r => match r with
      | .done b => Pure.pure b
      | .yield b => ForIn.forIn (List.range' (i + 1) n) b (g L)) ?_
      (fun L _ => by rw [List.range'_succ, List.forIn_cons]; rfl)
    refine bind (step i hi (by omega) acc) fun r => ?_
    cases r with
    | done b' => exact Stable.pure b' fun _ h => h
    | yield b' => exact ih (i + 1) b' (by omega) (by omega)

/-- `spend` within a work requirement of `amount` succeeds and adds `amount`
to the work counter. Frame-invariant postconditions follow with `Frame`. -/
theorem spend {Q : Unit → Workspace → Prop} (amount : Nat)
    (hQ : ∀ s, P s → Q () { s with statistics.work := s.statistics.work + amount }) :
    Stable f P (fun L => Computation.spend L amount) Q := by
  intro v
  refine ⟨{ work := amount }, .ok ((), v), fun s hv hs L _ hc => ?_⟩
  have hw : ¬ s.statistics.work + amount > L.work := by have := hc.work; simp at this; omega
  have hrun : (Computation.spend L amount).run s =
      (.ok (), { s with statistics.work := s.statistics.work + amount }) := by
    simp [Computation.spend, hw, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.lift, StateT.bind, StateT.get, StateT.set, Bind.bind,
      MonadState.get, MonadStateOf.get, MonadStateOf.set, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, getThe, StateT.map, Functor.map, Pure.pure, set]
  rw [hrun]
  refine ⟨rfl, hv, ?_, hQ s hs⟩
  constructor <;> simp [packedUsage]

/-- `spendEach` within a work requirement of `count * unit` succeeds and
adds `count * unit` to the work counter. -/
theorem spendEach {Q : Unit → Workspace → Prop} (count unit : Nat)
    (hQ : ∀ s, P s → Q () { s with statistics.work := s.statistics.work + count * unit }) :
    Stable f P (fun L => Computation.spendEach L count unit) Q := by
  intro v
  refine ⟨{ work := count * unit }, .ok ((), v), fun s hv hs L _ hc => ?_⟩
  have hw : s.statistics.work + count * unit ≤ L.work := by have := hc.work; simpa using this
  by_cases h0 : count = 0
  · subst h0
    have := hQ s hs
    simp only [Nat.zero_mul, Nat.add_zero] at this
    exact ⟨rfl, hv, Within.refl s _, this⟩
  have hrun : (Computation.spendEach L count unit).run s =
      (.ok (), { s with statistics.work := s.statistics.work + count * unit }) := by
    simp [Computation.spendEach, h0, hw, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.lift, StateT.bind, StateT.get, StateT.set, Bind.bind,
      MonadState.get, MonadStateOf.get, MonadStateOf.set, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, getThe, StateT.map, Functor.map, Pure.pure, set]
  rw [hrun]
  refine ⟨rfl, hv, ?_, hQ s hs⟩
  constructor <;> simp [packedUsage]

/-- `allocate` within a packed requirement of `amount` either succeeds,
adding `amount` to the allocated bytes, or reaches the address cap, a hard cap. -/
theorem allocate {Q : Unit → Workspace → Prop} (amount : Nat)
    (hQ : ∀ s, P s →
      Q () { s with statistics.allocatedBytes := s.statistics.allocatedBytes + amount }) :
    Stable f P (fun L => Computation.allocate L amount) Q := by
  intro v
  refine ⟨{ packedBytes := amount },
    if amount ≥ USize.size then .error (.representation .address) else .ok ((), v),
    fun s hv hs L _ hc => ?_⟩
  have hb : ¬ s.statistics.allocatedBytes + amount + s.table.bytes > L.packedBytes := by
    have := hc.packedBytes; simp only [packedUsage] at this; omega
  by_cases ha : amount ≥ USize.size
  · have hrun : ((Computation.allocate L amount).run s).1 = .error (.representation .address) := by
      simp [Computation.allocate, hb, ha, ExceptT.run, ExceptT.mk, ExceptT.bind,
        ExceptT.bindCont, ExceptT.lift, StateT.bind, StateT.get, Bind.bind,
        MonadState.get, MonadStateOf.get, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, getThe, StateT.map, Functor.map, Pure.pure]
      rfl
    simp only [ha, ↓reduceIte]
    exact ⟨hrun, trivial⟩
  · have hrun : (Computation.allocate L amount).run s =
        (.ok (), { s with statistics.allocatedBytes := s.statistics.allocatedBytes + amount }) := by
      simp [Computation.allocate, hb, ha, ExceptT.run, ExceptT.mk, ExceptT.bind,
        ExceptT.bindCont, ExceptT.lift, StateT.bind, StateT.get, StateT.set, Bind.bind,
        MonadState.get, MonadStateOf.get, MonadStateOf.set, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, getThe, StateT.map, Functor.map, Pure.pure, set]
    simp only [ha, ↓reduceIte, hrun]
    refine ⟨rfl, hv, ?_, hQ s hs⟩
    constructor <;> simp [packedUsage]
    omega

end Stable

end HexGroebnerTheory.Refines.Settle

/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.bind' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Stable.bind
/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.forIn_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Stable.forIn_range
/--
info: 'HexGroebnerTheory.Refines.Settle.Stable.allocate' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.Stable.allocate
