/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Stable
public import HexGroebner.ColumnMap
import all HexGroebner.ColumnMap
import all HexGroebner.Runtime

/-! Computations with a fixed outcome, and `ColumnMap.build`.

`Framed f x c out`: under allowances with flags `f` that fit `c`, every run of
`x` returns `out` (a value or a hard cap), leaves the monomial table and
support scratch unchanged, and grows its counters within `c`. `Fixed f x` says
some `c` and `out` frame `x`; unlike `Stable`, neither depends on the
workspace. `Fixed` is closed under `pure`, hard-cap `throw`, `bind`, `ite`,
loops, `spend`, `allocate`, `congr`, `guard` (counter checks) and `native`
(reading `nativeRows` from the flags); `Fixed.stable` turns it into `Stable`
for every precondition and every postcondition its successful runs establish.
The tactic `fixed_walk` applies these rules.

`build_fixed`: `ColumnMap.build` is fixed, so its column map (or hard cap) and
its charges are functions of the columns and the flags. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

/-- Under allowances with flags `f` that fit `c`, every run of `x` returns
`out` (a value, or a hard cap), leaves the monomial table and the support
scratch unchanged, and grows the counters by at most `c`. -/
structure Framed {α : Type} (f : Flags) (x : Limits → Computation α) (c : Need)
    (out : Except ComputeError α) : Prop where
  cap : ∀ e, out = .error e → Cap e
  run : ∀ s L, flags L = f → Fits L s c →
    ((x L).run s).1 = out ∧ Frame s ((x L).run s).2 ∧ Within s ((x L).run s).2 c

/-- Some requirement and outcome frame `x`; neither depends on the workspace. -/
def Fixed {α : Type} (f : Flags) (x : Limits → Computation α) : Prop :=
  ∃ c out, Framed f x c out

namespace Fixed

variable {α β : Type} {f : Flags}

theorem pure (a : α) : Fixed f (fun _ => (Pure.pure a : Computation α)) :=
  ⟨{}, .ok a, ⟨(fun _ h => nomatch h), fun s _ _ _ => ⟨rfl, Frame.refl s, Within.refl s _⟩⟩⟩

theorem throw {e : ComputeError} (h : Cap e) :
    Fixed f (fun _ => (MonadExcept.throw e : Computation α)) :=
  ⟨{}, .error e, ⟨fun _ he => by cases he; exact h,
    fun s _ _ _ => ⟨rfl, Frame.refl s, Within.refl s _⟩⟩⟩

theorem congr {x y : Limits → Computation α} (h : Fixed f y)
    (e : ∀ L, flags L = f → x L = y L) : Fixed f x := by
  obtain ⟨c, out, hcap, h⟩ := h
  exact ⟨c, out, hcap, fun s L hL hc => e L hL ▸ h s L hL hc⟩

/-- Runs agreeing with those of a fixed computation once the allowances also fit `q`. -/
theorem guard {x y : Limits → Computation α} (q : Need) (h : Fixed f y)
    (e : ∀ s L, flags L = f → Fits L s q → (x L).run s = (y L).run s) : Fixed f x := by
  obtain ⟨c, out, hcap, h⟩ := h
  refine ⟨max q c, out, hcap, fun s L hL hc => ?_⟩
  rw [e s L hL (hc.mono (Need.le_max_left q c))]
  obtain ⟨h1, h2, h3⟩ := h s L hL (hc.mono (Need.le_max_right q c))
  exact ⟨h1, h2, h3.mono (Need.le_max_right q c)⟩

/-- Sequential composition; the continuation is needed only on the predicted value. -/
theorem bind_of {x : Limits → Computation α} {g : Limits → α → Computation β} {c : Need}
    {out : Except ComputeError α} (hx : Framed f x c out)
    (hg : ∀ a, out = .ok a → Fixed f (fun L => g L a)) :
    Fixed f (fun L => x L >>= g L) := by
  obtain ⟨hcap, h⟩ := hx
  rcases out with e | a
  · refine ⟨c, .error e, fun _ h => by cases h; exact hcap _ rfl, fun s L hL hc => ?_⟩
    obtain ⟨hr, hf, hw⟩ := h s L hL hc
    rw [run_bind]
    rcases hrun : (x L).run s with ⟨_ | a, s'⟩ <;> rw [hrun] at hr hf hw <;> cases hr
    exact ⟨rfl, hf, hw⟩
  · obtain ⟨d, out', hcap', h'⟩ := hg a rfl
    refine ⟨c + d, out', hcap', fun s L hL hc => ?_⟩
    obtain ⟨hr, hf, hw⟩ := h s L hL (hc.mono (Need.le_add_left c d))
    rcases hrun : (x L).run s with ⟨r, s'⟩
    rw [hrun] at hr hf hw
    cases hr
    obtain ⟨h1, h2, h3⟩ := h' s' L hL (hc.rest hw)
    rw [run_bind, hrun]
    exact ⟨h1, h2.trans hf, hw.trans h3⟩

/-- A hard cap ends the computation. -/
theorem throw_bind {e : ComputeError} (h : Cap e) (g : Limits → α → Computation β) :
    Fixed f (fun L => (MonadExcept.throw e : Computation α) >>= g L) :=
  ⟨{}, .error e, ⟨fun _ he => by cases he; exact h,
    fun s _ _ _ => ⟨rfl, Frame.refl s, Within.refl s _⟩⟩⟩

theorem bind {x : Limits → Computation α} {g : Limits → α → Computation β} (hx : Fixed f x)
    (hg : ∀ a, Fixed f (fun L => g L a)) : Fixed f (fun L => x L >>= g L) := by
  obtain ⟨c, out, hx⟩ := hx
  exact bind_of hx fun a _ => hg a

theorem ite {p : Prop} [Decidable p] {x y : Limits → Computation α} (hx : p → Fixed f x)
    (hy : ¬ p → Fixed f y) : Fixed f (fun L => if p then x L else y L) := by
  by_cases hp : p
  · exact congr (hx hp) fun _ _ => by simp [hp]
  · exact congr (hy hp) fun _ _ => by simp [hp]

theorem forIn_list {γ : Type} (xs : List γ) (b : β)
    {g : Limits → γ → β → Computation (ForInStep β)} (h : ∀ a b, Fixed f (fun L => g L a b)) :
    Fixed f (fun L => ForIn.forIn xs b (g L)) := by
  induction xs generalizing b with
  | nil => simpa only [List.forIn_nil] using pure b
  | cons a xs ih =>
    refine congr (y := fun L => g L a b >>= fun r => match r with
      | .done b => Pure.pure b
      | .yield b => ForIn.forIn xs b (g L)) ?_ (fun L _ => List.forIn_cons ..)
    refine bind (h a b) fun r => ?_
    cases r with
    | done b' => exact pure b'
    | yield b' => exact ih b'

theorem forIn_range (r : Std.Legacy.Range) (b : β)
    {g : Limits → Nat → β → Computation (ForInStep β)} (h : ∀ a b, Fixed f (fun L => g L a b)) :
    Fixed f (fun L => ForIn.forIn r b (g L)) :=
  congr (forIn_list _ b h) fun _ _ => Std.Legacy.Range.forIn_eq_forIn_range' ..

theorem forIn_array {γ : Type} (xs : Array γ) (b : β)
    {g : Limits → γ → β → Computation (ForInStep β)} (h : ∀ a b, Fixed f (fun L => g L a b)) :
    Fixed f (fun L => ForIn.forIn xs b (g L)) :=
  congr (forIn_list _ b h) fun _ _ => (Array.forIn_toList ..).symm

theorem spend_framed (amount : Nat) :
    Framed f (fun L => Computation.spend L amount) { work := amount } (.ok ()) := by
  refine ⟨(fun _ h => nomatch h), fun s L _ hc => ?_⟩
  have hw : ¬ s.statistics.work + amount > L.work := by have := hc.work; simp at this; omega
  have hrun : (Computation.spend L amount).run s =
      (.ok (), { s with statistics.work := s.statistics.work + amount }) := by
    simp [Computation.spend, hw, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.lift, StateT.bind, StateT.get, StateT.set, Bind.bind,
      MonadState.get, MonadStateOf.get, MonadStateOf.set, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, getThe, StateT.map, Functor.map, Pure.pure, set]
  rw [hrun]
  refine ⟨rfl, Frame.refl _, ?_⟩
  constructor <;> simp [packedUsage]

theorem spend (amount : Nat) : Fixed f (fun L => Computation.spend L amount) :=
  ⟨_, _, spend_framed amount⟩

theorem allocate_framed (amount : Nat) :
    Framed f (fun L => Computation.allocate L amount) { packedBytes := amount }
      (if amount ≥ USize.size then .error (.representation .address) else .ok ()) := by
  refine ⟨fun e h => ?_, fun s L _ hc => ?_⟩
  · split at h
    · cases h; trivial
    · cases h
  have hb : ¬ s.statistics.allocatedBytes + amount + s.table.bytes > L.packedBytes := by
    have := hc.packedBytes; simp only [packedUsage] at this; omega
  by_cases ha : amount ≥ USize.size
  · have hrun : (Computation.allocate L amount).run s = (.error (.representation .address), s) := by
      simp [Computation.allocate, hb, ha, ExceptT.run, ExceptT.mk, ExceptT.bind,
        ExceptT.bindCont, ExceptT.lift, StateT.bind, StateT.get, Bind.bind,
        MonadState.get, MonadStateOf.get, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, getThe, StateT.map, Functor.map, Pure.pure]
      rfl
    simp only [ha, ↓reduceIte, hrun]
    exact ⟨trivial, Frame.refl s, Within.refl s _⟩
  · have hrun : (Computation.allocate L amount).run s =
        (.ok (), { s with statistics.allocatedBytes := s.statistics.allocatedBytes + amount }) := by
      simp [Computation.allocate, hb, ha, ExceptT.run, ExceptT.mk, ExceptT.bind,
        ExceptT.bindCont, ExceptT.lift, StateT.bind, StateT.get, StateT.set, Bind.bind,
        MonadState.get, MonadStateOf.get, MonadStateOf.set, liftM, MonadLiftT.monadLift,
        MonadLift.monadLift, getThe, StateT.map, Functor.map, Pure.pure, set]
    simp only [ha, ↓reduceIte, hrun]
    refine ⟨trivial, Frame.refl _, ?_⟩
    constructor <;> simp [packedUsage]
    omega

theorem allocate (amount : Nat) : Fixed f (fun L => Computation.allocate L amount) :=
  ⟨_, _, allocate_framed amount⟩

/-- A computation may read the `nativeRows` flag from `f`. -/
theorem native {x : Limits → Computation α}
    (h : Fixed f (fun L => x { L with nativeRows := f.nativeRows })) : Fixed f x :=
  congr h fun L hL => by rw [← hL]; rfl

/-- A fixed computation is stable for every precondition, with every
postcondition that its successful runs establish. -/
theorem stable {x : Limits → Computation α} {P : Workspace → Prop} {Q : α → Workspace → Prop}
    (h : Fixed f x)
    (hQ : ∀ s L a s', P s → flags L = f → (x L).run s = (.ok a, s') → Q a s') :
    Stable f P x Q := by
  obtain ⟨c, out, hcap, h⟩ := h
  intro v
  refine ⟨c, match out with | .ok a => .ok (a, v) | .error e => .error e, fun s hv hs L hL hc => ?_⟩
  obtain ⟨hr, hf, hw⟩ := h s L hL hc
  rcases hrun : (x L).run s with ⟨r, s'⟩
  rw [hrun] at hr hf hw
  cases hr
  rcases r with e | a
  · exact ⟨rfl, hcap e rfl⟩
  · refine ⟨rfl, ?_, hw, hQ s L a s' hs hL hrun⟩
    obtain ⟨h1, h2⟩ := hf
    rw [← hv]
    simp only [values] at h1 h2 ⊢
    rw [h1, h2]

end Fixed


/-- Walk a computation built from fixed pieces; the listed lemmas are tried first. -/
syntax "fixed_walk" ("[" term,* "]")? : tactic

macro_rules
  | `(tactic| fixed_walk $[[ $ts,* ]]?) => do
    let ts := (ts.map (·.getElems)).getD #[]
    `(tactic| repeat' (first
      $[| with_reducible exact $ts]*
      | with_reducible exact Fixed.pure _
      | with_reducible exact Fixed.spend _
      | with_reducible exact Fixed.throw trivial
      | with_reducible exact Fixed.throw_bind trivial _
      | with_reducible exact Fixed.allocate _
      | exact Fixed.throw trivial
      | exact Fixed.throw_bind trivial _
      | with_reducible refine Fixed.ite (fun _ => ?_) (fun _ => ?_)
      | with_reducible refine Fixed.forIn_range _ _ fun _ _ => ?_
      | with_reducible refine Fixed.forIn_array _ _ fun _ _ => ?_
      | with_reducible refine Fixed.forIn_list _ _ fun _ _ => ?_
      | with_reducible refine Fixed.bind ?_ fun _ => ?_
      | dsimp only))

private theorem zeros_fixed (f : Flags) (size : Nat) (native : Limits → Bool) :
    Fixed f (fun L => ColumnMap.zeros size (native L)) := by
  unfold ColumnMap.zeros
  simp only [Native.Columns.zeros, ite_self]
  refine Fixed.bind (Fixed.forIn_range _ _ fun a b => ?_) fun _ => Fixed.pure _
  generalize Native.Columns.zerosPortable b (min 4096 (size - a * 4096)) = o
  cases o <;> fixed_walk

private theorem buildHash_fixed (f : Flags) (columns : Array Nat) :
    Fixed f (fun L => ColumnMap.buildHash L columns) := by
  unfold ColumnMap.buildHash
  fixed_walk

private theorem index_fixed (f : Flags) (columns : Array Nat) :
    Fixed f (fun L => ColumnMap.index L columns) := by
  unfold ColumnMap.index
  fixed_walk [buildHash_fixed f columns, zeros_fixed f _ _]
  rename_i r
  obtain ⟨_ | r, _, _⟩ := r <;> fixed_walk

/-- **`ColumnMap.build` is fixed.** Its outcome (the column map, or a hard
cap) depends only on the columns and the flags, and so do its charges. -/
theorem build_fixed (f : Flags) (columns : Array Nat) :
    Fixed f (fun L => ColumnMap.build L columns) := by
  unfold ColumnMap.build
  simp only [Native.Columns.direct_native]
  fixed_walk [index_fixed f columns, buildHash_fixed f columns, zeros_fixed f _ _]

end HexGroebnerTheory.Refines.Settle

/--
info: 'HexGroebnerTheory.Refines.Settle.build_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Settle.build_fixed
