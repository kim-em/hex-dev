/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Stable
public import HexGroebner.Reducer
import all HexGroebner.Runtime
import all HexGroebner.Monomial

/-! Shared tools for the `Stable` lemmas of the reducer-index, support-scratch
and column-map primitives.

* `Stable.and_run` attaches to a stable computation any property of its
  successful runs, such as the correctness lemmas proved for every allowance
  (`Index.find_answer`, `Support.queueSupport_ok`, `Columns.build_ok`).
* `Stable.throw_bind`, `Stable.of_false`: a hard cap followed by anything.
* `Stable.supportStep`: an owned support-scratch operation is stable, its
  rejection being the hard cap `.representation .index`.
* `Scan.forIn_shift`, `Scan.fromZero_bound`: a pure loop keeping its work in its
  state and checking it against a bound is, under a large enough bound, the
  shift by its starting work of a fixed run from zero (`Scan.fromZero`).
* Table reads ignore the cumulative `work` copy that `values` projects out
  (`compare_work`, `sortIds_work`). -/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

namespace Stable

section
@[expose] public section

variable {α : Type} {f : Flags} {P : Workspace → Prop} {Q : α → Workspace → Prop}

/-- Attach to the postcondition a property `R` of every successful run from
a workspace satisfying the precondition. -/
theorem and_run {x : Limits → Computation α} {R : Workspace → α → Workspace → Prop}
    (h : Stable f P x Q)
    (hR : ∀ L s a s', P s → flags L = f → (x L).run s = (.ok a, s') → R s a s') :
    Stable f P x (fun a s' => Q a s' ∧ ∃ s, P s ∧ R s a s') := by
  intro v
  obtain ⟨c, out, h⟩ := h v
  refine ⟨c, out, fun s hv hs L hL hc => ?_⟩
  have h' := h s hv hs L hL hc
  rcases out with e | ⟨a, w⟩
  · exact h'
  · obtain ⟨h1, h2, h3, h4⟩ := h'
    refine ⟨h1, h2, h3, h4, s, hs, hR L s a _ hs hL ?_⟩
    rcases hrun : (x L).run s with ⟨r, s'⟩
    rw [hrun] at h1
    cases h1
    rfl

/-- Nothing is required of a computation that never runs. -/
theorem of_false {x : Limits → Computation α} : Stable f (fun _ => False) x Q :=
  fun _ => ⟨{}, .error (.representation .index), fun _ _ h => h.elim⟩

/-- A hard cap followed by anything is stable. -/
theorem throw_bind {β : Type} {e : ComputeError} (h : Cap e) {g : Limits → β → Computation α} :
    Stable f P (fun L => (MonadExcept.throw e : Computation β) >>= g L) Q :=
  Stable.bind (Q := fun _ _ => False) (Stable.throw h) fun _ => of_false

end
end

/-- An owned support-scratch step: its outcome is a function of the scratch,
and a rejection is the hard cap `.representation .index`. The operation may
read the allowances, as long as it is fixed by the flags. -/
theorem supportStep (op : Limits → ByteArray → Array Nat → Option (ByteArray × Array Nat))
    (op₀ : ByteArray → Array Nat → Option (ByteArray × Array Nat))
    (hop : ∀ L, flags L = f → op L = op₀) :
    Stable f P (fun L => Computation.supportStep (op L)) (fun _ _ => True) := by
  intro v
  refine ⟨{}, match op₀ v.support.bits v.support.queue with
    | some (b, q) => .ok ((), ⟨v.table, ⟨b, q⟩⟩)
    | none => .error (.representation .index), fun s hv _ L hL _ => ?_⟩
  subst hv
  simp only [hop L hL]
  simp only [Computation.supportStep, ExceptT.run, ExceptT.mk]
  split <;> rename_i h <;> simp only [values] at h <;> rw [h]
  · exact ⟨rfl, rfl, ⟨by simp, by simp [packedUsage], by simp, by simp, by simp, by simp⟩, trivial⟩
  · exact ⟨rfl, trivial⟩

end Stable

section
@[expose] public section

/-- Total number of trie edges, a bound on the edges of any one node. -/
def edgeCount (index : ReducerIndex) : Nat := (index.nodes.toList.map fun n => n.edges.size / 8).sum

theorem edges_le_edgeCount (index : ReducerIndex) (node : Nat) :
    (index.nodes[node]!).edges.size / 8 ≤ edgeCount index := by
  by_cases h : node < index.nodes.size
  · rw [getElem!_pos index.nodes node h]
    apply List.le_sum_of_mem
    exact List.mem_map.mpr ⟨_, Array.getElem_mem_toList h, rfl⟩
  · rw [getElem!_neg index.nodes node h]
    exact Nat.zero_le _

end
end

/-- A term-order comparison ignores the table's `work` field. -/
theorem compare_work (t : MonomialTable) (w : Nat) :
    MonomialTable.compare { t with work := w } = MonomialTable.compare t := by
  funext o a b; unfold MonomialTable.compare; rfl

theorem mergeRuns_work (t : MonomialTable) (w : Nat) (order : TermOrder) (src : Array Nat)
    (middle stop : Nat) (dst : Array Nat) (left right out : Nat) :
    MonomialTable.mergeRuns { t with work := w } order src middle stop dst left right out =
      MonomialTable.mergeRuns t order src middle stop dst left right out := by
  fun_induction MonomialTable.mergeRuns t order src middle stop dst left right out <;>
    rw [MonomialTable.mergeRuns] <;> simp_all [compare_work]

/-- Sorting identifiers ignores the table's `work` field. -/
theorem sortIds_work (t : MonomialTable) (w : Nat) (order : TermOrder) (ids : Array Nat) :
    Computation.sortIds { t with work := w } order ids = Computation.sortIds t order ids := by
  simp only [Computation.sortIds, MonomialTable.sortDescending_eq, MonomialTable.sortPortable,
    mergeRuns_work]

/-! The read-only scans (`minimal`, `ReducerIndex.findPortable`) keep their work
in the second component of the loop state `(exit, work, rest)` and compare it
with a bound `M` before each charge. Under a large enough bound, the loop is a
shift by the starting work of a run from zero that does not depend on `M`. -/

namespace Scan

section
@[expose] public section

/-- Add `w` to the work fields of a loop state, the exit value included. -/
def shiftState {ρ σ : Type} (sh : Nat → ρ → ρ) (w : Nat) : Option ρ × Nat × σ → Option ρ × Nat × σ
  | (o, w', st) => (o.map (sh w), w + w', st)

/-- `shiftState` on a loop step. -/
def shiftStep {ρ σ : Type} (sh : Nat → ρ → ρ) (w : Nat) :
    ForInStep (Option ρ × Nat × σ) → ForInStep (Option ρ × Nat × σ)
  | .done r => .done (shiftState sh w r)
  | .yield r => .yield (shiftState sh w r)

/-- The loop run from zero work by `step`, accumulating the work of each
continued step. -/
def fromZero {α ρ σ : Type} (sh : Nat → ρ → ρ) (step : α → Option ρ × Nat × σ → ForInStep (Option ρ × Nat × σ)) :
    List α → σ → Option ρ × Nat × σ
  | [], st => (none, 0, st)
  | x :: xs, st => match step x (none, 0, st) with
    | .done r => r
    | .yield (_, w', st') => shiftState sh w' (fromZero sh step xs st')

theorem shiftState_add {ρ σ : Type} {sh : Nat → ρ → ρ} (hsh : ∀ a b r, sh a (sh b r) = sh (a + b) r)
    (a b : Nat) (r : Option ρ × Nat × σ) : shiftState sh a (shiftState sh b r) = shiftState sh (a + b) r := by
  rcases r with ⟨_ | o, w, st⟩ <;> simp [shiftState, hsh, Nat.add_assoc]

/-- **Shifted loops.** If each step from work `w` under a bound `M ≥ w + c` is
the shift by `w` of a step `step` from zero, which continues with at most `c`
work, then a loop over `xs` from work `w` under `M ≥ w + |xs| * c` is the shift
by `w` of `fromZero`. -/
theorem forIn_shift {α ρ σ : Type} (sh : Nat → ρ → ρ) (hsh : ∀ a b r, sh a (sh b r) = sh (a + b) r)
    (body : α → Option ρ × Nat × σ → Id (ForInStep (Option ρ × Nat × σ)))
    (step : α → Option ρ × Nat × σ → ForInStep (Option ρ × Nat × σ)) (c M : Nat)
    (hstep : ∀ x st w, w + c ≤ M → body x (none, w, st) = shiftStep sh w (step x (none, 0, st)))
    (hyield : ∀ x st r, step x (none, 0, st) = .yield r → r.1 = none ∧ r.2.1 ≤ c) :
    ∀ xs st w, w + xs.length * c ≤ M → forIn xs (none, w, st) body = shiftState sh w (fromZero sh step xs st) := by
  intro xs
  induction xs with
  | nil => intro st w _; rfl
  | cons x xs ih =>
    intro st w hM
    simp only [List.length_cons, Nat.succ_mul] at hM
    rw [List.forIn_cons, hstep x st w (by omega)]
    simp only [fromZero]
    rcases hs : step x (none, 0, st) with r | ⟨o, w', st'⟩
    · rfl
    · obtain ⟨ho, hw⟩ := hyield x st _ hs
      simp only at ho hw
      subst ho
      show forIn xs (none, w + w', st') body = shiftState sh w (shiftState sh w' (fromZero sh step xs st'))
      rw [ih st' (w + w') (by omega), shiftState_add hsh]

/-- Bounds on `fromZero`: a predicate `G n` on exit states that the shifts
transport, holding with slack `c` for every early exit, holds with slack
`|xs| * c` for the run, unless the loop ran to completion within that work. -/
theorem fromZero_bound {α ρ σ : Type} (sh : Nat → ρ → ρ)
    (step : α → Option ρ × Nat × σ → ForInStep (Option ρ × Nat × σ)) (c : Nat)
    (G : Nat → Option ρ × Nat × σ → Prop)
    (hG : ∀ n w r, G n r → G (w + n) (shiftState sh w r)) (hmono : ∀ n n' r, n ≤ n' → G n r → G n' r)
    (hdone : ∀ x st r, step x (none, 0, st) = .done r → G c r)
    (hyield : ∀ x st r, step x (none, 0, st) = .yield r → r.1 = none ∧ r.2.1 ≤ c) :
    ∀ xs st, ((fromZero sh step xs st).1 = none ∧ (fromZero sh step xs st).2.1 ≤ xs.length * c) ∨
      G (xs.length * c) (fromZero sh step xs st) := by
  intro xs
  induction xs with
  | nil => intro st; left; simp [fromZero]
  | cons x xs ih =>
    intro st
    simp only [fromZero, List.length_cons, Nat.succ_mul]
    rcases hs : step x (none, 0, st) with r | ⟨o, w', st'⟩
    · exact .inr (hmono _ _ _ (by omega) (hdone x st r hs))
    · obtain ⟨-, hw⟩ := hyield x st _ hs
      simp only at hw
      rcases ih st' with ⟨h1, h2⟩ | h
      · left
        rcases hq : fromZero sh step xs st' with ⟨o', w'', st''⟩
        rw [hq] at h1 h2
        simp only at h1 h2
        subst h1
        simp only [shiftState, hq, Option.map_none, true_and]
        omega
      · exact .inr (hmono _ _ _ (by omega) (hG _ w' _ h))


/-- Outcome of one step of a reference loop from work `a`: a continued step
keeps no exit value and adds at most `C` work; an exit either keeps no exit
value within that work or has an exit value satisfying `G`. -/
def Bounded {ρ σ : Type} (G : ρ → Prop) (C a : Nat) : ForInStep (Option ρ × Nat × σ) → Prop
  | .yield (o, a', _) => o = none ∧ a ≤ a' ∧ a' ≤ a + C
  | .done (o, a', _) => (o = none → a ≤ a' ∧ a' ≤ a + C) ∧ ∀ p, o = some p → G p

/-- **Shifted loops, relational form.** If every step of `f` from work `d + a`
is the shift by `d` of the step of `g` from work `a`, whenever `a + C ≤ c`,
and the steps of `g` are `Bounded`, then a loop of `f` from `d + a` is the
shift by `d` of the loop of `g` from `a`, provided `a + |xs| * C ≤ c`, and the
loop of `g` exits with a value satisfying `G` or within `|xs| * C` work. -/
theorem forIn_rel {α ρ σ : Type} (sh : Nat → ρ → ρ)
    (f g : α → Option ρ × Nat × σ → Id (ForInStep (Option ρ × Nat × σ))) (C c d : Nat) (G : ρ → Prop)
    (hstep : ∀ x a st, a + C ≤ c →
      f x (none, d + a, st) = shiftStep sh d (g x (none, a, st)) ∧ Bounded G C a (g x (none, a, st))) :
    ∀ (xs : List α) (a : Nat) (st : σ), a + xs.length * C ≤ c →
      forIn (m := Id) xs ((none, d + a, st) : Option ρ × Nat × σ) f =
        shiftState sh d (forIn (m := Id) xs ((none, a, st) : Option ρ × Nat × σ) g) ∧
      ((forIn (m := Id) xs ((none, a, st) : Option ρ × Nat × σ) g).1 = none →
        a ≤ (forIn (m := Id) xs ((none, a, st) : Option ρ × Nat × σ) g).2.1 ∧
        (forIn (m := Id) xs ((none, a, st) : Option ρ × Nat × σ) g).2.1 ≤ a + xs.length * C) ∧
      ∀ p, (forIn (m := Id) xs ((none, a, st) : Option ρ × Nat × σ) g).1 = some p → G p := by
  intro xs
  induction xs with
  | nil => intro a st _; exact ⟨rfl, fun _ => ⟨Nat.le_refl _, by simp; rfl⟩, fun _ h => by cases h⟩
  | cons x xs ih =>
    intro a st hc
    simp only [List.length_cons, Nat.succ_mul] at hc ⊢
    obtain ⟨h1, h2⟩ := hstep x a st (by omega)
    rcases hs : g x (none, a, st) with ⟨o, a', st'⟩ | ⟨o, a', st'⟩ <;> rw [hs] at h1 h2
    · have eg : forIn (m := Id) (x :: xs) ((none, a, st) : Option ρ × Nat × σ) g = (o, a', st') := by
        rw [List.forIn_cons, hs]; rfl
      have ef : forIn (m := Id) (x :: xs) ((none, d + a, st) : Option ρ × Nat × σ) f =
          shiftState sh d (o, a', st') := by
        rw [List.forIn_cons, h1]; rfl
      rw [eg, ef]
      obtain ⟨h3, h4⟩ := h2
      refine ⟨rfl, fun ho => ?_, h4⟩
      have := h3 ho
      simp only
      omega
    · obtain ⟨rfl, h3, h4⟩ := h2
      have eg : forIn (m := Id) (x :: xs) ((none, a, st) : Option ρ × Nat × σ) g =
          forIn (m := Id) xs ((none, a', st') : Option ρ × Nat × σ) g := by
        rw [List.forIn_cons, hs]; rfl
      have ef : forIn (m := Id) (x :: xs) ((none, d + a, st) : Option ρ × Nat × σ) f =
          forIn (m := Id) xs ((none, d + a', st') : Option ρ × Nat × σ) f := by
        rw [List.forIn_cons, h1]; rfl
      rw [eg, ef]
      obtain ⟨e1, e2, e3⟩ := ih a' st' (by omega)
      refine ⟨e1, fun ho => ?_, e3⟩
      have := e2 ho
      omega
/-- `forIn_rel` from zero work, followed by a post-processing `post` that
commutes with the shifts: the loop of `f` from work `d` and its
post-processing is the shift of that of `g` from zero, and the latter
satisfies `Good` when the post-processing of every exit allowed by `forIn_rel`
does. -/
theorem forIn_post {α ρ σ β : Type} (sh : Nat → ρ → ρ)
    (f g : α → Option ρ × Nat × σ → Id (ForInStep (Option ρ × Nat × σ))) (C c d : Nat) (G : ρ → Prop)
    (hstep : ∀ x a st, a + C ≤ c →
      f x (none, d + a, st) = shiftStep sh d (g x (none, a, st)) ∧ Bounded G C a (g x (none, a, st)))
    (xs : List α) (st : σ) (hc : xs.length * C ≤ c) (post : Option ρ × Nat × σ → Id β)
    (shb : Nat → β → β) (Good : β → Prop) (hpost : ∀ r, post (shiftState sh d r) = shb d (post r))
    (hgood : ∀ r, (r.1 = none → r.2.1 ≤ xs.length * C) → (∀ p, r.1 = some p → G p) → Good (post r)) :
    (forIn (m := Id) xs ((none, d, st) : Option ρ × Nat × σ) f >>= post) =
        shb d (forIn (m := Id) xs ((none, 0, st) : Option ρ × Nat × σ) g >>= post) ∧
      Good (forIn (m := Id) xs ((none, 0, st) : Option ρ × Nat × σ) g >>= post) := by
  obtain ⟨h1, h2, h3⟩ := forIn_rel sh f g C c d G hstep xs 0 st (by omega)
  rw [Nat.add_zero] at h1
  show post (forIn (m := Id) xs _ f) = shb d (post (forIn (m := Id) xs _ g)) ∧
    Good (post (forIn (m := Id) xs _ g))
  rw [h1, hpost]
  exact ⟨rfl, hgood _ (fun h => by have := (h2 h).2; omega) h3⟩

end
end

end Scan

/-- One step of a stability proof with trivial postconditions: a combinator for
`pure`, a hard cap, `spend`, `allocate`, `bind`, `if`, a range or array loop,
or a case split. -/
macro "stable_step" : tactic => `(tactic| first
  | with_reducible exact Stable.pure _ (fun _ _ => trivial)
  | exact Stable.throw (by trivial)
  | with_reducible exact Stable.spend _ (fun _ _ => trivial)
  | with_reducible exact Stable.allocate _ (fun _ _ => trivial)
  | with_reducible refine Stable.bind (Q := fun _ _ => True) ?_ (fun _ => ?_)
  | with_reducible refine Stable.ite (fun _ => ?_) (fun _ => ?_)
  | (refine Stable.weaken (P := fun _ => True) ?_ (fun _ _ => trivial) (fun _ _ h => h)
     refine Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True)
       (fun _ _ _ _ => ?_) (fun _ _ _ => trivial))
  | (refine Stable.weaken (P := fun _ => True) ?_ (fun _ _ => trivial) (fun _ _ h => h)
     refine Stable.forIn_array (fun _ _ _ => True) (fun _ _ => True)
       (fun _ _ _ _ _ => ?_) (fun _ _ _ => trivial))
  | split)

end HexGroebnerTheory.Refines.Settle
