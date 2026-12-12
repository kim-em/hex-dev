/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Measure.Reducers
public import HexGroebnerTheory.Refines.Support

@[expose] public section

/-! The closure loop of symbolic preprocessing has enough fuel.

`Closure.Run push fuel q c q' c'` models the loop of
`SymbolicMatrix.prepareWith` over the support queue `q` of arena identifiers
with cursor `c`, run for at most `fuel` iterations and ending at `(q', c')`.
Each iteration stops when the cursor reaches the end of the queue; otherwise it
advances the cursor past `q[c]` and either skips it (a closed initial lead, or
no reducer) or queues the support `s` of its reducer through the de-duplicating
`Support.enqueue`, where `push q[c] s` records what is known about `s`.

`Run.exhausted`: if the identifiers are mapped injectively by `φ` into a finite
set `S` that contains the images of the initial queue and is closed under
`push`, a fuel of at least `S.card` leaves no queued identifier unprocessed, so
the executable's `.exhausted .monomials` check does not fire.
`Run.exhausted_hull` instantiates `S` with the finite closure
`Hull.hull (Reducers.out m G) seed` of the seed monomials, which depends only
on the monomial order, the basis denotations `G` and the seed. -/

namespace HexGroebnerTheory.Refines.Settle.Closure
open Support

/-- Runs of the closure loop of `SymbolicMatrix.prepareWith`. -/
inductive Run (push : ℕ → List ℕ → Prop) : ℕ → List ℕ → ℕ → List ℕ → ℕ → Prop
  /-- The fuel is spent. -/
  | fuel (q : List ℕ) (c : ℕ) : Run push 0 q c q c
  /-- Every queued identifier has been processed. -/
  | done (f : ℕ) (q : List ℕ) (c : ℕ) (h : q.length ≤ c) : Run push (f + 1) q c q c
  /-- The identifier at the cursor is skipped. -/
  | skip {f : ℕ} {q : List ℕ} {c : ℕ} {q' : List ℕ} {c' : ℕ} (h : c < q.length)
      (rest : Run push f q (c + 1) q' c') : Run push (f + 1) q c q' c'
  /-- The support `s` of the reducer of the identifier at the cursor is queued. -/
  | queue {f : ℕ} {q : List ℕ} {c : ℕ} {s q' : List ℕ} {c' : ℕ} (h : c < q.length)
      (hs : push q[c] s) (rest : Run push f (enqueue q s) (c + 1) q' c') :
      Run push (f + 1) q c q' c'

namespace Run
variable {push : ℕ → List ℕ → Prop} {f c c' : ℕ} {q q' : List ℕ}

/-- A run ends with every identifier processed or with its fuel spent. -/
theorem stop (h : Run push f q c q' c') : q'.length ≤ c' ∨ c' = c + f := by
  induction h with
  | fuel => exact .inr rfl
  | done _ _ _ h => exact .inl h
  | skip _ _ ih | queue _ _ _ ih => rcases ih with h | h <;> [exact .inl h; exact .inr (by omega)]

/-- The queue stays duplicate-free. -/
theorem nodup (h : Run push f q c q' c') (hq : q.Nodup) : q'.Nodup := by
  induction h with
  | fuel | done => exact hq
  | skip _ _ ih => exact ih hq
  | queue _ _ _ ih => exact ih (nodup_enqueue _ hq)

/-- Every queued identifier maps into a set that contains the images of the
initial queue and is closed under `push`. -/
theorem mem {β : Type*} {φ : ℕ → β} {S : Set β} (h : Run push f q c q' c')
    (hq : ∀ x ∈ q, φ x ∈ S) (hS : ∀ x s, push x s → φ x ∈ S → ∀ y ∈ s, φ y ∈ S) :
    ∀ x ∈ q', φ x ∈ S := by
  induction h with
  | fuel | done => exact hq
  | skip _ _ ih => exact ih hq
  | @queue _ q c s _ _ hc hs _ ih =>
    refine ih fun x hx => ?_
    rcases mem_enqueue.mp hx with hx | hx
    · exact hq x hx
    · exact hS _ s hs (hq _ (List.getElem_mem hc)) x hx

/-- **Enough fuel.** If the identifiers map injectively into a finite set `S`
that contains the images of the initial duplicate-free queue and is closed
under `push`, a run from cursor `0` with fuel at least `S.card` processes every
queued identifier. -/
theorem exhausted {β : Type*} {φ : ℕ → β} {S : Finset β} (h : Run push f q 0 q' c')
    (hq : q.Nodup) (hqS : ∀ x ∈ q, φ x ∈ S)
    (hS : ∀ x s, push x s → φ x ∈ S → ∀ y ∈ s, φ y ∈ S)
    (hinj : Set.InjOn φ {x | x ∈ q'}) (hf : S.card ≤ f) : q'.length ≤ c' := by
  classical
  rcases h.stop with hl | hc
  · exact hl
  · have hcard : q'.length ≤ S.card := by
      rw [← List.toFinset_card_of_nodup (h.nodup hq), ← Finset.card_image_of_injOn
        (f := φ) (fun x hx y hy => hinj (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy))]
      refine Finset.card_le_card fun b hb => ?_
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      exact h.mem (S := (S : Set β)) hqS hS x (List.mem_toFinset.mp hx)
    omega

open MvPolynomial in
/-- **Enough fuel for symbolic preprocessing.** Let `φ` map identifiers
injectively to exponent vectors, the initial queue map into `seed`, and every
queued reducer support of a column `x` be the support of `X^(φ x - d) · g` for
some `g ∈ G` with leading monomial `d` dividing `φ x`. A run from cursor `0`
with fuel at least the size of the closure `Hull.hull (Reducers.out m G) seed`
processes every queued identifier. -/
theorem exhausted_hull {σ R : Type*} [CommSemiring R] {m : MonomialOrder σ}
    {G : Finset (MvPolynomial σ R)} {seed : Finset (σ →₀ ℕ)} {φ : ℕ → σ →₀ ℕ}
    (h : Run push f q 0 q' c') (hq : q.Nodup) (hqS : ∀ x ∈ q, φ x ∈ seed)
    (hpush : ∀ x s, push x s → ∃ g ∈ G, m.degree g ≤ φ x ∧
      ∀ y ∈ s, φ y ∈ (monomial (φ x - m.degree g) (1 : R) * g).support)
    (hinj : Set.InjOn φ {x | x ∈ q'}) (hf : (Hull.hull (Reducers.out m G) seed).card ≤ f) :
    q'.length ≤ c' := by
  obtain ⟨hseed, hclosed⟩ := Reducers.hull_spec (m := m) G seed
  refine h.exhausted hq (fun x hx => hseed (hqS x hx)) (fun x s hs hx y hy => ?_) hinj hf
  obtain ⟨g, hg, hd, hsup⟩ := hpush x s hs
  exact hclosed _ hx g hg hd (hsup y hy)

end Run

end HexGroebnerTheory.Refines.Settle.Closure
