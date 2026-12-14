/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Signature.Inv
public import HexGroebnerTheory.Signature.Rewrite

@[expose] public section

/-! The cases of the cover argument for a selected J-pair signature
(`PLAN-refines-signature.md` §2.4, D4; SPEC step 3).

Let `(a, b)` be a regular pair of the labelled basis, `a` of larger ratio, with
J-pair signature `T` and LCM `L`, and let `g` be its rewriter: an element of
maximal rank among those whose signature divides `T`. Since `a` is one of them,
`rank g ≥ rank a`, so the multiple of `g` with signature `T` has leading
monomial at most `L`, with equality only at equal ranks (`rewrite_le`).

* **1-singular** (`consumed_cover`): if no element of smaller rank than `g`
  has a leading monomial dividing that of the multiple, the multiple's leading
  monomial is below `L` (equality would make `b`, of smaller rank, a divisor),
  so `g` covers `T` below `L`.
* **New element** (`pivot_cover`): a new element `h` of signature `T` whose
  leading monomial is at most that of the multiple covers `T` below `L`, or has
  leading monomial `L`; then `(h, b)` is a regular pair with signature `T`
  (`jsig_replace`). -/

noncomputable section

namespace HexGroebnerTheory.Refines.Signature
open Hex.Groebner Hex.Groebner.Signature HexGroebnerTheory.Signature Solve
open scoped Solve

variable {context : Context} {r : ℕ} {T : MonomialTable} {f : Fin r → Poly context}
  {lab : ℕ → Label (order context) f} {state : State}

/-- The rewriter's multiple of signature `T` has leading monomial at most `L`. -/
theorem rewriter_le (hT : Coherent T context.variables) (hv : Valid context T f lab state)
    {a b g : ℕ} (ha : a < state.basis.size) (hg : g < state.basis.size)
    (hgd : (lab g).sig ∣ Label.jsig (order context) f (lab a) (lab b))
    (hmax : ∀ x < state.basis.size, (lab x).sig ∣ Label.jsig (order context) f (lab a) (lab b) →
      state.rank[x]! ≤ state.rank[g]!) :
    (order context).toSyn ((Label.jsig (order context) f (lab a) (lab b)).mono - (lab g).sig.mono +
        (order context).degree (lab g).poly) ≤
      (order context).toSyn (Label.lcm (order context) f (lab a) (lab b)) := by
  refine rewrite_le hgd fun hlt => ?_
  have := (hv.rank_lt hT hg ha).mpr hlt
  have := hmax a ha (dvd_jsig _ _)
  omega

/-- **The 1-singular case.** -/
theorem consumed_cover (hT : Coherent T context.variables) (hv : Valid context T f lab state)
    {a b g : ℕ} (ha : a < state.basis.size) (hb : b < state.basis.size) (hg : g < state.basis.size)
    (hr : Label.RatioLt (order context) f (lab b) (lab a))
    (hgd : (lab g).sig ∣ Label.jsig (order context) f (lab a) (lab b))
    (hmax : ∀ x < state.basis.size, (lab x).sig ∣ Label.jsig (order context) f (lab a) (lab b) →
      state.rank[x]! ≤ state.rank[g]!)
    (hcons : ∀ d < state.basis.size, (order context).degree (lab d).poly ≤
      (Label.jsig (order context) f (lab a) (lab b)).mono - (lab g).sig.mono +
        (order context).degree (lab g).poly → state.rank[g]! ≤ state.rank[d]!) :
    Covered (order context) f (labels context f lab state.basis.size)
      (Label.jsig (order context) f (lab a) (lab b)) (Label.lcm (order context) f (lab a) (lab b)) := by
  refine ⟨lab g, ⟨g, hg, rfl⟩, hgd, ?_⟩
  rcases (rewriter_le hT hv ha hg hgd hmax).lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  have he := (order context).toSyn.injective heq
  have hrank : state.rank[g]! = state.rank[a]! :=
    (hv.rank_eq hT hg ha).mpr ((rewrite_eq hgd).mp he)
  have hba := (hv.rank_lt hT hb ha).mpr hr
  have := hcons b hb (by rw [he]; exact le_lcm_right _ _)
  omega

/-- **A new element of signature `T`.** -/
theorem pivot_cover (hT : Coherent T context.variables) (hv : Valid context T f lab state)
    {G : Set (Label (order context) f)} {a b g : ℕ} (ha : a < state.basis.size)
    (hg : g < state.basis.size) (hr : Label.RatioLt (order context) f (lab b) (lab a))
    (hgd : (lab g).sig ∣ Label.jsig (order context) f (lab a) (lab b))
    (hmax : ∀ x < state.basis.size, (lab x).sig ∣ Label.jsig (order context) f (lab a) (lab b) →
      state.rank[x]! ≤ state.rank[g]!)
    {h : Label (order context) f} (hG : h ∈ G)
    (hs : h.sig = Label.jsig (order context) f (lab a) (lab b))
    (hle : (order context).toSyn ((order context).degree h.poly) ≤
      (order context).toSyn ((Label.jsig (order context) f (lab a) (lab b)).mono - (lab g).sig.mono +
        (order context).degree (lab g).poly)) :
    Covered (order context) f G (Label.jsig (order context) f (lab a) (lab b))
        (Label.lcm (order context) f (lab a) (lab b)) ∨
      (Label.RatioLt (order context) f (lab b) h ∧
        Label.jsig (order context) f h (lab b) = Label.jsig (order context) f (lab a) (lab b)) := by
  rcases (hle.trans (rewriter_le hT hv ha hg hgd hmax)).lt_or_eq with hlt | heq
  · refine .inl ⟨h, hG, hs ▸ Term.dvd_refl _, ?_⟩
    rw [hs, tsub_self, zero_add]
    exact hlt
  · obtain ⟨h1, h2, -⟩ := jsig_replace hr hs ((order context).toSyn.injective heq)
    exact .inr ⟨h1, h2⟩

end HexGroebnerTheory.Refines.Signature
