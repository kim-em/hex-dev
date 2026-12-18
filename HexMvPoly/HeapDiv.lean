/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvPoly.Heap
public import HexMvPoly.Query
public import HexMvPoly.Ring

@[expose] public section
set_option backward.proofsInPublic true

/-!
The running remainder of heap division (Monagan and Pearce, *Polynomial
division using dynamic arrays, heaps, and packed exponent vectors*, 2007,
as in FLINT's `fmpz_mpoly_divides_monagan_pearce`).

Dividing `f` by `g` with quotient terms `q₀ > q₁ > … > q_{k-1}` found so far,
the running remainder is `f - (q₀ + ⋯ + q_{k-1}) · g`, less, in division with
remainder, the terms `s` already moved to the output remainder. Its terms above the
current leading monomial are cancelled, and the cancelled leading products
`qᵢ · lt(g)` are never formed. What remains is the unread tail of `f` minus,
for each non-leading divisor term `g_j` (a *row*), the products `qᵢ · g_j`
not yet read. A row's products decrease with `i`, so a max-heap holding the
next unread product of each row yields the remainder's terms in decreasing
order. The heap holds at most one entry per non-leading row. A row whose next
product needs a quotient term not yet found has no entry: it waits in a
suspended list and is reinserted when that term arrives.

`nextLead` reads products and dividend terms until it finds a monomial whose
summed coefficient is nonzero: the leading term of the running remainder, which
it removes from the state. `nextLead_spec` states this against `remainder`, the
unread dividend terms minus the `pending` products of the heap. Division with
remainder moves a term the divisor cannot cancel to its output after reading
it, so there the state stands for the running dividend with those terms
removed. The division loops are proved equal to their reference forms by
tracking `remainder` alongside the reference loop's remainder.
-/

namespace Hex.MvPoly

universe u

namespace HeapDiv

variable {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

/-- A row's next unread product `qs[idx] · g[row]`, keyed by its monomial. -/
structure Entry (n : Nat) where
  key : Mono n
  row : Nat
  idx : Nat

variable (cmp) in
/-- Heap order on entries: by key. -/
def Entry.le (a b : Entry n) : Bool := (cmp a.key b.key).isLE

section Exec

variable [Lean.Grind.CommRing R]

/-- Default term for out-of-range reads, which the invariants exclude. -/
def zeroTerm : Mono n × R := (Mono.zero, 0)

/-- The `j`-th term of `g` in increasing order. -/
@[inline] def gTerm (g : MvPoly n R cmp) (j : Nat) : Mono n × R :=
  g.terms[j]?.getD zeroTerm

/-- The `i`-th quotient term found. -/
@[inline] def qTerm (qs : Array (Mono n × R)) (i : Nat) : Mono n × R :=
  qs[i]?.getD zeroTerm

/-- Subtract the product read from a popped entry and move its row on to the
next quotient term, or suspend the row when that term is not yet found. -/
def advance (qs : Array (Mono n × R)) (g : MvPoly n R cmp) (e : Entry n)
    (c : R) (H : Heap (Entry n)) (susp : List Nat) :
    R × Heap (Entry n) × List Nat :=
  let gj := gTerm g e.row
  let c' := c - (qTerm qs e.idx).2 * gj.2
  if e.idx + 1 < qs.size then
    (c', H.insert (Entry.le cmp)
      ⟨Mono.mul (qTerm qs (e.idx + 1)).1 gj.1, e.row, e.idx + 1⟩, susp)
  else (c', H, e.row :: susp)

/-- Products still to be read from a list of entries, counting each entry
once more. -/
def weightList (k : Nat) (l : List (Entry n)) : Nat :=
  (l.map fun e => k - e.idx + 1).sum

/-- Products still to be read from the heap, counting each entry once more. -/
def weight (k : Nat) (H : Heap (Entry n)) : Nat := weightList k H.toList

theorem weight_perm {k : Nat} {H : Heap (Entry n)} {l : List (Entry n)}
    (h : H.toList.Perm l) : weight k H = weightList k l := by
  unfold weight weightList
  exact (h.map _).sum_nat

theorem toList_pop? {le : Entry n → Entry n → Bool} {H H' : Heap (Entry n)}
    {e : Entry n} (hp : H.pop? le = some (e, H')) :
    H.toList.Perm (e :: H'.toList) := by
  cases H with
  | leaf => simp [Heap.pop?] at hp
  | node r x a b =>
      simp only [Heap.pop?, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact List.Perm.cons _ (Heap.toList_merge _ a b).symm

theorem weight_pop? {le : Entry n → Entry n → Bool} {k : Nat}
    {H H' : Heap (Entry n)} {e : Entry n} (hp : H.pop? le = some (e, H')) :
    weight k H = weight k H' + (k - e.idx + 1) := by
  rw [weight_perm (toList_pop? hp)]
  simp only [weight, weightList, List.map_cons, List.sum_cons]
  omega

theorem weight_advance (qs : Array (Mono n × R)) (g : MvPoly n R cmp)
    (e : Entry n) (c : R) (H : Heap (Entry n)) (susp : List Nat) :
    weight qs.size (advance qs g e c H susp).2.1 <
      weight qs.size H + (qs.size - e.idx + 1) := by
  unfold advance
  split
  · simp only
    rw [weight_perm (Heap.toList_insert _ _ _)]
    simp only [weight, weightList, List.map_cons, List.sum_cons]
    omega
  · simp only
    omega

/-- Pop every entry whose key is `M`, subtracting its product from `c`. The
root is inspected before popping, so a heap with no entry at `M` is returned
unchanged. -/
def collect (qs : Array (Mono n × R)) (g : MvPoly n R cmp) (M : Mono n)
    (c : R) (H : Heap (Entry n)) (susp : List Nat) :
    R × Heap (Entry n) × List Nat :=
  match H.peek? with
  | none => (c, H, susp)
  | some e =>
      if cmp e.key M = .eq then
        match _hp : H.pop? (Entry.le cmp) with
        | none => (c, H, susp)
        | some (e', H') =>
            let s := advance qs g e' c H' susp
            collect qs g M s.1 s.2.1 s.2.2
      else (c, H, susp)
termination_by weight qs.size H
decreasing_by
  have := weight_pop? (k := qs.size) _hp
  have := weight_advance qs g e' c H' susp
  omega

theorem weight_collect (qs : Array (Mono n × R)) (g : MvPoly n R cmp)
    (M : Mono n) (c : R) (H : Heap (Entry n)) (susp : List Nat) :
    weight qs.size (collect qs g M c H susp).2.1 ≤ weight qs.size H := by
  unfold collect
  split
  · exact Nat.le_refl _
  · split
    · split
      · exact Nat.le_refl _
      · rename_i e' H' hp
        have h₁ := weight_pop? (k := qs.size) hp
        have h₂ := weight_advance qs g e' c H' susp
        have ih := weight_collect qs g M (advance qs g e' c H' susp).1
          (advance qs g e' c H' susp).2.1 (advance qs g e' c H' susp).2.2
        simp only
        omega
    · exact Nat.le_refl _
termination_by weight qs.size H
decreasing_by all_goals (simp_wf; omega)

/-- The next dividend term, if any is left. -/
@[inline] def fHead (f : MvPoly n R cmp) (fi : Nat) : Option (Mono n × R) :=
  if 0 < fi then f.terms[fi - 1]? else none

/-- Read the heap's top product as the first contribution at its monomial. -/
def popTop (qs : Array (Mono n × R)) (g : MvPoly n R cmp) (fi : Nat)
    (H : Heap (Entry n)) (susp : List Nat) :
    Option (Mono n × R × Nat × Heap (Entry n) × List Nat) :=
  match H.pop? (Entry.le cmp) with
  | none => none
  | some (e, H') =>
      let s := advance qs g e 0 H' susp
      some (e.key, s.1, fi, s.2.1, s.2.2)

/-- The largest unread monomial, its first contribution, and the state after
reading it. A dividend term is read before products at the same monomial. -/
def first (qs : Array (Mono n × R)) (g f : MvPoly n R cmp) (fi : Nat)
    (H : Heap (Entry n)) (susp : List Nat) :
    Option (Mono n × R × Nat × Heap (Entry n) × List Nat) :=
  match fHead f fi, H.peek? with
  | none, none => none
  | some t, none => some (t.1, t.2, fi - 1, H, susp)
  | some t, some e =>
      if (cmp e.key t.1).isLE then some (t.1, t.2, fi - 1, H, susp)
      else popTop qs g fi H susp
  | none, some _ => popTop qs g fi H susp

theorem fHead_pos {f : MvPoly n R cmp} {fi : Nat} {t : Mono n × R}
    (h : fHead f fi = some t) : 0 < fi := by
  unfold fHead at h
  split at h
  · assumption
  · simp at h

theorem first_measure {qs : Array (Mono n × R)} {g f : MvPoly n R cmp}
    {fi : Nat} {H : Heap (Entry n)} {susp : List Nat} {M : Mono n} {c : R}
    {fi' : Nat} {H' : Heap (Entry n)} {susp' : List Nat}
    (h : first qs g f fi H susp = some (M, c, fi', H', susp')) :
    fi' + weight qs.size H' < fi + weight qs.size H := by
  have hpop : popTop qs g fi H susp = some (M, c, fi', H', susp') →
      fi' + weight qs.size H' < fi + weight qs.size H := by
    intro hp
    unfold popTop at hp
    split at hp
    · simp at hp
    · rename_i e H₁ hpop
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨-, -, rfl, rfl, -⟩ := hp
      have := weight_pop? (k := qs.size) hpop
      have := weight_advance qs g e 0 H₁ susp
      omega
  unfold first at h
  split at h
  · simp at h
  · rename_i t hf _
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl, rfl, -⟩ := h
    have := fHead_pos hf
    omega
  · rename_i t e hf _
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl, rfl, -⟩ := h
      have := fHead_pos hf
      omega
    · exact hpop h
  · exact hpop h

/-- Read until the running remainder's leading term is found, returning it
(`none` when the remainder is zero) and the state with it removed. -/
def nextLead [DecidableEq R] (qs : Array (Mono n × R)) (g f : MvPoly n R cmp) (fi : Nat)
    (H : Heap (Entry n)) (susp : List Nat) :
    Option (Mono n × R) × Nat × Heap (Entry n) × List Nat :=
  match _h : first qs g f fi H susp with
  | none => (none, fi, H, susp)
  | some (M, c₀, fi₁, H₁, s₁) =>
      let s := collect qs g M c₀ H₁ s₁
      if s.1 = 0 then nextLead qs g f fi₁ s.2.1 s.2.2
      else (some (M, s.1), fi₁, s.2.1, s.2.2)
termination_by fi + weight qs.size H
decreasing_by
  have := first_measure _h
  have := weight_collect qs g M c₀ H₁ s₁
  omega

section Ticked

universe v

variable {m : Type u → Type v} [Monad m]

/-- `nextLead` in a monad, running `tick` before reading each monomial, so a run
of monomials whose contributions cancel is polled at every monomial. -/
def nextLeadM [DecidableEq R] (tick : m PUnit) (qs : Array (Mono n × R)) (g f : MvPoly n R cmp)
    (fi : Nat) (H : Heap (Entry n)) (susp : List Nat) :
    m (Option (Mono n × R) × Nat × Heap (Entry n) × List Nat) := do
  tick
  match _h : first qs g f fi H susp with
  | none => pure (none, fi, H, susp)
  | some (M, c₀, fi₁, H₁, s₁) =>
      let s := collect qs g M c₀ H₁ s₁
      if s.1 = 0 then nextLeadM tick qs g f fi₁ s.2.1 s.2.2
      else pure (some (M, s.1), fi₁, s.2.1, s.2.2)
termination_by fi + weight qs.size H
decreasing_by
  have := first_measure _h
  have := weight_collect qs g M c₀ H₁ s₁
  omega

theorem nextLeadM_id [DecidableEq R] (qs : Array (Mono n × R)) (g f : MvPoly n R cmp)
    (fi : Nat) (H : Heap (Entry n)) (susp : List Nat) :
    Id.run (nextLeadM (pure PUnit.unit) qs g f fi H susp) = nextLead qs g f fi H susp := by
  fun_induction nextLead qs g f fi H susp <;> rw [nextLeadM] <;> simp only [pure_bind] <;>
    split <;> simp_all (config := { zetaDelta := true })

end Ticked

/-- Resume every suspended row at the newest quotient term `qs[k]`. -/
def resume (qs : Array (Mono n × R)) (g : MvPoly n R cmp) (k : Nat)
    (susp : List Nat) (H : Heap (Entry n)) : Heap (Entry n) :=
  susp.foldl (fun H j =>
    H.insert (Entry.le cmp) ⟨Mono.mul (qTerm qs k).1 (gTerm g j).1, j, k⟩) H

end Exec

end HeapDiv

section Poly

variable {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
variable [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]

theorem foldl_addMonomial (l : List (Mono n × R)) (p : MvPoly n R cmp) :
    l.foldl (fun p t => addMonomial p t.1 t.2) p = p + ofTerms l := by
  induction l generalizing p with
  | nil => exact (add_zero p).symm
  | cons t l ih =>
      simp only [List.foldl_cons]
      rw [ih]
      conv => rhs; rw [ofTerms, List.foldl_cons, ih]
      rw [addMonomial_eq, addMonomial_eq, zero_add, add_assoc]

theorem ofTerms_nil : (ofTerms [] : MvPoly n R cmp) = 0 := rfl

theorem ofTerms_cons (t : Mono n × R) (l : List (Mono n × R)) :
    (ofTerms (t :: l) : MvPoly n R cmp) = monomial t.1 t.2 + ofTerms l := by
  rw [ofTerms, List.foldl_cons, foldl_addMonomial, addMonomial_eq, zero_add]

theorem ofTerms_append (l₁ l₂ : List (Mono n × R)) :
    (ofTerms (l₁ ++ l₂) : MvPoly n R cmp) = ofTerms l₁ + ofTerms l₂ := by
  rw [ofTerms, List.foldl_append, foldl_addMonomial]
  rfl

theorem monomial_zero (m : Mono n) : (monomial m 0 : MvPoly n R cmp) = 0 := by
  apply ext; intro k; rw [coeff_monomial, coeff_zero]; split <;> rfl

theorem monomial_add (m : Mono n) (a b : R) :
    (monomial m a : MvPoly n R cmp) + monomial m b = monomial m (a + b) := by
  apply ext; intro k
  rw [coeff_add, coeff_monomial, coeff_monomial, coeff_monomial]
  split
  · rfl
  · exact Lean.Grind.Semiring.add_zero 0

theorem monomial_sub (m : Mono n) (a b : R) :
    (monomial m (a - b) : MvPoly n R cmp) = monomial m a - monomial m b := by
  apply ext; intro k
  rw [coeff_sub, coeff_monomial, coeff_monomial, coeff_monomial]
  split
  · rfl
  · exact (Lean.Grind.AddCommGroup.sub_self 0).symm

theorem mem_monomials_of_add {p q : MvPoly n R cmp} {m : Mono n}
    (h : m ∈ (p + q).monomials) : m ∈ p.monomials ∨ m ∈ q.monomials := by
  rw [mem_monomials_iff, coeff_add] at h
  rw [mem_monomials_iff, mem_monomials_iff]
  by_cases hp : coeff m p = 0
  · right; intro hq; rw [hp, hq] at h; exact h (Lean.Grind.Semiring.add_zero 0)
  · left; exact hp

theorem mem_monomials_of_sub {p q : MvPoly n R cmp} {m : Mono n}
    (h : m ∈ (p - q).monomials) : m ∈ p.monomials ∨ m ∈ q.monomials := by
  rw [mem_monomials_iff, coeff_sub] at h
  rw [mem_monomials_iff, mem_monomials_iff]
  by_cases hp : coeff m p = 0
  · right; intro hq; rw [hp, hq] at h; exact h (Lean.Grind.AddCommGroup.sub_self 0)
  · left; exact hp

theorem mem_monomials_monomial {a m : Mono n} {c : R}
    (h : m ∈ (monomial a c : MvPoly n R cmp).monomials) : m = a := by
  rw [mem_monomials_iff, coeff_monomial] at h
  by_cases hm : m = a
  · exact hm
  · rw [ite_eq_right hm] at h; exact absurd rfl h

theorem mem_monomials_ofTerms {l : List (Mono n × R)} {m : Mono n}
    (h : m ∈ (ofTerms l : MvPoly n R cmp).monomials) : ∃ t ∈ l, t.1 = m := by
  induction l with
  | nil => rw [ofTerms_nil] at h; simp at h
  | cons t l ih =>
      rw [ofTerms_cons] at h
      rcases mem_monomials_of_add h with h | h
      · exact ⟨t, List.mem_cons_self, (mem_monomials_monomial h).symm⟩
      · obtain ⟨u, hu, rfl⟩ := ih h
        exact ⟨u, List.mem_cons_of_mem _ hu, rfl⟩

theorem mem_monomials_mul_monomial {p : MvPoly n R cmp} {a m : Mono n} {c : R}
    (h : m ∈ (p * monomial a c).monomials) :
    ∃ b ∈ p.monomials, m = Mono.mul b a := by
  obtain ⟨b, hb, a', ha', rfl⟩ := exists_mul_of_mem h
  rw [mem_monomials_monomial ha']
  exact ⟨b, hb, rfl⟩

variable [IsMonomialOrder cmp]

omit [DecidableEq R] [BEq R] [LawfulBEq R] [IsMonomialOrder cmp] in
theorem coeff_eq_zero_of_lt {p : MvPoly n R cmp} {M : Mono n}
    (h : ∀ m ∈ p.monomials, cmp m M = .lt) : coeff M p = 0 := by
  apply coeff_eq_zero_of_not_mem
  intro hM
  have := h M hM
  rw [Std.ReflCmp.compare_self (cmp := cmp)] at this
  contradiction

/-- A term above every other monomial of a polynomial is its leading term. -/
theorem leadingTerm_add_monomial {W : MvPoly n R cmp} {M : Mono n} {c : R}
    (hW : ∀ m ∈ W.monomials, cmp m M = .lt) (hc : c ≠ 0) :
    (W + monomial M c).leadingTerm = some (M, c) := by
  have hcoeff : coeff M (W + monomial M c) = c := by
    rw [coeff_add, coeff_eq_zero_of_lt hW, coeff_monomial, ite_eq_left rfl]
    exact Lean.Grind.AddCommMonoid.zero_add c
  apply (leadingTerm_eq_some_iff _ M c).mpr
  constructor
  · unfold coeff at hcoeff
    cases h : coeff? M (W + monomial M c) with
    | none => rw [h] at hcoeff; exact absurd hcoeff.symm hc
    | some d => rw [h] at hcoeff; rw [← hcoeff]; rfl
  · intro k hk
    rcases mem_monomials_of_add hk with hk | hk
    · rw [hW k hk]; rfl
    · rw [mem_monomials_monomial hk, Std.ReflCmp.compare_self (cmp := cmp)]; rfl

end Poly

namespace HeapDiv

variable {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

section Spec

variable [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]

/-- The unread dividend terms `f[0], …, f[fi-1]`. -/
def fPoly (f : MvPoly n R cmp) (fi : Nat) : MvPoly n R cmp :=
  ofTerms (f.termsList.take fi)

/-- The quotient terms from `qs[i]` on. -/
def qTail (qs : Array (Mono n × R)) (i : Nat) : MvPoly n R cmp :=
  ofTerms (qs.toList.drop i)

/-- The unread products of an entry's row. -/
def rowPoly (qs : Array (Mono n × R)) (g : MvPoly n R cmp) (e : Entry n) :
    MvPoly n R cmp :=
  qTail qs e.idx * monomial (gTerm g e.row).1 (gTerm g e.row).2

/-- The unread products of a list of entries. -/
def pending (qs : Array (Mono n × R)) (g : MvPoly n R cmp) (l : List (Entry n)) :
    MvPoly n R cmp :=
  l.foldr (fun e p => rowPoly qs g e + p) 0

/-- The running remainder a state stands for. -/
def remainder (qs : Array (Mono n × R)) (g f : MvPoly n R cmp) (fi : Nat)
    (H : Heap (Entry n)) : MvPoly n R cmp :=
  fPoly f fi - pending qs g H.toList

theorem pending_perm {qs : Array (Mono n × R)} {g : MvPoly n R cmp}
    {l₁ l₂ : List (Entry n)} (h : l₁.Perm l₂) : pending qs g l₁ = pending qs g l₂ := by
  unfold pending
  apply h.foldr_eq'
  intro x _ y _ z
  rw [← add_assoc, add_comm (rowPoly qs g y), add_assoc]

theorem pending_nil (qs : Array (Mono n × R)) (g : MvPoly n R cmp) :
    pending qs g [] = 0 := rfl

theorem pending_cons (qs : Array (Mono n × R)) (g : MvPoly n R cmp) (e : Entry n)
    (l : List (Entry n)) : pending qs g (e :: l) = rowPoly qs g e + pending qs g l := rfl

theorem pending_append (qs : Array (Mono n × R)) (g : MvPoly n R cmp)
    (l₁ l₂ : List (Entry n)) : pending qs g (l₁ ++ l₂) = pending qs g l₁ + pending qs g l₂ := by
  induction l₁ with
  | nil => exact (zero_add _).symm
  | cons e l ih => rw [List.cons_append, pending_cons, pending_cons, ih, add_assoc]

theorem qTail_eq_cons {qs : Array (Mono n × R)} {i : Nat} (h : i < qs.size) :
    (qTail qs i : MvPoly n R cmp) =
      monomial (qTerm qs i).1 (qTerm qs i).2 + qTail qs (i + 1) := by
  unfold qTail qTerm
  rw [List.drop_eq_getElem_cons (by simpa using h), ofTerms_cons]
  simp [Array.getElem?_eq_getElem h]

theorem qTail_size (qs : Array (Mono n × R)) :
    (qTail qs qs.size : MvPoly n R cmp) = 0 := by
  unfold qTail
  rw [show qs.size = qs.toList.length by simp, List.drop_length]
  rfl

theorem rowPoly_eq {qs : Array (Mono n × R)} {g : MvPoly n R cmp} {e : Entry n}
    (h : e.idx < qs.size) :
    rowPoly qs g e =
      monomial (Mono.mul (qTerm qs e.idx).1 (gTerm g e.row).1)
          ((qTerm qs e.idx).2 * (gTerm g e.row).2) +
        rowPoly qs g { e with idx := e.idx + 1 } := by
  unfold rowPoly
  rw [qTail_eq_cons h, add_mul, monomial_mul_monomial]

theorem rowPoly_last {qs : Array (Mono n × R)} {g : MvPoly n R cmp} {e : Entry n}
    (h : e.idx + 1 = qs.size) :
    rowPoly qs g { e with idx := e.idx + 1 } = 0 := by
  unfold rowPoly
  simp only
  rw [h, qTail_size, zero_mul]

theorem fPoly_zero (f : MvPoly n R cmp) : fPoly f 0 = 0 := by
  simp only [fPoly, List.take_zero]; rfl

theorem fPoly_eq {f : MvPoly n R cmp} {fi : Nat} {t : Mono n × R}
    (h : fHead f fi = some t) :
    fPoly f fi = fPoly f (fi - 1) + monomial t.1 t.2 := by
  have hpos := fHead_pos h
  unfold fHead at h
  rw [ite_eq_left hpos] at h
  have hlt : fi - 1 < f.termsList.length := by
    have := (Array.getElem?_eq_some_iff.mp h).1
    simpa [termsList] using this
  have ht : f.termsList[fi - 1] = t := by
    have := (Array.getElem?_eq_some_iff.mp h).2
    simpa [termsList] using this
  unfold fPoly
  conv => lhs; rw [show fi = fi - 1 + 1 by omega]
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, ht, Option.toList_some,
    ofTerms_append, ofTerms_cons, ofTerms_nil, add_zero]

/-- The structural invariant of a heap-division state. -/
structure WF (qs : Array (Mono n × R)) (g : MvPoly n R cmp) (H : Heap (Entry n))
    (susp : List Nat) : Prop where
  ordered : H.Ordered (Entry.le cmp)
  entry : ∀ e ∈ H.toList, e.idx < qs.size ∧
    e.key = Mono.mul (qTerm qs e.idx).1 (gTerm g e.row).1
  rows : (H.toList.map Entry.row ++ susp).Perm (List.range (g.terms.size - 1))
  desc : qs.toList.Pairwise fun a b => cmp b.1 a.1 = .lt

omit [Std.LawfulEqCmp cmp] in
theorem le_total (a b : Entry n) :
    Entry.le cmp a b = false → Entry.le cmp b a = true := by
  unfold Entry.le
  intro h
  cases hab : cmp a.key b.key with
  | lt => rw [hab] at h; contradiction
  | eq => rw [hab] at h; contradiction
  | gt => rw [Std.OrientedCmp.gt_iff_lt.mp hab]; rfl

omit [Std.LawfulEqCmp cmp] in
theorem le_trans (a b c : Entry n) :
    Entry.le cmp a b = true → Entry.le cmp b c = true → Entry.le cmp a c = true := by
  unfold Entry.le
  exact Std.TransCmp.isLE_trans

omit [Std.TransCmp cmp] in
theorem le_refl (a : Entry n) : Entry.le cmp a a = true := by
  unfold Entry.le
  rw [Std.ReflCmp.compare_self (cmp := cmp)]; rfl

variable [IsMonomialOrder cmp]

omit [DecidableEq R] [BEq R] [LawfulBEq R] in
omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [IsMonomialOrder cmp] in
theorem qTerm_lt {qs : Array (Mono n × R)}
    (hdesc : qs.toList.Pairwise fun a b => cmp b.1 a.1 = .lt) {i j : Nat}
    (hij : i < j) (hj : j < qs.size) :
    cmp (qTerm qs j).1 (qTerm qs i).1 = .lt := by
  unfold qTerm
  rw [Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem (by omega)]
  have := List.pairwise_iff_getElem.mp hdesc i j (by simpa using (by omega : i < qs.size))
    (by simpa using hj) hij
  simpa using this

/-- Every unread product of an entry lies at or below its key. -/
theorem rowPoly_le {qs : Array (Mono n × R)} {g : MvPoly n R cmp} {e : Entry n}
    (hdesc : qs.toList.Pairwise fun a b => cmp b.1 a.1 = .lt)
    (he : e.idx < qs.size ∧ e.key = Mono.mul (qTerm qs e.idx).1 (gTerm g e.row).1)
    {m : Mono n} (hm : m ∈ (rowPoly qs g e).monomials) : (cmp m e.key).isLE := by
  obtain ⟨b, hb, rfl⟩ := mem_monomials_mul_monomial hm
  obtain ⟨t, ht, rfl⟩ := mem_monomials_ofTerms hb
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  rw [List.getElem_drop] at *
  rw [he.2, ← IsMonomialOrder.mul_mono (cmp := cmp)]
  have hjs : e.idx + j < qs.size := by simp at hj; omega
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simp only [Nat.add_zero, qTerm, Array.getElem?_eq_getElem he.1, Option.getD_some]
    rw [show qs.toList[e.idx] = qs[e.idx] by simp, Std.ReflCmp.compare_self (cmp := cmp)]; rfl
  · have := qTerm_lt hdesc (by omega : e.idx < e.idx + j) hjs
    unfold qTerm at this
    rw [Array.getElem?_eq_getElem hjs, Array.getElem?_eq_getElem he.1] at this
    simp only [Option.getD_some] at this
    have hq : qTerm qs e.idx = qs[e.idx] := by
      simp [qTerm, Array.getElem?_eq_getElem he.1]
    rw [show qs.toList[e.idx + j] = qs[e.idx + j] by simp, hq, this]; rfl

theorem pending_le {qs : Array (Mono n × R)} {g : MvPoly n R cmp} {l : List (Entry n)}
    (hdesc : qs.toList.Pairwise fun a b => cmp b.1 a.1 = .lt)
    (hl : ∀ e ∈ l, e.idx < qs.size ∧
      e.key = Mono.mul (qTerm qs e.idx).1 (gTerm g e.row).1)
    {m : Mono n} (hm : m ∈ (pending qs g l).monomials) :
    ∃ e ∈ l, (cmp m e.key).isLE := by
  induction l with
  | nil => rw [pending_nil] at hm; simp at hm
  | cons e l ih =>
      rw [pending_cons] at hm
      rcases mem_monomials_of_add hm with hm | hm
      · exact ⟨e, List.mem_cons_self, rowPoly_le hdesc (hl e List.mem_cons_self) hm⟩
      · obtain ⟨e', he', h⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hm
        exact ⟨e', List.mem_cons_of_mem _ he', h⟩

/-- Products below a bound on every key lie below it. -/
theorem pending_lt {qs : Array (Mono n × R)} {g : MvPoly n R cmp} {l : List (Entry n)}
    (hdesc : qs.toList.Pairwise fun a b => cmp b.1 a.1 = .lt)
    (hl : ∀ e ∈ l, e.idx < qs.size ∧
      e.key = Mono.mul (qTerm qs e.idx).1 (gTerm g e.row).1)
    {M : Mono n} (hkeys : ∀ e ∈ l, cmp e.key M = .lt) :
    ∀ m ∈ (pending qs g l).monomials, cmp m M = .lt := by
  intro m hm
  obtain ⟨e, he, hle⟩ := pending_le hdesc hl hm
  exact Std.TransCmp.lt_of_isLE_of_lt hle (hkeys e he)

omit [IsMonomialOrder cmp] in
/-- The dividend terms below the next one. -/
theorem fPoly_lt {f : MvPoly n R cmp} {fi : Nat} {t : Mono n × R}
    (h : fHead f fi = some t) : ∀ m ∈ (fPoly f (fi - 1)).monomials, cmp m t.1 = .lt := by
  have hpos := fHead_pos h
  unfold fHead at h
  rw [ite_eq_left hpos] at h
  obtain ⟨hlt, ht⟩ := Array.getElem?_eq_some_iff.mp h
  intro m hm
  obtain ⟨u, hu, rfl⟩ := mem_monomials_ofTerms hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  rw [List.getElem_take]
  have hj' : j < fi - 1 := by simp at hj; omega
  have hs := List.pairwise_iff_getElem.mp f.sorted j (fi - 1) (by simp; omega)
    (by simpa using hlt) hj'
  rw [← ht]
  simpa [termsList] using hs

omit [IsMonomialOrder cmp] in
theorem fPoly_le {f : MvPoly n R cmp} {fi : Nat} {t : Mono n × R}
    (h : fHead f fi = some t) : ∀ m ∈ (fPoly f fi).monomials, (cmp m t.1).isLE := by
  intro m hm
  rw [fPoly_eq h] at hm
  rcases mem_monomials_of_add hm with hm | hm
  · rw [fPoly_lt h m hm]; rfl
  · rw [mem_monomials_monomial hm, Std.ReflCmp.compare_self (cmp := cmp)]; rfl

theorem advance_spec {qs : Array (Mono n × R)} {g : MvPoly n R cmp}
    {H H' : Heap (Entry n)} {susp : List Nat} {e : Entry n} (c : R)
    (hwf : WF qs g H susp) (hp : H.pop? (Entry.le cmp) = some (e, H')) :
    WF qs g (advance qs g e c H' susp).2.1 (advance qs g e c H' susp).2.2 ∧
      (advance qs g e c H' susp).1 = c - (qTerm qs e.idx).2 * (gTerm g e.row).2 ∧
      pending qs g H.toList =
        monomial e.key ((qTerm qs e.idx).2 * (gTerm g e.row).2) +
          pending qs g (advance qs g e c H' susp).2.1.toList ∧
      (∀ x ∈ (advance qs g e c H' susp).2.1.toList,
        (cmp x.key e.key).isLE) := by
  obtain ⟨hpeek, hperm, hord⟩ := Heap.pop?_spec le_total le_trans hwf.ordered hp
  have hmax := Heap.le_of_peek? hwf.ordered le_refl hpeek
  have he := hwf.entry e (hperm.mem_iff.mpr List.mem_cons_self)
  have hH' : ∀ x ∈ H'.toList, x ∈ H.toList := fun x hx =>
    hperm.mem_iff.mpr (List.mem_cons_of_mem _ hx)
  have hpend : pending qs g H.toList = rowPoly qs g e + pending qs g H'.toList := by
    rw [pending_perm hperm, pending_cons]
  rw [hpend, rowPoly_eq he.1, ← he.2, add_assoc]
  unfold advance
  split
  · rename_i hnext
    simp only
    have hperm' := Heap.toList_insert (Entry.le cmp)
      (⟨Mono.mul (qTerm qs (e.idx + 1)).1 (gTerm g e.row).1, e.row, e.idx + 1⟩ : Entry n) H'
    have hlt : cmp (Mono.mul (qTerm qs (e.idx + 1)).1 (gTerm g e.row).1) e.key = .lt := by
      rw [he.2, ← IsMonomialOrder.mul_mono (cmp := cmp)]
      exact qTerm_lt hwf.desc (Nat.lt_succ_self _) hnext
    refine ⟨⟨Heap.ordered_insert le_total le_trans _ hord, ?_, ?_, hwf.desc⟩, trivial, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp (hperm'.mem_iff.mp hx) with rfl | hx
      · exact ⟨hnext, rfl⟩
      · exact hwf.entry x (hH' x hx)
    · refine ((hperm'.map _).append_right _).trans ?_
      refine List.Perm.trans ?_ hwf.rows
      exact ((hperm.map Entry.row).append_right _).symm
    · rw [pending_perm hperm', pending_cons]
      rfl
    · intro x hx
      rcases List.mem_cons.mp (hperm'.mem_iff.mp hx) with rfl | hx
      · rw [hlt]; rfl
      · exact hmax x (hH' x hx)
  · rename_i hnext
    simp only
    refine ⟨⟨hord, fun x hx => hwf.entry x (hH' x hx), ?_, hwf.desc⟩, trivial, ?_, ?_⟩
    · refine List.perm_middle.trans ?_
      refine List.Perm.trans ?_ hwf.rows
      exact ((hperm.map Entry.row).append_right _).symm
    · rw [rowPoly_last (by omega), zero_add]
    · exact fun x hx => hmax x (hH' x hx)

/-- `collect` reads every product at `M`, given that no key exceeds `M`. -/
theorem collect_spec {qs : Array (Mono n × R)} {g : MvPoly n R cmp} {M : Mono n}
    (c : R) {H : Heap (Entry n)} {susp : List Nat} (hwf : WF qs g H susp)
    (hle : ∀ x ∈ H.toList, (cmp x.key M).isLE) :
    WF qs g (collect qs g M c H susp).2.1 (collect qs g M c H susp).2.2 ∧
      (∀ x ∈ (collect qs g M c H susp).2.1.toList, cmp x.key M = .lt) ∧
      pending qs g H.toList =
        monomial M (c - (collect qs g M c H susp).1) +
          pending qs g (collect qs g M c H susp).2.1.toList := by
  unfold collect
  split
  · rename_i hpk
    have hnil := Heap.peek?_eq_none_iff.mp hpk
    refine ⟨hwf, by simp [hnil], ?_⟩
    simp only
    rw [Lean.Grind.AddCommGroup.sub_self, monomial_zero, zero_add]
  · rename_i e hpk
    have hmax := Heap.le_of_peek? hwf.ordered le_refl hpk
    split
    · rename_i hkey
      split
      · rename_i hp
        obtain ⟨_, hp'⟩ := Heap.pop?_of_peek? (le := Entry.le cmp) hpk
        rw [hp] at hp'; cases hp'
      · rename_i e' H' hp
        obtain ⟨hpeek, -, -⟩ := Heap.pop?_spec le_total le_trans hwf.ordered hp
        rw [hpk] at hpeek; cases hpeek
        have hkM : e.key = M := Std.LawfulEqCmp.eq_of_compare hkey
        obtain ⟨hwf', hc, hpend, hnew⟩ := advance_spec c hwf hp
        have hle' : ∀ x ∈ (advance qs g e c H' susp).2.1.toList, (cmp x.key M).isLE := by
          intro x hx; rw [← hkM]; exact hnew x hx
        have hw₁ := weight_pop? (k := qs.size) hp
        have hw₂ := weight_advance qs g e c H' susp
        have ih := collect_spec (M := M) (advance qs g e c H' susp).1 hwf' hle'
        obtain ⟨ih₁, ih₂, ih₃⟩ := ih
        dsimp only
        refine ⟨ih₁, ih₂, ?_⟩
        rw [hpend, ih₃, ← add_assoc, hkM, monomial_add, hc]
        generalize (collect qs g M _ _ _).1 = d
        congr 2
        grind
    · rename_i hkey
      obtain ⟨H', hp⟩ := Heap.pop?_of_peek? (le := Entry.le cmp) hpk
      obtain ⟨-, hperm, -⟩ := Heap.pop?_spec le_total le_trans hwf.ordered hp
      refine ⟨hwf, ?_, ?_⟩
      · intro x hx
        have hxe := hmax x hx
        have heM := hle e (hperm.mem_iff.mpr List.mem_cons_self)
        have helt : cmp e.key M = .lt := by
          cases h : cmp e.key M with
          | lt => rfl
          | eq => exact absurd h hkey
          | gt => rw [h] at heM; contradiction
        exact Std.TransCmp.lt_of_isLE_of_lt hxe helt
      · simp only
        rw [Lean.Grind.AddCommGroup.sub_self, monomial_zero, zero_add]
termination_by weight qs.size H
decreasing_by all_goals (simp_wf; omega)

omit [DecidableEq R] [BEq R] [LawfulBEq R] [IsMonomialOrder cmp] in
theorem fHead_isSome {f : MvPoly n R cmp} {fi : Nat} (hpos : 0 < fi)
    (hfi : fi ≤ f.terms.size) : (fHead f fi).isSome := by
  unfold fHead
  rw [ite_eq_left hpos, Array.getElem?_eq_getElem (by omega)]
  rfl

omit [DecidableEq R] [BEq R] [LawfulBEq R] [IsMonomialOrder cmp] in
theorem fHead_none {f : MvPoly n R cmp} {fi : Nat} (hfi : fi ≤ f.terms.size)
    (h : fHead f fi = none) : fi = 0 := by
  rcases Nat.eq_zero_or_pos fi with h0 | hpos
  · exact h0
  · have := fHead_isSome hpos hfi; rw [h] at this; contradiction

omit [IsMonomialOrder cmp] in
theorem remainder_eq (qs : Array (Mono n × R)) (g f : MvPoly n R cmp) (fi : Nat)
    (H : Heap (Entry n)) : remainder qs g f fi H = fPoly f fi - pending qs g H.toList := rfl

theorem popTop_spec {qs : Array (Mono n × R)} {g f : MvPoly n R cmp} {fi : Nat}
    {H : Heap (Entry n)} {susp : List Nat} (hwf : WF qs g H susp)
    (hf : ∀ e, H.peek? = some e → ∀ m ∈ (fPoly f fi).monomials, cmp m e.key = .lt)
    {M : Mono n} {c₀ : R} {fi₁ : Nat} {H₁ : Heap (Entry n)} {s₁ : List Nat}
    (h : popTop qs g fi H susp = some (M, c₀, fi₁, H₁, s₁)) :
    WF qs g H₁ s₁ ∧ fi₁ = fi ∧ (∀ x ∈ H₁.toList, (cmp x.key M).isLE) ∧
      (∀ m ∈ (fPoly f fi₁).monomials, cmp m M = .lt) ∧
      remainder qs g f fi H = remainder qs g f fi₁ H₁ + monomial M c₀ := by
  unfold popTop at h
  split at h
  · simp at h
  · rename_i e H' hp
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨hpeek, -, -⟩ := Heap.pop?_spec le_total le_trans hwf.ordered hp
    obtain ⟨hwf', hc, hpend, hle⟩ := advance_spec 0 hwf hp
    refine ⟨hwf', rfl, hle, hf e hpeek, ?_⟩
    rw [remainder_eq, remainder_eq, hpend, hc]
    rw [show (0 : R) - (qTerm qs e.idx).2 * (gTerm g e.row).2 =
      0 - (qTerm qs e.idx).2 * (gTerm g e.row).2 from rfl, monomial_sub, monomial_zero]
    grind

omit [DecidableEq R] [BEq R] [LawfulBEq R] [IsMonomialOrder cmp] in
theorem popTop_ne_none {qs : Array (Mono n × R)} {g : MvPoly n R cmp} {fi : Nat}
    {H : Heap (Entry n)} {susp : List Nat} {e : Entry n} (hH : H.peek? = some e) :
    popTop qs g fi H susp ≠ none := by
  obtain ⟨H', hp⟩ := Heap.pop?_of_peek? (le := Entry.le cmp) hH
  unfold popTop
  rw [hp]
  simp

omit [IsMonomialOrder cmp] in
theorem first_none {qs : Array (Mono n × R)} {g f : MvPoly n R cmp} {fi : Nat}
    {H : Heap (Entry n)} {susp : List Nat} (hfi : fi ≤ f.terms.size)
    (h : first qs g f fi H susp = none) : remainder qs g f fi H = 0 := by
  unfold first at h
  split at h
  · rename_i hf hH
    rw [remainder_eq, fHead_none hfi hf, fPoly_zero, Heap.peek?_eq_none_iff.mp hH, pending_nil]
    grind
  · simp at h
  · rename_i t e hf hH
    split at h
    · simp at h
    · exact absurd h (popTop_ne_none hH)
  · rename_i e hf hH
    exact absurd h (popTop_ne_none hH)

theorem first_some {qs : Array (Mono n × R)} {g f : MvPoly n R cmp} {fi : Nat}
    {H : Heap (Entry n)} {susp : List Nat} (hwf : WF qs g H susp)
    (hfi : fi ≤ f.terms.size)
    {M : Mono n} {c₀ : R} {fi₁ : Nat} {H₁ : Heap (Entry n)} {s₁ : List Nat}
    (h : first qs g f fi H susp = some (M, c₀, fi₁, H₁, s₁)) :
    WF qs g H₁ s₁ ∧ fi₁ ≤ f.terms.size ∧ (∀ x ∈ H₁.toList, (cmp x.key M).isLE) ∧
      (∀ m ∈ (fPoly f fi₁).monomials, cmp m M = .lt) ∧
      remainder qs g f fi H = remainder qs g f fi₁ H₁ + monomial M c₀ := by
  have hfterm : ∀ t, fHead f fi = some t →
      remainder qs g f fi H = remainder qs g f (fi - 1) H + monomial t.1 t.2 := by
    intro t ht
    rw [remainder_eq, remainder_eq, fPoly_eq ht]
    grind
  unfold first at h
  split at h
  · simp at h
  · rename_i t hf hH
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    refine ⟨hwf, by omega, ?_, fPoly_lt hf, hfterm t hf⟩
    rw [Heap.peek?_eq_none_iff.mp hH]; simp
  · rename_i t e hf hH
    split at h
    · rename_i hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      refine ⟨hwf, by omega, ?_, fPoly_lt hf, hfterm t hf⟩
      intro x hx
      exact Std.TransCmp.isLE_trans (Heap.le_of_peek? hwf.ordered le_refl hH x hx) hle
    · rename_i hle
      obtain ⟨h₁, rfl, h₃, h₄, h₅⟩ := popTop_spec hwf (by
        intro e' he' m hm
        rw [hH] at he'; cases he'
        have htlt : cmp t.1 e.key = .lt := by
          cases hc : cmp e.key t.1 with
          | lt => rw [hc] at hle; contradiction
          | eq => rw [hc] at hle; contradiction
          | gt => exact Std.OrientedCmp.lt_of_gt hc
        exact Std.TransCmp.lt_of_isLE_of_lt (fPoly_le hf m hm) htlt) h
      exact ⟨h₁, hfi, h₃, h₄, h₅⟩
  · rename_i e hf hH
    have h0 := fHead_none hfi hf
    obtain ⟨h₁, rfl, h₃, h₄, h₅⟩ := popTop_spec hwf (by
      intro e' _ m hm
      rw [h0, fPoly_zero] at hm; simp at hm) h
    exact ⟨h₁, hfi, h₃, h₄, h₅⟩

/-- `nextLead` returns the leading term of the running remainder and removes
it. -/
theorem nextLead_spec {qs : Array (Mono n × R)} {g f : MvPoly n R cmp} {fi : Nat}
    {H : Heap (Entry n)} {susp : List Nat} (hwf : WF qs g H susp)
    (hfi : fi ≤ f.terms.size) :
    WF qs g (nextLead qs g f fi H susp).2.2.1 (nextLead qs g f fi H susp).2.2.2 ∧
      (nextLead qs g f fi H susp).2.1 ≤ f.terms.size ∧
      (nextLead qs g f fi H susp).1 = (remainder qs g f fi H).leadingTerm ∧
      remainder qs g f fi H =
        remainder qs g f (nextLead qs g f fi H susp).2.1 (nextLead qs g f fi H susp).2.2.1 +
          ((nextLead qs g f fi H susp).1.map fun t => monomial t.1 t.2).getD 0 := by
  unfold nextLead
  split
  · rename_i hfirst
    have hv := first_none hfi hfirst
    refine ⟨hwf, hfi, ?_, ?_⟩
    · rw [hv]; rfl
    · simp only [Option.map_none, Option.getD_none]; rw [add_zero]
  · rename_i M c₀ fi₁ H₁ s₁ hfirst
    obtain ⟨hwf₁, hfi₁, hle₁, hf₁, hv₁⟩ := first_some hwf hfi hfirst
    obtain ⟨hwf₂, hlt₂, hp₂⟩ := collect_spec (M := M) c₀ hwf₁ hle₁
    have hmeas := first_measure hfirst
    have hcw := weight_collect qs g M c₀ H₁ s₁
    have hv : remainder qs g f fi H =
        remainder qs g f fi₁ (collect qs g M c₀ H₁ s₁).2.1 +
          monomial M (collect qs g M c₀ H₁ s₁).1 := by
      rw [hv₁, remainder_eq, remainder_eq, hp₂]
      generalize (collect qs g M c₀ H₁ s₁).1 = d
      rw [monomial_sub]
      grind
    have hW : ∀ m ∈ (remainder qs g f fi₁ (collect qs g M c₀ H₁ s₁).2.1).monomials,
        cmp m M = .lt := by
      intro m hm
      rw [remainder_eq] at hm
      rcases mem_monomials_of_sub hm with hm | hm
      · exact hf₁ m hm
      · exact pending_lt hwf₂.desc hwf₂.entry hlt₂ m hm
    dsimp only
    split
    · rename_i hzero
      have ih := nextLead_spec (qs := qs) (g := g) (f := f) hwf₂ hfi₁
      rw [hzero, monomial_zero, add_zero] at hv
      rw [hv]
      exact ih
    · rename_i hne
      refine ⟨hwf₂, hfi₁, ?_, ?_⟩
      · rw [hv, leadingTerm_add_monomial hW hne]
      · exact hv
termination_by fi + weight qs.size H
decreasing_by all_goals (simp_wf; omega)

/-- The divisor terms of a list of rows. -/
def rowSum (g : MvPoly n R cmp) (js : List Nat) : MvPoly n R cmp :=
  js.foldr (fun j p => monomial (gTerm g j).1 (gTerm g j).2 + p) 0

/-- The divisor without its leading term: the sum of all rows. -/
def gTail (g : MvPoly n R cmp) : MvPoly n R cmp :=
  ofTerms (g.termsList.take (g.terms.size - 1))

omit [IsMonomialOrder cmp] in
theorem rowSum_perm {g : MvPoly n R cmp} {l₁ l₂ : List Nat} (h : l₁.Perm l₂) :
    rowSum g l₁ = rowSum g l₂ := by
  unfold rowSum
  apply h.foldr_eq'
  intro x _ y _ z
  rw [← add_assoc, add_comm (monomial (gTerm g y).1 _), add_assoc]

omit [IsMonomialOrder cmp] in
theorem rowSum_append (g : MvPoly n R cmp) (l₁ l₂ : List Nat) :
    rowSum g (l₁ ++ l₂) = rowSum g l₁ + rowSum g l₂ := by
  induction l₁ with
  | nil => exact (zero_add _).symm
  | cons j l ih =>
      simp only [rowSum, List.cons_append, List.foldr_cons] at ih ⊢
      rw [ih, add_assoc]

omit [IsMonomialOrder cmp] in
theorem rowSum_range (g : MvPoly n R cmp) {m : Nat} (hm : m ≤ g.terms.size) :
    rowSum g (List.range m) = ofTerms (g.termsList.take m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, rowSum_append, ih (by omega), List.take_add_one,
        List.getElem?_eq_getElem (by simp [termsList]; omega), Option.toList_some,
        ofTerms_append, ofTerms_cons, ofTerms_nil, add_zero]
      simp only [rowSum, List.foldr_cons, List.foldr_nil, add_zero, gTerm,
        Array.getElem?_eq_getElem (by omega : m < g.terms.size), Option.getD_some]
      rfl

omit [IsMonomialOrder cmp] in
theorem ofTerms_termsList (p : MvPoly n R cmp) : ofTerms p.termsList = p := by
  apply ext
  intro m
  rw [coeff_ofTerms, coeff_terms]

/-- A divisor is its tail plus its leading term. -/
theorem gTail_add {g : MvPoly n R cmp} {mg : Mono n} {cg : R}
    (hg : g.leadingTerm = some (mg, cg)) :
    gTail g + monomial mg cg = g ∧ gTerm g (g.terms.size - 1) = (mg, cg) := by
  have hl : g.termsList.getLast? = some (mg, cg) := hg
  have hne : g.termsList ≠ [] := by intro h; rw [h] at hl; simp at hl
  have hlen : 0 < g.termsList.length := List.length_pos_iff.mpr hne
  have hsize : g.terms.size = g.termsList.length := by simp [termsList]
  have hlast : g.termsList[g.termsList.length - 1] = (mg, cg) := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
    exact Option.some.inj hl
  constructor
  · conv => rhs; rw [← ofTerms_termsList g]
    unfold gTail
    conv => rhs; rw [← List.take_append_drop (g.terms.size - 1) g.termsList]
    rw [ofTerms_append, hsize, List.drop_eq_getElem_cons (by omega), hlast,
      List.drop_eq_nil_of_le (by omega), ofTerms_cons, ofTerms_nil, add_zero]
  · unfold gTerm
    rw [Array.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some]
    rw [← hlast]
    simp [termsList]

/-- Every row lies strictly below the leading divisor term. -/
theorem gTail_lt {g : MvPoly n R cmp} {mg : Mono n} {cg : R}
    (hg : g.leadingTerm = some (mg, cg)) :
    ∀ m ∈ (gTail g).monomials, cmp m mg = .lt := by
  intro m hm
  obtain ⟨t, ht, rfl⟩ := mem_monomials_ofTerms hm
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have hlast := (gTail_add hg).2
  have hsize : g.terms.size = g.termsList.length := by simp [termsList]
  have hj' : j < g.terms.size - 1 := by
    have := List.length_take_le (g.terms.size - 1) g.termsList
    simp only [List.length_take] at hj; omega
  have hlen : g.terms.toList.length = g.terms.size := by simp
  have hs := List.pairwise_iff_getElem.mp g.sorted j (g.terms.size - 1) (by omega)
    (by omega) hj'
  unfold gTerm at hlast
  rw [Array.getElem?_eq_getElem (by omega)] at hlast
  simp only [Option.getD_some] at hlast
  rw [List.getElem_take]
  have : g.termsList[g.terms.size - 1]'(by omega) = g.terms[g.terms.size - 1] := by
    simp [termsList]
  rw [← this] at hlast
  have hmg : mg = (g.termsList[g.terms.size - 1]'(by omega)).1 := by rw [hlast]
  rw [hmg]
  exact hs

omit [DecidableEq R] [BEq R] [LawfulBEq R] in
theorem qTerm_push_lt {qs : Array (Mono n × R)} {t : Mono n × R} {i : Nat}
    (hi : i < qs.size) : qTerm (qs.push t) i = qTerm qs i := by
  simp [qTerm, Array.getElem?_push, hi, Nat.ne_of_lt hi]

omit [DecidableEq R] [BEq R] [LawfulBEq R] in
theorem qTerm_push_size (qs : Array (Mono n × R)) (t : Mono n × R) :
    qTerm (qs.push t) qs.size = t := by
  simp [qTerm]

omit [IsMonomialOrder cmp] in
theorem qTail_push {qs : Array (Mono n × R)} {t : Mono n × R} {i : Nat}
    (hi : i ≤ qs.size) :
    (qTail (qs.push t) i : MvPoly n R cmp) = qTail qs i + monomial t.1 t.2 := by
  unfold qTail
  rw [Array.toList_push, List.drop_append_of_le_length (by simpa using hi),
    ofTerms_append, ofTerms_cons, ofTerms_nil, add_zero]

omit [IsMonomialOrder cmp] in
theorem pending_push {qs : Array (Mono n × R)} {g : MvPoly n R cmp} (t : Mono n × R)
    {l : List (Entry n)} (hl : ∀ e ∈ l, e.idx < qs.size) :
    pending (qs.push t) g l = pending qs g l + monomial t.1 t.2 * rowSum g (l.map Entry.row) := by
  induction l with
  | nil => simp only [pending_nil, List.map_nil]; rw [zero_add]; exact (mul_zero _).symm
  | cons e l ih =>
      rw [pending_cons, pending_cons, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
      simp only [List.map_cons, rowSum, List.foldr_cons]
      unfold rowPoly
      rw [qTail_push (Nat.le_of_lt (hl e List.mem_cons_self))]
      grind

/-- A resumed row's entry. -/
def resumed (qs : Array (Mono n × R)) (g : MvPoly n R cmp) (k j : Nat) : Entry n :=
  ⟨Mono.mul (qTerm qs k).1 (gTerm g j).1, j, k⟩

omit [DecidableEq R] [BEq R] [LawfulBEq R] [IsMonomialOrder cmp] in
theorem toList_resume (qs : Array (Mono n × R)) (g : MvPoly n R cmp) (k : Nat)
    (js : List Nat) (H : Heap (Entry n)) :
    (resume qs g k js H).toList.Perm (js.map (resumed qs g k) ++ H.toList) := by
  induction js generalizing H with
  | nil => exact List.Perm.refl _
  | cons j js ih =>
      simp only [resume, List.foldl_cons] at ih ⊢
      refine (ih _).trans ?_
      refine ((List.Perm.append_left _ (Heap.toList_insert _ _ _))).trans ?_
      exact List.perm_middle

omit [DecidableEq R] [BEq R] [LawfulBEq R] [IsMonomialOrder cmp] in
theorem ordered_resume (qs : Array (Mono n × R)) (g : MvPoly n R cmp) (k : Nat)
    (js : List Nat) {H : Heap (Entry n)} (ho : H.Ordered (Entry.le cmp)) :
    (resume qs g k js H).Ordered (Entry.le cmp) := by
  induction js generalizing H with
  | nil => exact ho
  | cons j js ih =>
      simp only [resume, List.foldl_cons] at ih ⊢
      exact ih (Heap.ordered_insert le_total le_trans _ ho)

omit [IsMonomialOrder cmp] in
theorem pending_resumed (qs : Array (Mono n × R)) (g : MvPoly n R cmp) (t : Mono n × R)
    (js : List Nat) :
    pending (qs.push t) g (js.map (resumed (qs.push t) g qs.size)) =
      monomial t.1 t.2 * rowSum g js := by
  induction js with
  | nil => exact (mul_zero _).symm
  | cons j js ih =>
      rw [List.map_cons, pending_cons, ih]
      simp only [rowSum, List.foldr_cons]
      unfold rowPoly resumed
      simp only
      rw [qTail_push (Nat.le_refl _), qTail_size, zero_add, mul_add]

omit [IsMonomialOrder cmp] in
/-- Appending a quotient term and resuming every suspended row adds that
term's products with the divisor's tail to the unread products. -/
theorem resume_spec {qs : Array (Mono n × R)} {g : MvPoly n R cmp}
    {H : Heap (Entry n)} {susp : List Nat} (t : Mono n × R) (hwf : WF qs g H susp)
    (hdesc : (qs.push t).toList.Pairwise fun a b => cmp b.1 a.1 = .lt) :
    WF (qs.push t) g (resume (qs.push t) g qs.size susp H) [] ∧
      pending (qs.push t) g (resume (qs.push t) g qs.size susp H).toList =
        pending qs g H.toList + monomial t.1 t.2 * gTail g := by
  have hperm := toList_resume (qs.push t) g qs.size susp H
  have hidx : ∀ e ∈ H.toList, e.idx < qs.size := fun e he => (hwf.entry e he).1
  refine ⟨⟨ordered_resume _ _ _ _ hwf.ordered, ?_, ?_, hdesc⟩, ?_⟩
  · intro x hx
    rcases List.mem_append.mp (hperm.mem_iff.mp hx) with hx | hx
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
      exact ⟨by simp [resumed], rfl⟩
    · obtain ⟨h₁, h₂⟩ := hwf.entry x hx
      exact ⟨by simp; omega, by rw [qTerm_push_lt h₁]; exact h₂⟩
  · rw [List.append_nil]
    refine (hperm.map _).trans ?_
    rw [List.map_append, List.map_map]
    have : (Entry.row ∘ resumed (qs.push t) g qs.size) = id := by
      funext j; rfl
    rw [this, List.map_id]
    exact List.perm_append_comm.trans hwf.rows
  · rw [pending_perm hperm, pending_append, pending_resumed, pending_push t hidx]
    have hrows := rowSum_perm (g := g) hwf.rows
    rw [rowSum_append, rowSum_range g (by omega)] at hrows
    rw [show gTail g = rowSum g (H.toList.map Entry.row) + rowSum g susp from hrows.symm]
    grind

/-- Removing the leading term leaves monomials strictly below it. -/
theorem lt_of_sub_leadingTerm {r : MvPoly n R cmp} {M : Mono n} {c : R}
    (h : r.leadingTerm = some (M, c)) :
    ∀ m ∈ (r - monomial M c).monomials, cmp m M = .lt := by
  intro m hm
  have hle := (leadingTerm_eq_some_iff r M c).mp h
  rw [mem_monomials_iff, coeff_sub, coeff_monomial] at hm
  by_cases hmM : m = M
  · subst hmM
    rw [ite_eq_left rfl, coeff_eq_of_leadingTerm h] at hm
    exact absurd (Lean.Grind.AddCommGroup.sub_self c) hm
  · rw [ite_eq_right hmM] at hm
    have hmem : m ∈ r.monomials := by
      rw [mem_monomials_iff]; intro h0; rw [h0] at hm
      exact hm (Lean.Grind.AddCommGroup.sub_self 0)
    have := hle.2 m hmem
    cases hc : cmp m M with
    | lt => rfl
    | eq => exact absurd (Std.LawfulEqCmp.eq_of_compare hc) hmM
    | gt => rw [hc] at this; contradiction

/-- A quotient term's products with the divisor's tail lie below the term's
product with the divisor's leading term. -/
theorem lt_of_mul_gTail {g : MvPoly n R cmp} {mg mq : Mono n} {cg cq : R}
    (hg : g.leadingTerm = some (mg, cg)) :
    ∀ m ∈ (monomial mq cq * gTail g).monomials, cmp m (Mono.mul mq mg) = .lt := by
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_of_mem hm
  rw [mem_monomials_monomial ha, Mono.mul_comm mq b, Mono.mul_comm mq mg,
    ← IsMonomialOrder.mul_mono (cmp := cmp)]
  exact gTail_lt hg b hb

variable (cmp) in
/-- The frontier order: `none` stands above every monomial. -/
def frontierLt : Option (Mono n) → Option (Mono n) → Prop
  | some _, none => True
  | some x, some y => cmp x y = .lt
  | none, _ => False

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] in
theorem frontierLt_wf : WellFounded (frontierLt cmp) := by
  have hsome : ∀ x, Acc (frontierLt cmp) (some x) := by
    intro x
    induction x using (IsMonomialOrder.wf (cmp := cmp)).induction with
    | _ x ih =>
        constructor
        intro y hy
        cases y with
        | none => cases hy
        | some y => exact ih y hy
  constructor
  intro a
  cases a with
  | some x => exact hsome x
  | none =>
      constructor
      intro y hy
      cases y with
      | none => cases hy
      | some y => exact hsome y

/-- Frontiers of the division loops, ordered by `frontierLt`. -/
structure Frontier (cmp : Mono n → Mono n → Ordering) where
  /-- The bounding monomial; `none` is the top. -/
  val : Option (Mono n)

instance : WellFoundedRelation (Frontier cmp) :=
  invImage Frontier.val ⟨frontierLt cmp, frontierLt_wf⟩

/-- `M` lies below the frontier. -/
def below (F : Option (Mono n)) (M : Mono n) : Bool :=
  match F with
  | none => true
  | some F => cmp M F == .lt

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [IsMonomialOrder cmp] in
theorem frontierLt_of_below {F : Option (Mono n)} {M : Mono n}
    (h : below (cmp := cmp) F M = true) : frontierLt cmp (some M) F := by
  cases F with
  | none => trivial
  | some F => exact beq_iff_eq.mp h

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [IsMonomialOrder cmp] in
theorem below_of_lt {F : Option (Mono n)} {M : Mono n}
    (h : ∀ F', F = some F' → cmp M F' = .lt) : below (cmp := cmp) F M = true := by
  cases F with
  | none => rfl
  | some F => exact beq_iff_eq.mpr (h F rfl)

omit [IsMonomialOrder cmp] in
theorem remainder_init (g f : MvPoly n R cmp) :
    remainder #[] g f f.terms.size .leaf = f := by
  rw [remainder_eq, show (Heap.leaf : Heap (Entry n)).toList = [] from rfl, pending_nil]
  unfold fPoly
  rw [show f.terms.size = f.termsList.length by simp [termsList], List.take_length,
    ofTerms_termsList]
  grind

omit [DecidableEq R] [BEq R] [LawfulBEq R] [IsMonomialOrder cmp] in
theorem wf_init (g : MvPoly n R cmp) :
    WF (#[] : Array (Mono n × R)) g .leaf (List.range (g.terms.size - 1)) :=
  ⟨trivial, by simp [Heap.toList], by simp [Heap.toList], by simp⟩

omit [IsMonomialOrder cmp] [DecidableEq R] [BEq R] [LawfulBEq R] in
theorem wf_push {qs : Array (Mono n × R)} {g : MvPoly n R cmp} {H : Heap (Entry n)}
    {susp : List Nat} (t : Mono n × R) (hwf : WF qs g H susp)
    (hdesc : (qs.push t).toList.Pairwise fun a b => cmp b.1 a.1 = .lt) :
    WF (qs.push t) g H susp :=
  ⟨hwf.ordered, fun e he => by
    obtain ⟨h₁, h₂⟩ := hwf.entry e he
    exact ⟨by simp; omega, by rw [qTerm_push_lt h₁]; exact h₂⟩, hwf.rows, hdesc⟩

omit [IsMonomialOrder cmp] in
theorem ofTerms_push (qs : Array (Mono n × R)) (t : Mono n × R) :
    (ofTerms (qs.push t).toList.reverse : MvPoly n R cmp) =
      ofTerms qs.toList.reverse + monomial t.1 t.2 := by
  rw [Array.toList_push, List.reverse_append, List.reverse_singleton, List.singleton_append,
    ofTerms_cons, add_comm]

omit [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] [Lean.Grind.CommRing R] [DecidableEq R] [BEq R]
  [LawfulBEq R] [IsMonomialOrder cmp] in
theorem desc_push {qs : Array (Mono n × R)} {t : Mono n × R}
    (hdesc : qs.toList.Pairwise fun a b => cmp b.1 a.1 = .lt)
    (hlt : ∀ x ∈ qs.toList, cmp t.1 x.1 = .lt) :
    (qs.push t).toList.Pairwise fun a b => cmp b.1 a.1 = .lt := by
  rw [Array.toList_push, List.pairwise_append]
  exact ⟨hdesc, by simp, fun a ha b hb => by
    rw [List.mem_singleton] at hb; subst hb; exact hlt a ha⟩

omit [IsMonomialOrder cmp] in
/-- The running remainder after a quotient step. -/
theorem remainder_step {qs : Array (Mono n × R)} {g f : MvPoly n R cmp} {fi : Nat}
    {H : Heap (Entry n)} {susp : List Nat} {t : Mono n × R} (hwf : WF qs g H susp)
    (hdesc : (qs.push t).toList.Pairwise fun a b => cmp b.1 a.1 = .lt) :
    WF (qs.push t) g (resume (qs.push t) g qs.size susp H) [] ∧
      remainder (qs.push t) g f fi (resume (qs.push t) g qs.size susp H) =
        remainder qs g f fi H - monomial t.1 t.2 * gTail g := by
  obtain ⟨hwf', hpend⟩ := resume_spec t hwf hdesc
  refine ⟨hwf', ?_⟩
  rw [remainder_eq, remainder_eq, hpend]
  grind

end Spec

end HeapDiv

end Hex.MvPoly
