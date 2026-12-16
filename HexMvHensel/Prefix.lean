/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel.Products

@[expose] public section

/-!
Omitting absent variables from the multivariate diophantine recursion.

The recursive solve only introduces the main variable and the variables it
recurses through.  When the bases and right-hand side do not involve a suffix
of the non-main variables, recursing through that suffix changes nothing: each
omitted level has a zero correction at every positive power.  Hence the stage
loop's `diophantinePrefix` call agrees with the full `diophantine` solve.
-/

namespace Hex.MvHensel.Frame

open Hex
open Hex.MvPoly

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp] [IsMonomialOrder cmp']

/-! # Monomials avoiding a set of non-main variables -/

/-- No non-main variable `remainingVar i z` with `V z` occurs in `u`. -/
def FreeOf (i : Fin (n + 1)) (V : Fin n → Prop) (u : Mono (n + 1)) : Prop :=
  ∀ z, V z → Mono.degreeOf (remainingVar i z) u = 0

/-- A product of two monomials avoiding the variables in `V` also avoids them. -/
theorem freeOf_mul {i : Fin (n + 1)} {V : Fin n → Prop} {a b : Mono (n + 1)}
    (ha : FreeOf i V a) (hb : FreeOf i V b) : FreeOf i V (Mono.mul a b) := by
  intro z hz
  rw [degreeOf_monoMul, ha z hz, hb z hz]

/-- The unit monomial avoids every set of non-main variables. -/
theorem freeOf_zero (i : Fin (n + 1)) (V : Fin n → Prop) :
    FreeOf i V (Mono.zero : Mono (n + 1)) :=
  fun _ _ => degreeOf_zero _

/-- If `p` and `q` involve none of the non-main variables in `V`, neither does `p * q`. -/
theorem supp_mul_freeOf {i : Fin (n + 1)} {V : Fin n → Prop}
    {p q : MvPoly (n + 1) Int cmp}
    (hp : Supp (FreeOf i V) p) (hq : Supp (FreeOf i V) q) :
    Supp (FreeOf i V) (p * q) :=
  supp_mul hp hq (fun _ _ ha hb => freeOf_mul ha hb)

/-- If every entry of two tuples involves none of the non-main variables in `V`, neither
does their combination `dot as bs`. -/
theorem supp_dot {i : Fin (n + 1)} {V : Fin n → Prop} :
    ∀ (as bs : List (MvPoly (n + 1) Int cmp)),
      (∀ a ∈ as, Supp (FreeOf i V) a) → (∀ b ∈ bs, Supp (FreeOf i V) b) →
        Supp (FreeOf i V) (dot as bs)
  | [], _, _, _ => supp_zero _
  | _ :: _, [], _, _ => by
      rw [dot_nil_right]
      exact supp_zero _
  | a :: as, b :: bs, ha, hb => by
      rw [dot_cons]
      exact supp_add
        (supp_mul_freeOf (ha a (List.mem_cons_self ..)) (hb b (List.mem_cons_self ..)))
        (supp_dot as bs (fun x hx => ha x (List.mem_cons_of_mem _ hx))
          (fun x hx => hb x (List.mem_cons_of_mem _ hx)))

/-- If every entry of `xs` involves none of the non-main variables in `V`, neither does
`prod xs`. -/
theorem supp_prod {i : Fin (n + 1)} {V : Fin n → Prop} :
    ∀ (xs : List (MvPoly (n + 1) Int cmp)),
      (∀ x ∈ xs, Supp (FreeOf i V) x) → Supp (FreeOf i V) (prod xs)
  | [], _ => by
      intro u hu
      rw [prod_nil, MvPoly.coeff_one] at hu
      by_cases h : u = Mono.zero
      · subst u
        exact freeOf_zero i V
      · rw [ite_eq_right h] at hu
        exact absurd rfl hu
  | x :: xs, h => by
      rw [prod_cons]
      exact supp_mul_freeOf (h x (List.mem_cons_self ..))
        (supp_prod xs (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- If every entry of `xs` involves none of the non-main variables in `V`, neither does
any of its complementary products. -/
theorem supp_complementProducts {i : Fin (n + 1)} {V : Fin n → Prop} :
    ∀ (xs : List (MvPoly (n + 1) Int cmp)),
      (∀ x ∈ xs, Supp (FreeOf i V) x) →
        ∀ b ∈ complementProducts (· * ·) 1 xs, Supp (FreeOf i V) b
  | [], _ => by
      rw [complementProducts_nil]
      intro b hb
      exact absurd hb (List.not_mem_nil)
  | x :: xs, h => by
      rw [complementProducts_cons]
      intro b hb
      rcases List.mem_cons.mp hb with hb | hb
      · subst b
        exact supp_prod xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
        exact supp_mul_freeOf (h x (List.mem_cons_self ..))
          (supp_complementProducts xs (fun y hy => h y (List.mem_cons_of_mem _ hy)) c hc)

/-! # Slices -/

/-- The degree-`0` slice in `x_j` of a polynomial not involving `x_j` is the polynomial
itself. -/
theorem sliceVar_zero_eq {j : Fin (n + 1)} {p : MvPoly (n + 1) Int cmp}
    (h : Supp (fun u => Mono.degreeOf j u = 0) p) : sliceVar j 0 p = p := by
  apply MvPoly.ext
  intro u
  rw [coeff_sliceVar, setDeg]
  by_cases hu : Mono.degreeOf j u = 0
  · rw [ite_eq_left hu, ← hu, MvPoly.insertVar_removeVar]
  · rw [ite_eq_right hu]
    by_cases hc : MvPoly.coeff u p = 0
    · exact hc.symm
    · exact absurd (h u hc) hu

/-- Every positive-degree slice in `x_j` of a polynomial not involving `x_j` is zero. -/
theorem sliceVar_succ_eq_zero {j : Fin (n + 1)} {p : MvPoly (n + 1) Int cmp}
    (h : Supp (fun u => Mono.degreeOf j u = 0) p) (e : Nat) :
    sliceVar j (e + 1) p = 0 := by
  apply MvPoly.ext
  intro u
  rw [coeff_sliceVar, setDeg, MvPoly.coeff_zero]
  by_cases hu : Mono.degreeOf j u = 0
  · rw [ite_eq_left hu]
    by_cases hc : MvPoly.coeff (MvPoly.insertVar j (e + 1) (MvPoly.removeVar j u)) p = 0
    · exact hc
    · have hdeg : Mono.degreeOf j (MvPoly.insertVar j (e + 1) (MvPoly.removeVar j u)) = 0 :=
        h _ hc
      rw [MvPoly.degreeOf_insertVar] at hdeg
      exact absurd hdeg (Nat.succ_ne_zero e)
  · rw [ite_eq_right hu]

/-- The degree-`e` slice in `x_j` is supported on monomials free of `x_j` whose lift to
`x_j`-degree `e` carries a nonzero coefficient of `p`. -/
theorem supp_sliceVar (j : Fin (n + 1)) (e : Nat) (p : MvPoly (n + 1) Int cmp) :
    Supp (fun u => Mono.degreeOf j u = 0 ∧
        MvPoly.coeff (MvPoly.insertVar j e (MvPoly.removeVar j u)) p ≠ 0)
      (sliceVar j e p) := by
  intro u hu
  rw [coeff_sliceVar, setDeg] at hu
  by_cases h : Mono.degreeOf j u = 0
  · rw [ite_eq_left h] at hu
    exact ⟨h, hu⟩
  · rw [ite_eq_right h] at hu
    exact absurd rfl hu

/-- Slicing in the non-main variable `w` of a polynomial avoiding `V` gives a polynomial
avoiding `w` and `V`. -/
theorem freeOf_sliceVar {i : Fin (n + 1)} {V : Fin n → Prop} (w : Fin n) (e : Nat)
    {p : MvPoly (n + 1) Int cmp} (h : Supp (FreeOf i V) p) :
    Supp (FreeOf i (fun z => z = w ∨ V z)) (sliceVar (remainingVar i w) e p) := by
  refine supp_mono (supp_sliceVar _ e p) ?_
  rintro u ⟨hu, hc⟩ z hz
  by_cases hzw : z = w
  · subst z
    exact hu
  · have hV : V z := hz.resolve_left hzw
    have hm := h _ hc z hV
    have hne : remainingVar i z ≠ remainingVar i w := fun h' => hzw (remainingVar_inj h')
    rw [degreeOf_setVar, ite_eq_right hne] at hm
    exact hm

/-! # Checked tuple helpers -/

/-- If the checked combination `mvCombination? as bs` succeeds, the tuples have equal
length. -/
theorem mvCombination_length :
    ∀ {as bs : List (MvPoly (n + 1) Int cmp)} {s : MvPoly (n + 1) Int cmp},
      mvCombination? as bs = some s → as.length = bs.length
  | [], [], _, _ => rfl
  | a :: as, b :: bs, s, h => by
      simp only [mvCombination?] at h
      cases ht : mvCombination? as bs with
      | none => simp [ht] at h
      | some t =>
          have := mvCombination_length ht
          simp [this]
  | [], _ :: _, _, h => by simp [mvCombination?] at h
  | _ :: _, [], _, h => by simp [mvCombination?] at h

/-- The right-fold combination `comb` agrees with `dot`. -/
theorem comb_eq_dot :
    ∀ (as bs : List (MvPoly (n + 1) Int cmp)), comb as bs = dot as bs
  | a :: as, b :: bs => by rw [comb, comb_eq_dot as bs, dot_cons]
  | [], _ => rfl
  | _ :: _, [] => rfl

/-- A successful checked combination `mvCombination? as bs` returns `dot as bs`. -/
theorem mvCombination_some {as bs : List (MvPoly (n + 1) Int cmp)} {s : MvPoly (n + 1) Int cmp}
    (h : mvCombination? as bs = some s) : s = dot as bs := by
  rw [mvCombination_eq (mvCombination_length h), comb_eq_dot] at h
  exact (Option.some.inj h).symm

/-- If both summand tuples are supported on `S`, so is every entry of a successful checked
sum `tupleAdd? as bs`. -/
theorem tupleAdd_supp {S : Mono (n + 1) → Prop} :
    ∀ {as bs cs : List (MvPoly (n + 1) Int cmp)},
      tupleAdd? as bs = some cs → (∀ a ∈ as, Supp S a) → (∀ b ∈ bs, Supp S b) →
        ∀ c ∈ cs, Supp S c
  | [], [], cs, h, _, _ => by
      simp only [tupleAdd?, Option.some.injEq] at h
      subst h
      intro c hc
      exact absurd hc List.not_mem_nil
  | a :: as, b :: bs, cs, h, ha, hb => by
      simp only [tupleAdd?] at h
      cases ht : tupleAdd? as bs with
      | none => simp [ht] at h
      | some t =>
          simp only [ht, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
          subst h
          intro c hc
          rcases List.mem_cons.mp hc with hc | hc
          · subst c
            exact supp_add (ha a (List.mem_cons_self ..)) (hb b (List.mem_cons_self ..))
          · exact tupleAdd_supp ht (fun x hx => ha x (List.mem_cons_of_mem _ hx))
              (fun x hx => hb x (List.mem_cons_of_mem _ hx)) c hc
  | [], _ :: _, _, h, _, _ => by simp [tupleAdd?] at h
  | _ :: _, [], _, h, _, _ => by simp [tupleAdd?] at h

/-- Adding a tuple of zeros of the same length with `tupleAdd?` returns the original
tuple. -/
theorem tupleAdd_zero :
    ∀ (as bs : List (MvPoly (n + 1) Int cmp)), as.length = bs.length →
      (∀ b ∈ bs, b = 0) → tupleAdd? as bs = some as
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hlen, hb => by
      have hb0 : b = 0 := hb b (List.mem_cons_self ..)
      rw [tupleAdd?, tupleAdd_zero as bs (by simpa using hlen)
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)), hb0]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
        List.cons.injEq, and_true]
      exact Lean.Grind.AddCommMonoid.add_zero a
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

/-! # The univariate base -/

/-- Symmetric reduction modulo `q` sends the zero polynomial to `0`. -/
theorem reduceUni_zero (q : Nat) : reduceUni q (0 : ZPoly) = 0 := by
  apply DensePoly.ext_coeff
  intro e
  unfold reduceUni
  rw [DensePoly.coeff_ofCoeffs, DensePoly.coeff_zero, Array.getD_eq_getD_getElem?,
    Array.getElem?_map]
  have h0 : (DensePoly.toArray (0 : ZPoly))[e]? = none := by
    have h00 : DensePoly.toArray (0 : ZPoly) = #[] := rfl
    rw [h00]
    rfl
  rw [h0]
  rfl

/-- Reducing `0` modulo any polynomial gives `0`, including when `remUnit?` fails and the
default is used. -/
theorem remUnit_zero (q : Nat) (g : ZPoly) : (remUnit? q 0 g).getD 0 = 0 := by
  unfold remUnit?
  dsimp only
  split
  · rfl
  · rename_i hg
    split
    · rfl
    · simp only [Option.getD_some]
      have hsize : (0 : ZPoly).size = 0 := rfl
      rw [hsize]
      simp only [remUnitAux, reduceUni_zero]
      rw [ite_eq_left (by rw [hsize]; omega)]

/-- With right-hand side `0`, every univariate correction returned by `solveUniGo` is `0`. -/
theorem solveUniGo_zero (q : Nat) :
    ∀ (Fs ss : List ZPoly), ∀ F ∈ solveUniGo q 0 Fs ss, F = 0
  | F :: Fs, s :: ss => by
      intro G hG
      simp only [solveUniGo] at hG
      rcases List.mem_cons.mp hG with hG | hG
      · subst G
        rw [zMul_eq, Lean.Grind.Semiring.mul_zero]
        exact remUnit_zero q F
      · exact solveUniGo_zero q Fs ss G hG
  | [], _ => by simp [solveUniGo]
  | _ :: _, [] => by simp [solveUniGo]

/-- The univariate image at the origin of `0` is `0`. -/
theorem imageAt0_zero (i : Fin (n + 1)) :
    imageAt i cmp' (fun _ => 0) (0 : MvPoly (n + 1) Int cmp) = 0 := by
  apply DensePoly.ext_coeff
  intro e
  rw [imageAt0_coeff, MvPoly.coeff_zero, DensePoly.coeff_zero]

/-- If some right-hand side passes the `uniRange` check for `images`, so does `0`, which
lies below every degree bound. -/
theorem uniRange_zero {q : Nat} {images : List ZPoly} {c : ZPoly}
    (h : uniRange q images c = true) : uniRange q images 0 = true := by
  unfold uniRange at h ⊢
  cases hd : (uniProduct images).degree? with
  | none => rw [hd] at h; simp at h
  | some bound =>
      simp only
      rw [reduceUni_zero]
      rfl

/-- A successful checked univariate solve has the expected tuple lengths, passes the
degree-range check, and returns the embedded output of `solveUni`. -/
theorem solveUniChecked_spec {q : Nat} {i : Fin (n + 1)} {count : Nat}
    {images witness : List ZPoly} {c : ZPoly} {ans : List (MvPoly (n + 1) Int cmp)}
    (h : solveUniChecked? q i cmp' count images witness c = some ans) :
    images.length = count ∧ witness.length = count ∧ uniRange q images c = true ∧
      (solveUni q images witness c).length = count ∧
      ans = (solveUni q images witness c).map (embedUni (cmp := cmp) i cmp') := by
  unfold solveUniChecked? at h
  split at h
  · simp at h
  rename_i h1
  split at h
  · simp at h
  rename_i h2
  simp only at h
  split at h
  · simp at h
  rename_i h3
  simp only [Option.some.injEq] at h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Classical.not_not] at h1 h3
  simp only [Bool.not_eq_true', Bool.not_eq_false] at h2
  exact ⟨h1.1, h1.2, by simpa using h2, h3, h.symm⟩

/-- If the checked univariate solve succeeds for some right-hand side, it also succeeds for
`0` and returns a tuple of zeros of the expected length. -/
theorem solveUniChecked_zero {q : Nat} {i : Fin (n + 1)} {count : Nat}
    {images witness : List ZPoly} {c : ZPoly} {ans : List (MvPoly (n + 1) Int cmp)}
    (h : solveUniChecked? q i cmp' count images witness c = some ans) :
    ∃ zs, solveUniChecked? (cmp := cmp) q i cmp' count images witness 0 = some zs ∧
      zs.length = count ∧ ∀ z ∈ zs, z = 0 := by
  obtain ⟨h1, h2, h3, h4, _⟩ := solveUniChecked_spec h
  have h4' : (solveUni q images witness 0).length = count := by
    unfold solveUni
    rw [solveUniGo_length q 0 images witness (by rw [h1, h2]), h1]
  refine ⟨(solveUni q images witness 0).map (embedUni (cmp := cmp) i cmp'), ?_, ?_, ?_⟩
  · unfold solveUniChecked?
    rw [h1, h2, uniRange_zero h3]
    simp [h4']
  · rw [List.length_map, h4']
  · intro z hz
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hz
    rw [solveUniGo_zero q images witness F hF, embedUni_zero]

/-! # Monadic folds -/

/-- An invariant preserved by every successful step of `f` holds at the result of a
successful `List.foldlM`. -/
theorem foldlM_inv {α β : Type} (P : α → Prop) (f : α → β → Option α)
    (hf : ∀ x b x', P x → f x b = some x' → P x') :
    ∀ (l : List β) (x x' : α), P x → l.foldlM f x = some x' → P x'
  | [], x, x', hx, h => by
      simp only [List.foldlM_nil] at h
      cases h
      exact hx
  | b :: l, x, x', hx, h => by
      rw [List.foldlM_cons] at h
      cases hb : f x b with
      | none => simp [hb] at h
      | some y =>
          simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
          exact foldlM_inv P f hf l y x' (hf x b y hx hb) h

/-- Two step functions agreeing on states satisfying an invariant preserved by `g` give the
same `List.foldlM` from a state satisfying it. -/
theorem foldlM_congr_inv {α β : Type} (P : α → Prop) (f g : α → β → Option α)
    (hfg : ∀ x b, P x → f x b = g x b)
    (hg : ∀ x b x', P x → g x b = some x' → P x') :
    ∀ (l : List β) (x : α), P x → l.foldlM f x = l.foldlM g x
  | [], _, _ => rfl
  | b :: l, x, hx => by
      rw [List.foldlM_cons, List.foldlM_cons, hfg x b hx]
      cases hb : g x b with
      | none => rfl
      | some y =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          exact foldlM_congr_inv P f g hfg hg l y (hg x b y hx hb)

/-- If every step fixes `x`, then `List.foldlM` from `x` returns `x`. -/
theorem foldlM_const {α β : Type} (f : α → β → Option α) (x : α)
    (hf : ∀ b, f x b = some x) : ∀ (l : List β), l.foldlM f x = some x
  | [] => rfl
  | b :: l => by
      rw [List.foldlM_cons, hf b]
      simp only [Option.bind_eq_bind, Option.bind_some]
      exact foldlM_const f x hf l

/-- `foldlM` of `fun x b => next x (pre x) b`, stopping as soon as
`halt x (pre x)` holds.  The value `pre x` is computed once per step and
shared by the test and the step. -/
def foldlMUntil {α β γ : Type} (pre : α → γ) (halt : α → γ → Bool)
    (next : α → γ → β → Option α) : List β → α → Option α
  | [], x => some x
  | b :: l, x =>
      let e := pre x
      if halt x e then some x
      else (next x e b).bind (foldlMUntil pre halt next l)

/-- Stopping early changes nothing when every stopped state is a fixed point
of the remaining steps. -/
theorem foldlMUntil_eq {α β γ : Type} (pre : α → γ) (halt : α → γ → Bool)
    (next : α → γ → β → Option α)
    (hfix : ∀ x, halt x (pre x) = true → ∀ b, next x (pre x) b = some x) :
    ∀ (l : List β) (x : α),
      foldlMUntil pre halt next l x = l.foldlM (fun x b => next x (pre x) b) x
  | [], _ => rfl
  | b :: l, x => by
      unfold foldlMUntil
      rw [List.foldlM_cons]
      by_cases hs : halt x (pre x) = true
      · rw [ite_eq_left hs, hfix x hs b]
        simp only [Option.bind_eq_bind, Option.bind_some]
        exact (foldlM_const _ x (hfix x hs) l).symm
      · rw [ite_eq_right hs]
        cases next x (pre x) b with
        | none => rfl
        | some y =>
            simp only [Option.bind_eq_bind, Option.bind_some]
            exact foldlMUntil_eq pre halt next hfix l y

/-- A fold whose state also carries `g x`, read through `pre'` in place of
`pre x`, agrees with the plain fold. -/
theorem foldlMUntil_carry {α β γ γ' δ : Type} (g : α → δ)
    (pre : α → γ) (halt : α → γ → Bool) (next : α → γ → β → Option α)
    (pre' : α × δ → γ') (halt' : α × δ → γ' → Bool)
    (next' : α × δ → γ' → β → Option (α × δ))
    (hhalt : ∀ x, halt' (x, g x) (pre' (x, g x)) = halt x (pre x))
    (hnext : ∀ x b, next' (x, g x) (pre' (x, g x)) b =
      (next x (pre x) b).map fun y => (y, g y)) :
    ∀ (l : List β) (x : α),
      foldlMUntil pre' halt' next' l (x, g x) =
        (foldlMUntil pre halt next l x).map fun y => (y, g y)
  | [], _ => rfl
  | b :: l, x => by
      unfold foldlMUntil
      dsimp only
      rw [hhalt]
      split
      · rfl
      · rw [hnext]
        cases next x (pre x) b with
        | none => rfl
        | some y =>
            simp only [Option.map_some, Option.bind_some]
            exact foldlMUntil_carry g pre halt next pre' halt' next' hhalt hnext l y

/-! # The recursion only introduces the variables it visits -/

/-- The recursive diophantine solve over variables `l` returns corrections that involve no
non-main variable outside `l`. -/
theorem aux_supp (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat) (images witness : List ZPoly) :
    ∀ (l : List (Fin n)) (bs : List (MvPoly (n + 1) Int cmp)) (c : MvPoly (n + 1) Int cmp)
      (ans : List (MvPoly (n + 1) Int cmp)),
      diophantineAux q i cmp' d images witness l bs c = some ans →
        ∀ a ∈ ans, Supp (FreeOf i (fun z => z ∉ l)) a
  | [], bs, c, ans, h => by
      rw [diophantineAux] at h
      obtain ⟨_, _, _, _, rfl⟩ := solveUniChecked_spec h
      intro a ha
      obtain ⟨F, _, rfl⟩ := List.mem_map.mp ha
      exact supp_mono (supp_embedUni i F) (fun u hu z _ => hu z)
  | w :: ws, bs, c, ans, h => by
      rw [diophantineAux] at h
      cases hinit : diophantineAux q i cmp' d images witness ws
          (bs.map (sliceVar (remainingVar i w) 0)) (sliceVar (remainingVar i w) 0 c) with
      | none => simp [hinit] at h
      | some initial =>
          simp only [hinit, Option.bind_eq_bind, Option.bind_some] at h
          refine foldlM_inv (fun cur => ∀ a ∈ cur, Supp (FreeOf i (fun z => z ∉ w :: ws)) a)
            _ ?_ _ initial ans ?_ h
          · intro cur k next hcur hstep
            cases hsum : mvCombination? cur bs with
            | none => simp [hsum] at hstep
            | some sum =>
                cases hcor : diophantineAux q i cmp' d images witness ws
                    (bs.map (sliceVar (remainingVar i w) 0))
                    (sliceVar (remainingVar i w) (k + 1) (c - sum)) with
                | none => simp [hsum, hcor] at hstep
                | some cor =>
                    simp only [hsum, hcor, Option.bind_some] at hstep
                    refine tupleAdd_supp hstep hcur ?_
                    intro r hr
                    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
                    have hxs := aux_supp q i d images witness ws _ _ cor hcor x hx
                    refine supp_mono (supp_embedPower _ (k + 1) hxs) ?_
                    rintro u ⟨a, ha, rfl⟩ z hz
                    have hzw : z ≠ w := fun h' => hz (h' ▸ List.mem_cons_self ..)
                    have hne : remainingVar i z ≠ remainingVar i w :=
                      fun h' => hzw (remainingVar_inj h')
                    rw [degreeOf_monoMul, degreeOf_scale_unit, ite_eq_right hne,
                      ha z (fun h' => hz (List.mem_cons_of_mem _ h'))]
          · intro a ha
            exact supp_mono (aux_supp q i d images witness ws _ _ initial hinit a ha)
              (fun u hu z hz => hu z (fun h' => hz (List.mem_cons_of_mem _ h')))
termination_by l => l.length

/-- When the bases and right-hand side involve none of the variables in `l`, recursing
through `l` gives the same result as the univariate base solve. -/
theorem aux_eq_nil (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat) (images witness : List ZPoly) :
    ∀ (l : List (Fin n)) (bs : List (MvPoly (n + 1) Int cmp)) (c : MvPoly (n + 1) Int cmp),
      (∀ b ∈ bs, Supp (FreeOf i (· ∈ l)) b) → Supp (FreeOf i (· ∈ l)) c →
        diophantineAux q i cmp' d images witness l bs c =
          diophantineAux q i cmp' d images witness [] bs c
  | [], _, _, _, _ => rfl
  | w :: ws, bs, c, hbs, hc => by
      have hw : ∀ p : MvPoly (n + 1) Int cmp, Supp (FreeOf i (· ∈ w :: ws)) p →
          Supp (fun u => Mono.degreeOf (remainingVar i w) u = 0) p :=
        fun p hp => supp_mono hp (fun u hu => hu w (List.mem_cons_self ..))
      have hws : ∀ p : MvPoly (n + 1) Int cmp, Supp (FreeOf i (· ∈ w :: ws)) p →
          Supp (FreeOf i (· ∈ ws)) p :=
        fun p hp => supp_mono hp (fun u hu z hz => hu z (List.mem_cons_of_mem _ hz))
      have hlow : bs.map (sliceVar (remainingVar i w) 0) = bs := by
        conv => rhs; rw [← List.map_id bs]
        apply List.map_congr_left
        intro b hb
        exact sliceVar_zero_eq (hw b (hbs b hb))
      have hc0 : sliceVar (remainingVar i w) 0 c = c := sliceVar_zero_eq (hw c hc)
      conv => lhs; rw [diophantineAux]
      simp only [hlow, hc0]
      rw [aux_eq_nil q i d images witness ws bs c (fun b hb => hws b (hbs b hb)) (hws c hc)]
      cases h0 : diophantineAux q i cmp' d images witness [] bs c with
      | none => rfl
      | some A0 =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          rw [diophantineAux] at h0
          obtain ⟨_, _, _, h4, hA0⟩ := solveUniChecked_spec h0
          have hA0len : A0.length = bs.length := by rw [hA0, List.length_map, h4]
          have hA0main : ∀ a ∈ A0, Supp (FreeOf i (· ∈ w :: ws)) a := by
            intro a ha
            rw [hA0] at ha
            obtain ⟨F, _, rfl⟩ := List.mem_map.mp ha
            exact supp_mono (supp_embedUni i F) (fun u hu z _ => hu z)
          apply foldlM_const
          intro k
          rw [mvCombination_eq hA0len, comb_eq_dot]
          simp only [Option.bind_some]
          have hrhs : sliceVar (remainingVar i w) (k + 1) (c - dot A0 bs) = 0 :=
            sliceVar_succ_eq_zero (hw _ (supp_sub hc (supp_dot A0 bs hA0main hbs))) k
          rw [hrhs, aux_eq_nil q i d images witness ws bs 0 (fun b hb => hws b (hbs b hb))
            (supp_zero _)]
          rw [diophantineAux, imageAt0_zero]
          obtain ⟨zs, hzs, hzlen, hz0⟩ := solveUniChecked_zero h0
          rw [hzs]
          simp only [Option.bind_some]
          apply tupleAdd_zero
          · rw [List.length_map, hzlen, hA0len]
          · intro r hr
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
            rw [hz0 z hz]
            unfold embedPower
            exact Lean.Grind.Semiring.zero_mul _

/-- Variables `l2` that the bases and right-hand side do not involve can be dropped from
the end of the recursion list without changing the diophantine solve. -/
theorem aux_append (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat) (images witness : List ZPoly)
    (l2 : List (Fin n)) :
    ∀ (l1 : List (Fin n)) (bs : List (MvPoly (n + 1) Int cmp)) (c : MvPoly (n + 1) Int cmp),
      (∀ z ∈ l2, z ∉ l1) →
      (∀ b ∈ bs, Supp (FreeOf i (· ∈ l2)) b) → Supp (FreeOf i (· ∈ l2)) c →
        diophantineAux q i cmp' d images witness (l1 ++ l2) bs c =
          diophantineAux q i cmp' d images witness l1 bs c
  | [], bs, c, _, hbs, hc => by
      rw [List.nil_append]
      exact aux_eq_nil q i d images witness l2 bs c hbs hc
  | w :: ws, bs, c, hdisj, hbs, hc => by
      have hwl2 : w ∉ l2 := fun h => hdisj w h (List.mem_cons_self ..)
      have hdisj' : ∀ z ∈ l2, z ∉ ws := fun z hz h => hdisj z hz (List.mem_cons_of_mem _ h)
      have hslice : ∀ (e : Nat) (p : MvPoly (n + 1) Int cmp), Supp (FreeOf i (· ∈ l2)) p →
          Supp (FreeOf i (· ∈ l2)) (sliceVar (remainingVar i w) e p) :=
        fun e p hp => supp_mono (freeOf_sliceVar w e hp) (fun u hu z hz => hu z (Or.inr hz))
      have hlow : ∀ b ∈ bs.map (sliceVar (remainingVar i w) 0),
          Supp (FreeOf i (· ∈ l2)) b := by
        intro b hb
        obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
        exact hslice 0 b' (hbs b' hb')
      rw [List.cons_append]
      conv => lhs; rw [diophantineAux]
      conv => rhs; rw [diophantineAux]
      dsimp only
      rw [aux_append q i d images witness l2 ws _ _ hdisj' hlow (hslice 0 c hc)]
      cases hinit : diophantineAux q i cmp' d images witness ws
          (bs.map (sliceVar (remainingVar i w) 0)) (sliceVar (remainingVar i w) 0 c) with
      | none => rfl
      | some initial =>
          simp only [Option.bind_eq_bind, Option.bind_some]
          apply foldlM_congr_inv (fun cur => ∀ a ∈ cur, Supp (FreeOf i (· ∈ l2)) a)
          · intro cur k hcur
            cases hsum : mvCombination? cur bs with
            | none => simp
            | some sum =>
                simp only [Option.bind_some]
                have hs : Supp (FreeOf i (· ∈ l2)) sum := by
                  rw [mvCombination_some hsum]
                  exact supp_dot cur bs hcur hbs
                rw [aux_append q i d images witness l2 ws _ _ hdisj' hlow
                  (hslice (k + 1) _ (supp_sub hc hs))]
          · intro cur k next hcur hstep
            cases hsum : mvCombination? cur bs with
            | none => simp [hsum] at hstep
            | some sum =>
                cases hcor : diophantineAux q i cmp' d images witness ws
                    (bs.map (sliceVar (remainingVar i w) 0))
                    (sliceVar (remainingVar i w) (k + 1) (c - sum)) with
                | none => simp [hsum, hcor] at hstep
                | some cor =>
                    simp only [hsum, hcor, Option.bind_some] at hstep
                    refine tupleAdd_supp hstep hcur ?_
                    intro r hr
                    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
                    have hxs := aux_supp q i d images witness ws _ _ cor hcor x hx
                    refine supp_mono (supp_embedPower _ (k + 1) hxs) ?_
                    rintro u ⟨a, ha, rfl⟩ z hz
                    have hzw : z ≠ w := fun h' => hwl2 (h' ▸ hz)
                    have hne : remainingVar i z ≠ remainingVar i w :=
                      fun h' => hzw (remainingVar_inj h')
                    rw [degreeOf_monoMul, degreeOf_scale_unit, ite_eq_right hne, ha z (hdisj' z hz)]
          · intro a ha
            exact supp_mono (aux_supp q i d images witness ws _ _ initial hinit a ha)
              (fun u hu z hz => hu z (hdisj' z hz))

/-- A variable lies in the first `y` entries of `List.finRange n` exactly when its index is
below `y`. -/
theorem mem_take_finRange {y : Nat} {z : Fin n} :
    z ∈ (List.finRange n).take y ↔ z.val < y := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.getElem_finRange, Fin.val_cast]
    simp at hj
    omega
  · intro h
    refine ⟨z.val, by simp; omega, ?_⟩
    apply Fin.ext
    simp

/-- A variable lies in `(List.finRange n).drop y` exactly when its index is at least `y`. -/
theorem mem_drop_finRange {y : Nat} {z : Fin n} :
    z ∈ (List.finRange n).drop y ↔ y ≤ z.val := by
  rw [List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simp only [List.getElem_finRange, Fin.val_cast]
    omega
  · intro h
    refine ⟨z.val - y, by simp; omega, ?_⟩
    apply Fin.ext
    simp only [List.getElem_finRange, Fin.val_cast]
    omega

/-- A prefix solve agrees with the full solve when the bases and right-hand
side omit every variable from position `y` on. -/
theorem diophantinePrefix_eq {q : Nat} {i : Fin (n + 1)} {d : Fin n → Nat}
    {bs : List (MvPoly (n + 1) Int cmp)} {images witness : List ZPoly}
    {c : MvPoly (n + 1) Int cmp} (y : Nat)
    (hbs : ∀ b ∈ bs, Supp (FreeOf i (fun z => y ≤ z.val)) b)
    (hc : Supp (FreeOf i (fun z => y ≤ z.val)) c) :
    diophantinePrefix q i cmp' y d bs images witness c =
      diophantine q i cmp' d bs images witness c := by
  have hfree : ∀ p : MvPoly (n + 1) Int cmp, Supp (FreeOf i (fun z => y ≤ z.val)) p →
      Supp (FreeOf i (· ∈ (List.finRange n).drop y)) p :=
    fun p hp => supp_mono hp (fun u hu z hz => hu z (mem_drop_finRange.mp hz))
  have haux : diophantineAux q i cmp' d images witness (List.finRange n) bs c =
      diophantineAux q i cmp' d images witness ((List.finRange n).take y) bs c := by
    conv => lhs; rw [← List.take_append_drop y (List.finRange n)]
    exact aux_append q i d images witness _ _ bs c
      (fun z hz h => Nat.lt_irrefl _
        (Nat.lt_of_lt_of_le (mem_take_finRange.mp h) (mem_drop_finRange.mp hz)))
      (fun b hb => hfree b (hbs b hb)) (hfree c hc)
  have ht : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  unfold diophantine diophantinePrefix
  rw [ht, haux]

/-- A prefix solve introduces no variable from position `y` on. -/
theorem diophantinePrefix_supp {q : Nat} {i : Fin (n + 1)} {d : Fin n → Nat}
    {bs : List (MvPoly (n + 1) Int cmp)} {images witness : List ZPoly}
    {c : MvPoly (n + 1) Int cmp} {y : Nat} {ans : List (MvPoly (n + 1) Int cmp)}
    (h : diophantinePrefix q i cmp' y d bs images witness c = some ans) :
    ∀ a ∈ ans, Supp (FreeOf i (fun z => y ≤ z.val)) a := by
  unfold diophantinePrefix at h
  cases haux : diophantineAux q i cmp' d images witness ((List.finRange n).take y) bs c with
  | none => simp [haux] at h
  | some answer =>
      have hans : answer = ans := by
        simp [haux] at h
        exact h.2.2.2
      subst hans
      intro a ha
      exact supp_mono (aux_supp q i d images witness _ bs c answer haux a ha)
        (fun u hu z hz => hu z (fun h' => Nat.lt_irrefl _
          (Nat.lt_of_lt_of_le (mem_take_finRange.mp h') hz)))

/-! # Stopping the diophantine recursion early

Each level of `diophantineAux` corrects every power of its variable up to the
box degree, although the solution usually has lower degree.  Once the
remaining right-hand side `c - Σ Δ_j b_j` vanishes, every later correction
solves a zero equation; when that solve returns zeros the remaining steps
are the identity.  `diophantineAuxFast` stops there, after checking at run
time that the zero equation returns zeros, and `diophantinePrefix` runs it
through `@[csimp]`.  FLINT's `fmpz_mpoly_pfrac` stops on the same test. -/

/-- A solve of the zero equation that returns all zeros, of the tuple's
length. -/
def zeroSolve (current : List (MvPoly (n + 1) Int cmp)) :
    Option (List (MvPoly (n + 1) Int cmp)) → Bool
  | some zs => zs.length == current.length && zs.all (· == 0)
  | none => false

/-- If `zeroSolve` accepts a solve result, the result is a tuple of zeros with the length
of `current`. -/
theorem zeroSolve_spec {current : List (MvPoly (n + 1) Int cmp)}
    {zs? : Option (List (MvPoly (n + 1) Int cmp))}
    (h : zeroSolve current zs? = true) :
    ∃ zs, zs? = some zs ∧ zs.length = current.length ∧ ∀ z ∈ zs, z = 0 := by
  cases zs? with
  | none => simp [zeroSolve] at h
  | some zs =>
      simp only [zeroSolve, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      exact ⟨zs, rfl, h.1, h.2⟩

/-- One level of the early-stopping recursion: correct every power of
`selected` up to `D`, solving each slice with `solve`, and stop once the
remaining right-hand side is zero and `solve 0` returns zeros. -/
def stopFold (solve : MvPoly (n + 1) Int cmp → Option (List (MvPoly (n + 1) Int cmp)))
    (selected : Fin (n + 1)) (D : Nat) (bs : List (MvPoly (n + 1) Int cmp))
    (c : MvPoly (n + 1) Int cmp) (initial : List (MvPoly (n + 1) Int cmp)) :
    Option (List (MvPoly (n + 1) Int cmp)) :=
  foldlMUntil (fun current => mvCombination? current bs)
    (fun current sum? => match sum? with
      | some sum => c - sum == 0 && zeroSolve current (solve 0)
      | none => false)
    (fun current sum? k => do
      let sum ← sum?
      let correction ← solve (sliceVar selected (k + 1) (c - sum))
      tupleAdd? current (correction.map (embedPower selected (k + 1))))
    (List.range D) initial

/-- `diophantineAux`, stopping each level once its remaining right-hand side
is zero and the zero equation one level down is solved by zeros. -/
def diophantineAuxStop (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (d : Fin n → Nat) (images witness : List ZPoly) :
    List (Fin n) → List (MvPoly (n + 1) Int cmp) →
      MvPoly (n + 1) Int cmp →
        Option (List (MvPoly (n + 1) Int cmp))
  | [], bs, c =>
      solveUniChecked? q i cmp' bs.length images witness
        (imageAt i cmp' (fun _ => 0) c)
  | y :: ys, bs, c => do
      let selected := remainingVar i y
      let lowerBs := bs.map (sliceVar selected 0)
      let initial ← diophantineAuxStop q i cmp' d images witness ys lowerBs
        (sliceVar selected 0 c)
      stopFold (diophantineAuxStop q i cmp' d images witness ys lowerBs)
        selected (d y) bs c initial

/-- The early-stopping recursion `diophantineAuxStop` computes the same result as
`diophantineAux`. -/
theorem diophantineAux_eq_stop (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat)
    (images witness : List ZPoly) :
    ∀ (l : List (Fin n)) (bs : List (MvPoly (n + 1) Int cmp))
      (c : MvPoly (n + 1) Int cmp),
      diophantineAux q i cmp' d images witness l bs c =
        diophantineAuxStop q i cmp' d images witness l bs c
  | [], bs, c => by
      rw [diophantineAux, diophantineAuxStop]
  | y :: ys, bs, c => by
      have ih : ∀ bs, diophantineAux q i cmp' d images witness ys bs =
          diophantineAuxStop q i cmp' d images witness ys bs :=
        fun bs => funext (diophantineAux_eq_stop q i d images witness ys bs)
      rw [diophantineAux, diophantineAuxStop]
      simp only [ih]
      congr 1
      funext initial
      unfold stopFold
      rw [foldlMUntil_eq]
      intro current hstop k
      cases hsum : mvCombination? current bs with
      | none => simp [hsum] at hstop
      | some sum =>
          simp only [hsum, Bool.and_eq_true, beq_iff_eq] at hstop
          obtain ⟨hzero, hsolve⟩ := hstop
          obtain ⟨zs, hzs, hlen, hall⟩ := zeroSolve_spec hsolve
          simp only [Option.bind_eq_bind, Option.bind_some, hzero, sliceVar_zero, hzs]
          apply tupleAdd_zero
          · rw [List.length_map, hlen]
          · intro r hr
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
            rw [hall z hz, embedPower_zero]

/-! # Carrying the remaining right-hand side

`diophantineAuxStop` forms `Σ Δ_j b_j` from scratch at every step of a
level, although a step changes each `Δ_j` by one slice. `diophantineAuxFast`
carries the remaining right-hand side `c - Σ Δ_j b_j` instead and subtracts
`Σ_j r_j b_j` for the raised corrections `r_j` of each step, which multiplies
slices by the bases instead of whole solutions. FLINT's `fmpz_mpoly_pfrac`
updates its error the same way. The top level also hands its remaining
right-hand side to `diophantinePrefixFast`, whose final check then needs no
further products. -/

/-- Adding the corrections `rs` to `xs` adds their combination to the
combination of `xs`. -/
theorem mvCombination_tupleAdd :
    ∀ {xs rs ys bs : List (MvPoly (n + 1) Int cmp)} {sum : MvPoly (n + 1) Int cmp},
      tupleAdd? xs rs = some ys → mvCombination? xs bs = some sum →
        mvCombination? ys bs = (mvCombination? rs bs).map (sum + ·)
  | [], [], ys, bs, sum, hadd, hcomb => by
      cases bs with
      | nil =>
          simp only [tupleAdd?, Option.some.injEq] at hadd
          simp only [mvCombination?, Option.some.injEq] at hcomb
          subst hadd hcomb
          simp only [mvCombination?, Option.map_some, Option.some.injEq]
          grind
      | cons b bs => simp [mvCombination?] at hcomb
  | a :: as, r :: rs, ys, bs, sum, hadd, hcomb => by
      cases bs with
      | nil => simp [mvCombination?] at hcomb
      | cons b bs =>
          simp only [tupleAdd?, Option.bind_eq_bind] at hadd
          cases htail : tupleAdd? as rs with
          | none => simp [htail] at hadd
          | some tail =>
              simp only [htail, Option.bind_some, Option.some.injEq] at hadd
              subst hadd
              simp only [mvCombination?, Option.bind_eq_bind] at hcomb ⊢
              cases hst : mvCombination? as bs with
              | none => simp [hst] at hcomb
              | some st =>
                  simp only [hst, Option.bind_some, Option.some.injEq] at hcomb
                  subst hcomb
                  rw [mvCombination_tupleAdd htail hst]
                  cases mvCombination? rs bs with
                  | none => rfl
                  | some t =>
                      simp only [Option.map_some, Option.bind_some, Option.some.injEq]
                      grind
  | [], _ :: _, _, _, _, hadd, _ => by simp [tupleAdd?] at hadd
  | _ :: _, [], _, _, _, hadd, _ => by simp [tupleAdd?] at hadd

/-- The remaining right-hand side `c - Σ Δ_j b_j` of a tuple. -/
def remainder (bs : List (MvPoly (n + 1) Int cmp)) (c : MvPoly (n + 1) Int cmp)
    (xs : List (MvPoly (n + 1) Int cmp)) : Option (MvPoly (n + 1) Int cmp) :=
  (mvCombination? xs bs).map (c - ·)

/-- `stopFold`, carrying the remaining right-hand side. -/
def carryFold (solve : MvPoly (n + 1) Int cmp → Option (List (MvPoly (n + 1) Int cmp)))
    (selected : Fin (n + 1)) (D : Nat) (bs : List (MvPoly (n + 1) Int cmp))
    (c : MvPoly (n + 1) Int cmp) (initial : List (MvPoly (n + 1) Int cmp)) :
    Option (List (MvPoly (n + 1) Int cmp) × Option (MvPoly (n + 1) Int cmp)) :=
  foldlMUntil
    (fun (state : List (MvPoly (n + 1) Int cmp) × Option (MvPoly (n + 1) Int cmp)) =>
      state.2)
    (fun state rem? => match rem? with
      | some rem => rem == 0 && zeroSolve state.1 (solve 0)
      | none => false)
    (fun state rem? k => do
      let rem ← rem?
      let correction ← solve (sliceVar selected (k + 1) rem)
      let raised := correction.map (embedPower selected (k + 1))
      let next ← tupleAdd? state.1 raised
      pure (next, (mvCombination? raised bs).map (rem - ·)))
    (List.range D) (initial, remainder bs c initial)

/-- `carryFold` returns the result of `stopFold` together with its remaining
right-hand side. -/
theorem carryFold_eq
    (solve : MvPoly (n + 1) Int cmp → Option (List (MvPoly (n + 1) Int cmp)))
    (selected : Fin (n + 1)) (D : Nat) (bs : List (MvPoly (n + 1) Int cmp))
    (c : MvPoly (n + 1) Int cmp) (initial : List (MvPoly (n + 1) Int cmp)) :
    carryFold solve selected D bs c initial =
      (stopFold solve selected D bs c initial).map
        fun y => (y, remainder bs c y) := by
  unfold carryFold stopFold
  rw [foldlMUntil_carry (remainder bs c)]
  · intro x
    unfold remainder
    cases mvCombination? x bs <;> rfl
  · intro x b
    unfold remainder
    cases hsum : mvCombination? x bs with
    | none => rfl
    | some sum =>
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
        cases solve (sliceVar selected (b + 1) (c - sum)) with
        | none => rfl
        | some correction =>
            simp only [Option.bind_some]
            cases hadd : tupleAdd? x (correction.map (embedPower selected (b + 1))) with
            | none => rfl
            | some next =>
                simp only [Option.bind_some, Option.map_some]
                rw [mvCombination_tupleAdd hadd hsum]
                cases mvCombination? (correction.map (embedPower selected (b + 1))) bs with
                | none => rfl
                | some t =>
                    simp only [Option.map_some]
                    have h : c - sum - t = c - (sum + t) := by grind
                    rw [h]
                    rfl

/-- `diophantineAuxStop` with each level's remaining right-hand side carried
through `carryFold`. -/
def diophantineAuxFast (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (d : Fin n → Nat) (images witness : List ZPoly) :
    List (Fin n) → List (MvPoly (n + 1) Int cmp) →
      MvPoly (n + 1) Int cmp →
        Option (List (MvPoly (n + 1) Int cmp))
  | [], bs, c =>
      solveUniChecked? q i cmp' bs.length images witness
        (imageAt i cmp' (fun _ => 0) c)
  | y :: ys, bs, c => do
      let selected := remainingVar i y
      let lowerBs := bs.map (sliceVar selected 0)
      let initial ← diophantineAuxFast q i cmp' d images witness ys lowerBs
        (sliceVar selected 0 c)
      let final ← carryFold (diophantineAuxFast q i cmp' d images witness ys lowerBs)
        selected (d y) bs c initial
      pure final.1

/-- Carrying the remaining right-hand side does not change the result of
`diophantineAuxStop`. -/
theorem diophantineAuxStop_eq_fast (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat)
    (images witness : List ZPoly) :
    ∀ (l : List (Fin n)) (bs : List (MvPoly (n + 1) Int cmp))
      (c : MvPoly (n + 1) Int cmp),
      diophantineAuxStop q i cmp' d images witness l bs c =
        diophantineAuxFast q i cmp' d images witness l bs c
  | [], bs, c => by
      rw [diophantineAuxStop, diophantineAuxFast]
  | y :: ys, bs, c => by
      have ih : ∀ bs, diophantineAuxStop q i cmp' d images witness ys bs =
          diophantineAuxFast q i cmp' d images witness ys bs :=
        fun bs => funext (diophantineAuxStop_eq_fast q i d images witness ys bs)
      rw [diophantineAuxStop, diophantineAuxFast]
      simp only [ih]
      congr 1
      funext initial
      rw [carryFold_eq]
      cases stopFold _ _ _ _ _ initial <;> rfl

/-- `diophantineAuxFast` computes the same result as `diophantineAux`. -/
theorem diophantineAux_eq_fast (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat)
    (images witness : List ZPoly) (l : List (Fin n))
    (bs : List (MvPoly (n + 1) Int cmp)) (c : MvPoly (n + 1) Int cmp) :
    diophantineAux q i cmp' d images witness l bs c =
      diophantineAuxFast q i cmp' d images witness l bs c :=
  (diophantineAux_eq_stop q i d images witness l bs c).trans
    (diophantineAuxStop_eq_fast q i d images witness l bs c)

/-- `diophantineAuxFast`, also returning the top level's remaining
right-hand side. -/
def diophantineAuxRem (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (d : Fin n → Nat) (images witness : List ZPoly) :
    List (Fin n) → List (MvPoly (n + 1) Int cmp) →
      MvPoly (n + 1) Int cmp →
        Option (List (MvPoly (n + 1) Int cmp) × Option (MvPoly (n + 1) Int cmp))
  | [], bs, c =>
      (diophantineAuxFast q i cmp' d images witness [] bs c).map
        fun y => (y, remainder bs c y)
  | y :: ys, bs, c => do
      let selected := remainingVar i y
      let lowerBs := bs.map (sliceVar selected 0)
      let initial ← diophantineAuxFast q i cmp' d images witness ys lowerBs
        (sliceVar selected 0 c)
      carryFold (diophantineAuxFast q i cmp' d images witness ys lowerBs)
        selected (d y) bs c initial

/-- `diophantineAuxRem` returns the result of `diophantineAuxFast` together with
the top level's remaining right-hand side. -/
theorem diophantineAuxRem_eq (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat)
    (images witness : List ZPoly) (l : List (Fin n))
    (bs : List (MvPoly (n + 1) Int cmp)) (c : MvPoly (n + 1) Int cmp) :
    diophantineAuxRem q i cmp' d images witness l bs c =
      (diophantineAuxFast q i cmp' d images witness l bs c).map
        fun y => (y, remainder bs c y) := by
  cases l with
  | nil => rfl
  | cons y ys =>
      rw [diophantineAuxRem, diophantineAuxFast]
      dsimp only
      cases diophantineAuxFast q i cmp' d images witness ys
          (bs.map (sliceVar (remainingVar i y) 0))
          (sliceVar (remainingVar i y) 0 c) with
      | none => rfl
      | some initial =>
          simp only [Option.bind_eq_bind, Option.bind_some, carryFold_eq]
          cases stopFold _ _ _ _ _ initial <;> rfl

/-- `checkDiophantine`, read off the remaining right-hand side. -/
def checkRemainder (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat) :
    Option (MvPoly (n + 1) Int cmp) → Bool
  | some rem => reduceMod q (truncate i d (-rem)) == 0
  | none => false

/-- `checkDiophantine` is `checkRemainder` applied to the remaining right-hand
side. -/
theorem checkDiophantine_eq (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat)
    (bs answer : List (MvPoly (n + 1) Int cmp)) (c : MvPoly (n + 1) Int cmp) :
    checkDiophantine q i d bs answer c =
      checkRemainder q i d (remainder bs c answer) := by
  unfold checkDiophantine remainder
  cases mvCombination? answer bs with
  | none => rfl
  | some sum =>
      simp only [Option.map_some, checkRemainder]
      have h : sum - c = -(c - sum) := by grind
      rw [h]

/-- `diophantinePrefix` with the early-stopping recursion and the final
check read off the carried remainder. -/
def diophantinePrefixFast (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (count : Nat) (d : Fin n → Nat)
    (bs : List (MvPoly (n + 1) Int cmp))
    (images witness : List ZPoly) (c : MvPoly (n + 1) Int cmp) :
    Option (List (MvPoly (n + 1) Int cmp)) := do
  if q ≤ 1 || images.isEmpty || images.length != witness.length ||
      images.length != bs.length then none else pure ()
  let (answer, rem?) ← diophantineAuxRem q i cmp' d images witness
    ((List.finRange n).take count) bs c
  if !mvDegreeBounded i images answer then none
  else if !checkRemainder q i d rem? then none
  else some answer

/-- Compile `diophantinePrefix` to the early-stopping `diophantinePrefixFast`. -/
@[csimp] theorem diophantinePrefix_eq_fast :
    @diophantinePrefix = @diophantinePrefixFast := by
  funext n cmp _ q i cmp' _ count d bs images witness c
  simp only [diophantinePrefix, diophantinePrefixFast, diophantineAux_eq_fast,
    diophantineAuxRem_eq]
  cases diophantineAuxFast q i cmp' d images witness
      ((List.finRange n).take count) bs c with
  | none => rfl
  | some answer =>
      simp only [Option.map_some, checkDiophantine_eq]
      split <;> rfl

/-! # Ticked twins -/

/-- Ticked twin of `carryFold`, running `tick` before each carry step. -/
def carryFoldM {m : Type → Type} [Monad m] (tick : m PUnit)
    (solve : MvPoly (n + 1) Int cmp → OptionT m (List (MvPoly (n + 1) Int cmp)))
    (selected : Fin (n + 1)) (bs : List (MvPoly (n + 1) Int cmp)) :
    List Nat → List (MvPoly (n + 1) Int cmp) × Option (MvPoly (n + 1) Int cmp) →
      OptionT m (List (MvPoly (n + 1) Int cmp) × Option (MvPoly (n + 1) Int cmp))
  | [], state => pure state
  | k :: ks, state => do
      tick
      let halted ← match state.2 with
        | some rem =>
          if rem == 0 then do
            let zs ← OptionT.lift (solve 0).run
            pure (zeroSolve state.1 zs)
          else pure false
        | none => pure false
      if halted then pure state
      else
        let some rem := state.2 | failure
        let correction ← solve (sliceVar selected (k + 1) rem)
        let raised := correction.map (embedPower selected (k + 1))
        let some next := tupleAdd? state.1 raised | failure
        carryFoldM tick solve selected bs ks (next, (mvCombination? raised bs).map (rem - ·))

/-- Ticked twin of `diophantineAuxFast`, running `tick` before each carry step
of every level. -/
def diophantineAuxFastM {m : Type → Type} [Monad m] (tick : m PUnit) (q : Nat)
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (d : Fin n → Nat) (images witness : List ZPoly) :
    List (Fin n) → List (MvPoly (n + 1) Int cmp) →
      MvPoly (n + 1) Int cmp → OptionT m (List (MvPoly (n + 1) Int cmp))
  | [], bs, c =>
      OptionT.mk (pure (solveUniChecked? q i cmp' bs.length images witness
        (imageAt i cmp' (fun _ => 0) c)))
  | y :: ys, bs, c => do
      let selected := remainingVar i y
      let lowerBs := bs.map (sliceVar selected 0)
      let initial ← diophantineAuxFastM tick q i cmp' d images witness ys lowerBs
        (sliceVar selected 0 c)
      let final ← carryFoldM tick (diophantineAuxFastM tick q i cmp' d images witness ys lowerBs)
        selected bs (List.range (d y)) (initial, remainder bs c initial)
      pure final.1

/-- Ticked twin of `diophantinePrefixFast`. Its answer is untrusted. -/
def diophantinePrefixM {m : Type → Type} [Monad m] (tick : m PUnit) (q : Nat)
    (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (count : Nat) (d : Fin n → Nat)
    (bs : List (MvPoly (n + 1) Int cmp))
    (images witness : List ZPoly) (c : MvPoly (n + 1) Int cmp) :
    OptionT m (List (MvPoly (n + 1) Int cmp)) := do
  if q ≤ 1 || images.isEmpty || images.length != witness.length ||
      images.length != bs.length then failure
  let (answer, rem?) ← match (List.finRange n).take count with
    | [] => do
      let answer ← diophantineAuxFastM tick q i cmp' d images witness [] bs c
      pure (answer, remainder bs c answer)
    | y :: ys => do
      let selected := remainingVar i y
      let lowerBs := bs.map (sliceVar selected 0)
      let initial ← diophantineAuxFastM tick q i cmp' d images witness ys lowerBs
        (sliceVar selected 0 c)
      carryFoldM tick (diophantineAuxFastM tick q i cmp' d images witness ys lowerBs)
        selected bs (List.range (d y)) (initial, remainder bs c initial)
  if !mvDegreeBounded i images answer then failure
  else if !checkRemainder q i d rem? then failure
  else pure answer

end Hex.MvHensel.Frame
