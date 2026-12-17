/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel.Uni
import HexMvGcd.Cert

@[expose] public section

/-!
The recursive multivariate diophantine solver used by the Hensel stage loop.

At one recursion level, `sliceVar y 0` sets the selected non-main variable to
zero.  After solving that smaller problem, the solver corrects one power of
`y` at a time.  The coefficient at each power is again a problem in one fewer
active variable, and the recursion bottoms out in `solveUni`.

Every partial operation is represented by `Option`: unequal tuples are never
zipped or truncated, and a univariate right-hand side outside the degree range
of the partial-fraction map stops the computation.
-/

namespace Hex.MvHensel

open Hex
open Hex.MvPoly

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp] [IsMonomialOrder cmp']

/-! # Slicing and embedding -/

/-- The coefficient of `x_j ^ e`, kept in the original arity with `x_j`
removed from every retained monomial. -/
def sliceVar (j : Fin (n + 1)) (e : Nat)
    (p : MvPoly (n + 1) Int cmp) : MvPoly (n + 1) Int cmp :=
  p.foldTerms
    (fun acc m c =>
      if Mono.degreeOf j m = e then
        acc.addMonomial (MvPoly.insertVar j 0 (MvPoly.removeVar j m)) c
      else acc)
    0

/-- Multiply a coefficient slice by the power which places it back at its
original coordinate. -/
def embedPower (j : Fin (n + 1)) (e : Nat)
    (p : MvPoly (n + 1) Int cmp) : MvPoly (n + 1) Int cmp :=
  p * X j ^ e

/-- Embed an integer univariate polynomial in the selected main variable. -/
def embedUni (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (f : ZPoly) : MvPoly (n + 1) Int cmp :=
  MvPoly.ofUnivariate (cmp := cmp) i cmp'
    (DensePoly.ofCoeffs (f.toArray.map fun c => MvPoly.C c))

/-! # Checked tuple arithmetic -/

/-- Add two polynomial tuples, rejecting unequal lengths. -/
def tupleAdd? :
    List (MvPoly (n + 1) Int cmp) →
      List (MvPoly (n + 1) Int cmp) →
        Option (List (MvPoly (n + 1) Int cmp))
  | [], [] => some []
  | a :: as, b :: bs => do
      let tail ← tupleAdd? as bs
      some ((a + b) :: tail)
  | _, _ => none

/-- Form `Σ_j coefficients[j] * bases[j]`, rejecting unequal lengths. -/
def mvCombination? :
    List (MvPoly (n + 1) Int cmp) →
      List (MvPoly (n + 1) Int cmp) →
        Option (MvPoly (n + 1) Int cmp)
  | [], [] => some 0
  | a :: as, b :: bs => do
      let tail ← mvCombination? as bs
      some (a * b + tail)
  | _, _ => none

/-- Whether a reduced univariate right-hand side lies in the image of the
degree-bounded partial-fraction map.  The zero polynomial is below every
degree; a zero product has no usable degree bound. -/
def uniRange (q : Nat) (images : List ZPoly) (c : ZPoly) : Bool :=
  match (uniProduct images).degree? with
  | none => false
  | some bound =>
      match (reduceUni q c).degree? with
      | none => true
      | some degree => degree < bound

/-- The base solve, including the degree-range and tuple-length checks which
turn the total `solveUni` primitive into the partial public operation needed
by the multivariate recursion. -/
def solveUniChecked? (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (count : Nat) (images witness : List ZPoly) (c : ZPoly) :
    Option (List (MvPoly (n + 1) Int cmp)) :=
  if images.length != count || witness.length != count then none
  else if !uniRange q images c then none
  else
    let answer := solveUni q images witness c
    if answer.length != count then none
    else some (answer.map (embedUni (cmp := cmp) i cmp'))

/-! # Variable recursion -/

/-- Recursive worker.  `active` lists the non-main variables still present.
The public entry point supplies every remaining variable exactly once. -/
def diophantineAux (q : Nat) (i : Fin (n + 1))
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
      let initial ← diophantineAux q i cmp' d images witness ys lowerBs
        (sliceVar selected 0 c)
      (List.range (d y)).foldlM
        (fun current k => do
          let sum ← mvCombination? current bs
          let rhs := sliceVar selected (k + 1) (c - sum)
          let correction ←
            diophantineAux q i cmp' d images witness ys lowerBs rhs
          let raised := correction.map (embedPower selected (k + 1))
          tupleAdd? current raised)
        initial
termination_by active => active.length

/-- Check the main-variable degree bounds of a candidate tuple. -/
def mvDegreeBounded (i : Fin (n + 1)) (images : List ZPoly)
    (answer : List (MvPoly (n + 1) Int cmp)) : Bool :=
  images.length == answer.length &&
    (List.range images.length).all fun j =>
      MvPoly.degreeOf i (answer.getD j 0) <
        (images.getD j 0).natDegree

/-- Check the computed equation throughout the requested truncation box. -/
def checkDiophantine (q : Nat) (i : Fin (n + 1)) (d : Fin n → Nat)
    (bs answer : List (MvPoly (n + 1) Int cmp))
    (c : MvPoly (n + 1) Int cmp) : Bool :=
  match mvCombination? answer bs with
  | none => false
  | some sum => reduceMod q (truncate i d (sum - c)) == 0

/-- Solve `Σ_j Δ_j b_j ≡ c (mod q)` by recursing through the first `count`
non-main variables, then check the result inside the full degree box `d`.
Callers may omit a future-variable suffix known not to occur in the bases or
right-hand side; the unchanged final checker rejects an incorrect omission. -/
def diophantinePrefix (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (count : Nat) (d : Fin n → Nat)
    (bs : List (MvPoly (n + 1) Int cmp))
    (images witness : List ZPoly) (c : MvPoly (n + 1) Int cmp) :
    Option (List (MvPoly (n + 1) Int cmp)) := do
  if q ≤ 1 || images.isEmpty || images.length != witness.length ||
      images.length != bs.length then none else pure ()
  let answer ← diophantineAux q i cmp' d images witness
    ((List.finRange n).take count) bs c
  if !mvDegreeBounded i images answer then none
  else if !checkDiophantine q i d bs answer c then none
  else some answer

/-- Solve `Σ_j Δ_j b_j ≡ c (mod q)` inside the non-main degree box `d`,
with `deg_i Δ_j < deg images[j]`.  A malformed tuple, an out-of-range
recursive right-hand side, or a failed final equation returns `none`. -/
def diophantine (q : Nat) (i : Fin (n + 1))
    (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (d : Fin n → Nat) (bs : List (MvPoly (n + 1) Int cmp))
    (images witness : List ZPoly) (c : MvPoly (n + 1) Int cmp) :
    Option (List (MvPoly (n + 1) Int cmp)) :=
  diophantinePrefix q i cmp' n d bs images witness c

/-! # Monomial coordinates -/

/-- Distinct remaining variables are inserted at distinct positions. -/
theorem remainingVar_inj {i : Fin (n + 1)} {y z : Fin n}
    (h : remainingVar i y = remainingVar i z) : y = z := by
  have hv := congrArg Fin.val h
  unfold remainingVar at hv
  apply Fin.ext
  split at hv <;> split at hv <;> simp at hv <;> omega

/-- Removing the main variable reads the remaining coordinates. -/
theorem degreeOf_removeVar (i : Fin (n + 1)) (u : Mono (n + 1)) (y : Fin n) :
    Mono.degreeOf y (removeVar i u) = Mono.degreeOf (remainingVar i y) u := by
  unfold Mono.degreeOf removeVar remainingVar
  split <;> simp_all

/-- Monomials are determined by their exponents. -/
theorem mono_ext {k : Nat} {a b : Mono k}
    (h : ∀ w, Mono.degreeOf w a = Mono.degreeOf w b) : a = b := by
  apply Vector.ext
  intro l hl
  exact h ⟨l, hl⟩

/-- Away from the inserted coordinate, insertion ignores the inserted
exponent. -/
theorem degreeOf_insertVar_ne {v w : Fin (n + 1)} (h : w ≠ v) (e e' : Nat)
    (m : Mono n) :
    Mono.degreeOf w (MvPoly.insertVar v e m) =
      Mono.degreeOf w (MvPoly.insertVar v e' m) := by
  have hval : w.val ≠ v.val := fun hv => h (Fin.ext hv)
  unfold Mono.degreeOf MvPoly.insertVar
  simp [hval]

/-- Replace the exponent of `v` in `u` by `e`. -/
def setDeg (v : Fin (n + 1)) (e : Nat) (u : Mono (n + 1)) : Mono (n + 1) :=
  MvPoly.insertVar v e (MvPoly.removeVar v u)

/-- After `setDeg v e u`, the exponent of `v` is `e`. -/
@[simp] theorem degreeOf_setDeg (v : Fin (n + 1)) (e : Nat)
    (u : Mono (n + 1)) : Mono.degreeOf v (setDeg v e u) = e :=
  MvPoly.degreeOf_insertVar v e _

/-- `setDeg v e` leaves the exponent of every variable other than `v`
unchanged. -/
theorem degreeOf_setDeg_ne {v w : Fin (n + 1)} (h : w ≠ v) (e : Nat)
    (u : Mono (n + 1)) :
    Mono.degreeOf w (setDeg v e u) = Mono.degreeOf w u := by
  unfold setDeg
  rw [degreeOf_insertVar_ne h e (Mono.degreeOf v u),
    MvPoly.insertVar_removeVar]

/-- Setting the exponent of `v` to its current value returns the monomial
unchanged. -/
@[simp] theorem setDeg_self (v : Fin (n + 1)) (u : Mono (n + 1)) :
    setDeg v (Mono.degreeOf v u) u = u :=
  MvPoly.insertVar_removeVar v u

/-- Of two successive `setDeg v` updates, only the outer one is visible. -/
@[simp] theorem setDeg_setDeg (v : Fin (n + 1)) (e e' : Nat)
    (u : Mono (n + 1)) : setDeg v e (setDeg v e' u) = setDeg v e u := by
  unfold setDeg
  rw [MvPoly.removeVar_insertVar]

/-- `setDeg` agrees with a monomial whenever it fixes every coordinate. -/
theorem setDeg_eq_of_degreeOf {v : Fin (n + 1)} {e : Nat} {u : Mono (n + 1)}
    (h : Mono.degreeOf v u = e) : setDeg v e u = u := by
  subst e
  exact setDeg_self v u

/-! # Coefficients of the solver operations -/

/-- The coefficient at `u` of a guarded fold that adds `t.2` at `g t.1` for each term `t` passing
`P` is the coefficient of `init` plus the sum of the coefficients `t.2` of the terms passing
`P` with `g t.1 = u`. -/
private theorem coeff_foldl_guard (P : Mono (n + 1) → Prop) [DecidablePred P]
    (g : Mono (n + 1) → Mono (n + 1)) (ts : List (Mono (n + 1) × Int))
    (init : MvPoly (n + 1) Int cmp) (u : Mono (n + 1)) :
    MvPoly.coeff u (ts.foldl
        (fun acc t => if P t.1 then acc.addMonomial (g t.1) t.2 else acc)
        init) =
      (ts.filter (fun t => decide (P t.1 ∧ g t.1 = u))).foldl
        (fun acc t => acc + t.2) (MvPoly.coeff u init) := by
  induction ts generalizing init with
  | nil => rfl
  | cons t ts ih =>
      rw [List.foldl_cons, ih]
      by_cases hP : P t.1
      · by_cases hg : g t.1 = u
        · simp [hP, hg, MvPoly.coeff_addMonomial]
        · have hu : u ≠ g t.1 := fun h => hg h.symm
          simp [hP, hg, hu, MvPoly.coeff_addMonomial]
      · simp [hP]

/-- For `u` free of `x_j`, a monomial `m` has exponent `e` in `x_j` and reduces to `u` when that
exponent is set to `0` exactly when `m = setDeg j e u`. -/
private theorem slice_key {j : Fin (n + 1)} {e : Nat} {u m : Mono (n + 1)}
    (hu : Mono.degreeOf j u = 0) :
    (Mono.degreeOf j m = e ∧ setDeg j 0 m = u) ↔ m = setDeg j e u := by
  constructor
  · rintro ⟨hm, hset⟩
    calc
      m = setDeg j e m := (setDeg_eq_of_degreeOf hm).symm
      _ = setDeg j e (setDeg j 0 m) := (setDeg_setDeg j e 0 m).symm
      _ = setDeg j e u := by rw [hset]
  · intro hm
    subst m
    refine ⟨degreeOf_setDeg j e u, ?_⟩
    rw [setDeg_setDeg]
    exact setDeg_eq_of_degreeOf hu

/-- A slice reads the coefficients at the selected exponent. -/
theorem coeff_sliceVar (j : Fin (n + 1)) (e : Nat)
    (p : MvPoly (n + 1) Int cmp) (u : Mono (n + 1)) :
    MvPoly.coeff u (sliceVar j e p) =
      if Mono.degreeOf j u = 0 then MvPoly.coeff (setDeg j e u) p
      else 0 := by
  unfold sliceVar
  rw [MvPoly.foldTerms_eq_foldl_termsList]
  change MvPoly.coeff u (p.termsList.foldl
      (fun acc t => if Mono.degreeOf j t.1 = e then
        acc.addMonomial (setDeg j 0 t.1) t.2 else acc) 0) = _
  rw [coeff_foldl_guard (fun m => Mono.degreeOf j m = e)
    (fun m => setDeg j 0 m), MvPoly.coeff_zero]
  split
  · rename_i hu
    rw [← MvPoly.coeff_terms (setDeg j e u) p]
    congr 1
    apply List.filter_congr
    intro t _
    exact decide_eq_decide.mpr (slice_key hu)
  · rename_i hu
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro t _ ht
      have ht' := of_decide_eq_true ht
      apply hu
      rw [← ht'.2]
      exact degreeOf_setDeg j 0 t.1

/-- Exponents of a monomial product add. -/
@[simp] theorem degreeOf_monoMul {k : Nat} (w : Fin k) (a b : Mono k) :
    Mono.degreeOf w (Mono.mul a b) = Mono.degreeOf w a + Mono.degreeOf w b :=
  Mono.getElem_mul a b w

attribute [simp] degreeOf_unit

/-- Multiplication by a variable shifts its exponent by one. -/
theorem coeff_mul_X (p : MvPoly (n + 1) Int cmp) (v : Fin (n + 1))
    (u : Mono (n + 1)) :
    MvPoly.coeff u (p * MvPoly.X v) =
      if 1 ≤ Mono.degreeOf v u then
        MvPoly.coeff (setDeg v (Mono.degreeOf v u - 1) u) p
      else 0 := by
  rw [MvPoly.coeff_mul]
  simp only [MvPoly.coeff_X]
  have hsplit : ∀ ab ∈ Mono.splits u, ab.2 = Mono.unit v →
      ab.1 = setDeg v (Mono.degreeOf v u - 1) u := by
    intro ab hab h2
    have hmul := (Mono.splits_mem_iff u ab.1 ab.2).mp hab
    rw [h2] at hmul
    apply mono_ext
    intro w
    have hw := congrArg (Mono.degreeOf w) hmul
    simp only [degreeOf_monoMul, degreeOf_unit] at hw
    by_cases hwv : w = v
    · subst w
      simp only [ite_true] at hw
      rw [degreeOf_setDeg]
      omega
    · simp only [hwv, ite_false] at hw
      rw [degreeOf_setDeg_ne hwv]
      omega
  split
  · rename_i hu
    let q : Mono (n + 1) × Mono (n + 1) :=
      (setDeg v (Mono.degreeOf v u - 1) u, Mono.unit v)
    have hq : q ∈ Mono.splits u := by
      apply (Mono.splits_mem_iff ..).mpr
      apply mono_ext
      intro w
      simp only [degreeOf_monoMul, degreeOf_unit]
      by_cases hwv : w = v
      · subst w
        simp only [ite_true, degreeOf_setDeg]
        omega
      · simp only [hwv, ite_false, degreeOf_setDeg_ne hwv]
        omega
    calc
      (Mono.splits u).foldl
          (fun acc ab => acc + MvPoly.coeff ab.1 p *
            if ab.2 = Mono.unit v then 1 else 0) 0 =
        (Mono.splits u).foldl
          (fun acc ab => acc + if ab = q then MvPoly.coeff ab.1 p else 0) 0 := by
        apply List.foldl_add_congr
        intro ab hab
        by_cases h2 : ab.2 = Mono.unit v
        · have h1 := hsplit ab hab h2
          have habq : ab = q := Prod.ext h1 h2
          rw [ite_eq_left h2, ite_eq_left habq, Int.mul_one]
        · have habq : ab ≠ q := fun h => h2 (congrArg Prod.snd h)
          rw [ite_eq_right h2, ite_eq_right habq, Int.mul_zero]
      _ = 0 + MvPoly.coeff q.1 p :=
        List.foldl_add_single _ _ _ _ hq (Mono.splits_nodup _)
      _ = _ := Int.zero_add _
  · rename_i hu
    apply List.foldl_add_eq_self
    intro ab hab
    have h2 : ab.2 ≠ Mono.unit v := by
      intro h2
      have hmul := (Mono.splits_mem_iff u ab.1 ab.2).mp hab
      have hw := congrArg (Mono.degreeOf v) hmul
      rw [h2] at hw
      simp only [degreeOf_monoMul, degreeOf_unit, ite_true] at hw
      omega
    rw [ite_eq_right h2, Int.mul_zero]

/-- Multiplication by a variable power shifts its exponent. -/
theorem coeff_mul_pow_X (p : MvPoly (n + 1) Int cmp) (v : Fin (n + 1))
    (k : Nat) (u : Mono (n + 1)) :
    MvPoly.coeff u (p * MvPoly.X v ^ k) =
      if k ≤ Mono.degreeOf v u then
        MvPoly.coeff (setDeg v (Mono.degreeOf v u - k) u) p
      else 0 := by
  induction k generalizing u with
  | zero =>
      rw [MvPoly.pow_zero, MvPoly.mul_one]
      simp
  | succ k ih =>
      rw [MvPoly.pow_succ, ← MvPoly.mul_assoc, coeff_mul_X, ih]
      simp only [degreeOf_setDeg, setDeg_setDeg]
      by_cases h1 : 1 ≤ Mono.degreeOf v u
      · rw [ite_eq_left h1]
        by_cases hk : k ≤ Mono.degreeOf v u - 1
        · rw [ite_eq_left hk,
            ite_eq_left (show k + 1 ≤ Mono.degreeOf v u by omega)]
          congr 2
          omega
        · rw [ite_eq_right hk,
            ite_eq_right (show ¬ k + 1 ≤ Mono.degreeOf v u by omega)]
      · rw [ite_eq_right h1,
          ite_eq_right (show ¬ k + 1 ≤ Mono.degreeOf v u by omega)]

/-- The coefficient of `embedPower j e p = p * x_j ^ e` at `u` is the
coefficient of `p` at `u` with its `x_j` exponent lowered by `e`, and zero
when that exponent is below `e`. -/
theorem coeff_embedPower (j : Fin (n + 1)) (e : Nat)
    (p : MvPoly (n + 1) Int cmp) (u : Mono (n + 1)) :
    MvPoly.coeff u (embedPower j e p) =
      if e ≤ Mono.degreeOf j u then
        MvPoly.coeff (setDeg j (Mono.degreeOf j u - e) u) p
      else 0 :=
  coeff_mul_pow_X p j e u

/-- Reading an entry of a mapped array, with default `0`, applies a zero-preserving map to the
entry read from the original array. -/
private theorem getD_map {R S : Type} [Zero R] [Zero S]
    (f : R → S) (hzero : f 0 = 0) (a : Array R) (k : Nat) :
    (a.map f).getD k 0 = f (a.getD k 0) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_map]
  cases h : a[k]? <;> simp [hzero]

/-- The embedded univariate polynomial lives on the main-variable axis. -/
theorem coeff_embedUni (i : Fin (n + 1)) (f : ZPoly) (u : Mono (n + 1)) :
    MvPoly.coeff u (embedUni (cmp := cmp) i cmp' f) =
      if MvPoly.removeVar i u = Mono.zero then f.coeff (Mono.degreeOf i u)
      else 0 := by
  have h := MvPoly.ofUnivariate_coeff (cmp := cmp) i
    (DensePoly.ofCoeffs (f.toArray.map fun c => (MvPoly.C c : MvPoly n Int cmp')))
    (Mono.degreeOf i u) (MvPoly.removeVar i u)
  rw [MvPoly.insertVar_removeVar] at h
  unfold embedUni
  rw [h, DensePoly.coeff_ofCoeffs]
  have hg : (f.toArray.map fun c => (MvPoly.C c : MvPoly n Int cmp')).getD
      (Mono.degreeOf i u) 0 = MvPoly.C (f.coeff (Mono.degreeOf i u)) :=
    (getD_map _ MvPoly.C_zero _ _).trans
      (congrArg MvPoly.C (DensePoly.toArray_getD f _))
  erw [hg]
  rw [MvPoly.coeff_C]

/-- A product fold over the integers started at `0` is `0`. -/
private theorem foldl_mul_zero_start {α : Type} (xs : List α) (f : α → Int) :
    xs.foldl (fun acc x => acc * f x) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, Int.zero_mul, ih]

/-- A product fold over the integers is `0` when some factor is `0`. -/
private theorem foldl_mul_eq_zero {α : Type} (xs : List α) (f : α → Int)
    (z : Int) (h : ∃ x ∈ xs, f x = 0) :
    xs.foldl (fun acc x => acc * f x) z = 0 := by
  induction xs generalizing z with
  | nil => simp at h
  | cons x xs ih =>
      rw [List.foldl_cons]
      by_cases hx : f x = 0
      · rw [hx, Int.mul_zero, foldl_mul_zero_start]
      · rcases h with ⟨y, hy, hfy⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd hfy hx
        · exact ih _ ⟨y, hy, hfy⟩

/-- Evaluating a monomial at the origin gives `1` for the constant monomial
and `0` for every other monomial. -/
theorem prod_zero_point {k : Nat} (m : Mono k) :
    Mono.prod (fun _ => (0 : Int)) m = if m = Mono.zero then 1 else 0 := by
  split
  · rename_i hm
    subst m
    exact Mono.prod_zero _
  · rename_i hm
    have hex : ∃ j : Fin k, m[j] ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      apply hm
      apply Vector.ext
      intro a ha
      apply Classical.byContradiction
      intro hne
      have hne' : m[(⟨a, ha⟩ : Fin k)] ≠ 0 := by
        simpa [Mono.zero] using hne
      exact hno ⟨⟨a, ha⟩, hne'⟩
    rcases hex with ⟨j, hj⟩
    unfold Mono.prod
    apply foldl_mul_eq_zero
    refine ⟨j, List.mem_finRange j, ?_⟩
    rw [Mono.powBySq_eq_pow]
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [ht, Lean.Grind.Semiring.pow_succ, Int.mul_zero]

/-- Adding `t.2` for the terms with `t.1 = m` and `0` otherwise is the sum over the terms filtered
by `t.1 = m`. -/
private theorem foldl_ite_filter {k : Nat} (xs : List (Mono k × Int)) (z : Int)
    (m : Mono k) :
    xs.foldl (fun acc t => acc + if t.1 = m then t.2 else 0) z =
      (xs.filter (fun t => t.1 = m)).foldl (fun acc t => acc + t.2) z := by
  induction xs generalizing z with
  | nil => rfl
  | cons t xs ih =>
      rw [List.foldl_cons, List.filter_cons]
      by_cases ht : t.1 = m
      · simp only [ht, ite_true, decide_true, List.foldl_cons]
        exact ih _
      · simp only [ht, ite_false, decide_false, Int.add_zero]
        exact ih _

/-- Evaluating at the origin reads the constant coefficient. -/
theorem eval_zero_point {k : Nat} {order : Mono k → Mono k → Ordering}
    [IsMonomialOrder order] (c : MvPoly k Int order) :
    MvPoly.eval (fun _ => (0 : Int)) c = MvPoly.coeff Mono.zero c := by
  rw [MvPoly.eval_eq, ← MvPoly.coeff_terms, ← foldl_ite_filter]
  apply List.foldl_add_congr
  intro t _
  rw [prod_zero_point]
  split <;> simp

/-- The image at the origin reads the main-variable axis. -/
theorem coeff_imageAt_zero (i : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp)
    (k : Nat) :
    (imageAt i cmp' (fun _ => 0) p).coeff k =
      MvPoly.coeff (MvPoly.insertVar i k Mono.zero) p := by
  unfold imageAt
  rw [DensePoly.coeff_ofCoeffs]
  have hzero :
      MvPoly.evalHorner (fun _ => (0 : Int)) (0 : MvPoly n Int cmp') = 0 := by
    rw [MvPoly.evalHorner_eq, MvPoly.eval_eq]
    rfl
  have hg := (getD_map (fun c => MvPoly.evalHorner (fun _ => (0 : Int)) c) hzero
    (MvPoly.toUnivariate i cmp' p).toArray k).trans
    (congrArg (MvPoly.evalHorner (fun _ => (0 : Int)))
      (DensePoly.toArray_getD (MvPoly.toUnivariate i cmp' p) k))
  erw [hg]
  rw [MvPoly.evalHorner_eq, eval_zero_point, MvPoly.toUnivariate_coeff]

/-! # Exponent bounds on supports -/

/-- Every supported monomial has exponent at most `D` in `v`.  At `D = 0`
this says the polynomial does not involve `v`. -/
def DegLe (v : Fin (n + 1)) (D : Nat) (p : MvPoly (n + 1) Int cmp) : Prop :=
  ∀ u, MvPoly.coeff u p ≠ 0 → Mono.degreeOf v u ≤ D

/-- The zero polynomial satisfies every exponent bound. -/
theorem degLe_zero (v : Fin (n + 1)) (D : Nat) :
    DegLe v D (0 : MvPoly (n + 1) Int cmp) :=
  fun u h => absurd (MvPoly.coeff_zero u) h

/-- An exponent bound in `v` may be weakened to any larger bound. -/
theorem DegLe.mono {v : Fin (n + 1)} {D D' : Nat}
    {p : MvPoly (n + 1) Int cmp} (h : D ≤ D') (hp : DegLe v D p) :
    DegLe v D' p :=
  fun u hu => Nat.le_trans (hp u hu) h

/-- An exponent bound in `v` shared by `p` and `q` holds for `p + q`. -/
theorem DegLe.add {v : Fin (n + 1)} {D : Nat} {p q : MvPoly (n + 1) Int cmp}
    (hp : DegLe v D p) (hq : DegLe v D q) : DegLe v D (p + q) := by
  intro u hu
  rw [MvPoly.coeff_add] at hu
  by_cases h : MvPoly.coeff u p = 0
  · rw [h, Int.zero_add] at hu
    exact hq u hu
  · exact hp u h

/-- An exponent bound in `v` shared by `p` and `q` holds for `p - q`. -/
theorem DegLe.sub {v : Fin (n + 1)} {D : Nat} {p q : MvPoly (n + 1) Int cmp}
    (hp : DegLe v D p) (hq : DegLe v D q) : DegLe v D (p - q) := by
  intro u hu
  rw [MvPoly.coeff_sub] at hu
  by_cases h : MvPoly.coeff u p = 0
  · apply hq u
    intro hzero
    apply hu
    rw [h, hzero]
    rfl
  · exact hp u h

/-- Exponent bounds in `v` add under multiplication: if `p` has exponent at
most `A` and `q` at most `B` in `v`, then `p * q` has exponent at most `A +
B`. -/
theorem DegLe.mul {v : Fin (n + 1)} {A B : Nat} {p q : MvPoly (n + 1) Int cmp}
    (hp : DegLe v A p) (hq : DegLe v B q) : DegLe v (A + B) (p * q) := by
  intro u hu
  have hm : u ∈ (p * q).monomials := (MvPoly.mem_monomials_iff _ _).mpr hu
  obtain ⟨a, ha, b, hb, hab⟩ := MvPoly.exists_mul_of_mem hm
  subst hab
  rw [degreeOf_monoMul]
  exact Nat.add_le_add (hp a ((MvPoly.mem_monomials_iff _ _).mp ha))
    (hq b ((MvPoly.mem_monomials_iff _ _).mp hb))

/-- The polynomial degree is bounded by any support bound. -/
theorem degreeOf_le {k : Nat} {order : Mono k → Mono k → Ordering} [IsMonomialOrder order]
    {v : Fin k} {D : Nat} {p : MvPoly k Int order}
    (hp : ∀ u, MvPoly.coeff u p ≠ 0 → Mono.degreeOf v u ≤ D) : MvPoly.degreeOf v p ≤ D := by
  rw [MvPoly.degreeOf_eq]
  rw [MvPoly.foldTerms_eq_foldl_termsList]
  change p.termsList.foldl (fun d t => max d (Mono.degreeOf v t.1)) 0 ≤ D
  have hterm : ∀ t ∈ p.termsList, Mono.degreeOf v t.1 ≤ D := by
    intro t ht
    apply hp
    have hmono : t.1 ∈ p.monomials := List.mem_map.mpr ⟨t, ht, rfl⟩
    exact (MvPoly.mem_monomials_iff _ _).mp hmono
  have fold_le : ∀ (ts : List (Mono k × Int)) (init : Nat), init ≤ D →
      (∀ t ∈ ts, Mono.degreeOf v t.1 ≤ D) →
      ts.foldl (fun d t => max d (Mono.degreeOf v t.1)) init ≤ D := by
    intro ts
    induction ts with
    | nil => intro init h _; exact h
    | cons t ts ih =>
        intro init hinit hts
        simp only [List.foldl_cons]
        apply ih
        · exact Nat.max_le.mpr ⟨hinit, hts t (List.mem_cons_self ..)⟩
        · intro s hs
          exact hts s (List.mem_cons_of_mem t hs)
  exact fold_le p.termsList 0 (Nat.zero_le D) hterm

/-- Every polynomial satisfies the exponent bound given by its own degree in
`v`. -/
theorem degLe_degreeOf (v : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) :
    DegLe v (MvPoly.degreeOf v p) p :=
  fun _ hu => MvPoly.degreeOf_monomial_le v p
    ((MvPoly.mem_monomials_iff _ _).mpr hu)

/-- Taking the coefficient slice at a power of `v` preserves an exponent bound
in a different variable `w`. -/
theorem DegLe.sliceVar {v w : Fin (n + 1)} {D : Nat} (e : Nat)
    {p : MvPoly (n + 1) Int cmp} (h : w ≠ v) (hp : DegLe w D p) :
    DegLe w D (Hex.MvHensel.sliceVar v e p) := by
  intro u hu
  rw [coeff_sliceVar] at hu
  split at hu
  · have hle := hp _ hu
    rwa [degreeOf_setDeg_ne h] at hle
  · exact absurd rfl hu

/-- A coefficient slice `sliceVar v e p` does not involve `v`. -/
theorem degLe_sliceVar (v : Fin (n + 1)) (e : Nat)
    (p : MvPoly (n + 1) Int cmp) : DegLe v 0 (sliceVar v e p) := by
  intro u hu
  rw [coeff_sliceVar] at hu
  split at hu
  · rename_i h
    exact Nat.le_of_eq h
  · exact absurd rfl hu

/-- Multiplying by a power of `v` preserves an exponent bound in a different
variable `w`. -/
theorem DegLe.embedPower {v w : Fin (n + 1)} {D : Nat} (k : Nat)
    {p : MvPoly (n + 1) Int cmp} (h : w ≠ v) (hp : DegLe w D p) :
    DegLe w D (Hex.MvHensel.embedPower v k p) := by
  intro u hu
  rw [coeff_embedPower] at hu
  split at hu
  · have hle := hp _ hu
    rwa [degreeOf_setDeg_ne h] at hle
  · exact absurd rfl hu

/-- A univariate polynomial embedded in the main variable does not involve any
remaining variable. -/
theorem degLe_embedUni (i : Fin (n + 1)) (y : Fin n) (f : ZPoly) :
    DegLe (remainingVar i y) 0 (embedUni (cmp := cmp) i cmp' f) := by
  intro u hu
  rw [coeff_embedUni] at hu
  split at hu
  · rename_i hzero
    rw [← degreeOf_removeVar, hzero]
    simp [Mono.degreeOf, Mono.zero]
  · exact absurd rfl hu

/-- A univariate polynomial `f` embedded in the main variable `x_i` has
exponent at most `f.natDegree` in `x_i`. -/
theorem degLe_embedUni_main (i : Fin (n + 1)) (f : ZPoly) :
    DegLe i f.natDegree (embedUni (cmp := cmp) i cmp' f) := by
  intro u hu
  rw [coeff_embedUni] at hu
  split at hu
  · have hlt : Mono.degreeOf i u < f.size := by
      apply Classical.byContradiction
      intro hge
      exact hu (DensePoly.coeff_eq_zero_of_size_le f (Nat.le_of_not_gt hge))
    rw [DensePoly.natDegree_eq_size_sub_one]
    omega
  · exact absurd rfl hu

/-! # Tuple algebra -/

/-- The partial-fraction combination `Σ_j a_j b_j`, as a right fold. -/
def comb : List (MvPoly (n + 1) Int cmp) → List (MvPoly (n + 1) Int cmp) →
    MvPoly (n + 1) Int cmp
  | a :: as, b :: bs => a * b + comb as bs
  | _, _ => 0

/-- On tuples of equal length the checked combination `mvCombination?`
succeeds and returns `comb as bs`. -/
theorem mvCombination_eq {as bs : List (MvPoly (n + 1) Int cmp)}
    (h : as.length = bs.length) : mvCombination? as bs = some (comb as bs) := by
  induction as generalizing bs with
  | nil =>
      cases bs with
      | nil => rfl
      | cons b bs => simp at h
  | cons a as ih =>
      cases bs with
      | nil => simp at h
      | cons b bs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          simp [mvCombination?, ih h, comb]

/-- On tuples of equal length the checked sum `tupleAdd?` succeeds and returns
the pointwise sum. -/
theorem tupleAdd_eq {as cs : List (MvPoly (n + 1) Int cmp)}
    (h : as.length = cs.length) :
    tupleAdd? as cs = some (List.zipWith (· + ·) as cs) := by
  induction as generalizing cs with
  | nil =>
      cases cs with
      | nil => rfl
      | cons c cs => simp at h
  | cons a as ih =>
      cases cs with
      | nil => simp at h
      | cons c cs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          simp [tupleAdd?, ih h]

/-- The combination `Σ_j a_j b_j` is additive in the coefficient tuple, for
tuples of the same length as the bases. -/
theorem comb_zipWith_add {as cs bs : List (MvPoly (n + 1) Int cmp)}
    (h1 : as.length = bs.length) (h2 : cs.length = bs.length) :
    comb (List.zipWith (· + ·) as cs) bs = comb as bs + comb cs bs := by
  induction bs generalizing as cs with
  | nil =>
      cases as <;> cases cs <;> simp_all [comb] <;> grind
  | cons b bs ih =>
      cases as with
      | nil => simp at h1
      | cons a as =>
          cases cs with
          | nil => simp at h2
          | cons c cs =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2
              simp only [List.zipWith_cons_cons, comb, ih h1 h2]
              grind

/-- Multiplying every coefficient by `x_v ^ k` multiplies the combination by
`x_v ^ k`; this is how a correction computed for one power of `x_v` enters the
running sum. -/
theorem comb_embedPower (v : Fin (n + 1)) (k : Nat)
    (cs bs : List (MvPoly (n + 1) Int cmp)) :
    comb (cs.map (embedPower v k)) bs = embedPower v k (comb cs bs) := by
  induction cs generalizing bs with
  | nil =>
      cases bs <;> simp [comb, embedPower] <;> grind
  | cons c cs ih =>
      cases bs with
      | nil => simp [comb, embedPower]; grind
      | cons b bs =>
          simp only [List.map_cons, comb, ih]
          unfold embedPower
          grind

/-- A coefficient of `comb (a :: as) (b :: bs)` is the coefficient of `a * b`
plus that of the remaining combination. -/
theorem coeff_comb_cons (a b : MvPoly (n + 1) Int cmp)
    (as bs : List (MvPoly (n + 1) Int cmp)) (u : Mono (n + 1)) :
    MvPoly.coeff u (comb (a :: as) (b :: bs)) =
      MvPoly.coeff u (a * b) + MvPoly.coeff u (comb as bs) := by
  rw [comb, MvPoly.coeff_add]

/-- Below exponent zero in `v`, a product only sees the `v`-free slice of
its right factor. -/
theorem coeff_mul_slice (v : Fin (n + 1)) (a b : MvPoly (n + 1) Int cmp)
    {u : Mono (n + 1)} (hu : Mono.degreeOf v u = 0) :
    MvPoly.coeff u (a * b) = MvPoly.coeff u (a * sliceVar v 0 b) := by
  rw [MvPoly.coeff_mul, MvPoly.coeff_mul]
  apply List.foldl_add_congr
  intro ab hab
  have hmul := (Mono.splits_mem_iff u ab.1 ab.2).mp hab
  have hdeg := congrArg (Mono.degreeOf v) hmul
  rw [degreeOf_monoMul] at hdeg
  have h2 : Mono.degreeOf v ab.2 = 0 := by omega
  rw [coeff_sliceVar, ite_eq_left h2, setDeg_eq_of_degreeOf h2]

/-- At a monomial with exponent zero in `v`, the combination against `bs`
agrees with the combination against the `v`-free slices `sliceVar v 0` of the
bases, which are the bases of the lower recursive problem. -/
theorem coeff_comb_slice (v : Fin (n + 1))
    (as bs : List (MvPoly (n + 1) Int cmp)) {u : Mono (n + 1)}
    (hu : Mono.degreeOf v u = 0) :
    MvPoly.coeff u (comb as bs) =
      MvPoly.coeff u (comb as (bs.map (sliceVar v 0))) := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih =>
      cases bs with
      | nil => rfl
      | cons b bs =>
          rw [List.map_cons, coeff_comb_cons, coeff_comb_cons,
            coeff_mul_slice v a b hu, ih]

/-- If every product `as[j] * bs[j]` has exponent at most `D` in `v`, then so
does the combination `comb as bs`. -/
theorem DegLe.comb {v : Fin (n + 1)} {D : Nat}
    {as bs : List (MvPoly (n + 1) Int cmp)}
    (h : ∀ j, j < as.length → DegLe v D (as.getD j 0 * bs.getD j 0)) :
    DegLe v D (Hex.MvHensel.comb as bs) := by
  induction as generalizing bs with
  | nil => cases bs <;> exact degLe_zero v D
  | cons a as ih =>
      cases bs with
      | nil => exact degLe_zero v D
      | cons b bs =>
          apply DegLe.add (h 0 (by simp))
          apply ih
          intro j hj
          exact h (j + 1) (by simp; omega)

/-- For `f` with `f 0 = 0`, reading entry `j` with default `0` commutes with
`List.map f`. -/
theorem getD_map_zero {α β : Type} [Zero α] [Zero β] (f : α → β)
    (hf : f 0 = 0) (xs : List α) (j : Nat) : (xs.map f).getD j 0 = f (xs.getD j 0) := by
  induction xs generalizing j with
  | nil => simp [hf]
  | cons x xs ih =>
      cases j with
      | zero => rfl
      | succ j => simpa using ih j

/-- For tuples of equal length, entry `j` of the pointwise sum is the sum of
the entries `j`, reading with default `0`. -/
theorem getD_zipWith_add (as cs : List (MvPoly (n + 1) Int cmp)) (j : Nat)
    (h : as.length = cs.length) :
    (List.zipWith (· + ·) as cs).getD j 0 = as.getD j 0 + cs.getD j 0 := by
  induction as generalizing cs j with
  | nil =>
      cases cs with
      | nil => simp; grind
      | cons c cs => simp at h
  | cons a as ih =>
      cases cs with
      | nil => simp at h
      | cons c cs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          cases j with
          | zero => rfl
          | succ j => simpa using ih cs j h

/-- Every coefficient slice of the zero polynomial is zero. -/
theorem sliceVar_zero (v : Fin (n + 1)) (e : Nat) :
    sliceVar v e (0 : MvPoly (n + 1) Int cmp) = 0 := by
  apply MvPoly.ext
  intro u
  rw [coeff_sliceVar]
  split <;> simp

/-- Multiplying zero by a variable power gives zero. -/
theorem embedPower_zero (v : Fin (n + 1)) (e : Nat) :
    embedPower v e (0 : MvPoly (n + 1) Int cmp) = 0 := by
  unfold embedPower
  exact MvPoly.zero_mul _

/-- The zero univariate polynomial embeds as the zero multivariate polynomial.
-/
theorem embedUni_zero (i : Fin (n + 1)) :
    embedUni (cmp := cmp) i cmp' 0 = 0 := by
  apply MvPoly.ext
  intro u
  rw [coeff_embedUni]
  split <;> simp

/-! # The image at the origin -/

/-- The constant coefficient of a product is the product of the constant
coefficients. -/
theorem coeff_zero_mul {k : Nat} {order : Mono k → Mono k → Ordering}
    [IsMonomialOrder order] (a b : MvPoly k Int order) :
    MvPoly.coeff Mono.zero (a * b) =
      MvPoly.coeff Mono.zero a * MvPoly.coeff Mono.zero b := by
  rw [MvPoly.coeff_mul]
  have hq : (Mono.zero, Mono.zero) ∈ Mono.splits (Mono.zero : Mono k) :=
    (Mono.splits_mem_iff ..).mpr (Mono.zero_mul _)
  have hall : ∀ ab ∈ Mono.splits (Mono.zero : Mono k),
      ab = (Mono.zero, Mono.zero) := by
    intro ab hab
    have hmul := (Mono.splits_mem_iff _ ab.1 ab.2).mp hab
    have hz (x y : Mono k) (h : Mono.mul x y = Mono.zero) : x = Mono.zero := by
      apply Vector.ext
      intro j hj
      have hj' := congrArg (fun m : Mono k => m[(⟨j, hj⟩ : Fin k)]) h
      simp only [Mono.getElem_mul] at hj'
      simp [Mono.zero] at hj' ⊢
      omega
    have h1 := hz ab.1 ab.2 hmul
    rw [Mono.mul_comm] at hmul
    have h2 := hz ab.2 ab.1 hmul
    exact Prod.ext h1 h2
  calc
    (Mono.splits Mono.zero).foldl
        (fun acc ab => acc + MvPoly.coeff ab.1 a * MvPoly.coeff ab.2 b) 0 =
      (Mono.splits Mono.zero).foldl
        (fun acc ab => acc + if ab = (Mono.zero, Mono.zero) then
          MvPoly.coeff ab.1 a * MvPoly.coeff ab.2 b else 0) 0 := by
      apply List.foldl_add_congr
      intro ab hab
      rw [ite_eq_left (hall ab hab)]
    _ = 0 + MvPoly.coeff Mono.zero a * MvPoly.coeff Mono.zero b :=
      List.foldl_add_single _ _ _ _ hq (Mono.splits_nodup _)
    _ = _ := Int.zero_add _

/-- The image at the origin is the coefficientwise constant term of the
recursive view. -/
private theorem imageAt_zero_eq (i : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) :
    imageAt i cmp' (fun _ => 0) p =
      MvPoly.denseMapCoeffs (MvPoly.coeff Mono.zero)
        (MvPoly.toUnivariate i cmp' p) := by
  apply DensePoly.ext_coeff
  intro k
  rw [coeff_imageAt_zero, MvPoly.coeff_denseMapCoeffs _ (MvPoly.coeff_zero _),
    MvPoly.toUnivariate_coeff]

/-- The univariate image at the origin is multiplicative. -/
theorem imageAt_zero_mul (i : Fin (n + 1)) (p q : MvPoly (n + 1) Int cmp) :
    imageAt i cmp' (fun _ => 0) (p * q) =
      imageAt i cmp' (fun _ => 0) p * imageAt i cmp' (fun _ => 0) q := by
  rw [imageAt_zero_eq, imageAt_zero_eq, imageAt_zero_eq,
    MvPoly.toUnivariate_mul]
  exact MvPoly.denseMapCoeffs_mul (S := MvPoly n Int cmp') (T := Int)
    (fun c => MvPoly.coeff Mono.zero c) (MvPoly.coeff_zero _)
    (fun a b => MvPoly.coeff_add Mono.zero a b)
    (fun a b => coeff_zero_mul a b) _ _

/-- The univariate image at the origin is additive. -/
theorem imageAt_zero_add (i : Fin (n + 1)) (p q : MvPoly (n + 1) Int cmp) :
    imageAt i cmp' (fun _ => 0) (p + q) =
      imageAt i cmp' (fun _ => 0) p + imageAt i cmp' (fun _ => 0) q := by
  apply DensePoly.ext_coeff
  intro k
  rw [DensePoly.coeff_add _ _ _ (Int.add_zero _), coeff_imageAt_zero,
    coeff_imageAt_zero, coeff_imageAt_zero, MvPoly.coeff_add]

/-- The univariate image at the origin of the zero polynomial is zero. -/
theorem imageAt_zero_zero (i : Fin (n + 1)) :
    imageAt i cmp' (fun _ => 0) (0 : MvPoly (n + 1) Int cmp) = 0 := by
  apply DensePoly.ext_coeff
  intro k
  rw [coeff_imageAt_zero, MvPoly.coeff_zero, DensePoly.coeff_zero]

/-- The univariate image at the origin recovers a univariate polynomial
embedded in the main variable. -/
theorem imageAt_zero_embedUni (i : Fin (n + 1)) (f : ZPoly) :
    imageAt i cmp' (fun _ => 0) (embedUni (cmp := cmp) i cmp' f) = f := by
  apply DensePoly.ext_coeff
  intro k
  rw [coeff_imageAt_zero, coeff_embedUni, MvPoly.removeVar_insertVar,
    ite_eq_left rfl, MvPoly.degreeOf_insertVar]

/-- Integer-polynomial partial-fraction combination, as a right fold. -/
def combZ : List ZPoly → List ZPoly → ZPoly
  | a :: as, b :: bs => a * b + combZ as bs
  | _, _ => 0

/-- The image at the origin of a combination with embedded univariate
coefficients is the univariate combination `combZ` of those coefficients
against the images of the bases. -/
theorem imageAt_zero_comb (i : Fin (n + 1)) (ss : List ZPoly)
    (bs : List (MvPoly (n + 1) Int cmp)) :
    imageAt i cmp' (fun _ => 0) (comb (ss.map (embedUni (cmp := cmp) i cmp')) bs) =
      combZ ss (bs.map (imageAt i cmp' (fun _ => 0))) := by
  induction ss generalizing bs with
  | nil => cases bs <;> exact imageAt_zero_zero i
  | cons s ss ih =>
      cases bs with
      | nil => exact imageAt_zero_zero i
      | cons b bs =>
          simp only [List.map_cons, comb, combZ]
          rw [imageAt_zero_add, imageAt_zero_mul, imageAt_zero_embedUni, ih]

/-- The coefficients of the fold that adds the products of `ss.zip bs` to `z` are those of `z`
plus those of the combination `combZ ss bs`. -/
private theorem coeff_foldl_uni (ss bs : List ZPoly) (z : ZPoly) (k : Nat) :
    ((ss.zip bs).foldl (fun acc pair => zAdd acc (zMul pair.1 pair.2)) z).coeff k =
      z.coeff k + (combZ ss bs).coeff k := by
  induction ss generalizing bs z with
  | nil => cases bs <;> simp [combZ]
  | cons s ss ih =>
      cases bs with
      | nil => simp [combZ]
      | cons b bs =>
          rw [List.zip_cons_cons, List.foldl_cons, ih]
          simp only [combZ, zAdd, zMul, ← DensePoly.add_eq_addImpl,
            ← DensePoly.mul_eq_mulImpl]
          change (DensePoly.add z (DensePoly.mul s b)).coeff k + _ =
            z.coeff k + (s * b + combZ ss bs).coeff k
          change (z + s * b).coeff k + _ = _
          rw [DensePoly.coeff_add _ _ _ (Int.add_zero _),
            DensePoly.coeff_add _ _ _ (Int.add_zero _), Int.add_assoc]

/-- The solver's univariate partial-fraction combination `uniCombination` has
the same coefficients as the right fold `combZ`. -/
theorem coeff_uniCombination (ss bs : List ZPoly) (k : Nat) :
    (uniCombination ss bs).coeff k = (combZ ss bs).coeff k := by
  unfold uniCombination
  rw [coeff_foldl_uni, DensePoly.coeff_zero, Int.zero_add]

/-! # Lists and the univariate solve -/

/-- Two lists of the same length are equal when they agree at every index,
reading with default `0`. -/
theorem list_ext_getD {α : Type} [Zero α] {xs ys : List α}
    (hlen : xs.length = ys.length)
    (h : ∀ j, j < xs.length → xs.getD j 0 = ys.getD j 0) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have h0 := h 0 (by simp)
          simp only [List.getD_cons_zero] at h0
          rw [h0, ih hlen (fun j hj => by simpa using h (j + 1) (by simp; omega))]

/-- There is one complementary product `∏_{m ≠ j} F_m` for each image `F_j`.
-/
theorem complements_length (images : List ZPoly) :
    (complements images).length = images.length := by
  simp [complements, complementProducts]

/-- With one witness component per image, `solveUni` returns one correction
per image. -/
theorem solveUni_length {q : Nat} {images witness : List ZPoly} {c : ZPoly}
    (h : witness.length = images.length) :
    (solveUni q images witness c).length = images.length := by
  unfold solveUni
  induction images generalizing witness with
  | nil => cases witness <;> rfl
  | cons F Fs ih =>
      cases witness with
      | nil => simp at h
      | cons s ss =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          simp [solveUniGo, ih h]

/-- For `0 < q`, an integer divisible by `q` has symmetric residue `0`. -/
private theorem symMod_eq_zero {a : Int} {q : Nat} (hq : 0 < q)
    (h : a % (q : Int) = 0) : Modular.symMod a q = 0 :=
  Modular.symMod_unique (by simp; omega) (by rw [h]; rfl)

/-- Each coefficient of `reduceUni q f` is the symmetric residue modulo `q` of
the corresponding coefficient of `f`. -/
theorem coeff_reduceUni (q : Nat) (f : ZPoly) (k : Nat) :
    (reduceUni q f).coeff k = Modular.symMod (f.coeff k) q := by
  unfold reduceUni
  rw [DensePoly.coeff_ofCoeffs]
  exact (getD_map (fun c => Modular.symMod c q) (symMod_zero q) _ _).trans
    (congrArg (fun c => Modular.symMod c q) (DensePoly.toArray_getD f k))

/-- A support bound in the main variable bounds the degree of the reduced
image. -/
theorem natDegree_reduceUni_image (q : Nat) (i : Fin (n + 1)) {D : Nat}
    {c : MvPoly (n + 1) Int cmp} (hc : DegLe i D c) :
    (reduceUni q (imageAt i cmp' (fun _ => 0) c)).natDegree ≤ D := by
  have hsize : (reduceUni q (imageAt i cmp' (fun _ => 0) c)).size ≤ D + 1 := by
    apply size_le_of_coeff
    intro k hk
    rw [coeff_reduceUni, coeff_imageAt_zero]
    have hzero : MvPoly.coeff (MvPoly.insertVar i k Mono.zero) c = 0 := by
      apply Classical.byContradiction
      intro hne
      have hle := hc _ hne
      rw [MvPoly.degreeOf_insertVar] at hle
      omega
    rw [hzero]
    exact symMod_zero q
  rw [DensePoly.natDegree_eq_size_sub_one]
  omega

/-! # The base solve -/

/-- On the main-variable axis, every data polynomial is determined by its
image at the origin. -/
theorem axis_or_side (i : Fin (n + 1)) (u : Mono (n + 1)) :
    u = MvPoly.insertVar i (Mono.degreeOf i u) Mono.zero ∨
      ∃ y : Fin n, Mono.degreeOf (remainingVar i y) u ≠ 0 := by
  by_cases hax : MvPoly.removeVar i u = Mono.zero
  · left
    rw [← hax, MvPoly.insertVar_removeVar]
  · right
    apply Classical.byContradiction
    intro hno
    apply hax
    apply Vector.ext
    intro a ha
    apply Classical.byContradiction
    intro hne
    apply hno
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [← degreeOf_removeVar]
    simpa [Mono.degreeOf, Mono.zero] using hne

/-- Correctness of the base case of the diophantine recursion. If the bases
and the right-hand side `c` involve only the main variable, the bases have the
complementary products of `images` as their images at the origin, and `c` has
main-variable degree below that of the product of `images`, then
`solveUniChecked?` succeeds. Its answer has one entry per image, satisfies
`deg_i Δ_j < deg images[j]`, involves only the main variable, and solves `Σ_j
Δ_j b_j ≡ c (mod q)` throughout the box `d`. -/
theorem base_spec {q : Nat} {i : Fin (n + 1)} {d : Fin n → Nat}
    {images witness : List ZPoly}
    (huni : UniValid q images witness)
    (hN : 0 < (uniProduct images).natDegree)
    {bs : List (MvPoly (n + 1) Int cmp)} {c : MvPoly (n + 1) Int cmp}
    (hlen : bs.length = images.length)
    (hb : ∀ j, j < bs.length →
      imageAt i cmp' (fun _ => 0) (bs.getD j 0) =
        (complements images).getD j 0)
    (hc : DegLe i ((uniProduct images).natDegree - 1) c)
    (hcflat : ∀ y, DegLe (remainingVar i y) 0 c)
    (hbflat : ∀ y j, j < bs.length → DegLe (remainingVar i y) 0 (bs.getD j 0)) :
    ∃ ans,
      solveUniChecked? q i cmp' bs.length images witness
          (imageAt i cmp' (fun _ => 0) c) = some ans ∧
      ans.length = images.length ∧
      (∀ j, j < images.length →
        DegLe i ((images.getD j 0).natDegree - 1) (ans.getD j 0)) ∧
      (∀ y j, j < images.length → DegLe (remainingVar i y) 0 (ans.getD j 0)) ∧
      BoxCongr i d q (comb ans bs) c := by
  let c' := imageAt i cmp' (fun _ => 0) c
  let s := solveUni q images witness c'
  have hslen : s.length = images.length := solveUni_length huni.lengths
  have hred : (reduceUni q c').natDegree < (uniProduct images).natDegree :=
    Nat.lt_of_le_of_lt (natDegree_reduceUni_image (cmp' := cmp') q i hc)
      (by omega)
  have hrange : uniRange q images c' = true := by
    have hsz : (uniProduct images).size ≠ 0 := by
      intro h
      rw [DensePoly.natDegree_eq_size_sub_one, h] at hN
      omega
    unfold uniRange
    rw [DensePoly.degree?, dite_eq_right hsz]
    simp only
    by_cases hz : (reduceUni q c').size = 0
    · rw [DensePoly.degree?, dite_eq_left hz]
    · rw [DensePoly.degree?, dite_eq_right hz]
      simp only [decide_eq_true_eq]
      rw [DensePoly.natDegree_eq_size_sub_one,
        DensePoly.natDegree_eq_size_sub_one] at hred
      exact hred
  have hcheck : solveUniChecked? q i cmp' bs.length images witness c' =
      some (s.map (embedUni (cmp := cmp) i cmp')) := by
    unfold solveUniChecked?
    simp [hlen, huni.lengths, hrange, hslen, s]
  have hget : ∀ j, (s.map (embedUni (cmp := cmp) i cmp')).getD j 0 =
      embedUni (cmp := cmp) i cmp' (s.getD j 0) :=
    fun j => getD_map_zero _ (embedUni_zero i) s j
  refine ⟨s.map (embedUni (cmp := cmp) i cmp'), hcheck, by simp [hslen], ?_, ?_, ?_⟩
  · intro j hj
    rw [hget]
    have hdeg := solveUni_degree (q := q) (witness := witness) (c := c') j
      (huni.positiveDegree j hj)
    exact (degLe_embedUni_main i _).mono (Nat.le_sub_one_of_lt hdeg)
  · intro y j _
    rw [hget]
    exact degLe_embedUni i y _
  · intro u _
    rcases axis_or_side i u with hax | ⟨y, hy⟩
    · have hbs : bs.map (imageAt i cmp' (fun _ => 0)) = complements images := by
        apply list_ext_getD
        · simp [complements_length, hlen]
        · intro j hj
          rw [List.length_map] at hj
          rw [getD_map_zero _ (imageAt_zero_zero i), hb j hj]
      have hspec := solveUni_spec (c := c') huni.modulus huni.lengths huni.positiveDegree
        huni.unitLeading huni.identity hred (Mono.degreeOf i u)
      rw [coeff_uniCombination] at hspec
      have h1 : MvPoly.coeff u (comb (s.map (embedUni (cmp := cmp) i cmp')) bs) =
          (combZ s (complements images)).coeff (Mono.degreeOf i u) := by
        rw [← hbs, ← imageAt_zero_comb (cmp' := cmp'), coeff_imageAt_zero, ← hax]
      have h2 : MvPoly.coeff u c = c'.coeff (Mono.degreeOf i u) := by
        change _ = (imageAt i cmp' (fun _ => 0) c).coeff _
        rw [coeff_imageAt_zero, ← hax]
      rw [h1, h2]
      exact hspec
    · have h1 : MvPoly.coeff u c = 0 := by
        apply Classical.byContradiction
        intro hne
        exact hy (Nat.le_zero.mp (hcflat y u hne))
      have hflat : DegLe (remainingVar i y) 0
          (comb (s.map (embedUni (cmp := cmp) i cmp')) bs) := by
        apply DegLe.comb
        intro j hj
        rw [List.length_map, hslen] at hj
        rw [hget]
        exact (degLe_embedUni i y _).mul (hbflat y j (by omega))
      have h2 : MvPoly.coeff u
          (comb (s.map (embedUni (cmp := cmp) i cmp')) bs) = 0 := by
        apply Classical.byContradiction
        intro hne
        exact hy (Nat.le_zero.mp (hflat u hne))
      rw [h1, h2]
      rfl

/-! # The variable recursion -/

/-- Invariant principle for an `Option`-valued `foldlM` over `List.range K`:
if `P 0 init` holds and every step from a state satisfying `P k` succeeds with
a state satisfying `P (k + 1)`, then the fold succeeds with a result
satisfying `P K`. It drives the power-by-power correction loop of
`diophantineAux`. -/
theorem foldlM_range_inv {β : Type} (f : β → Nat → Option β)
    (P : Nat → β → Prop) (K : Nat) (init : β) (h0 : P 0 init)
    (hstep : ∀ k b, k < K → P k b → ∃ b', f b k = some b' ∧ P (k + 1) b') :
    ∃ b, (List.range K).foldlM f init = some b ∧ P K b := by
  induction K with
  | zero => exact ⟨init, rfl, h0⟩
  | succ K ih =>
      obtain ⟨b, hb, hP⟩ := ih (fun k b hk hP => hstep k b (by omega) hP)
      obtain ⟨b', hb', hP'⟩ := hstep K b (by omega) hP
      refine ⟨b', ?_, hP'⟩
      rw [List.range_succ, List.foldlM_append, hb]
      simp [hb']

/-- Setting a remaining variable to zero does not change the univariate image
at the origin. -/
theorem imageAt_zero_sliceVar (i : Fin (n + 1)) (y : Fin n)
    (p : MvPoly (n + 1) Int cmp) :
    imageAt i cmp' (fun _ => 0) (sliceVar (remainingVar i y) 0 p) =
      imageAt i cmp' (fun _ => 0) p := by
  apply DensePoly.ext_coeff
  intro k
  rw [coeff_imageAt_zero, coeff_imageAt_zero, coeff_sliceVar]
  have hzero : Mono.degreeOf (remainingVar i y)
      (MvPoly.insertVar i k Mono.zero) = 0 := by
    rw [← degreeOf_removeVar, MvPoly.removeVar_insertVar]
    simp [Mono.degreeOf, Mono.zero]
  rw [ite_eq_left hzero, setDeg_eq_of_degreeOf hzero]

/-- Taking the coefficient slice at a power of a remaining variable does not
increase the degree in the main variable. -/
theorem degreeOf_sliceVar_le (i : Fin (n + 1)) (y : Fin n) (e : Nat)
    (p : MvPoly (n + 1) Int cmp) :
    MvPoly.degreeOf i (sliceVar (remainingVar i y) e p) ≤
      MvPoly.degreeOf i p :=
  degreeOf_le ((degLe_degreeOf i p).sliceVar e (remainingVar_ne i y).symm)

/-- If `x ≡ b - a (mod q)`, then `a + x ≡ b (mod q)`. -/
private theorem modDiff_shift {a b x : Int} {q : Nat}
    (h : (x - (b - a)) % (q : Int) = 0) : (a + x - b) % (q : Int) = 0 := by
  have hrw : a + x - b = x - (b - a) := by omega
  rw [hrw]
  exact h

/-- The recursive worker succeeds on in-range data free of every inactive
remaining variable, and its answer satisfies the box equation. -/
theorem aux_spec {q : Nat} {i : Fin (n + 1)} {d : Fin n → Nat}
    {images witness : List ZPoly}
    (huni : UniValid q images witness)
    (hN : 0 < (uniProduct images).natDegree) :
    ∀ (active : List (Fin n)) (bs : List (MvPoly (n + 1) Int cmp))
      (c : MvPoly (n + 1) Int cmp),
      bs.length = images.length →
      (∀ j, j < bs.length → imageAt i cmp' (fun _ => 0) (bs.getD j 0) =
        (complements images).getD j 0) →
      (∀ j, j < bs.length → MvPoly.degreeOf i (bs.getD j 0) +
        (images.getD j 0).natDegree ≤ (uniProduct images).natDegree) →
      DegLe i ((uniProduct images).natDegree - 1) c →
      (∀ y, y ∉ active → DegLe (remainingVar i y) 0 c) →
      (∀ y, y ∉ active → ∀ j, j < bs.length →
        DegLe (remainingVar i y) 0 (bs.getD j 0)) →
      ∃ ans, diophantineAux q i cmp' d images witness active bs c = some ans ∧
        ans.length = images.length ∧
        (∀ j, j < images.length →
          DegLe i ((images.getD j 0).natDegree - 1) (ans.getD j 0)) ∧
        (∀ y, y ∉ active → ∀ j, j < images.length →
          DegLe (remainingVar i y) 0 (ans.getD j 0)) ∧
        BoxCongr i d q (comb ans bs) c := by
  intro active
  induction active with
  | nil =>
      intro bs c hlen hb _ hc hcfree hbfree
      obtain ⟨ans, h1, h2, h3, h4, h5⟩ := base_spec (d := d) huni hN hlen hb hc
        (fun y => hcfree y List.not_mem_nil)
        (fun y j hj => hbfree y List.not_mem_nil j hj)
      refine ⟨ans, ?_, h2, h3, fun y _ j hj => h4 y j hj, h5⟩
      rw [diophantineAux]
      exact h1
  | cons y ys ih =>
      intro bs c hlen hb hbdeg hc hcfree hbfree
      have hi : i ≠ remainingVar i y := (remainingVar_ne i y).symm
      have hvy : ∀ y', y' ≠ y → remainingVar i y' ≠ remainingVar i y :=
        fun y' hy' h => hy' (remainingVar_inj h)
      have hnot : ∀ y', y' ∉ ys → y' ≠ y → y' ∉ y :: ys := by
        intro y' h1 h2 hmem
        rcases List.mem_cons.mp hmem with h | h
        · exact h2 h
        · exact h1 h
      have hpos : ∀ j, j < images.length → 1 ≤ (images.getD j 0).natDegree :=
        huni.positiveDegree
      let v := remainingVar i y
      let lowerBs := bs.map (sliceVar v 0)
      have hlowlen : lowerBs.length = images.length := by
        simp [lowerBs, hlen]
      have hlowget : ∀ j, lowerBs.getD j 0 = sliceVar v 0 (bs.getD j 0) :=
        fun j => getD_map_zero _ (sliceVar_zero v 0) bs j
      have hlowb : ∀ j, j < lowerBs.length →
          imageAt i cmp' (fun _ => 0) (lowerBs.getD j 0) =
            (complements images).getD j 0 := by
        intro j hj
        rw [hlowget, imageAt_zero_sliceVar]
        exact hb j (by omega)
      have hlowdeg : ∀ j, j < lowerBs.length →
          MvPoly.degreeOf i (lowerBs.getD j 0) +
            (images.getD j 0).natDegree ≤ (uniProduct images).natDegree := by
        intro j hj
        rw [hlowget]
        have h1 : MvPoly.degreeOf i (sliceVar v 0 (bs.getD j 0)) ≤
            MvPoly.degreeOf i (bs.getD j 0) := degreeOf_sliceVar_le i y 0 _
        have h2 := hbdeg j (by omega)
        omega
      have hlowfree : ∀ y', y' ∉ ys → ∀ j, j < lowerBs.length →
          DegLe (remainingVar i y') 0 (lowerBs.getD j 0) := by
        intro y' hy' j hj
        rw [hlowget]
        by_cases hyy : y' = y
        · subst y'
          exact degLe_sliceVar _ 0 _
        · exact (hbfree y' (hnot y' hy' hyy) j (by omega)).sliceVar 0 (hvy y' hyy)
      -- the initial solve
      obtain ⟨initial, hinit, hil, hideg, hifree, hibox⟩ :=
        ih lowerBs (sliceVar v 0 c) hlowlen hlowb hlowdeg
          (hc.sliceVar 0 hi)
          (by
            intro y' hy'
            by_cases hyy : y' = y
            · subst y'
              exact degLe_sliceVar _ 0 _
            · exact (hcfree y' (hnot y' hy' hyy)).sliceVar 0 (hvy y' hyy))
          hlowfree
      -- the correction loop
      let P : Nat → List (MvPoly (n + 1) Int cmp) → Prop := fun K cur =>
        cur.length = images.length ∧
        (∀ j, j < images.length →
          DegLe i ((images.getD j 0).natDegree - 1) (cur.getD j 0)) ∧
        (∀ y', y' ∉ y :: ys → ∀ j, j < images.length →
          DegLe (remainingVar i y') 0 (cur.getD j 0)) ∧
        ∀ u : Mono (n + 1),
          (∀ t : Fin n, Mono.degreeOf (remainingVar i t) u ≤ d t) →
          Mono.degreeOf v u ≤ K →
          (MvPoly.coeff u (comb cur bs) - MvPoly.coeff u c) % (q : Int) = 0
      have h0 : P 0 initial := by
        refine ⟨hil, hideg, ?_, ?_⟩
        · intro y' hy' j hj
          exact hifree y' (fun hm => hy' (List.mem_cons_of_mem y hm)) j hj
        · intro u hu hdeg
          have hv0 : Mono.degreeOf v u = 0 := by omega
          have h1 := hibox u hu
          rw [← coeff_comb_slice v initial bs hv0] at h1
          rw [coeff_sliceVar, ite_eq_left hv0, setDeg_eq_of_degreeOf hv0] at h1
          exact h1
      have hsumdeg : ∀ cur : List (MvPoly (n + 1) Int cmp),
          cur.length = images.length →
          (∀ j, j < images.length →
            DegLe i ((images.getD j 0).natDegree - 1) (cur.getD j 0)) →
          DegLe i ((uniProduct images).natDegree - 1) (comb cur bs) := by
        intro cur hcl hcd
        apply DegLe.comb
        intro j hj
        rw [hcl] at hj
        apply ((hcd j hj).mul (degLe_degreeOf i (bs.getD j 0))).mono
        have h1 := hbdeg j (by omega)
        have h2 := hpos j hj
        omega
      have hsumfree : ∀ cur : List (MvPoly (n + 1) Int cmp),
          cur.length = images.length →
          (∀ y', y' ∉ y :: ys → ∀ j, j < images.length →
            DegLe (remainingVar i y') 0 (cur.getD j 0)) →
          ∀ y', y' ∉ y :: ys → DegLe (remainingVar i y') 0 (comb cur bs) := by
        intro cur hcl hcf y' hy'
        apply DegLe.comb
        intro j hj
        rw [hcl] at hj
        exact (hcf y' hy' j hj).mul (hbfree y' hy' j (by omega))
      have hstep : ∀ k cur, k < d y → P k cur →
          ∃ next,
            (do
              let sum ← mvCombination? cur bs
              let rhs := sliceVar v (k + 1) (c - sum)
              let correction ←
                diophantineAux q i cmp' d images witness ys lowerBs rhs
              let raised := correction.map (embedPower v (k + 1))
              tupleAdd? cur raised) = some next ∧ P (k + 1) next := by
        intro k cur _ hP
        obtain ⟨hcl, hcd, hcf, hcb⟩ := hP
        have hsum := mvCombination_eq (show cur.length = bs.length by omega)
        let rhs := sliceVar v (k + 1) (c - comb cur bs)
        obtain ⟨delta, hdelta, hdl, hdd, hdf, hdb⟩ :=
          ih lowerBs rhs hlowlen hlowb hlowdeg
            ((hc.sub (hsumdeg cur hcl hcd)).sliceVar (k + 1) hi)
            (by
              intro y' hy'
              by_cases hyy : y' = y
              · subst y'
                exact degLe_sliceVar _ _ _
              · exact ((hcfree y' (hnot y' hy' hyy)).sub
                  (hsumfree cur hcl hcf y' (hnot y' hy' hyy))).sliceVar
                  (k + 1) (hvy y' hyy))
            hlowfree
        let raised := delta.map (embedPower v (k + 1))
        have hrl : cur.length = raised.length := by simp [raised, hdl, hcl]
        have hadd := tupleAdd_eq hrl
        let next := List.zipWith (· + ·) cur raised
        have hnget : ∀ j, next.getD j 0 =
            cur.getD j 0 + embedPower v (k + 1) (delta.getD j 0) := by
          intro j
          rw [getD_zipWith_add _ _ _ hrl,
            getD_map_zero _ (embedPower_zero v (k + 1))]
        refine ⟨next, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [hsum, Option.bind_eq_bind, Option.bind_some]
          change (diophantineAux q i cmp' d images witness ys lowerBs rhs).bind
            (fun correction => tupleAdd? cur
              (correction.map (embedPower v (k + 1)))) = some next
          rw [hdelta]
          exact hadd
        · simp [next, raised, hcl, hdl]
        · intro j hj
          rw [hnget]
          exact (hcd j hj).add ((hdd j hj).embedPower (k + 1) hi)
        · intro y' hy' j hj
          rw [hnget]
          have hyy : y' ≠ y := fun h => hy' (h ▸ List.mem_cons_self ..)
          exact (hcf y' hy' j hj).add
            ((hdf y' (fun hm => hy' (List.mem_cons_of_mem y hm)) j hj).embedPower
              (k + 1) (hvy y' hyy))
        · intro u hu hdeg
          have hcomb : comb next bs =
              comb cur bs + embedPower v (k + 1) (comb delta bs) := by
            rw [comb_zipWith_add (by omega) (by simp [raised, hdl]; omega),
              comb_embedPower]
          rw [hcomb, MvPoly.coeff_add, coeff_embedPower]
          by_cases hk : k + 1 ≤ Mono.degreeOf v u
          · rw [ite_eq_left hk]
            have hvu : Mono.degreeOf v u = k + 1 := by omega
            let u0 := setDeg v 0 u
            have hu0 : Mono.degreeOf v u0 = 0 := degreeOf_setDeg v 0 u
            have hbox0 : ∀ t : Fin n,
                Mono.degreeOf (remainingVar i t) u0 ≤ d t := by
              intro t
              by_cases hty : t = y
              · subst t
                change Mono.degreeOf v u0 ≤ _
                rw [hu0]
                exact Nat.zero_le _
              · rw [degreeOf_setDeg_ne (hvy t hty)]
                exact hu t
            have h1 := hdb u0 hbox0
            rw [← coeff_comb_slice v delta bs hu0] at h1
            have hrhs : MvPoly.coeff u0 rhs =
                MvPoly.coeff u c - MvPoly.coeff u (comb cur bs) := by
              change MvPoly.coeff u0 (sliceVar v (k + 1) (c - comb cur bs)) = _
              rw [coeff_sliceVar, ite_eq_left hu0, setDeg_setDeg,
                ← hvu, setDeg_self, MvPoly.coeff_sub]
            rw [hrhs] at h1
            rw [Nat.sub_eq_zero_of_le (Nat.le_of_eq hvu)]
            exact modDiff_shift h1
          · rw [ite_eq_right hk, Int.add_zero]
            exact hcb u hu (by omega)
      obtain ⟨final, hfold, hfinal⟩ :=
        foldlM_range_inv _ P (d y) initial h0 hstep
      obtain ⟨hfl, hfd, hff, hfb⟩ := hfinal
      refine ⟨final, ?_, hfl, hfd, ?_, ?_⟩
      · rw [diophantineAux]
        show (diophantineAux q i cmp' d images witness ys lowerBs
          (sliceVar v 0 c)).bind _ = _
        rw [hinit]
        exact hfold
      · intro y' hy' j hj
        exact hff y' hy' j hj
      · intro u hu
        exact hfb u hu (hu y)

/-! # Mathematical contract -/

/-- Under the partial-fraction hypotheses and the load-bearing degree bound
on the multivariate bases, the recursive solve succeeds, satisfies the box
equation, and preserves each factor's main-variable degree bound. -/
theorem diophantine_spec {q : Nat} {i : Fin (n + 1)}
    {d : Fin n → Nat} {bs : List (MvPoly (n + 1) Int cmp)}
    {images witness : List ZPoly} {c : MvPoly (n + 1) Int cmp}
    (huni : UniValid q images witness)
    (hbs : bs.length = images.length)
    (hc : MvPoly.degreeOf i c < (uniProduct images).natDegree)
    (hb : ∀ j, j < bs.length →
      imageAt i cmp' (fun _ => 0) (bs.getD j 0) =
        (complements images).getD j 0)
    (hbdeg : ∀ j, j < bs.length →
      MvPoly.degreeOf i (bs.getD j 0) +
          (images.getD j 0).natDegree ≤
        (uniProduct images).natDegree) :
    ∃ answer sum,
      diophantine q i cmp' d bs images witness c = some answer ∧
      mvCombination? answer bs = some sum ∧
      BoxCongr i d q sum c ∧
      ∀ j, j < images.length →
        MvPoly.degreeOf i (answer.getD j 0) <
          (images.getD j 0).natDegree := by
  have hN : 0 < (uniProduct images).natDegree := by omega
  have hcle : DegLe i ((uniProduct images).natDegree - 1) c := by
    intro u hu
    have := MvPoly.degreeOf_monomial_le i c ((MvPoly.mem_monomials_iff _ _).mpr hu)
    omega
  obtain ⟨ans, haux, hal, had, _, hbox⟩ :=
    aux_spec (cmp' := cmp') (d := d) huni hN (List.finRange n) bs c hbs hb hbdeg
      hcle (fun y hy => absurd (List.mem_finRange y) hy)
      (fun y hy => absurd (List.mem_finRange y) hy)
  have hdeg : ∀ j, j < images.length →
      MvPoly.degreeOf i (ans.getD j 0) < (images.getD j 0).natDegree := by
    intro j hj
    have h1 := degreeOf_le (had j hj)
    have h2 := huni.positiveDegree j hj
    omega
  have hsum := mvCombination_eq (show ans.length = bs.length by omega)
  have hne : images.isEmpty = false := by
    cases images with
    | nil => exact absurd hN (by decide)
    | cons _ _ => rfl
  have hq := huni.modulus
  have hwl := huni.lengths
  have htake : (List.finRange n).take n = List.finRange n :=
    List.take_of_length_le (by simp)
  have hbound : mvDegreeBounded i images ans = true := by
    unfold mvDegreeBounded
    simp only [hal, beq_self_eq_true, Bool.true_and, List.all_eq_true,
      List.mem_range, decide_eq_true_eq]
    exact hdeg
  have hcheck : checkDiophantine q i d bs ans c = true := by
    unfold checkDiophantine
    rw [hsum]
    simp only [beq_iff_eq]
    apply MvPoly.ext
    intro u
    unfold reduceMod
    rw [MvPoly.coeff_mapCoeffs (symMod_zero q), coeff_truncate, MvPoly.coeff_zero]
    split
    · rename_i hu
      rw [MvPoly.coeff_sub]
      exact symMod_eq_zero (by omega) (hbox u hu)
    · exact symMod_zero q
  refine ⟨ans, comb ans bs, ?_, hsum, hbox, hdeg⟩
  unfold diophantine diophantinePrefix
  simp [Nat.not_le.mpr hq, hne, hwl, hbs, htake, haux, hbound, hcheck]

end Hex.MvHensel
