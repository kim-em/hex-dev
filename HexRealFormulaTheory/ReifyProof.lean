/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormulaTheory.Normalization
public import HexReflectTheory.Carrier
public import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Ring

@[expose] public section

/-! Proof interfaces for coordinate projection and positive denominator clearing. -/

namespace Hex.RealFormula

open scoped HexMvPolyTheory

/-- One step of `projectMono`, at a source coordinate `i` with exponent `k`. -/
def projectStep (σ : Fin m → Option (Fin n)) (acc : Option (Mono n)) (t : Fin m × Nat) :
    Option (Mono n) :=
  if t.2 = 0 then acc else
  match acc, σ t.1 with
  | some v, some j => some (v.set j (v[j] + t.2))
  | _, _ => none

/-- The image under `σ` of the monomial `e`, the exponents of coordinates with
a common image added, or `none` when `e` has a positive exponent at a
coordinate outside the scope, whose term `project` drops. Only the coordinates
with a positive exponent are looked up in `σ`. -/
def projectMono (σ : Fin m → Option (Fin n)) (e : Mono m) : Option (Mono n) :=
  ((List.finRange m).zip e.toList).foldl (projectStep σ) (some (Vector.replicate n 0))

/-- Project a sealed polynomial environment into one binder scope. Coordinates
outside that scope are set to zero, rather than becoming new parameters: a term
with a positive exponent at one of them is dropped, and every other term is
renamed by `projectMono`. This is the substitution `x i := (σ i).elim 0 X`,
computed term by term without polynomial multiplication. The renamed terms are
collected first and normalized once by `MvPoly.ofTerms`, which compiles to one
sort and one combining pass, since a coordinate permutation can reverse the
term order. -/
def Poly.project (σ : Fin m → Option (Fin n)) (p : Poly m) : Poly n :=
  MvPoly.ofTerms (p.termsList.filterMap fun t => (projectMono σ t.1).map (·, t.2))

private theorem foldl_projectStep_none (σ : Fin m → Option (Fin n)) :
    ∀ L : List (Fin m × Nat), L.foldl (projectStep σ) none = none
  | [] => rfl
  | t :: L => by
    simp only [List.foldl_cons]
    have : projectStep σ none t = none := by unfold projectStep; split <;> rfl
    rw [this, foldl_projectStep_none σ L]

private theorem prod_set [CommSemiring S] (x : Fin n → S) (v : Mono n) (j : Fin n) (k : Nat) :
    Mono.prod x (v.set j (v[j] + k)) = Mono.prod x v * x j ^ k := by
  rw [HexMvPolyTheory.monoProd_eq_prod, HexMvPolyTheory.monoProd_eq_prod]
  have hw : ∀ i : Fin n, HexMvPolyTheory.monoEquiv (v.set j (v[j] + k)) i =
      HexMvPolyTheory.monoEquiv v i + if i = j then k else 0 := by
    intro i
    simp only [HexMvPolyTheory.monoEquiv_apply]
    by_cases h : i = j
    · subst h; simp
    · have h' : (j : Nat) ≠ i := fun e => h (Fin.ext e.symm)
      simp [h', h]
  simp_rw [hw, pow_add]
  rw [Finset.prod_mul_distrib]
  congr 1
  simp [pow_ite]

private theorem foldl_projectStep [CommSemiring S] (σ : Fin m → Option (Fin n)) (x : Fin n → S) :
    ∀ (L : List (Fin m × Nat)) (v : Mono n),
      match L.foldl (projectStep σ) (some v) with
      | some e' => Mono.prod x e' =
          Mono.prod x v * (L.map fun t => (σ t.1).elim 0 x ^ t.2).prod
      | none => (L.map fun t => (σ t.1).elim 0 x ^ t.2).prod = 0
  | [], v => by simp
  | t :: L, v => by
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    by_cases h0 : t.2 = 0
    · have hs : projectStep σ (some v) t = some v := by simp [projectStep, h0]
      rw [hs, h0, pow_zero, one_mul]
      exact foldl_projectStep σ x L v
    · cases hσ : σ t.1 with
      | none =>
        have hs : projectStep σ (some v) t = none := by simp [projectStep, h0, hσ]
        rw [hs, foldl_projectStep_none]
        simp [zero_pow h0]
      | some j =>
        have hs : projectStep σ (some v) t = some (v.set j (v[j] + t.2)) := by
          simp [projectStep, h0, hσ]
        rw [hs]
        have ih := foldl_projectStep σ x L (v.set j (v[j] + t.2))
        split at ih
        · rename_i e' he
          rw [he]
          simp only [Option.elim_some]
          rw [ih, prod_set]; ring
        · rename_i he
          rw [he]
          simp only
          rw [ih, mul_zero]

private theorem zip_finRange (e : Mono m) :
    (List.finRange m).zip e.toList = (List.finRange m).map fun i => (i, e[i]) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-- `projectMono` evaluates as the substitution: the renamed monomial has the
value of the original one under the projected valuation, and a dropped one has
the value zero. -/
theorem projectMono_spec [CommSemiring S] (σ : Fin m → Option (Fin n)) (x : Fin n → S)
    (e : Mono m) :
    match projectMono σ e with
    | some e' => Mono.prod x e' = Mono.prod (fun i => (σ i).elim 0 x) e
    | none => Mono.prod (fun i => (σ i).elim 0 x) e = 0 := by
  have key : Mono.prod (fun i => (σ i).elim 0 x) e =
      (((List.finRange m).zip e.toList).map fun t => (σ t.1).elim 0 x ^ t.2).prod := by
    rw [HexMvPolyTheory.monoProd_eq_prod, zip_finRange, List.map_map, Fin.prod_univ_def]
    simp [HexMvPolyTheory.monoEquiv_apply, Function.comp_def]
  have h := foldl_projectStep σ x ((List.finRange m).zip e.toList) (Vector.replicate n 0)
  unfold projectMono
  cases he : ((List.finRange m).zip e.toList).foldl (projectStep σ)
      (some (Vector.replicate n 0)) with
  | some e' =>
    rw [he] at h
    simp only
    rw [h, key]
    have : Mono.prod x (Vector.replicate n 0) = 1 := by
      rw [HexMvPolyTheory.monoProd_eq_prod]; simp [HexMvPolyTheory.monoEquiv_apply]
    rw [this, one_mul]
  | none =>
    rw [he] at h
    simp only
    rw [key, h]

/-- Projection evaluates as the substitution `x i := (σ i).elim 0 ρ`. -/
theorem Poly.project_correct (σ : Fin m → Option (Fin n)) (p : Poly m) (ρ : Fin n → ℝ) :
    (p.project σ).eval ρ = p.eval (fun i => (σ i).elim 0 ρ) := by
  let φ := Int.castRingHom ℝ
  let step (acc : Poly n) (t : Mono m × Int) : Poly n :=
    match projectMono σ t.1 with
    | some e' => acc.addMonomial e' t.2
    | none => acc
  have go : ∀ (L : List (Mono m × Int)) (acc : Poly n),
      MvPoly.eval₂ φ ρ (L.foldl step acc) =
        L.foldl (fun s t => s + φ t.2 * Mono.prod (fun i => (σ i).elim 0 ρ) t.1)
          (MvPoly.eval₂ φ ρ acc) := by
    intro L
    induction L with
    | nil => intro acc; rfl
    | cons t L ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih]
      congr 1
      have hspec := projectMono_spec σ ρ t.1
      simp only [step]
      cases he : projectMono σ t.1 with
      | some e' =>
        rw [he] at hspec
        simp only
        rw [MvPoly.eval₂_addMonomial _ _ (map_zero φ) (map_add φ), hspec]
      | none =>
        rw [he] at hspec
        simp only
        rw [hspec, mul_zero, add_zero]
  have hfold : ∀ (L : List (Mono m × Int)) (acc : Poly n),
      (L.filterMap fun t => (projectMono σ t.1).map (·, t.2)).foldl
        (fun p t => p.addMonomial t.1 t.2) acc = L.foldl step acc := by
    intro L
    induction L with
    | nil => intro acc; rfl
    | cons t L ih =>
      intro acc
      cases he : projectMono σ t.1 <;> simp [step, he, ih]
  unfold project eval MvPoly.ofTerms
  rw [hfold, MvPoly.eval₂_eq _ _ p]
  have := go p.termsList 0
  rw [MvPoly.eval₂_zero _ _ (map_zero φ)] at this
  exact this

/-- The semantics of a single scoped atom, by definition. Stating it lets the
reifier compose proofs without a definitional-equality search, which can
unfold the atom's polynomial instead of reducing the structure projection. -/
theorem Scoped.toProp_atom {n : Nat} (p : Poly n) (c : Cmp) (ρ : Fin n → ℝ) :
    Scoped.toProp (.matrix (.atom ⟨p, c⟩)) ρ ↔ c.toProp (p.eval ρ) := Iff.rfl

/-- Source comparisons use the same orientation as integer atom differences. -/
def Cmp.rel (c : Cmp) (a b : ℝ) : Prop :=
  match c with
  | .eq => a = b | .ne => a ≠ b | .lt => a < b
  | .le => a ≤ b | .gt => b < a | .ge => b ≤ a

theorem Cmp.clear_correct (c : Cmp) {a b p : ℝ} {d : Nat}
    (hd : 0 < d) (hp : (a - b) * d = p) : c.toProp p ↔ c.rel a b := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd'
  rw [← hp, mul_comm]
  cases c <;> simp [toProp, rel, mul_neg_iff, mul_nonpos_iff, sub_eq_zero,
    hd', hd0, hd'.le, not_lt_of_ge hd'.le, not_le_of_gt hd']

namespace Denominator

theorem leaf (a : ℝ) : a * (1 : Nat) = a := by simp

theorem scalar {a : ℝ} {n : Int} {d : Nat} (h : Mathlib.Meta.NormNum.IsRat a n d) :
    a * d = n := by
  rw [h.to_raw_eq]
  exact div_mul_cancel₀ _ h.den_nz

theorem negative {a : ℝ} {n d : Nat} (h : a * d = (Int.negOfNat n : ℤ)) :
    a * d = -(n : ℝ) := by simpa using h

theorem natural {a : ℝ} {n d : Nat} (h : a * d = (Int.ofNat n : ℤ)) :
    a * d = (n : ℝ) := by simpa using h

/-- A sum cleared by a common multiple `l = d * u = e * v` of the two
denominators; the reifier uses the least common multiple. -/
theorem add {a b p q : ℝ} {d e l u v : Nat} (ha : a * d = p) (hb : b * e = q)
    (hu : d * u = l) (hv : e * v = l) : (a + b) * (l : Nat) = p * u + q * v := by
  rw [← ha, ← hb, add_mul]
  nth_rewrite 1 [← hu]
  rw [← hv, Nat.cast_mul, Nat.cast_mul]; ring

theorem sub {a b p q : ℝ} {d e l u v : Nat} (ha : a * d = p) (hb : b * e = q)
    (hu : d * u = l) (hv : e * v = l) : (a - b) * (l : Nat) = p * u - q * v := by
  rw [← ha, ← hb, sub_mul]
  nth_rewrite 1 [← hu]
  rw [← hv, Nat.cast_mul, Nat.cast_mul]; ring

theorem mul {a b p q : ℝ} {d e : Nat} (ha : a * d = p) (hb : b * e = q) :
    (a * b) * (d * e : Nat) = p * q := by
  rw [← ha, ← hb, Nat.cast_mul]; ring

theorem neg {a p : ℝ} {d : Nat} (ha : a * d = p) : (-a) * d = -p := by
  rw [← ha]; ring

/-- The power rule states the new denominator as the literal `n`, so no
later elaboration step has to evaluate `d ^ k`: Lean's elaborator refuses to
evaluate a literal power above `exponentiation.threshold`. -/
theorem pow {a p : ℝ} {d : Nat} (ha : a * d = p) (k n : Nat) (hn : d ^ k = n) :
    a ^ k * (n : Nat) = p ^ k := by
  rw [← hn, ← ha, Nat.cast_pow, mul_pow]

theorem div_pos {a b p : ℝ} {d e k : Nat} (ha : a * d = p)
    (hb : b * e = k) (hk : 0 < k) :
    (a / b) * (d * k : Nat) = p * e := by
  have hb0 : b ≠ 0 := by
    intro h
    have : (k : ℝ) = 0 := by simpa [h] using hb.symm
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)) this
  rw [Nat.cast_mul, ← hb, ← ha]
  calc a / b * ((d : ℝ) * (b * e)) = (a / b * b) * (d * e) := by ring
       _ = (a * d) * e := by rw [div_mul_cancel₀ _ hb0]; ring

theorem div_neg {a b p : ℝ} {d e k : Nat} (ha : a * d = p)
    (hb : b * e = -(k : ℝ)) (hk : 0 < k) :
    (a / b) * (d * k : Nat) = (-p) * e := by
  have h := div_pos (neg ha) (a := -a) (b := -b)
    (by simpa using congrArg Neg.neg hb) hk
  simpa using h

end Denominator

/-- Transport a reified scoped proof to the caller's arbitrary free valuation. -/
theorem Scoped.transport (p : Scoped n) (a b : Fin n → ℝ) (source : Prop)
    (hab : a = b) (h : p.toProp a ↔ source) : p.toProp b ↔ source := hab ▸ h

theorem Scoped.imp_correct (p q : Scoped n) (ρ : Fin n → ℝ) :
    (p.imp q).toProp ρ ↔ (p.toProp ρ → q.toProp ρ) := by
  simp [imp, toProp, imp_iff_not_or]

theorem Scoped.iff_correct (p q : Scoped n) (ρ : Fin n → ℝ) :
    (p.iff q).toProp ρ ↔ (p.toProp ρ ↔ q.toProp ρ) := Iff.rfl

/-- The quantifier-free formula of a scoped formula without binders; `↔`
becomes `QF.iff`. -/
def Scoped.toQF? : Scoped n → Option (QF n)
  | .matrix p => some p
  | .not p =>
    match p.toQF? with
    | some a => some (.not a)
    | none => none
  | .and p q =>
    match p.toQF?, q.toQF? with
    | some a, some b => some (.and a b)
    | _, _ => none
  | .or p q =>
    match p.toQF?, q.toQF? with
    | some a, some b => some (.or a b)
    | _, _ => none
  | .iff p q =>
    match p.toQF?, q.toQF? with
    | some a, some b => some (a.iff b)
    | _, _ => none
  | .quant _ _ => none

theorem Scoped.toQF?_correct {p : Scoped n} {q : QF n} (h : p.toQF? = some q)
    (ρ : Fin n → ℝ) : q.toProp ρ ↔ p.toProp ρ := by
  induction p with
  | matrix p => cases h; rfl
  | not p ih =>
    simp only [toQF?] at h
    split at h <;> cases h
    rename_i h'
    exact not_congr (ih h' ρ)
  | and p r ihp ihr | or p r ihp ihr =>
    simp only [toQF?] at h
    split at h <;> cases h
    rename_i hp hr
    first | exact and_congr (ihp hp ρ) (ihr hr ρ) | exact or_congr (ihp hp ρ) (ihr hr ρ)
  | iff p r ihp ihr =>
    simp only [toQF?] at h
    split at h <;> cases h
    rename_i hp hr
    exact (QF.iff_correct _ _ ρ).trans (iff_congr (ihp hp ρ) (ihr hr ρ))
  | quant _ _ => cases h

end Hex.RealFormula
