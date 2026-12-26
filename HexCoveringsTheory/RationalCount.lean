/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexCoveringsTheory.RootCount
public import HexCoverings.RationalCount

/-!
# Root counts at rational coordinates

An integer coefficient list `l`, constant first, denotes `ZList.toR l : ℝ[X]`; the list
operations of `Hex.Coverings.ZList` are the polynomial operations, and `ZList.evalAt` is the
value at `a / d` scaled by a positive power of `d`. A chain checked by `Chain.polysQ` is a
signed remainder sequence of a positive multiple of the specialized member, seeded by its
derivative (`polysQ_sound`), so `count_of_variations` reads the counts off its sign
variations.

`Fact.checkQ_sound` is the soundness theorem of `Fact.checkQ`. It holds at every `θ`: the
coordinates it reads are constant polynomials. `Fact.checkAt_sound` combines it with
`Fact.check_sound`.
-/

@[expose] public section

open Hex Hex.Coverings Hex.RealFormula HexRealRootsTheory Polynomial

namespace HexCoveringsTheory

namespace ZList

open Hex.Coverings.ZList (trim addR scale sub mul derivGo deriv horner evalAt lead ofZ?)

/-- An integer coefficient list, constant first, as a real polynomial. -/
noncomputable def toR : ZList → ℝ[X]
  | [] => 0
  | c :: cs => C (c : ℝ) + X * toR cs

/-- The empty list denotes `0`. -/
@[simp] theorem toR_nil : toR [] = 0 := rfl

/-- `c :: cs` denotes `c + X · cs`. -/
@[simp] theorem toR_cons (c : Int) (cs : ZList) : toR (c :: cs) = C (c : ℝ) + X * toR cs := rfl

/-- Coefficient `n` of `toR l` is entry `n` of `l`, and `0` past its end. -/
theorem coeff_toR (l : ZList) (n : ℕ) : (toR l).coeff n = ((l.getD n 0 : Int) : ℝ) := by
  induction l generalizing n with
  | nil => simp
  | cons c cs ih =>
    cases n with
    | zero => simp
    | succ n => rw [toR_cons, coeff_add, coeff_C, coeff_X_mul, ih]; simp

/-- Trimming trailing zeros keeps the polynomial. -/
theorem toR_trim (l : ZList) : toR (trim l) = toR l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e : trim (a :: l) = if trim l = [] ∧ a = 0 then [] else a :: trim l :=
      DensePoly.trimTrailingZerosList_cons a l
    rw [e]
    split
    · rename_i h
      rw [toR_cons, ← ih, h.1, h.2]
      simp
    · rw [toR_cons, toR_cons, ih]

/-- `addR` is the sum. -/
theorem toR_addR : ∀ p q : ZList, toR (addR p q) = toR p + toR q
  | [], q => by simp [addR]
  | _ :: _, [] => by simp [addR]
  | x :: xs, y :: ys => by
    simp only [addR, toR_cons, toR_addR xs ys]
    push_cast
    rw [C_add]
    ring

/-- Multiplying every coefficient by `c` multiplies the polynomial by `c`. -/
theorem toR_map_mul (c : Int) (p : ZList) : toR (p.map (c * ·)) = C (c : ℝ) * toR p := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, toR_cons, ih]
    push_cast
    rw [C_mul]
    ring

/-- Negating every coefficient negates the polynomial. -/
theorem toR_map_neg (p : ZList) : toR (p.map (- ·)) = - toR p := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, toR_cons, ih]
    push_cast
    rw [C_neg]
    ring

/-- `scale c` is the product by the constant `c`. -/
theorem toR_scale (c : Int) (p : ZList) : toR (scale c p) = C (c : ℝ) * toR p := by
  rw [Hex.Coverings.ZList.scale, toR_trim, toR_map_mul]

/-- `sub` is the difference. -/
theorem toR_sub (p q : ZList) : toR (sub p q) = toR p - toR q := by
  rw [Hex.Coverings.ZList.sub, toR_trim, toR_addR, toR_map_neg, sub_eq_add_neg]

/-- `mul` is the product. -/
theorem toR_mul (p q : ZList) : toR (mul p q) = toR p * toR q := by
  rw [Hex.Coverings.ZList.mul, toR_trim]
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.foldr_cons, toR_addR, toR_map_mul, toR_cons, ih, toR_cons]
    simp only [Int.cast_zero, C_0, zero_add]
    ring

private theorem toR_derivGo (k : ℕ) (l : ZList) :
    toR (derivGo k l) = C (k : ℝ) * toR l + X * derivative (toR l) := by
  induction l generalizing k with
  | nil => simp [derivGo]
  | cons c cs ih =>
    simp only [derivGo, toR_cons, ih, derivative_add, derivative_C, derivative_mul, derivative_X]
    push_cast
    rw [C_mul, C_add, C_1]
    ring

/-- `deriv` is the derivative. -/
theorem toR_deriv (p : ZList) : toR (deriv p) = derivative (toR p) := by
  rw [Hex.Coverings.ZList.deriv, toR_trim]
  cases p with
  | nil => simp [derivGo]
  | cons c cs =>
    simp only [List.drop_succ_cons, List.drop_zero, toR_derivGo, toR_cons, derivative_add,
      derivative_C, derivative_mul, derivative_X]
    simp

/-- Summing the groups of a list of terms sorted by degree gives the coefficient list of the
sum of the terms (`DegreeSort.getD_groups`). -/
theorem toR_groups {S : List (ℕ × Int)} (hS : DegreeSort.Sorted S) :
    toR ((DegreeSort.groups S).map List.sum) = (S.map fun u ↦ C (u.2 : ℝ) * X ^ u.1).sum := by
  ext n
  rw [coeff_toR, coeff_list_sum_map]
  have e : ((DegreeSort.groups S).map List.sum).getD n 0 =
      ((DegreeSort.groups S).getD n []).sum := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases (DegreeSort.groups S)[n]? <;> rfl
  rw [e, DegreeSort.getD_groups hS, List.sum_reverse]
  clear e hS
  induction S with
  | nil => simp [DegreeSort.ofDeg]
  | cons u S ih =>
    obtain ⟨k, c⟩ := u
    by_cases h : n = k
    · subst h
      simp only [DegreeSort.ofDeg, List.filter_cons, beq_self_eq_true, ite_true, List.map_cons,
        List.sum_cons, coeff_C_mul_X_pow] at ih ⊢
      push_cast at ih ⊢
      rw [ih]
    · simp only [DegreeSort.ofDeg, List.filter_cons, beq_iff_eq, Ne.symm h, ite_false,
        List.map_cons, List.sum_cons, coeff_C_mul_X_pow, h, zero_add] at ih ⊢
      exact ih

/-- The second component of `horner p a d` is `d ^ |p|`. -/
private theorem horner_snd (p : ZList) (a d : Int) : (horner p a d).2 = d ^ p.length := by
  induction p with
  | nil => simp [horner]
  | cons c cs ih =>
    have e : (horner (c :: cs) a d).2 = (horner cs a d).2 * d := rfl
    rw [e, ih, List.length_cons, pow_succ]

/-- Homogenized Horner: `(horner p a d).1 · d = d ^ |p| · p(a / d)`. -/
private theorem horner_fst (p : ZList) (a d : Int) (hd : (d : ℝ) ≠ 0) :
    ((horner p a d).1 : ℝ) * d = (d : ℝ) ^ p.length * (toR p).eval ((a : ℝ) / d) := by
  induction p with
  | nil => simp [horner]
  | cons c cs ih =>
    have h2 := horner_snd cs a d
    have e : (horner (c :: cs) a d).1 =
        c * (horner cs a d).2 + a * (horner cs a d).1 := rfl
    rw [e, h2]
    simp only [toR_cons, eval_add, eval_C, eval_mul, eval_X, List.length_cons]
    push_cast
    set E := (toR cs).eval ((a : ℝ) / d)
    have key : (d : ℝ) ^ (cs.length + 1) * ((c : ℝ) + (a : ℝ) / d * E) =
        (c : ℝ) * (d : ℝ) ^ cs.length * d + (a : ℝ) * ((d : ℝ) ^ cs.length * E) := by
      field_simp
      ring
    rw [key, ← ih]
    ring

/-- An integer's sign is the sign of its real cast. -/
theorem sgn_intCast (n : Int) : sgn (n : ℝ) = n.sign := by
  rw [sgn, sign_intCast, Int.sign_eq_sign]

/-- For `d > 0`, the sign of `evalAt p a d` is the sign of `p` at `a / d`. -/
theorem sign_evalAt (p : ZList) (a d : Int) (hd : 0 < d) :
    (evalAt p a d).sign = sgn ((toR p).eval ((a : ℝ) / d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := horner_fst p a d hd'.ne'
  rw [← sgn_intCast, Hex.Coverings.ZList.evalAt_eq]
  have h1 : sgn (((horner p a d).1 : ℝ)) = sgn (((horner p a d).1 : ℝ) * d) := by
    rw [sgn, sgn, sign_mul, sign_pos hd', mul_one]
  rw [h1, h, sgn, sgn, sign_mul, sign_pos (pow_pos hd' _), one_mul]

/-- For `d > 0`, `evalAt p a d = 0` implies that `p` vanishes at `a / d`. -/
theorem evalAt_eq_zero {p : ZList} {a d : Int} (hd : 0 < d) (h : evalAt p a d = 0) :
    (toR p).eval ((a : ℝ) / d) = 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have := horner_fst p a d hd'.ne'
  rw [← Hex.Coverings.ZList.evalAt_eq, h, Int.cast_zero, zero_mul] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ hd'.ne')

/-- The last entry of a list is its entry at `length - 1`. -/
private theorem getLastD_eq_getD (l : ZList) : l.getLastD 0 = l.getD (l.length - 1) 0 := by
  rcases List.eq_nil_or_concat l with rfl | ⟨L, x, rfl⟩
  · rfl
  · simp [List.getD_eq_getElem?_getD]

/-- A list with a nonzero last entry denotes a polynomial of degree `length - 1` with that
leading coefficient. -/
theorem natDegree_toR {l : ZList} (h : lead l ≠ 0) :
    (toR l).natDegree = l.length - 1 ∧ (toR l).leadingCoeff = (lead l : ℝ) := by
  have hc : (toR l).coeff (l.length - 1) = (lead l : ℝ) := by
    rw [coeff_toR, lead, getLastD_eq_getD]
  have hne : (toR l).coeff (l.length - 1) ≠ 0 := by rw [hc]; exact_mod_cast h
  have hle : (toR l).natDegree ≤ l.length - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_toR, List.getD_eq_default _ _ (by omega)]
    simp
  have hdeg : (toR l).natDegree = l.length - 1 := natDegree_eq_of_le_of_coeff_ne_zero hle hne
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hc]⟩

/-- A constant polynomial in `t` denotes its constant at every `θ`. -/
theorem eval_of_size_le {z : ZPoly} (hz : z.size ≤ 1) (θ : ℝ) :
    (toPolyℝ z).eval θ = (z.coeff 0 : ℝ) := by
  have : toPolyℝ z = C (z.coeff 0 : ℝ) := by
    ext n
    rw [coeff_toPolyℝ, coeff_C]
    cases n with
    | zero => simp
    | succ n =>
      rw [DensePoly.coeff_eq_zero_of_size_le z (by omega : z.size ≤ n + 1)]
      simp only [Nat.add_one_ne_zero, ite_false]
      exact Int.cast_zero
  rw [this, eval_C]

/-- `ofZ?` accepts only polynomials of size at most one, and returns their constant. -/
theorem ofZ?_spec {z : ZPoly} {v : Int} (h : ofZ? z = some v) : z.size ≤ 1 ∧ v = z.coeff 0 := by
  unfold ofZ? at h
  have hs : z.size = z.coeffs.toList.length := by simp [DensePoly.size]
  have hc : z.coeff 0 = z.coeffs.toList.getD 0 0 := by
    simp [DensePoly.coeff, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]
    rfl
  split at h
  · rename_i hl
    cases h
    rw [hs, hc, hl]
    exact ⟨by simp, rfl⟩
  · rename_i a hl
    cases h
    rw [hs, hc, hl]
    exact ⟨by simp, rfl⟩
  · cases h

end ZList

open ZList

/-- The rational prefix is the constant coefficients of the first `j` coordinates, all of which
are constant. -/
theorem rationalPrefix?_spec {cs : List (ZPoly × ℕ)} {j : ℕ} {xs : List (Int × ℕ)}
    (h : rationalPrefix? cs j = some xs) :
    xs = (cs.take j).map (fun c ↦ (c.1.coeff 0, c.2)) ∧ ∀ c ∈ cs.take j, c.1.size ≤ 1 := by
  unfold rationalPrefix? at h
  generalize cs.take j = l at h ⊢
  induction l generalizing xs with
  | nil => simp at h; subst h; simp
  | cons c l ih =>
    rw [List.mapM_cons] at h
    cases hc : Hex.Coverings.ZList.ofZ? c.1 with
    | none => simp [hc] at h
    | some v =>
      cases hl : l.mapM (fun c ↦ (Hex.Coverings.ZList.ofZ? c.1).map (·, c.2)) with
      | none => simp [hc, hl] at h
      | some l' =>
        simp only [hc, hl, Option.map_some, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at h
        subst h
        obtain ⟨rfl, hl'⟩ := ih hl
        obtain ⟨hz, rfl⟩ := ofZ?_spec hc
        refine ⟨rfl, fun d hd ↦ ?_⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hz
        · exact hl' d hd

/-- The cleared value of one monomial at rational coordinates, as `eval_termValue`. -/
theorem termValue_eq (θ : ℝ) {cs : List (ZPoly × ℕ)} (hcs : ∀ c ∈ cs, 0 < c.2)
    (hconst : ∀ c ∈ cs, c.1.size ≤ 1) {Es e : List ℕ} (hE : List.Forall₂ (· ≤ ·) e Es)
    (hlen : cs.length ≤ e.length) (hz : ∀ x ∈ e.drop cs.length, x = 0) :
    (Hex.Coverings.ZList.termValue (cs.map fun c ↦ (c.1.coeff 0, c.2)) Es e : ℝ) =
      clearing cs Es * MvPoly.Kernel.evalMono (samplePoint cs θ) e := by
  induction cs generalizing e Es with
  | nil =>
    have hall : (e.all fun x ↦ x == 0) = true := by
      simpa only [List.all_eq_true, beq_iff_eq, List.length_nil, List.drop_zero] using hz
    cases Es <;> simp [Hex.Coverings.ZList.termValue, hall, clearing, samplePoint] <;>
      cases e <;> rfl
  | cons c cs ih =>
    cases hE with
    | nil => simp at hlen
    | @cons ei E e Es hle hE =>
      obtain ⟨a, d⟩ := c
      have hd : (0 : ℝ) < d := by exact_mod_cast hcs (a, d) (List.mem_cons_self ..)
      have ha := eval_of_size_le (hconst (a, d) (List.mem_cons_self ..)) θ
      simp only [List.map_cons, Hex.Coverings.ZList.termValue, List.headD_cons, List.tail_cons,
        clearing, samplePoint, MvPoly.Kernel.evalMono, kernel_pow_eq]
      push_cast
      rw [ih (fun c hc ↦ hcs c (List.mem_cons_of_mem _ hc))
        (fun c hc ↦ hconst c (List.mem_cons_of_mem _ hc)) hE (by simpa using hlen)
        (by simpa using hz)]
      simp only [samplePoint]
      rw [ha]
      have hpow : (d : ℝ) ^ E = (d : ℝ) ^ ei * (d : ℝ) ^ (E - ei) := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      rw [hpow, div_pow]
      field_simp

/-- Specializing at rational coordinates gives the clearing denominator times the polynomial in
the remaining coordinate, as `eval_specialize`. -/
theorem eval_specializeQ (θ : ℝ) {cs : List (ZPoly × ℕ)} (hcs : ∀ c ∈ cs, 0 < c.2) {j : ℕ}
    (hconst : ∀ c ∈ cs.take j, c.1.size ≤ 1) (hj : j - 1 ≤ cs.length) {f : KPoly}
    (hf : ∀ u ∈ f, u.1.length = j) (t : ℝ) :
    (toR (Hex.Coverings.ZList.specialize ((cs.take j).map fun c ↦ (c.1.coeff 0, c.2)) j f)).eval
        t =
      clearing (cs.take (j - 1)) ((LiteralSample.degrees f).take (j - 1)) *
        Kernel.evalPoly ((samplePoint cs θ).take (j - 1) ++ [t]) f := by
  set base := cs.take (j - 1)
  set degs := (LiteralSample.degrees f).take (j - 1)
  have hbase : ∀ c ∈ base, 0 < c.2 := fun c hc ↦ hcs c (List.mem_of_mem_take hc)
  have hbconst : ∀ c ∈ base, c.1.size ≤ 1 := fun c hc ↦
    hconst c ((List.take_sublist_take_left (by omega : j - 1 ≤ j)).subset hc)
  have hxs : ((cs.take j).map fun c ↦ (c.1.coeff 0, c.2)).take (j - 1) =
      base.map fun c ↦ (c.1.coeff 0, c.2) := by
    simp [base, List.map_take, List.take_take]
  have hy : samplePoint base θ = (samplePoint cs θ).take (j - 1) := by
    simp [base, samplePoint, List.map_take]
  have hylen : ((samplePoint cs θ).take (j - 1)).length = j - 1 := by
    simp [samplePoint]; omega
  have key : ∀ l : KPoly, (∀ u ∈ l,
      List.Forall₂ (· ≤ ·) (u.1.take (j - 1)) degs ∧ (u.1.take (j - 1)).length = base.length) →
      ((l.map fun (u : List ℕ × Int) ↦ C ((u.2 * Hex.Coverings.ZList.termValue
          (base.map fun (c : ZPoly × ℕ) ↦ (c.1.coeff 0, c.2)) degs (u.1.take (j - 1)) : Int) : ℝ) *
          X ^ u.1.getD (j - 1) 0).sum).eval t =
        clearing base degs * Kernel.evalPoly ((samplePoint cs θ).take (j - 1) ++ [t]) l := by
    intro l
    induction l with
    | nil => simp [Kernel.evalPoly]
    | cons u l ih =>
      intro hl
      obtain ⟨h1, h2⟩ := hl u (List.mem_cons_self ..)
      rw [List.map_cons, List.sum_cons, eval_add, ih (fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)),
        eval_mul, eval_C, eval_pow, eval_X]
      push_cast
      rw [termValue_eq θ hbase hbconst h1 h2.ge (by rw [← h2, List.drop_length]; simp), hy]
      obtain ⟨m, c⟩ := u
      simp only [Kernel.evalPoly, evalMono_append, hylen]
      ring
  have hd := le_degrees hf
  simp only [Hex.Coverings.ZList.specialize, hxs]
  obtain ⟨hsort, hperm, -⟩ := DegreeSort.sort_spec (f.map fun (u : List ℕ × Int) ↦
    (u.1.getD (j - 1) 0, u.2 * Hex.Coverings.ZList.termValue
      (base.map fun (c : ZPoly × ℕ) ↦ (c.1.coeff 0, c.2)) degs
      (u.1.take (j - 1))))
  rw [toR_trim, toR_groups hsort, (hperm.map _).sum_eq, List.map_map]
  exact key f (fun u hu ↦ ⟨List.forall₂_take _ (hd u hu), by simp [base, hf u hu]; omega⟩)

/-- A chain entry over `ℤ`: nonzero, of degree `length - 1`, with its leading sign. -/
def EntryQ (e : ZList × Int) : Prop :=
  toR e.1 ≠ 0 ∧ (toR e.1).natDegree = e.1.length - 1 ∧ e.2 = sgn (toR e.1).leadingCoeff

/-- A list with a nonzero last entry, with the sign of that entry, is a chain entry. -/
theorem entryQ_of_lead {p : ZList} {l : Int} (hl : (lead p).sign = l) (hl0 : l ≠ 0) :
    EntryQ (p, l) := by
  have h0 : lead p ≠ 0 := by intro h; rw [h] at hl; simp at hl; exact hl0 hl.symm
  obtain ⟨hdeg, hlc⟩ := natDegree_toR h0
  refine ⟨fun h ↦ ?_, hdeg, ?_⟩
  · have : (toR p).leadingCoeff = 0 := by rw [h, leadingCoeff_zero]
    rw [hlc] at this
    exact h0 (by exact_mod_cast this)
  · dsimp only
    rw [hlc, sgn_intCast, hl]

/-- Invariant of `Chain.polysQ.go`, as `polys_go`. -/
private theorem polysQ_go :
    ∀ (steps : List Step) (prev cur : ZList × Int) (acc out : List (ZList × Int)),
    Chain.polysQ.go steps prev cur acc = some out → toR prev.1 ≠ 0 → EntryQ cur →
    ∃ rest, out = acc.reverse ++ cur :: rest ∧ (∀ e ∈ rest, EntryQ e) ∧
      TauCeti.Sturm.IsSignedRemainderSeq ((prev :: cur :: rest).map (toR ·.1))
  | [], _, _, _, _, h, _, _ => by simp [Chain.polysQ.go] at h
  | st :: steps, prev, cur, acc, out, h, hprev, hcur => by
    simp only [Chain.polysQ.go] at h
    split at h
    · rename_i q next _ _
      split at h
      · cases h
      rename_i hchk
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt,
        not_or, Bool.not_eq_false, beq_iff_eq] at hchk
      obtain ⟨⟨hsc, hns⟩, hbeq⟩ := hchk
      have hid := congrArg toR hbeq
      rw [toR_scale, toR_sub, toR_mul, toR_scale] at hid
      have hsc' : (0 : ℝ) < st.scale := Int.cast_pos.2 (by omega)
      have hns' : (0 : ℝ) < st.nextScale := Int.cast_pos.2 (by omega)
      split at h
      · rename_i hz
        split at h
        · cases h
          refine ⟨[], by simp, by simp, ?_⟩
          rw [List.isEmpty_iff.1 hz, toR_nil, mul_zero, sub_zero] at hid
          refine TauCeti.Sturm.IsSignedRemainderSeq.pair hprev ⟨C (st.scale : ℝ)⁻¹ * toR q, ?_⟩
          calc toR prev.1 = C (st.scale : ℝ)⁻¹ * (C (st.scale : ℝ) * toR prev.1) := by
                rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hsc'.ne', C_1, one_mul]
            _ = _ := by rw [hid]; ring
        · cases h
      · split at h
        · cases h
        rename_i hl0
        have hnext : EntryQ (next, (lead next).sign) :=
          entryQ_of_lead rfl (by simpa using hl0)
        obtain ⟨rest, hout, hrest, hseq⟩ := polysQ_go steps cur _ (cur :: acc) out h hcur.1 hnext
        refine ⟨(next, (lead next).sign) :: rest, by simp [hout], ?_, ?_⟩
        · intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact hnext
          · exact hrest e he
        · exact TauCeti.Sturm.IsSignedRemainderSeq.cons hprev
            (TauCeti.Sturm.IsRemainder.of_identity _ _ _ hsc' hns' hid) hseq
    · cases h

/-- A chain checked over `ℤ` is a signed remainder sequence of a positive multiple of `F`, seeded
by its derivative, as `polys_sound`. -/
theorem polysQ_sound {F : ZList} {c : Chain} {ps : List (ZList × Int)}
    (h : c.polysQ F = some ps) :
    (ps = [] → toR F = 0) ∧
    ∀ hd tl, ps = hd :: tl → (∃ κ : ℝ, 0 < κ ∧ toR hd.1 = C κ * toR F) ∧
      (tl.map (toR ·.1)).head?.getD 0 = derivative (toR hd.1) ∧
      TauCeti.Sturm.IsSignedRemainderSeq (ps.map (toR ·.1)) ∧ ∀ e ∈ ps, EntryQ e := by
  simp only [Chain.polysQ] at h
  split at h
  · cases h
  rename_i head _
  split at h
  · cases h
  rename_i hchk
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt,
    not_or, not_le, Bool.not_eq_false, beq_iff_eq] at hchk
  obtain ⟨hsc, hbeq⟩ := hchk
  have hκ : (0 : ℝ) < c.scale := Int.cast_pos.2 hsc
  have hF : toR head = C (c.scale : ℝ) * toR F := by rw [← hbeq, toR_scale]
  split at h
  · rename_i hz
    split at h
    · cases h
      refine ⟨fun _ ↦ ?_, by simp⟩
      rw [List.isEmpty_iff.1 hz, toR_nil] at hF
      exact (mul_eq_zero.1 hF.symm).resolve_left (C_ne_zero.2 hκ.ne')
    · cases h
  split at h
  · cases h
  rename_i hl0
  have hhead : EntryQ (head, (lead head).sign) := entryQ_of_lead rfl (by simpa using hl0)
  split at h
  · rename_i hd
    split at h
    · cases h
      refine ⟨by simp, fun hd' tl he ↦ ?_⟩
      cases he
      refine ⟨⟨_, hκ, hF⟩, ?_, by simpa using TauCeti.Sturm.IsSignedRemainderSeq.singleton hhead.1,
        by simpa using hhead⟩
      rw [← toR_deriv, List.isEmpty_iff.1 hd]
      rfl
    · cases h
  split at h
  · cases h
  rename_i hd hld
  have hdE : EntryQ (deriv head, (lead head).sign) :=
    entryQ_of_lead (by simpa using hld) (by simpa using hl0)
  obtain ⟨rest, hout, hrest, hseq⟩ := polysQ_go _ _ _ _ _ h hhead.1 hdE
  subst hout
  refine ⟨by simp, fun hd' tl he ↦ ?_⟩
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.cons.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  refine ⟨⟨_, hκ, hF⟩, by simp [toR_deriv], by simpa using hseq, ?_⟩
  intro e he
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.mem_cons] at he
  rcases he with rfl | rfl | he
  · exact hhead
  · exact hdE
  · exact hrest e he

/-- On chain entries, the signs at `-∞` give the sign variations of the chain at `-∞`. -/
private theorem signVar_negInfQ {ps : List (ZList × Int)} (h : ∀ e ∈ ps, EntryQ e) :
    signVar (signsNegInfQ ps) = TauCeti.Sturm.signVariationsAtBot (ps.map (toR ·.1)) := by
  rw [TauCeti.Sturm.signVariationsAtBot_def, ← signVar_sgn, List.map_map, List.map_map,
    signsNegInfQ]
  congr 1
  apply List.map_congr_left
  rintro ⟨p, l⟩ hp
  obtain ⟨-, hdeg, hl⟩ := h _ hp
  dsimp only at hdeg hl
  subst hl
  simp only [Function.comp_apply, hdeg]
  rcases Nat.even_or_odd (p.length - 1) with he | ho
  · rw [he.neg_one_pow, mul_one, ite_eq_left (by simpa [beq_iff_eq] using Nat.even_iff.1 he)]
  · rw [ho.neg_one_pow, ite_eq_right (by simpa [beq_iff_eq] using Nat.odd_iff.1 ho), mul_neg_one]
    simp only [sgn, Left.sign_neg, SignType.coe_neg]

/-- On chain entries, the leading signs give the sign variations of the chain at `+∞`. -/
private theorem signVar_posInfQ {ps : List (ZList × Int)} (h : ∀ e ∈ ps, EntryQ e) :
    signVar (ps.map (·.2)) = TauCeti.Sturm.signVariationsAtTop (ps.map (toR ·.1)) := by
  rw [TauCeti.Sturm.signVariationsAtTop_def, ← signVar_sgn, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨p, l⟩ hp
  exact (h _ hp).2.2

/-- The signs at `a / d`, `d > 0`, give the sign variations of the chain there. -/
private theorem signVar_atQ (ps : List (ZList × Int)) {a d : Int} (hd : 0 < d) :
    signVar (signsAtQ ps a d) =
      TauCeti.Sturm.signVariationsAt (ps.map (toR ·.1)) ((a : ℝ) / d) := by
  rw [TauCeti.Sturm.signVariationsAt_def, ← signVar_sgn, List.map_map, List.map_map, signsAtQ]
  congr 1
  apply List.map_congr_left
  rintro ⟨p, l⟩ -
  exact sign_evalAt p a d hd

/-- A checked fact over `ℤ` is about a member of level `j ≥ 1` with exponent lists of length
`j`. -/
theorem Fact.checkQ_arity {cs : List (ZPoly × ℕ)} {j : ℕ} {f : KPoly} {fact : Fact} {c : Count}
    (h : fact.checkQ cs j f = some c) : 1 ≤ j ∧ ∀ u ∈ f, u.1.length = j := by
  unfold Fact.checkQ at h
  by_cases hg : (!(decide (j ≥ 1) && List.all f fun t => t.1.length == j)) = true
  · rw [ite_eq_left hg] at h
    cases h
  simp only [ge_iff_le, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    not_le, List.all_eq_false, beq_iff_eq, not_or, not_lt, not_exists, not_and,
    Decidable.not_not] at hg
  exact ⟨hg.1, fun u hu ↦ hg.2 u hu⟩

/-- **Root counts over `ℤ`.** Let every coordinate of `coords` have a positive denominator, let
`θ` be any real number, and let `q` be the fibre of `f` over the first `j - 1` coordinates of the
sample point `samplePoint coords θ`. If `fact.checkQ coords j f` accepts with the count `c`, then
the sample point has a coordinate `b` at index `j - 1`, `c.zero` holds exactly when `q = 0`, and
if `q ≠ 0` then `c` gives the number of distinct real roots of `q`, the number of them strictly
below `b`, and whether `b` is a root of `q`. -/
theorem Fact.checkQ_sound {coords : List (ZPoly × ℕ)} (hcs : ∀ c ∈ coords, 0 < c.2) (θ : ℝ)
    {j : ℕ} {f : KPoly} {fact : Fact} {c : Count} (h : fact.checkQ coords j f = some c)
    (q : ℝ[X]) (hq : ∀ t, q.eval t =
      Kernel.evalPoly ((samplePoint coords θ).take (j - 1) ++ [t]) f) :
    ∃ b, (samplePoint coords θ)[j - 1]? = some b ∧ (c.zero = true ↔ q = 0) ∧
      (q ≠ 0 → c.total = q.roots.toFinset.card ∧
        c.below = (q.roots.toFinset.filter (· < b)).card ∧ (c.isRoot = true ↔ q.IsRoot b)) := by
  have harity := Fact.checkQ_arity h
  unfold Fact.checkQ at h
  by_cases hg : (!(decide (j ≥ 1) && List.all f fun t => t.1.length == j)) = true
  · rw [ite_eq_left hg] at h
    cases h
  rw [ite_eq_right hg] at h
  dsimp only at h
  cases hxs : rationalPrefix? coords j with
  | none => rw [hxs] at h; cases h
  | some xs =>
  rw [hxs] at h
  dsimp only [Option.bind_eq_bind, Option.bind_some] at h
  cases hx : xs[j - 1]? with
  | none => rw [hx] at h; cases h
  | some x =>
  obtain ⟨a, d⟩ := x
  rw [hx] at h
  dsimp only [Option.bind_eq_bind, Option.bind_some] at h
  obtain ⟨hxsE, hconst⟩ := rationalPrefix?_spec hxs
  -- the sample coordinate
  have hxlt : j - 1 < xs.length := (List.getElem?_eq_some_iff.1 hx).1
  have hlen : j - 1 < coords.length := by
    rw [hxsE, List.length_map, List.length_take] at hxlt; omega
  have hcj : coords[j - 1]? = some (coords[j - 1]'hlen) := List.getElem?_eq_getElem hlen
  have hxj : xs[j - 1]? = some ((coords[j - 1]'hlen).1.coeff 0, (coords[j - 1]'hlen).2) := by
    rw [hxsE, List.getElem?_map, List.getElem?_take_of_lt (by omega), hcj]; rfl
  rw [hx] at hxj
  simp only [Option.some.injEq, Prod.mk.injEq] at hxj
  obtain ⟨rfl, rfl⟩ := hxj
  have hcmem : coords[j - 1]'hlen ∈ coords.take j :=
    List.mem_iff_getElem?.2 ⟨j - 1, by rw [List.getElem?_take_of_lt (by omega), hcj]⟩
  have hd : (0 : ℝ) < (coords[j - 1]'hlen).2 := by
    exact_mod_cast hcs _ (List.getElem_mem hlen)
  set a := (coords[j - 1]'hlen).1.coeff 0
  set d := (coords[j - 1]'hlen).2
  set b : ℝ := (a : ℝ) / d
  have hb : (samplePoint coords θ)[j - 1]? = some b := by
    simp only [samplePoint, List.getElem?_map, hcj, Option.map_some, b, a, d,
      eval_of_size_le (hconst _ hcmem)]
  refine ⟨b, hb, ?_⟩
  -- the specialization
  subst hxsE
  set F := Hex.Coverings.ZList.specialize ((coords.take j).map fun c ↦ (c.1.coeff 0, c.2)) j f
  set κ₁ := clearing (coords.take (j - 1)) ((LiteralSample.degrees f).take (j - 1))
  have hκ₁ : 0 < κ₁ := clearing_pos (fun c hc ↦ hcs c (List.mem_of_mem_take hc)) _
  have hF : toR F = C κ₁ * q := by
    apply Polynomial.funext
    intro t
    rw [eval_specializeQ θ hcs hconst (by omega) harity.2, eval_mul, eval_C, hq]
  cases hps : Chain.polysQ F fact.chain with
  | none => rw [hps] at h; cases h
  | some ps =>
  rw [hps] at h
  dsimp only [Option.bind_eq_bind, Option.bind_some] at h
  obtain ⟨hnil, hcons⟩ := polysQ_sound hps
  by_cases hemp : ps.isEmpty = true
  · rw [ite_eq_left hemp] at h
    cases h
    have : q = 0 := by
      have := hnil (List.isEmpty_iff.1 hemp)
      rw [hF] at this
      exact (mul_eq_zero.1 this).resolve_left (C_ne_zero.2 hκ₁.ne')
    simp [this]
  rw [ite_eq_right hemp] at h
  obtain ⟨hd₀, tl, rfl⟩ := List.exists_cons_of_ne_nil (by simpa using hemp)
  obtain ⟨⟨κ, hκ, hP⟩, hseed, hseq, hentry⟩ := hcons hd₀ tl rfl
  set P := toR hd₀.1
  have hPq : P = C (κ * κ₁) * q := by rw [hP, hF, C_mul, mul_assoc]
  have hκκ : (0 : ℝ) < κ * κ₁ := mul_pos hκ hκ₁
  have hq0 : q ≠ 0 := by
    intro h0
    exact (hentry _ (List.mem_cons_self ..)).1 (by change P = 0; rw [hPq, h0, mul_zero])
  have heval (t : ℝ) : P.eval t = (κ * κ₁) * q.eval t := by rw [hPq, eval_mul, eval_C]
  -- the bracket
  set lr : ℝ := (fact.lo.toRat : ℝ)
  set hr : ℝ := (fact.hi.toRat : ℝ)
  have hlo₁ : ((fact.lo.toRat.num : ℤ) : ℝ) / (((fact.lo.toRat.den : ℕ) : ℤ) : ℝ) = lr := by
    push_cast; exact (Rat.cast_def _).symm
  have hhi₁ : ((fact.hi.toRat.num : ℤ) : ℝ) / (((fact.hi.toRat.den : ℕ) : ℤ) : ℝ) = hr := by
    push_cast; exact (Rat.cast_def _).symm
  have hloD : (0 : ℝ) < (fact.lo.toRat.den : ℝ) := by exact_mod_cast fact.lo.toRat.den_pos
  have hhiD : (0 : ℝ) < (fact.hi.toRat.den : ℝ) := by exact_mod_cast fact.hi.toRat.den_pos
  by_cases hside : (!(decide (0 < (d : Int)) &&
      decide (0 < a * (fact.lo.toRat.den : Int) - fact.lo.toRat.num * (d : Int)) &&
      decide (0 < fact.hi.toRat.num * (d : Int) - a * (fact.hi.toRat.den : Int)))) = true
  · rw [ite_eq_left hside] at h
    cases h
  rw [ite_eq_right hside] at h
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hside
  obtain ⟨⟨-, hls⟩, hhs⟩ := hside
  have hlb : lr < b := by
    have : (0 : ℝ) < (a : ℝ) * (fact.lo.toRat.den : ℝ) - (fact.lo.toRat.num : ℝ) * d := by
      exact_mod_cast hls
    rw [← hlo₁, show ((((fact.lo.toRat.den : ℕ) : ℤ) : ℝ)) = (fact.lo.toRat.den : ℝ) by norm_cast,
      div_lt_div_iff₀ hloD hd]
    linarith
  have hbh : b < hr := by
    have : (0 : ℝ) < (fact.hi.toRat.num : ℝ) * d - (a : ℝ) * (fact.hi.toRat.den : ℝ) := by
      exact_mod_cast hhs
    rw [← hhi₁, show ((((fact.hi.toRat.den : ℕ) : ℤ) : ℝ)) = (fact.hi.toRat.den : ℝ) by norm_cast,
      div_lt_div_iff₀ hd hhiD]
    linarith
  -- endpoint signs
  have hloZ : (0 : Int) < (fact.lo.toRat.den : Int) := by exact_mod_cast fact.lo.toRat.den_pos
  have hhiZ : (0 : Int) < (fact.hi.toRat.den : Int) := by exact_mod_cast fact.hi.toRat.den_pos
  by_cases hz : ((signsAtQ (hd₀ :: tl) fact.lo.toRat.num fact.lo.toRat.den).headD 0 == 0 ||
      (signsAtQ (hd₀ :: tl) fact.hi.toRat.num fact.hi.toRat.den).headD 0 == 0) = true
  · rw [ite_eq_left hz] at h
    cases h
  rw [ite_eq_right hz] at h
  simp only [signsAtQ, List.map_cons, List.headD_cons, Bool.or_eq_true, beq_iff_eq,
    not_or] at hz
  rw [sign_evalAt _ _ _ hloZ, sign_evalAt _ _ _ hhiZ, hlo₁, hhi₁] at hz
  have hPl : P.eval lr ≠ 0 := by intro h0; apply hz.1; simp [P, h0, sgn]
  have hPh : P.eval hr ≠ 0 := by intro h0; apply hz.2; simp [P, h0, sgn]
  by_cases hord : (decide (signVar (signsNegInfQ (hd₀ :: tl)) <
        signVar (signsAtQ (hd₀ :: tl) fact.lo.toRat.num fact.lo.toRat.den)) ||
      decide (signVar (signsAtQ (hd₀ :: tl) fact.lo.toRat.num fact.lo.toRat.den) <
        signVar (signsAtQ (hd₀ :: tl) fact.hi.toRat.num fact.hi.toRat.den)) ||
      decide (signVar (signsAtQ (hd₀ :: tl) fact.hi.toRat.num fact.hi.toRat.den) <
        signVar (List.map (fun x => x.2) (hd₀ :: tl)))) = true
  · rw [ite_eq_left hord] at h
    cases h
  rw [ite_eq_right hord] at h
  -- Sturm–Tarski
  have hcs' : (hd₀ :: tl).map (toR ·.1) = P :: tl.map (toR ·.1) := rfl
  rw [hcs'] at hseq
  have hNeg : signVar (signsNegInfQ (hd₀ :: tl)) =
      Tarski.variations (P :: tl.map (toR ·.1)) .negInf := by
    rw [signVar_negInfQ hentry, hcs']; rfl
  have hPos : signVar ((hd₀ :: tl).map (·.2)) =
      Tarski.variations (P :: tl.map (toR ·.1)) .posInf := by
    rw [signVar_posInfQ hentry, hcs']; rfl
  have hLo : signVar (signsAtQ (hd₀ :: tl) fact.lo.toRat.num fact.lo.toRat.den) =
      Tarski.variations (P :: tl.map (toR ·.1)) (.finite lr) := by
    rw [signVar_atQ _ hloZ, hlo₁, hcs']; rfl
  have hHi : signVar (signsAtQ (hd₀ :: tl) fact.hi.toRat.num fact.hi.toRat.den) =
      Tarski.variations (P :: tl.map (toR ·.1)) (.finite hr) := by
    rw [signVar_atQ _ hhiZ, hhi₁, hcs']; rfl
  have hcount (isRoot : Bool) := count_of_variations (isRoot := isRoot) hseq
    (by simpa using hseed) hκκ hPq hq0 hlb hbh hPl hPh
  simp only [← hNeg, ← hPos, ← hLo, ← hHi] at hcount
  by_cases h0 : (signVar (signsAtQ (hd₀ :: tl) fact.lo.toRat.num fact.lo.toRat.den) -
      signVar (signsAtQ (hd₀ :: tl) fact.hi.toRat.num fact.hi.toRat.den) == 0) = true
  · rw [ite_eq_left h0] at h
    cases h
    simp only [beq_iff_eq] at h0
    exact ⟨by simpa using hq0, fun _ ↦ hcount false (.inl ⟨h0, rfl⟩)⟩
  rw [ite_eq_right h0] at h
  by_cases h1' : (signVar (signsAtQ (hd₀ :: tl) fact.lo.toRat.num fact.lo.toRat.den) -
      signVar (signsAtQ (hd₀ :: tl) fact.hi.toRat.num fact.hi.toRat.den) == 1 &&
      Hex.Coverings.ZList.evalAt ((hd₀ :: tl).headD ([], 0)).1 a d == 0) = true
  · rw [ite_eq_left h1'] at h
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq, List.headD_cons] at h1'
    obtain ⟨hone, hat⟩ := h1'
    have hPb : P.eval b = 0 := evalAt_eq_zero (by exact_mod_cast hd) hat
    have hqb : q.IsRoot b := by
      rw [IsRoot, ← mul_right_inj' hκκ.ne', mul_zero, ← heval, hPb]
    exact ⟨by simpa using hq0, fun _ ↦ hcount true (.inr ⟨hone, rfl, hqb⟩)⟩
  · rw [ite_eq_right h1'] at h
    cases h

/-- If `fact.checkQ` accepts, the coordinates have an entry at index `j - 1`. -/
theorem Fact.checkQ_coord {cs : List (ZPoly × ℕ)} {j : ℕ} {f : KPoly} {fact : Fact} {c : Count}
    (h : fact.checkQ cs j f = some c) : j - 1 < cs.length := by
  unfold Fact.checkQ at h
  by_cases hg : (!(decide (j ≥ 1) && List.all f fun t => t.1.length == j)) = true
  · rw [ite_eq_left hg] at h
    cases h
  rw [ite_eq_right hg] at h
  dsimp only at h
  cases hxs : rationalPrefix? cs j with
  | none => rw [hxs] at h; cases h
  | some xs =>
  cases hx : xs[j - 1]? with
  | none =>
    rw [hxs] at h; dsimp only [Option.bind_eq_bind, Option.bind_some] at h; rw [hx] at h; cases h
  | some x =>
  have hxlt := (List.getElem?_eq_some_iff.1 hx).1
  rw [(rationalPrefix?_spec hxs).1, List.length_map, List.length_take] at hxlt
  omega

/-- If `fact.checkAt` accepts, the sample has a coordinate at index `j - 1`. -/
theorem Fact.checkAt_coord {s : LiteralSample} {j : ℕ} {f : KPoly} {fact : Fact} {c : Count}
    (h : fact.checkAt s j f = some c) : j - 1 < s.coords.length := by
  unfold Fact.checkAt at h
  cases hQ : fact.checkQ s.coords j f with
  | some c' => exact Fact.checkQ_coord hQ
  | none =>
    rw [hQ] at h
    cases hcj : s.coords[j - 1]? with
    | none => simp [Fact.check, hcj] at h
    | some _ => exact (List.getElem?_eq_some_iff.1 hcj).1

/-- A fact checked over `ℤ` or, failing that, at the sample: `Fact.check_sound` for
`Fact.checkAt`. -/
theorem Fact.checkAt_sound {s : LiteralSample} {I : DyadicInterval}
    (hI : s.interval? = some I) {θ : ℝ} (hθ : rootsOf s I = {θ}) (hcs : ∀ c ∈ s.coords, 0 < c.2)
    {j : ℕ} {f : KPoly} {fact : Fact} {c : Count} (h : fact.checkAt s j f = some c)
    (q : ℝ[X]) (hq : ∀ t, q.eval t =
      Kernel.evalPoly ((samplePoint s.coords θ).take (j - 1) ++ [t]) f) :
    ∃ b, (samplePoint s.coords θ)[j - 1]? = some b ∧ (c.zero = true ↔ q = 0) ∧
      (q ≠ 0 → c.total = q.roots.toFinset.card ∧
        c.below = (q.roots.toFinset.filter (· < b)).card ∧ (c.isRoot = true ↔ q.IsRoot b)) := by
  unfold Fact.checkAt at h
  cases hQ : fact.checkQ s.coords j f with
  | some c' =>
    rw [hQ] at h
    cases h
    exact Fact.checkQ_sound hcs θ hQ q hq
  | none =>
    rw [hQ] at h
    exact Fact.check_sound hI hθ hcs h q hq

/-- A fact accepted by `Fact.checkAt` is about a member of level `j ≥ 1` with exponent lists of
length `j`. -/
theorem Fact.checkAt_arity {s : LiteralSample} {j : ℕ} {f : KPoly} {fact : Fact} {c : Count}
    (h : fact.checkAt s j f = some c) : 1 ≤ j ∧ ∀ u ∈ f, u.1.length = j := by
  unfold Fact.checkAt at h
  cases hQ : fact.checkQ s.coords j f with
  | some c' => exact Fact.checkQ_arity hQ
  | none => rw [hQ] at h; exact Fact.check_arity h

end HexCoveringsTheory
