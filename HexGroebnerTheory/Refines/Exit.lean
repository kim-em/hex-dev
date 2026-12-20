/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Surjection
public import HexGroebnerTheory.Refines.Round.Basic
public import HexGroebner.ExitSearch
public import HexPolyFpTheory.Basic
import all HexGroebner.ExitSearch
import all HexGroebner.Monomial

@[expose] public section

/-! # Soundness of the certified exit test

`groebner_of_check`: if `Exit.check` accepts a witness for a basis whose
denotations lie in the ideal of the input generators, the basis is a Gröbner
basis of that ideal. Write `χ` for the witness modulus and `qᵢ` for its point,
read as Mathlib polynomials over `ZMod p`, and work in `AdjoinRoot χ`. Every
`reduce` changes its argument by a multiple of `χ` (`mk_reduce`), so the plan
entries take the values of their monomials at `q` (`values_spec`), the
evaluation of a raw polynomial along its hints is its value at `q`
(`evaluate_spec`), and the zero tests give `f(q) = 0` for every generator and
`ℓ(q) = t`. The reasons cover the staircase by the listed monomials
(`covers_spec`), so `HexGroebnerTheory.Macaulay.isGroebnerBasis_of_adjoinRoot`
applies. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Exit
open Hex Hex.Groebner Solve
open scoped Solve

/-! ## Residues modulo the witness modulus -/

section Residue

variable {p : ℕ} [ZMod64.Bounds p]

local notation "φ" => HexPolyFpTheory.toMathlibPolynomial

theorem toPoly_mulFast (a b : FpPoly p) : φ (FpPoly.mulFast a b) = φ a * φ b := by
  rw [FpPoly.mulFast_eq, HexPolyFpTheory.toMathlibPolynomial_mul]

/-- `reduce` preserves the residue class modulo the modulus, for every inverse. -/
theorem mk_reduce (M I a : FpPoly p) :
    AdjoinRoot.mk (φ M) (φ (Exit.reduce M I a)) = AdjoinRoot.mk (φ M) (φ a) := by
  unfold Exit.reduce
  rw [HexPolyFpTheory.toMathlibPolynomial_sub, toPoly_mulFast, map_sub, map_mul,
    AdjoinRoot.mk_self, mul_zero, sub_zero]

theorem eq_zero_of_isZero {a : FpPoly p} (h : a.isZero = true) : φ a = 0 := by
  rw [(DensePoly.size_eq_zero_iff a).mp ((DensePoly.isZero_eq_true_iff a).mp h)]
  exact HexPolyFpTheory.toMathlibPolynomial_zero

/-- The value at `q` of an exponent array, read at arity `n`. -/
def ev {n : ℕ} {A : Type*} [CommRing A] (q : Fin n → A) (e : Array ℕ) : A :=
  ∏ c : Fin n, q c ^ e.getD c 0

theorem ev_modify {n : ℕ} {A : Type*} [CommRing A] (q : Fin n → A) {e : Array ℕ}
    (he : e.size = n) {i : ℕ} (hi : i < n) :
    ev q (e.modify i (· + 1)) = ev q e * q ⟨i, hi⟩ := by
  unfold ev
  have : ∀ c : Fin n, q c ^ (e.modify i (· + 1)).getD c 0 =
      q c ^ e.getD c 0 * (if c = ⟨i, hi⟩ then q c else 1) := by
    intro c
    by_cases hc : c = ⟨i, hi⟩
    · subst hc
      rw [ite_eq_left rfl, ← pow_succ]
      congr 1
      simp [Array.getD_eq_getD_getElem?, Array.getElem_modify, he, hi]
    · rw [ite_eq_right hc, mul_one]
      congr 1
      have : (c : ℕ) ≠ i := fun h => hc (Fin.ext h)
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Ne.symm this]
  rw [Finset.prod_congr rfl fun c _ => this c, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

/-- The plan entries: as many values as exponent arrays, each array of arity
`n`, each value the residue of its monomial at `q`. -/
theorem values_spec (n : ℕ) (M I : FpPoly p) (point : Array (FpPoly p)) (plan : Array (ℕ × ℕ))
    (q : Fin n → AdjoinRoot (φ M)) (hq : ∀ i : Fin n, q i = AdjoinRoot.mk (φ M) (φ (point.getD i 0))) :
    (Exit.values n M I point plan).2.size = (Exit.values n M I point plan).1.size ∧
      ∀ j (hj : j < (Exit.values n M I point plan).1.size),
        (Exit.values n M I point plan).1[j].size = n ∧
          AdjoinRoot.mk (φ M) (φ ((Exit.values n M I point plan).2.getD j 0)) =
            ev q (Exit.values n M I point plan).1[j] := by
  unfold Exit.values
  refine Array.foldl_induction (motive := fun _ (r : Array (Array ℕ) × Array (FpPoly p)) =>
    r.2.size = r.1.size ∧ ∀ j (hj : j < r.1.size), r.1[j].size = n ∧
      AdjoinRoot.mk (φ M) (φ (r.2.getD j 0)) = ev q r.1[j]) ?_ ?_
  · refine ⟨rfl, fun j hj => ?_⟩
    simp only [List.size_toArray, List.length_cons, List.length_nil] at hj
    obtain rfl : j = 0 := by omega
    refine ⟨by simp, ?_⟩
    simp only [List.getElem_toArray, List.getElem_cons_zero]
    rw [show (#[(1 : FpPoly p)].getD 0 0) = 1 from rfl, HexPolyFpTheory.toMathlibPolynomial_one,
      map_one]
    unfold ev
    simp [Array.getD_eq_getD_getElem?]
  · rintro k ⟨exps, vals⟩ ⟨hsize, hr⟩
    dsimp only at hsize hr
    obtain ⟨j, i⟩ := plan[k]
    dsimp only
    split
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hj, hi⟩ := hc
      refine ⟨by simp [hsize], fun j' hj' => ?_⟩
      simp only [Array.size_push] at hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | rfl
      · rw [Array.getElem_push_lt hj']
        refine ⟨(hr j' hj').1, ?_⟩
        have hv : j' < vals.size := by omega
        have := (hr j' hj').2
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hv, Option.getD_some] at this
        dsimp only
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hv, Option.getD_some]
        exact this
      · rw [Array.getElem_push_eq, getElem!_pos exps j hj]
        refine ⟨by simp [(hr j hj).1], ?_⟩
        rw [Array.getD_eq_getD_getElem?, ← hsize, Array.getElem?_push_size, Option.getD_some,
          Exit.mulReduce_eq, mk_reduce, toPoly_mulFast, map_mul, (hr j hj).2, ← hq ⟨i, hi⟩,
          ev_modify q (hr j hj).1 hi]
    · exact ⟨hsize, hr⟩

/-- The value at `q` of a raw polynomial: the sum of its terms. -/
def rawValue {n : ℕ} {A : Type*} [CommRing A] [Algebra (ZMod p) A] (q : Fin n → A)
    (f : RawPolynomial) : A :=
  (f.toList.map fun t => algebraMap (ZMod p) A (t.coefficient.toNat : ZMod p) * ev q t.exponents).sum

/-- A successful evaluation along the hints is the value of the polynomial. -/
theorem evaluate_spec {n : ℕ} {M : FpPoly p} {exps : Array (Array ℕ)} {vals : Array (FpPoly p)}
    (q : Fin n → AdjoinRoot (φ M))
    (hvals : ∀ j (hj : j < exps.size), AdjoinRoot.mk (φ M) (φ (vals.getD j 0)) = ev q exps[j])
    {f : RawPolynomial} {hints : Array ℕ} {v : FpPoly p}
    (h : Exit.evaluate exps vals f hints = some v) :
    AdjoinRoot.mk (φ M) (φ v) = rawValue (p := p) q f := by
  unfold Exit.evaluate at h
  split at h
  · cases h
  let g : RawTerm → AdjoinRoot (φ M) := fun t =>
    algebraMap (ZMod p) (AdjoinRoot (φ M)) (t.coefficient.toNat : ZMod p) * ev q t.exponents
  have key : ∀ (L : List ℕ) (acc : FpPoly p), (∀ k ∈ L, k < f.size) →
      L.foldlM (init := acc) (fun acc k =>
        let j := hints[k]!
        if j < exps.size && exps[j]! == f[k]!.exponents then
          some (acc + FpPoly.mulFast (DensePoly.C (ZMod64.ofNat p f[k]!.coefficient.toNat))
            (vals.getD j 0))
        else none) = some v →
      AdjoinRoot.mk (φ M) (φ v) = AdjoinRoot.mk (φ M) (φ acc) + (L.map fun k => g f[k]!).sum := by
    intro L
    induction L with
    | nil =>
      intro acc _ h
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      simp
    | cons k L ih =>
      intro acc hL h
      rw [List.foldlM_cons] at h
      dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨hj, he⟩ := hc
        rw [Option.bind_eq_bind, Option.bind_some] at h
        rw [ih _ (fun k hk => hL k (List.mem_cons_of_mem _ hk)) h, List.map_cons, List.sum_cons,
          ← add_assoc]
        congr 1
        rw [HexPolyFpTheory.toMathlibPolynomial_add, map_add, toPoly_mulFast, map_mul,
          hvals _ hj, ← getElem!_pos exps _ hj, he, HexPolyFpTheory.toMathlibPolynomial_C]
        congr 1
        rw [AdjoinRoot.mk_C, HexModArithTheory.ZMod64.toZMod, ZMod64.toNat_ofNat, ZMod.natCast_mod]
        rfl
      · simp at h
  rw [key _ 0 (fun k hk => List.mem_range.mp hk) h, HexPolyFpTheory.toMathlibPolynomial_zero, map_zero,
    zero_add]
  unfold rawValue
  congr 1
  apply List.ext_getElem (by simp)
  intro k h₁ h₂
  simp only [List.length_map, List.length_range] at h₁
  simp [getElem!_pos f k h₁, g]

end Residue

/-! ## The staircase cover -/

/-- An exponent array as a Mathlib monomial of arity `n`. -/
def toMono (n : ℕ) (a : Array ℕ) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun c => a.getD c 0

@[simp] theorem toMono_apply (n : ℕ) (a : Array ℕ) (c : Fin n) : toMono n a c = a.getD c 0 := rfl

/-- A monomial that no `lead j` divides is listed, when the reasons cover the
staircase. -/
theorem covers_spec {n leads : ℕ} {lead : ℕ → ℕ → ℕ} {S : Array (Array ℕ)} {R : Array ℕ}
    (h : Exit.covers n leads lead S R = true) (α : Fin n →₀ ℕ)
    (hα : ∀ j < leads, ¬ ∀ c : Fin n, lead j c ≤ α c) :
    α ∈ (S.toList.map (toMono n)).toFinset := by
  unfold Exit.covers at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hpos, h0⟩, -⟩, hall⟩ := h
  suffices ∀ d (α : Fin n →₀ ℕ), ∑ c, α c = d → (∀ j < leads, ¬ ∀ c : Fin n, lead j c ≤ α c) →
      ∃ k, ∃ hk : k < S.size, toMono n S[k] = α by
    obtain ⟨k, hk, e⟩ := this _ α rfl hα
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨S[k], Array.getElem_mem_toList hk, e⟩
  intro d
  induction d with
  | zero =>
    intro α hd _
    refine ⟨0, hpos, ?_⟩
    ext c
    rw [← getElem!_pos S 0 hpos, h0]
    have : α c = 0 := Finset.sum_eq_zero_iff.mp hd c (Finset.mem_univ _)
    simp [this, Array.getD_eq_getD_getElem?]
  | succ d ih =>
    intro α hd hα
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hz
      push Not at hz
      simp [hz] at hd
    set α' := α - Finsupp.single i 1
    have hα' : α = α' + Finsupp.single i 1 := by
      ext c
      by_cases hc : c = i
      · subst hc; simp [α']; omega
      · simp [α', Ne.symm hc]
    have hd' : ∑ c, α' c = d := by
      have : ∑ c, α c = ∑ c, α' c + 1 := by
        rw [hα']; simp [Finset.sum_add_distrib, Finsupp.single_apply]
      omega
    obtain ⟨k, hk, hk'⟩ := ih α' hd' fun j hj hle => hα j hj fun c =>
      (hle c).trans (by rw [hα']; simp)
    obtain ⟨hsz, hrow⟩ := hall k hk
    rw [getElem!_pos S k hk] at hsz hrow
    have hv := hrow i i.isLt
    have hmono : toMono n (S[k].modify i (· + 1)) = α := by
      ext c
      rw [hα', ← hk']
      by_cases hc : c = i
      · subst hc; simp [Array.getD_eq_getD_getElem?, Array.getElem_modify, hsz]
      · have : (c : ℕ) ≠ i := fun h => hc (Fin.ext h)
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Ne.symm this, Ne.symm hc]
    split at hv
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      obtain ⟨hr, he⟩ := hv
      refine ⟨_, hr, ?_⟩
      rw [← getElem!_pos S _ hr, he, hmono]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hv
      obtain ⟨hr, hle⟩ := hv
      refine absurd (fun c => ?_) (hα _ hr)
      have := hle c c.isLt
      have hc : (c : ℕ) < (S[k].modify i (· + 1)).size := by simp [hsz]
      rw [← hmono, toMono_apply, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc,
        Option.getD_some, ← getElem!_pos (S[k].modify i (· + 1)) (c : ℕ) hc]
      exact this

/-! ## Soundness -/

local notation "φ" => HexPolyFpTheory.toMathlibPolynomial

/-- The value of a denoted raw polynomial at a point is its term sum. -/
theorem aeval_denoteRaw {context : Context} {A : Type*} [CommRing A]
    [Algebra (ZMod context.field.modulus.toNat) A] (q : Fin context.variables → A)
    (f : RawPolynomial) :
    MvPolynomial.aeval q (denoteRaw context f) = rawValue (p := context.field.modulus.toNat) q f := by
  unfold denoteRaw
  rw [denote_eq_sum, map_list_sum, List.map_map]
  unfold rawValue terms
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply, MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  unfold ev
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  simp [HexMvPolyTheory.monoEquiv_apply, Hex.MvPoly.Kernel.mono, Array.getD_eq_getD_getElem?,
    List.getD_eq_getElem?_getD]

/-- **Soundness of the exit test.** If `Exit.check` accepts a witness for a
basis over a coherent arena whose denotations lie in the ideal of the
generators, the basis is a Gröbner basis of that ideal. -/
theorem groebner_of_check {context : Context} {T : MonomialTable} {basis : Array BasisElement}
    {raw : Array RawPolynomial} {w : Exit.Witness} (hT : T.arity = context.variables)
    (hB : Round.Basis context T basis)
    (hG : {x | x ∈ denotes context T basis} ⊆
      Ideal.span {f | f ∈ raw.toList.map (denoteRaw context)})
    (h : Exit.check context T (basis.map (·.polynomial.monomial 0)) raw w = true) :
    IsGroebnerBasis (order context) {x | x ∈ denotes context T basis}
      (Ideal.span {f | f ∈ raw.toList.map (denoteRaw context)}) := by
  let := Exit.bounds context.field
  unfold Exit.check at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, hk⟩ := h
  unfold Exit.congruent at hk
  dsimp only at hk
  generalize (Exit.poly w.modulus : FpPoly context.field.modulus.toNat) = M at hk
  generalize (Exit.poly w.inverse : FpPoly context.field.modulus.toNat) = I at hk
  generalize w.point.map (Exit.poly (p := context.field.modulus.toNat)) = point at hk
  let q : Fin context.variables → AdjoinRoot (φ M) := fun i =>
    AdjoinRoot.mk (φ M) (φ (point.getD i 0))
  obtain ⟨-, hvals⟩ := values_spec context.variables M I point w.plan q (fun _ => rfl)
  generalize Exit.values context.variables M I point w.plan = r at hk hvals
  obtain ⟨exps, vals⟩ := r
  dsimp only at hk hvals
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hk
  obtain ⟨⟨⟨⟨hM, -⟩, -⟩, hgen⟩, hform⟩ := hk
  have hv : ∀ j (hj : j < exps.size), AdjoinRoot.mk (φ M) (φ (vals.getD j 0)) = ev q exps[j] :=
    fun j hj => (hvals j hj).2
  have hM0 : M ≠ 0 := by
    intro h0
    rw [h0, DensePoly.size_zero] at hM
    omega
  refine Macaulay.isGroebnerBasis_of_adjoinRoot (order context) _ _ hG
    (w.staircase.toList.map (toMono context.variables)).toFinset ?_ (χ := φ M) ?_ ?_ q ?_
    (denoteRaw context w.form) ?_
  · intro α hα
    refine covers_spec hc α fun j hj hle => ?_
    have hjb : j < basis.size := by simpa using hj
    have hmem : Round.den context T basis j ∈ {x | x ∈ denotes context T basis} := by
      unfold Round.den denotes
      rw [getElem!_pos basis j hjb]
      exact List.mem_map.mpr ⟨basis[j], Array.getElem_mem_toList hjb, rfl⟩
    have hne : Round.den context T basis j ≠ 0 := by
      unfold Round.den
      rw [getElem!_pos basis j hjb]
      intro hz
      have := ((hB.canonical _ (Array.getElem_mem hjb)).size_eq_zero hT).mpr hz
      have := hB.nonzero _ (Array.getElem_mem hjb)
      omega
    refine hα _ hmem hne ?_
    rw [hB.degree hT hjb, Finsupp.le_def]
    intro c
    have := hle c
    rw [getElem!_pos _ j hj, Array.getElem_map] at this
    unfold Round.lm mono vec Index.lead
    rw [getElem!_pos basis j hjb]
    simpa [HexMvPolyTheory.monoEquiv_apply] using this
  · intro h0
    rw [← HexPolyFpTheory.fpPolyEquiv_apply, map_eq_zero_iff _ HexPolyFpTheory.fpPolyEquiv.injective]
      at h0
    exact hM0 h0
  · rw [HexPolyFpTheory.natDegree_toMathlibPolynomial, DensePoly.natDegree_eq_size_sub_one, hM]
    refine (List.toFinset_card_le _).trans ?_
    simp
  · intro f hf
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hr
    have hg' : g < raw.size := by simpa using hg
    have := hgen g hg'
    rw [getElem!_pos raw g hg'] at this
    split at this
    · rename_i v hev
      rw [aeval_denoteRaw, Array.getElem_toList, ← evaluate_spec q hv hev,
        ← mk_reduce M I v, eq_zero_of_isZero this, map_zero]
    · cases this
  · split at hform
    · rename_i v hev
      rw [aeval_denoteRaw, ← evaluate_spec q hv hev]
      have := eq_zero_of_isZero hform
      rw [← AdjoinRoot.mk_X, ← sub_eq_zero, ← map_sub, ← HexPolyFpTheory.toMathlibPolynomial_X,
        ← HexPolyFpTheory.toMathlibPolynomial_sub, ← mk_reduce M I, this, map_zero]
    · cases hform

/-! ## The attempt -/

/-- The exit test reads the arena only through its exponents. -/
theorem check_work (context : Context) (T : MonomialTable) (leads : Array ℕ)
    (raw : Array RawPolynomial) (w : Exit.Witness) (work : ℕ) :
    Exit.check context { T with work } leads raw w = Exit.check context T leads raw w := by
  have : MonomialTable.exponent { T with work } = MonomialTable.exponent T := by
    funext id c; unfold MonomialTable.exponent; rfl
  unfold Exit.check
  rw [this]

/-- A `true` verdict of `Exit.outcome` comes with an accepted witness. -/
theorem outcome_spec {context : Context} {limits : Limits} {raw : Array RawPolynomial}
    {basis : Array BasisElement} {cache : ReducerCache} {pending : ℕ} {scratch : Workspace}
    {amount : ℕ} (h : Exit.outcome context limits raw basis cache pending scratch = (true, amount)) :
    ∃ w, Exit.check context scratch.table (basis.map (·.polynomial.monomial 0)) raw w = true := by
  unfold Exit.outcome at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · exact ⟨_, (Prod.mk.inj h).1⟩
  · cases h
  · cases h

/-- **The attempt.** `Exit.attempt` changes only the work counter, and a `true`
verdict comes with a witness accepted by `Exit.check` over the arena. -/
theorem attempt_spec {context : Context} {limits : Limits} {raw : Array RawPolynomial}
    {basis : Array BasisElement} {cache : ReducerCache} {pending : ℕ} {s : Workspace} :
    Holds ((Exit.attempt context limits raw basis cache pending).run s)
      (fun b s' => Frame s s' ∧
        (b = true → ∃ w, Exit.check context s.table (basis.map (·.polynomial.monomial 0)) raw w = true))
      (fun _ s' => Frame s s') := by
  unfold Exit.attempt
  rw [Solve.holds_get_bind]
  generalize hout : Exit.outcome context limits raw basis cache pending
    { table := { s.table with work := 0 }, support := s.support } = o
  obtain ⟨ok, amount⟩ := o
  refine holds_spend_bind _ _ _ _ (fun s' hs => ⟨hs, fun hok => ?_⟩) (fun s' hs => hs)
  subst hok
  obtain ⟨w, hw⟩ := outcome_spec hout
  exact ⟨w, by rwa [check_work] at hw⟩

end HexGroebnerTheory.Refines.Exit

/--
info: 'HexGroebnerTheory.Refines.Exit.groebner_of_check' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms HexGroebnerTheory.Refines.Exit.groebner_of_check
