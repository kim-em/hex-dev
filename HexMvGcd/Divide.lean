/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

import HexBasic.Fold
public import HexBasic.ExactDiv
public import HexMvGcd.Coeff
public import HexMvPoly.Query
public import HexMvPoly.HeapDiv

@[expose] public section
set_option backward.proofsInPublic true

/-!
Checked single-divisor reduction for distributed multivariate polynomials.

The loops use the well-founded monomial order, not an arbitrary fuel bound.
Every coefficient quotient is checked by multiplying it back before it can
affect the quotient polynomial.

Quotient completeness and decidable divisibility assume `LawfulGcdOps R`,
because a bare `GcdOps` may set `exactDiv` to a junk operation. The executable functions and forward soundness
remain available under bare `GcdOps`; completeness and instances that consume
it require the law package.
-/

namespace Hex.MvPoly

universe u

variable {n : Nat} {R : Type u} {cmp : Mono n → Mono n → Ordering}
  [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]

section Dvd

variable [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]

/-- Polynomial divisibility, with the quotient on the left to agree with the
library's multiplication-facing exact-division convention. -/
instance instDvd : Dvd (MvPoly n R cmp) where
  dvd g f := ∃ q, f = q * g

end Dvd

section Divide

variable [Lean.Grind.CommRing R] [DecidableEq R] [BEq R] [LawfulBEq R]
  [Dvd R] [GcdOps R] [IsMonomialOrder cmp]

/-- The leading-monomial relation lifted with `none` as its least element.
This makes zero smaller than every nonzero running dividend. -/
def leadRel (a b : MvPoly n R cmp) : Prop :=
  Option.lt (fun x y => cmp x y = .lt) a.leadingMono b.leadingMono

omit [DecidableEq R] [BEq R] [LawfulBEq R] [Dvd R] [GcdOps R] in
/-- `leadRel` is well-founded because the monomial order is; this justifies termination of the
division loops, which strictly lower the leading monomial of the running dividend. -/
theorem leadRel_wf :
    WellFounded (leadRel (n := n) (R := R) (cmp := cmp)) := by
  apply InvImage.wf (fun p : MvPoly n R cmp => p.leadingMono)
  exact Option.wellFounded_lt IsMonomialOrder.wf

/-- Well-founded recursion on polynomials by leading monomial, used to define the division loops. -/
local instance instDivideWf : WellFoundedRelation (MvPoly n R cmp) where
  rel := leadRel
  wf := leadRel_wf

/-- Monomial multiplication is left-cancellative. -/
private theorem mul_left_cancel {a b c : Mono n}
    (h : Mono.mul a b = Mono.mul a c) : b = c := by
  apply Vector.ext
  intro i hi
  let j : Fin n := ⟨i, hi⟩
  have hj := congrArg (fun m : Mono n => m[j]) h
  simp only [Mono.getElem_mul] at hj
  exact Nat.add_left_cancel hj

omit [Std.LawfulEqCmp cmp] [DecidableEq R] [BEq R] [LawfulBEq R]
    [Dvd R] [GcdOps R] in
/-- Monomial multiplication is monotone in both arguments for the monomial order: `a ≤ b` and
`c ≤ d` give `a c ≤ b d`. -/
private theorem mul_isLE {a b c d : Mono n}
    (hab : (cmp a b).isLE) (hcd : (cmp c d).isLE) :
    (cmp (Mono.mul a c) (Mono.mul b d)).isLE := by
  have hleft : (cmp (Mono.mul a c) (Mono.mul b c)).isLE := by
    rw [← IsMonomialOrder.mul_mono (cmp := cmp) a b c]
    exact hab
  have hright : (cmp (Mono.mul b c) (Mono.mul b d)).isLE := by
    rw [Mono.mul_comm b c, Mono.mul_comm b d,
      ← IsMonomialOrder.mul_mono (cmp := cmp) c d b]
    exact hcd
  exact Std.TransCmp.isLE_trans hleft hright

omit [DecidableEq R] [BEq R] [LawfulBEq R] [Dvd R] [GcdOps R] in
/-- If `a ≤ b`, `c ≤ d` and `a c = b d` in the monomial order, then `a = b`. -/
private theorem left_eq_of_mul_eq {a b c d : Mono n}
    (hab : (cmp a b).isLE) (hcd : (cmp c d).isLE)
    (hmul : Mono.mul a c = Mono.mul b d) : a = b := by
  cases hcmp : cmp a b with
  | lt =>
      have hleft : cmp (Mono.mul a c) (Mono.mul b c) = .lt := by
        rw [← IsMonomialOrder.mul_mono (cmp := cmp) a b c]
        exact hcmp
      have hright : (cmp (Mono.mul b c) (Mono.mul b d)).isLE := by
        rw [Mono.mul_comm b c, Mono.mul_comm b d,
          ← IsMonomialOrder.mul_mono (cmp := cmp) c d b]
        exact hcd
      have hlt := Std.TransCmp.lt_of_lt_of_isLE hleft hright
      rw [hmul] at hlt
      have hself : cmp (Mono.mul b d) (Mono.mul b d) = .eq :=
        Std.ReflCmp.compare_self
      rw [hself] at hlt
      contradiction
  | eq => exact Std.LawfulEqCmp.eq_of_compare hcmp
  | gt => simp [hcmp] at hab

omit [DecidableEq R] [Dvd R] [GcdOps R] in
/-- Multiplying `g` with leading term `cg · mg` by the term `c · m` gives leading term
`(c cg) · (m mg)`, provided `c cg ≠ 0`. -/
private theorem leadingTerm_monomial_mul {g : MvPoly n R cmp}
    {m mg : Mono n} {c cg : R}
    (hg : g.leadingTerm = some (mg, cg)) (hprod : c * cg ≠ 0) :
    (monomial m c * g).leadingTerm =
      some (Mono.mul m mg, c * cg) := by
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  have hcoeff : coeff (Mono.mul m mg) (monomial m c * g) = c * cg := by
    rw [coeff_mul]
    have hmem : (m, mg) ∈ Mono.splits (Mono.mul m mg) :=
      (Mono.splits_mem_iff ..).mpr rfl
    calc
      (Mono.splits (Mono.mul m mg)).foldl
          (fun acc ab =>
            acc + coeff ab.1 (monomial m c : MvPoly n R cmp) *
              coeff ab.2 g) 0 =
          (Mono.splits (Mono.mul m mg)).foldl
            (fun acc ab => acc + if ab = (m, mg) then c * cg else 0) 0 := by
              apply List.foldl_congr
              intro acc ab hab
              by_cases hab' : ab = (m, mg)
              · subst ab
                rw [ite_eq_left rfl, coeff_monomial,
                  ite_eq_left rfl, coeff_eq_of_leadingTerm hg]
              · rw [ite_eq_right hab']
                by_cases ham : ab.1 = m
                · have hmul := (Mono.splits_mem_iff ..).mp hab
                  have hbm : ab.2 = mg := by
                    apply mul_left_cancel (a := m)
                    calc
                      Mono.mul m ab.2 = Mono.mul ab.1 ab.2 := by rw [ham]
                      _ = Mono.mul m mg := hmul
                  exact False.elim (hab' (Prod.ext ham hbm))
                · rw [coeff_monomial, ite_eq_right ham,
                    Lean.Grind.Semiring.zero_mul]
      _ = 0 + c * cg :=
        List.foldl_add_single _ _ _ _ hmem
          (Mono.splits_nodup (Mono.mul m mg))
      _ = c * cg := by grind
  apply (leadingTerm_eq_some_iff
    (monomial m c * g) (Mono.mul m mg) (c * cg)).mpr
  constructor
  · cases hopt : (monomial m c * g).coeff? (Mono.mul m mg) with
    | none =>
        have hzero : coeff (Mono.mul m mg) (monomial m c * g) = 0 := by
          unfold coeff
          rw [hopt]
          rfl
        exact False.elim (hprod (hcoeff.symm.trans hzero))
    | some value =>
        have hvalue : value = c * cg := by
          have hlookup :
              coeff (Mono.mul m mg) (monomial m c * g) = value := by
            unfold coeff
            rw [hopt]
            rfl
          exact hlookup.symm.trans hcoeff
        exact congrArg some hvalue
  · intro k hk
    rcases exists_mul_of_mem hk with ⟨a, ha, b, hb, rfl⟩
    have ham : a = m := by
      have hacoeff := (mem_monomials_iff a
        (monomial m c : MvPoly n R cmp)).mp ha
      rw [coeff_monomial] at hacoeff
      by_cases heq : a = m
      · exact heq
      · rw [ite_eq_right heq] at hacoeff
        exact False.elim (hacoeff rfl)
    subst a
    rw [Mono.mul_comm m b, Mono.mul_comm m mg,
      ← IsMonomialOrder.mul_mono (cmp := cmp) b mg m]
    exact le_leadingTerm hg b hb

omit [Dvd R] [GcdOps R] in
/-- The leading term of a product is the product of the leading terms when
the coefficient ring has no zero divisors. -/
theorem leadingTerm_mul_of_no_zero_div
    (noZeroDiv : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0)
    {p q : MvPoly n R cmp} {mp mq : Mono n} {cp cq : R}
    (hp : p.leadingTerm = some (mp, cp))
    (hq : q.leadingTerm = some (mq, cq)) :
    (p * q).leadingTerm = some (Mono.mul mp mq, cp * cq) := by
  have hpc := (leadingTerm_eq_some_iff p mp cp).mp hp |>.1
  have hqc := (leadingTerm_eq_some_iff q mq cq).mp hq |>.1
  have hcp : cp ≠ 0 := by
    intro hzero
    exact p.coeff?_ne_zero mp (hpc.trans (congrArg some hzero))
  have hcq : cq ≠ 0 := by
    intro hzero
    exact q.coeff?_ne_zero mq (hqc.trans (congrArg some hzero))
  have hprod : cp * cq ≠ 0 := by
    intro hzero
    rcases noZeroDiv cp cq hzero with hzero | hzero
    · exact hcp hzero
    · exact hcq hzero
  have hcoeff : coeff (Mono.mul mp mq) (p * q) = cp * cq := by
    rw [coeff_mul]
    have hmem : (mp, mq) ∈ Mono.splits (Mono.mul mp mq) :=
      (Mono.splits_mem_iff ..).mpr rfl
    calc
      (Mono.splits (Mono.mul mp mq)).foldl
          (fun acc ab => acc + coeff ab.1 p * coeff ab.2 q) 0 =
          (Mono.splits (Mono.mul mp mq)).foldl
            (fun acc ab => acc + if ab = (mp, mq) then cp * cq else 0) 0 := by
              apply List.foldl_congr
              intro acc ab hab
              by_cases hpq : ab = (mp, mq)
              · subst ab
                rw [ite_eq_left rfl, coeff_eq_of_leadingTerm hp,
                  coeff_eq_of_leadingTerm hq]
              · rw [ite_eq_right hpq]
                by_cases hpa : coeff ab.1 p = 0
                · rw [hpa, Lean.Grind.Semiring.zero_mul]
                · by_cases hqb : coeff ab.2 q = 0
                  · rw [hqb, Lean.Grind.Semiring.mul_zero]
                  · have hma : ab.1 ∈ p.monomials :=
                      (mem_monomials_iff ab.1 p).mpr hpa
                    have hmb : ab.2 ∈ q.monomials :=
                      (mem_monomials_iff ab.2 q).mpr hqb
                    have ha := le_leadingTerm hp ab.1 hma
                    have hb := le_leadingTerm hq ab.2 hmb
                    have hmul := (Mono.splits_mem_iff ..).mp hab
                    have heqa : ab.1 = mp :=
                      left_eq_of_mul_eq ha hb hmul
                    have heqb : ab.2 = mq := by
                      have hmul' : Mono.mul mp ab.2 = Mono.mul mp mq := by
                        exact (congrArg (fun a => Mono.mul a ab.2) heqa).symm.trans hmul
                      exact mul_left_cancel hmul'
                    exact False.elim (hpq (Prod.ext heqa heqb))
      _ = 0 + cp * cq :=
        List.foldl_add_single _ _ _ _ hmem
          (Mono.splits_nodup (Mono.mul mp mq))
      _ = cp * cq := by grind
  apply (leadingTerm_eq_some_iff (p * q)
    (Mono.mul mp mq) (cp * cq)).mpr
  constructor
  · cases hopt : (p * q).coeff? (Mono.mul mp mq) with
    | none =>
        have hzero : coeff (Mono.mul mp mq) (p * q) = 0 := by
          unfold coeff
          rw [hopt]
          rfl
        exact False.elim (hprod (hcoeff.symm.trans hzero))
    | some value =>
        have hvalue : value = cp * cq := by
          have hlookup : coeff (Mono.mul mp mq) (p * q) = value := by
            unfold coeff
            rw [hopt]
            rfl
          exact hlookup.symm.trans hcoeff
        exact congrArg some hvalue
  · intro m hm
    rcases exists_mul_of_mem hm with ⟨a, ha, b, hb, rfl⟩
    exact mul_isLE (le_leadingTerm hp a ha) (le_leadingTerm hq b hb)

/-- The leading-term product law specialized to executable gcd domains. -/
theorem leadingTerm_mul [LawfulGcdOps R]
    {p q : MvPoly n R cmp} {mp mq : Mono n} {cp cq : R}
    (hp : p.leadingTerm = some (mp, cp))
    (hq : q.leadingTerm = some (mq, cq)) :
    (p * q).leadingTerm = some (Mono.mul mp mq, cp * cq) :=
  leadingTerm_mul_of_no_zero_div LawfulGcdOps.no_zero_div hp hq

omit [DecidableEq R] [Dvd R] [GcdOps R] in
/-- Cancelling the leading term strictly lowers the leading monomial: if `r` has leading term
`c * x ^ m` and `s` has coefficient `c` at `m` and no monomial above `m`, then
`leadRel (r - s) r`. -/
private theorem leadRel_sub_of_cancel {r s : MvPoly n R cmp}
    {m : Mono n} {c : R} (hr : r.leadingTerm = some (m, c))
    (hs : ∀ k ∈ s.monomials, (cmp k m).isLE)
    (hc : coeff m s = c) : leadRel (r - s) r := by
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  unfold leadRel
  rw [leadingMono_eq, leadingMono_eq]
  rw [hr]
  cases hnext : (r - s).leadingTerm with
  | none => exact True.intro
  | some next =>
      rcases next with ⟨k, d⟩
      change cmp k m = .lt
      have hk : k ∈ (r - s).monomials := by
        apply (mem_monomials_iff k (r - s)).mpr
        intro hzero
        have hd := coeff_eq_of_leadingTerm hnext
        rw [hzero] at hd
        have hdne : d ≠ 0 := by
          have hlookup := (leadingTerm_eq_some_iff (r - s) k d).mp hnext |>.1
          intro hdzero
          exact (r - s).coeff?_ne_zero k
            (hlookup.trans (congrArg some hdzero))
        exact hdne hd.symm
      have hle : (cmp k m).isLE := by
        by_cases hkr : k ∈ r.monomials
        · exact le_leadingTerm hr k hkr
        · apply hs k
          apply (mem_monomials_iff k s).mpr
          intro hks
          have hzero : coeff k (r - s) = 0 := by
            rw [coeff_sub, coeff_eq_zero_of_not_mem k r hkr, hks]
            exact Lean.Grind.AddCommGroup.sub_self 0
          exact ((mem_monomials_iff k (r - s)).mp hk) hzero
      cases hcmp : cmp k m with
      | lt => rfl
      | eq =>
          have hkm : k = m := Std.LawfulEqCmp.eq_of_compare hcmp
          subst k
          have hzero : coeff m (r - s) = 0 := by
            rw [coeff_sub, coeff_eq_of_leadingTerm hr, hc]
            exact Lean.Grind.AddCommGroup.sub_self c
          exact False.elim (((mem_monomials_iff m (r - s)).mp hk) hzero)
      | gt => simp [hcmp] at hle

omit [DecidableEq R] [Dvd R] [GcdOps R] in
/-- Removing the leading term strictly lowers the leading monomial. -/
private theorem leadRel_moveLeading {r : MvPoly n R cmp}
    {m : Mono n} {c : R} (hr : r.leadingTerm = some (m, c)) :
    leadRel (r - monomial m c) r := by
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  apply leadRel_sub_of_cancel hr
  · intro k hk
    have hkcoeff := (mem_monomials_iff k
      (monomial m c : MvPoly n R cmp)).mp hk
    rw [coeff_monomial] at hkcoeff
    have hkm : k = m := by
      by_cases heq : k = m
      · exact heq
      · rw [ite_eq_right heq] at hkcoeff
        exact False.elim (hkcoeff rfl)
    subst k
    simp only [Std.ReflCmp.compare_self, Ordering.isLE]
  · rw [coeff_monomial]
    simp

omit [DecidableEq R] [Dvd R] [GcdOps R] in
/-- A division step strictly lowers the leading monomial: subtracting the monomial multiple of
`g` that cancels the leading term of `r`. -/
private theorem leadRel_reduce {g r : MvPoly n R cmp}
    {mr mg mq : Mono n} {cr cg cq : R}
    (hr : r.leadingTerm = some (mr, cr))
    (hg : g.leadingTerm = some (mg, cg))
    (hmq : Mono.div mg mr = some mq) (hcq : cq * cg = cr) :
    leadRel (r - monomial mq cq * g) r := by
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  have hmono : Mono.mul mq mg = mr := by
    rw [Mono.mul_comm]
    exact (Mono.div_eq_some_iff mg mr mq).mp hmq
  have hcr : cr ≠ 0 := by
    have hlookup := (leadingTerm_eq_some_iff r mr cr).mp hr |>.1
    intro hzero
    exact r.coeff?_ne_zero mr (hlookup.trans (congrArg some hzero))
  have hprod : cq * cg ≠ 0 := by
    intro hzero
    apply hcr
    rw [← hcq]
    exact hzero
  have hlead := leadingTerm_monomial_mul (m := mq) hg hprod
  rw [hmono, hcq] at hlead
  exact leadRel_sub_of_cancel hr (le_leadingTerm hlead)
    (coeff_eq_of_leadingTerm hlead)

/-- Move the leading term of `r` into the accumulated remainder. -/
def moveLeading (r s : MvPoly n R cmp) (m : Mono n) (c : R) :
    MvPoly n R cmp × MvPoly n R cmp :=
  let t := monomial m c
  (r - t, s + t)

/-- The well-founded division-with-remainder loop. -/
def divModAux (g q r s : MvPoly n R cmp) :
    MvPoly n R cmp × MvPoly n R cmp :=
  match _hr : r.leadingTerm with
  | none => (q, s)
  | some (mr, cr) =>
      match _hg : g.leadingTerm with
      | none => (q, s + r)
      | some (mg, cg) =>
          match hmq : Mono.div mg mr with
          | none =>
              let next := moveLeading r s mr cr
              divModAux g q next.1 next.2
          | some mq =>
              let cq := GcdOps.exactDiv cr cg
              if cq * cg = cr then
                let t := monomial mq cq
                divModAux g (q + t) (r - t * g) s
              else
                let next := moveLeading r s mr cr
                divModAux g q next.1 next.2
termination_by r
decreasing_by
  all_goals simp_wf
  · simpa [moveLeading] using leadRel_moveLeading _hr
  · simpa [cq, t] using leadRel_reduce _hr _hg hmq ‹cq * cg = cr›
  · simpa [moveLeading] using leadRel_moveLeading _hr

/-- Division with remainder against one divisor. The zero-divisor branch is
fixed as `(0, f)`. -/
def divMod (f g : MvPoly n R cmp) : MvPoly n R cmp × MvPoly n R cmp :=
  if g = 0 then (0, f) else divModAux g 0 f 0

/-- The fail-fast exact-division loop. Unlike `divModAux`, a term that cannot
be cancelled immediately rejects the candidate. -/
def divExactAux (g q r : MvPoly n R cmp) : Option (MvPoly n R cmp) :=
  match _hr : r.leadingTerm with
  | none => some q
  | some (mr, cr) =>
      match _hg : g.leadingTerm with
      | none => none
      | some (mg, cg) =>
          match hmq : Mono.div mg mr with
          | none => none
          | some mq =>
              let cq := GcdOps.exactDiv cr cg
              if cq * cg = cr then
                let t := monomial mq cq
                divExactAux g (q + t) (r - t * g)
              else
                none
termination_by r
decreasing_by
  simp_wf
  simpa [cq, t] using leadRel_reduce _hr _hg hmq ‹cq * cg = cr›

/-- Exact quotient, rejecting a zero divisor before entering the fail-fast
reduction loop. -/
def divExact? (f g : MvPoly n R cmp) : Option (MvPoly n R cmp) :=
  if g = 0 then
    none
  else if f = 0 then
    some 0
  else
    divExactAux g 0 f

namespace HeapDiv

omit [Dvd R] in
/-- The reference exact-division loop stops with its quotient once the remainder is zero. -/
theorem divExactAux_none {g q r : MvPoly n R cmp} (hr : r.leadingTerm = none) :
    divExactAux g q r = some q := by
  unfold divExactAux
  split
  · rfl
  · rename_i h; rw [hr] at h; cases h

omit [Dvd R] in
/-- The reference exact-division loop fails when the divisor's leading monomial
does not divide the remainder's. -/
theorem divExactAux_div_none {g q r : MvPoly n R cmp} {M mg : Mono n} {c cg : R}
    (hr : r.leadingTerm = some (M, c)) (hg : g.leadingTerm = some (mg, cg))
    (hd : Mono.div mg M = none) : divExactAux g q r = none := by
  unfold divExactAux
  split
  · rename_i h; rw [hr] at h; cases h
  · rename_i mr cr h
    rw [hr] at h; cases h
    split
    · rfl
    · rename_i mg' cg' h'
      rw [hg] at h'; cases h'
      split
      · rfl
      · rename_i mq h''; rw [hd] at h''; cases h''

omit [Dvd R] in
/-- One step of the reference exact-division loop when the leading monomials divide. -/
theorem divExactAux_div_some {g q r : MvPoly n R cmp} {M mg mq : Mono n} {c cg : R}
    (hr : r.leadingTerm = some (M, c)) (hg : g.leadingTerm = some (mg, cg))
    (hd : Mono.div mg M = some mq) :
    divExactAux g q r =
      if GcdOps.exactDiv c cg * cg = c then
        divExactAux g (q + monomial mq (GcdOps.exactDiv c cg))
          (r - monomial mq (GcdOps.exactDiv c cg) * g)
      else none := by
  conv => lhs; unfold divExactAux
  split
  · rename_i h; rw [hr] at h; cases h
  · rename_i mr cr h
    rw [hr] at h; cases h
    split
    · rename_i h'; rw [hg] at h'; cases h'
    · rename_i mg' cg' h'
      rw [hg] at h'; cases h'
      split
      · rename_i h''; rw [hd] at h''; cases h''
      · rename_i mq' h''
        rw [hd] at h''; cases h''
        rfl

omit [Dvd R] in
/-- The reference division loop returns quotient and remainder once the running dividend is zero. -/
theorem divModAux_none {g q r s : MvPoly n R cmp} (hr : r.leadingTerm = none) :
    divModAux g q r s = (q, s) := by
  unfold divModAux
  split
  · rfl
  · rename_i h; rw [hr] at h; cases h

omit [Dvd R] in
/-- The reference division loop moves a leading term the divisor does not cancel
to the remainder. -/
theorem divModAux_div_none {g q r s : MvPoly n R cmp} {M mg : Mono n} {c cg : R}
    (hr : r.leadingTerm = some (M, c)) (hg : g.leadingTerm = some (mg, cg))
    (hd : Mono.div mg M = none) :
    divModAux g q r s = divModAux g q (r - monomial M c) (s + monomial M c) := by
  conv => lhs; unfold divModAux
  split
  · rename_i h; rw [hr] at h; cases h
  · rename_i mr cr h
    rw [hr] at h; cases h
    split
    · rename_i h'; rw [hg] at h'; cases h'
    · rename_i mg' cg' h'
      rw [hg] at h'; cases h'
      split
      · rfl
      · rename_i mq h''; rw [hd] at h''; cases h''

omit [Dvd R] in
/-- One step of the reference division loop when the leading monomials divide. -/
theorem divModAux_div_some {g q r s : MvPoly n R cmp} {M mg mq : Mono n} {c cg : R}
    (hr : r.leadingTerm = some (M, c)) (hg : g.leadingTerm = some (mg, cg))
    (hd : Mono.div mg M = some mq) :
    divModAux g q r s =
      if GcdOps.exactDiv c cg * cg = c then
        divModAux g (q + monomial mq (GcdOps.exactDiv c cg))
          (r - monomial mq (GcdOps.exactDiv c cg) * g) s
      else divModAux g q (r - monomial M c) (s + monomial M c) := by
  conv => lhs; unfold divModAux
  split
  · rename_i h; rw [hr] at h; cases h
  · rename_i mr cr h
    rw [hr] at h; cases h
    split
    · rename_i h'; rw [hg] at h'; cases h'
    · rename_i mg' cg' h'
      rw [hg] at h'; cases h'
      split
      · rename_i h''; rw [hd] at h''; cases h''
      · rename_i mq' h''
        rw [hd] at h''; cases h''
        rfl

/-- Heap exact division: `divExactAux` reading the running remainder's
leading term from the heap of unread products instead of forming the
remainder. `F` bounds the leading monomials still to come. -/
def divExactLoop [IsMonomialOrder cmp] (f g : MvPoly n R cmp) (mg : Mono n) (cg : R)
    (F : Option (Mono n)) (fi : Nat) (H : Heap (Entry n)) (susp : List Nat)
    (qs : Array (Mono n × R)) : Option (MvPoly n R cmp) :=
  match _hn : nextLead qs g f fi H susp with
  | (none, _) => some (ofTerms qs.toList.reverse)
  | (some (M, c), fi', H', s') =>
      if _hF : below (cmp := cmp) F M then
        match Mono.div mg M with
        | none => none
        | some mq =>
            let cq := GcdOps.exactDiv c cg
            if cq * cg = c then
              let k := qs.size
              let qs' := qs.push (mq, cq)
              divExactLoop f g mg cg (some M) fi' (resume qs' g k s' H') [] qs'
            else none
      else none
termination_by Frontier.mk (cmp := cmp) F
decreasing_by exact frontierLt_of_below _hF

/-- Heap division with remainder: `divModAux` reading the running dividend's
leading term from the heap. Terms that the divisor's leading term does not
cancel go to the remainder array `ss`, in decreasing order. -/
def divModLoop [IsMonomialOrder cmp] (f g : MvPoly n R cmp) (mg : Mono n) (cg : R)
    (F : Option (Mono n)) (fi : Nat) (H : Heap (Entry n)) (susp : List Nat)
    (qs ss : Array (Mono n × R)) : MvPoly n R cmp × MvPoly n R cmp :=
  match _hn : nextLead qs g f fi H susp with
  | (none, _) => (ofTerms qs.toList.reverse, ofTerms ss.toList.reverse)
  | (some (M, c), fi', H', s') =>
      if _hF : below (cmp := cmp) F M then
        match Mono.div mg M with
        | none => divModLoop f g mg cg (some M) fi' H' s' qs (ss.push (M, c))
        | some mq =>
            let cq := GcdOps.exactDiv c cg
            if cq * cg = c then
              let k := qs.size
              let qs' := qs.push (mq, cq)
              divModLoop f g mg cg (some M) fi' (resume qs' g k s' H') [] qs' ss
            else divModLoop f g mg cg (some M) fi' H' s' qs (ss.push (M, c))
      else (0, 0)
termination_by Frontier.mk (cmp := cmp) F
decreasing_by all_goals exact frontierLt_of_below _hF

omit [Dvd R] in
/-- What a quotient step does to the invariants: the facts both loops need
after reading the leading term `(M, c)` of `r` with `Mono.div mg M = some mq`
and an exact coefficient quotient. -/
theorem quotStep {f g : MvPoly n R cmp} {mg mq M : Mono n} {cg c : R}
    (hg : g.leadingTerm = some (mg, cg)) (F : Option (Mono n)) {fi : Nat}
    {H : Heap (Entry n)} {susp : List Nat} {qs : Array (Mono n × R)}
    (r : MvPoly n R cmp) (hwf : WF qs g H susp)
    (hr : remainder qs g f fi H = r - monomial M c) (hlead : r.leadingTerm = some (M, c))
    (hMF : ∀ F', F = some F' → cmp M F' = .lt)
    (hqF : ∀ x ∈ qs.toList, ∀ F', F = some F' → (cmp F' (Mono.mul x.1 mg)).isLE)
    (hqs : F = none → qs = #[])
    (hd : Mono.div mg M = some mq) (hcq : GcdOps.exactDiv c cg * cg = c) :
    let t := (mq, GcdOps.exactDiv c cg)
    WF (qs.push t) g (resume (qs.push t) g qs.size susp H) [] ∧
      remainder (qs.push t) g f fi (resume (qs.push t) g qs.size susp H) =
        r - monomial t.1 t.2 * g ∧
      (∀ m ∈ (r - monomial t.1 t.2 * g).monomials, ∀ F', some M = some F' →
        cmp m F' = .lt) ∧
      (∀ x ∈ (qs.push t).toList, ∀ F', some M = some F' →
        (cmp F' (Mono.mul x.1 mg)).isLE) := by
  intro t
  have hmul : Mono.mul mq mg = M := by
    rw [Mono.mul_comm]; exact (Mono.div_eq_some_iff mg M mq).mp hd
  have hold : ∀ x ∈ qs.toList, cmp M (Mono.mul x.1 mg) = .lt := by
    intro x hx
    cases hFv : F with
    | none => rw [hqs hFv] at hx; simp at hx
    | some F' => exact Std.TransCmp.lt_of_lt_of_isLE (hMF F' hFv) (hqF x hx F' hFv)
  have hlt : ∀ x ∈ qs.toList, cmp t.1 x.1 = .lt := by
    intro x hx
    rw [IsMonomialOrder.mul_mono (cmp := cmp) t.1 x.1 mg, hmul]
    exact hold x hx
  have hdesc := desc_push hwf.desc hlt
  obtain ⟨hwf₂, hv₂⟩ := remainder_step (f := f) (fi := fi) hwf hdesc
  have hsplit := (gTail_add hg).1
  have hprod : monomial t.1 t.2 * g = monomial t.1 t.2 * gTail g + monomial M c := by
    conv => lhs; rw [← hsplit]
    rw [mul_add, monomial_mul_monomial, hmul, hcq]
  have hr' : r - monomial t.1 t.2 * g =
      (r - monomial M c) - monomial t.1 t.2 * gTail g := by
    rw [hprod]; grind
  refine ⟨hwf₂, by rw [hv₂, hr', hr], ?_, ?_⟩
  · intro m hm F' hF'
    cases hF'
    rw [hr'] at hm
    rcases mem_monomials_of_sub hm with hm | hm
    · exact lt_of_sub_leadingTerm hlead m hm
    · rw [← hmul]; exact lt_of_mul_gTail hg m hm
  · intro x hx F' hF'
    cases hF'
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · rw [hold x hx]; rfl
    · show (cmp M (Mono.mul mq mg)).isLE
      rw [hmul, Std.ReflCmp.compare_self (cmp := cmp)]; rfl

omit [Dvd R] [GcdOps R] in
/-- Reading the next leading term: the facts both loops need. -/
theorem readStep {f g : MvPoly n R cmp} (F : Option (Mono n)) {fi : Nat}
    {H : Heap (Entry n)} {susp : List Nat} {qs : Array (Mono n × R)}
    {r : MvPoly n R cmp} (hwf : WF qs g H susp) (hfi : fi ≤ f.terms.size)
    (hr : remainder qs g f fi H = r)
    (hF : ∀ m ∈ r.monomials, ∀ F', F = some F' → cmp m F' = .lt)
    {M : Mono n} {c : R} {fi' : Nat} {H' : Heap (Entry n)} {s' : List Nat}
    (hn : nextLead qs g f fi H susp = (some (M, c), fi', H', s')) :
    WF qs g H' s' ∧ fi' ≤ f.terms.size ∧ r.leadingTerm = some (M, c) ∧
      remainder qs g f fi' H' = r - monomial M c ∧ below (cmp := cmp) F M = true ∧
      (∀ F', F = some F' → cmp M F' = .lt) ∧
      (∀ m ∈ (r - monomial M c).monomials, ∀ F', some M = some F' → cmp m F' = .lt) := by
  obtain ⟨hwf₁, hfi₁, hlead, hv⟩ := nextLead_spec (f := f) hwf hfi
  rw [hn] at hwf₁ hfi₁ hlead hv
  simp only [Option.map_some, Option.getD_some] at hwf₁ hfi₁ hlead hv
  rw [hr] at hlead hv
  have hlead' := hlead.symm
  have hMr : M ∈ r.monomials :=
    (mem_monomials_iff_isSome M r).mpr (by
      rw [((leadingTerm_eq_some_iff r M c).mp hlead').1]; rfl)
  refine ⟨hwf₁, hfi₁, hlead', by rw [hv]; grind, below_of_lt (hF M hMr), hF M hMr, ?_⟩
  intro m hm F' hF'; cases hF'; exact lt_of_sub_leadingTerm hlead' m hm

omit [Dvd R] in
/-- The heap loop computes the reference loop from any state whose running
remainder is the reference remainder. -/
theorem divExactLoop_eq {f g : MvPoly n R cmp} {mg : Mono n} {cg : R}
    (hg : g.leadingTerm = some (mg, cg)) (F : Option (Mono n)) {fi : Nat}
    {H : Heap (Entry n)} {susp : List Nat} {qs : Array (Mono n × R)}
    (q r : MvPoly n R cmp) (hwf : WF qs g H susp) (hfi : fi ≤ f.terms.size)
    (hr : remainder qs g f fi H = r) (hq : ofTerms qs.toList.reverse = q)
    (hF : ∀ m ∈ r.monomials, ∀ F', F = some F' → cmp m F' = .lt)
    (hqF : ∀ x ∈ qs.toList, ∀ F', F = some F' → (cmp F' (Mono.mul x.1 mg)).isLE)
    (hqs : F = none → qs = #[]) :
    divExactLoop f g mg cg F fi H susp qs = divExactAux g q r := by
  unfold divExactLoop
  split
  · rename_i hn
    obtain ⟨-, -, hlead, -⟩ := nextLead_spec (f := f) hwf hfi
    rw [hn, hr] at hlead
    rw [divExactAux_none hlead.symm, hq]
  · rename_i M c fi' H' s' hn
    obtain ⟨hwf₁, hfi₁, hlead, hv, hbelow, hMF, -⟩ := readStep F hwf hfi hr hF hn
    simp only [hbelow, ↓reduceDIte]
    cases hd : Mono.div mg M with
    | none => rw [divExactAux_div_none hlead hg hd]
    | some mq =>
        rw [divExactAux_div_some hlead hg hd]
        dsimp only
        by_cases hcq : GcdOps.exactDiv c cg * cg = c
        · simp only [hcq, ↓reduceIte]
          obtain ⟨hwf₂, hv₂, hF₂, hqF₂⟩ :=
            quotStep hg F r hwf₁ hv hlead hMF hqF hqs hd hcq
          exact divExactLoop_eq hg (some M) _ _ hwf₂ hfi₁ hv₂
            (by rw [ofTerms_push, hq]) hF₂ hqF₂ (fun h => by cases h)
        · simp only [hcq, ↓reduceIte]
termination_by Frontier.mk (cmp := cmp) F
decreasing_by exact frontierLt_of_below hbelow

omit [Dvd R] in
/-- The heap loop with remainder computes the reference loop from any state
whose running dividend is the reference one. -/
theorem divModLoop_eq {f g : MvPoly n R cmp} {mg : Mono n} {cg : R}
    (hg : g.leadingTerm = some (mg, cg)) (F : Option (Mono n)) {fi : Nat}
    {H : Heap (Entry n)} {susp : List Nat} {qs ss : Array (Mono n × R)}
    (q r s : MvPoly n R cmp) (hwf : WF qs g H susp) (hfi : fi ≤ f.terms.size)
    (hr : remainder qs g f fi H = r) (hq : ofTerms qs.toList.reverse = q)
    (hs : ofTerms ss.toList.reverse = s)
    (hF : ∀ m ∈ r.monomials, ∀ F', F = some F' → cmp m F' = .lt)
    (hqF : ∀ x ∈ qs.toList, ∀ F', F = some F' → (cmp F' (Mono.mul x.1 mg)).isLE)
    (hqs : F = none → qs = #[]) :
    divModLoop f g mg cg F fi H susp qs ss = divModAux g q r s := by
  unfold divModLoop
  split
  · rename_i hn
    obtain ⟨-, -, hlead, -⟩ := nextLead_spec (f := f) hwf hfi
    rw [hn, hr] at hlead
    rw [divModAux_none hlead.symm, hq, hs]
  · rename_i M c fi' H' s' hn
    obtain ⟨hwf₁, hfi₁, hlead, hv, hbelow, hMF, hmove⟩ := readStep F hwf hfi hr hF hn
    simp only [hbelow, ↓reduceDIte]
    have hqF' : ∀ x ∈ qs.toList, ∀ F', some M = some F' →
        (cmp F' (Mono.mul x.1 mg)).isLE := by
      intro x hx F' hF'
      cases hF'
      cases hFv : F with
      | none => rw [hqs hFv] at hx; simp at hx
      | some F₀ =>
          rw [Std.TransCmp.lt_of_lt_of_isLE (hMF F₀ hFv) (hqF x hx F₀ hFv)]; rfl
    have hmoved : ofTerms (ss.push (M, c)).toList.reverse = s + monomial M c := by
      rw [ofTerms_push, hs]
    cases hd : Mono.div mg M with
    | none =>
        rw [divModAux_div_none hlead hg hd]
        exact divModLoop_eq hg (some M) q _ _ hwf₁ hfi₁ hv hq hmoved hmove hqF'
          (fun h => by cases h)
    | some mq =>
        rw [divModAux_div_some hlead hg hd]
        dsimp only
        by_cases hcq : GcdOps.exactDiv c cg * cg = c
        · simp only [hcq, ↓reduceIte]
          obtain ⟨hwf₂, hv₂, hF₂, hqF₂⟩ :=
            quotStep hg F r hwf₁ hv hlead hMF hqF hqs hd hcq
          exact divModLoop_eq hg (some M) _ _ _ hwf₂ hfi₁ hv₂
            (by rw [ofTerms_push, hq]) hs hF₂ hqF₂ (fun h => by cases h)
        · simp only [hcq, ↓reduceIte]
          exact divModLoop_eq hg (some M) q _ _ hwf₁ hfi₁ hv hq hmoved hmove hqF'
            (fun h => by cases h)
termination_by Frontier.mk (cmp := cmp) F
decreasing_by all_goals exact frontierLt_of_below hbelow

/-- Heap exact division from the empty state. The zero tests of `divExact?`
read the divisor's leading term and the dividend's size. -/
def divExactHeap (f g : MvPoly n R cmp) : Option (MvPoly n R cmp) :=
  match g.leadingTerm with
  | none => none
  | some (mg, cg) =>
      if f.terms.size = 0 then some 0
      else divExactLoop f g mg cg none f.terms.size .leaf (List.range (g.terms.size - 1)) #[]

section Ticked

universe v

variable {m : Type u → Type v} [Monad m]

/-- `divExactLoop` in a monad, reading the running remainder through `nextLeadM`,
which runs `tick` before each monomial it reads. -/
def divExactLoopM [IsMonomialOrder cmp] (tick : m PUnit) (f g : MvPoly n R cmp) (mg : Mono n)
    (cg : R) (F : Option (Mono n)) (fi : Nat) (H : Heap (Entry n)) (susp : List Nat)
    (qs : Array (Mono n × R)) : m (Option (MvPoly n R cmp)) := do
  match ← nextLeadM tick qs g f fi H susp with
  | (none, _) => pure (some (ofTerms qs.toList.reverse))
  | (some (M, c), fi', H', s') =>
      if _hF : below (cmp := cmp) F M then
        match Mono.div mg M with
        | none => pure none
        | some mq =>
            let cq := GcdOps.exactDiv c cg
            if cq * cg = c then
              let k := qs.size
              let qs' := qs.push (mq, cq)
              divExactLoopM tick f g mg cg (some M) fi' (resume qs' g k s' H') [] qs'
            else pure none
      else pure none
termination_by Frontier.mk (cmp := cmp) F
decreasing_by exact frontierLt_of_below _hF

omit [Dvd R] in
/-- With the trivial tick in `Id`, `divExactLoopM` is `divExactLoop`. -/
theorem divExactLoopM_id (f g : MvPoly n R cmp) (mg : Mono n) (cg : R)
    (F : Option (Mono n)) (fi : Nat) (H : Heap (Entry n)) (susp : List Nat)
    (qs : Array (Mono n × R)) :
    Id.run (divExactLoopM (pure PUnit.unit) f g mg cg F fi H susp qs) =
      divExactLoop f g mg cg F fi H susp qs := by
  rw [divExactLoopM, divExactLoop, ← nextLeadM_id, Id.run_bind]
  generalize Id.run (nextLeadM (pure PUnit.unit) qs g f fi H susp) = r
  obtain ⟨_ | ⟨M, c⟩, fi', H', s'⟩ := r
  · rfl
  · dsimp only
    split
    · split
      · rfl
      · split
        · exact divExactLoopM_id ..
        · rfl
    · rfl
termination_by Frontier.mk (cmp := cmp) F
decreasing_by exact frontierLt_of_below ‹_›

/-- `divExactHeap` in a monad, running `tick` before each monomial of the running
remainder that it reads (`divExactLoopM`). -/
def divExactHeapM (tick : m PUnit) (f g : MvPoly n R cmp) : m (Option (MvPoly n R cmp)) :=
  match g.leadingTerm with
  | none => pure none
  | some (mg, cg) =>
      if f.terms.size = 0 then pure (some 0)
      else divExactLoopM tick f g mg cg none f.terms.size .leaf (List.range (g.terms.size - 1)) #[]

omit [Dvd R] in
/-- With the trivial tick in `Id`, `divExactHeapM` is `divExactHeap`. -/
theorem divExactHeapM_id (f g : MvPoly n R cmp) :
    Id.run (divExactHeapM (pure PUnit.unit) f g) = divExactHeap f g := by
  unfold divExactHeapM divExactHeap
  split
  · rfl
  · split
    · rfl
    · exact divExactLoopM_id ..

end Ticked

omit [Dvd R] [GcdOps R] in
/-- A polynomial with no stored terms is zero. -/
theorem eq_zero_of_size {f : MvPoly n R cmp} (h : f.terms.size = 0) : f = 0 :=
  (leadingTerm_eq_none_iff f).mp (by
    unfold leadingTerm termsList
    rw [Array.size_eq_zero_iff.mp h]
    rfl)

omit [Dvd R] in
/-- Heap exact division computes `divExact?`. -/
theorem divExact?_eq_heap (f g : MvPoly n R cmp) : divExact? f g = divExactHeap f g := by
  unfold divExactHeap
  split
  · rename_i hg
    rw [leadingTerm_eq_none_iff] at hg
    simp [divExact?, hg]
  · rename_i mg cg hg
    have hg0 : g ≠ 0 := by intro h; rw [h, leadingTerm_zero] at hg; cases hg
    have href : divExact? f g = divExactAux g 0 f := by
      unfold divExact?
      simp only [hg0, ↓reduceIte]
      split
      · rename_i hf; subst hf; rw [divExactAux_none leadingTerm_zero]
      · rfl
    rw [href]
    split
    · rename_i hf
      rw [eq_zero_of_size hf, divExactAux_none leadingTerm_zero]
    exact (divExactLoop_eq hg none 0 f (wf_init g) (Nat.le_refl _) (remainder_init g f) rfl
      (fun _ _ _ h => by cases h) (fun _ h => by simp at h) (fun _ => rfl)).symm

/-- Heap division with remainder from the empty state. -/
def divModHeap (f g : MvPoly n R cmp) : MvPoly n R cmp × MvPoly n R cmp :=
  match g.leadingTerm with
  | none => (0, f)
  | some (mg, cg) =>
      if f.terms.size = 0 then (0, 0)
      else divModLoop f g mg cg none f.terms.size .leaf (List.range (g.terms.size - 1)) #[] #[]

omit [Dvd R] in
/-- Heap division with remainder computes `divMod`. -/
theorem divMod_eq_heap (f g : MvPoly n R cmp) : divMod f g = divModHeap f g := by
  unfold divModHeap
  split
  · rename_i hg
    rw [leadingTerm_eq_none_iff] at hg
    simp [divMod, hg]
  · rename_i mg cg hg
    have hg0 : g ≠ 0 := by intro h; rw [h, leadingTerm_zero] at hg; cases hg
    unfold divMod
    simp only [hg0, ↓reduceIte]
    split
    · rename_i hf
      rw [eq_zero_of_size hf, divModAux_none leadingTerm_zero]
    exact (divModLoop_eq hg none 0 f 0 (wf_init g) (Nat.le_refl _) (remainder_init g f) rfl rfl
      (fun _ _ _ h => by cases h) (fun _ h => by simp at h) (fun _ => rfl)).symm

section Ticked

universe v

variable {m : Type u → Type v} [Monad m]

/-- `divModLoop` in a monad, reading the running remainder through `nextLeadM`,
which runs `tick` before each monomial it reads. -/
def divModLoopM [IsMonomialOrder cmp] (tick : m PUnit) (f g : MvPoly n R cmp) (mg : Mono n)
    (cg : R) (F : Option (Mono n)) (fi : Nat) (H : Heap (Entry n)) (susp : List Nat)
    (qs ss : Array (Mono n × R)) : m (MvPoly n R cmp × MvPoly n R cmp) := do
  match ← nextLeadM tick qs g f fi H susp with
  | (none, _) => pure (ofTerms qs.toList.reverse, ofTerms ss.toList.reverse)
  | (some (M, c), fi', H', s') =>
      if _hF : below (cmp := cmp) F M then
        match Mono.div mg M with
        | none => divModLoopM tick f g mg cg (some M) fi' H' s' qs (ss.push (M, c))
        | some mq =>
            let cq := GcdOps.exactDiv c cg
            if cq * cg = c then
              let k := qs.size
              let qs' := qs.push (mq, cq)
              divModLoopM tick f g mg cg (some M) fi' (resume qs' g k s' H') [] qs' ss
            else divModLoopM tick f g mg cg (some M) fi' H' s' qs (ss.push (M, c))
      else pure (0, 0)
termination_by Frontier.mk (cmp := cmp) F
decreasing_by all_goals exact frontierLt_of_below _hF

omit [Dvd R] in
/-- With the trivial tick in `Id`, `divModLoopM` is `divModLoop`. -/
theorem divModLoopM_id (f g : MvPoly n R cmp) (mg : Mono n) (cg : R)
    (F : Option (Mono n)) (fi : Nat) (H : Heap (Entry n)) (susp : List Nat)
    (qs ss : Array (Mono n × R)) :
    Id.run (divModLoopM (pure PUnit.unit) f g mg cg F fi H susp qs ss) =
      divModLoop f g mg cg F fi H susp qs ss := by
  rw [divModLoopM, divModLoop, ← nextLeadM_id, Id.run_bind]
  generalize Id.run (nextLeadM (pure PUnit.unit) qs g f fi H susp) = r
  obtain ⟨_ | ⟨M, c⟩, fi', H', s'⟩ := r
  · rfl
  · dsimp only
    split
    · split
      · exact divModLoopM_id ..
      · split
        · exact divModLoopM_id ..
        · exact divModLoopM_id ..
    · rfl
termination_by Frontier.mk (cmp := cmp) F
decreasing_by all_goals exact frontierLt_of_below ‹_›

/-- `divModHeap` in a monad (`divModLoopM`). -/
def divModHeapM (tick : m PUnit) (f g : MvPoly n R cmp) :
    m (MvPoly n R cmp × MvPoly n R cmp) :=
  match g.leadingTerm with
  | none => pure (0, f)
  | some (mg, cg) =>
      if f.terms.size = 0 then pure (0, 0)
      else divModLoopM tick f g mg cg none f.terms.size .leaf (List.range (g.terms.size - 1))
        #[] #[]

omit [Dvd R] in
/-- With the trivial tick in `Id`, `divModHeapM` is `divModHeap`. -/
theorem divModHeapM_id (f g : MvPoly n R cmp) :
    Id.run (divModHeapM (pure PUnit.unit) f g) = divModHeap f g := by
  unfold divModHeapM divModHeap
  split
  · rfl
  · split
    · rfl
    · exact divModLoopM_id ..

end Ticked

end HeapDiv

/-- Compile `divExact?` as heap division. -/
@[csimp] theorem divExact?_eq_divExactHeap :
    @divExact? = @HeapDiv.divExactHeap := by
  repeat (apply funext; intro)
  exact HeapDiv.divExact?_eq_heap _ _

/-- Compile `divMod` as heap division. -/
@[csimp] theorem divMod_eq_divModHeap :
    @divMod = @HeapDiv.divModHeap := by
  repeat (apply funext; intro)
  exact HeapDiv.divMod_eq_heap _ _

section Ticked

universe v

variable {m : Type u → Type v} [Monad m]

/-- `divMod f g` in a monad, running `tick` before each monomial of the running
remainder that the heap division reads (`HeapDiv.divModHeapM`), as `divM` does. -/
def divModM (tick : m PUnit) (f g : MvPoly n R cmp) : m (MvPoly n R cmp × MvPoly n R cmp) :=
  HeapDiv.divModHeapM tick f g

omit [Dvd R] in
/-- With the trivial tick in `Id`, `divModM` is `divMod`. -/
theorem divModM_id (f g : MvPoly n R cmp) :
    Id.run (divModM (pure PUnit.unit) f g) = divMod f g := by
  rw [HeapDiv.divMod_eq_heap, ← HeapDiv.divModHeapM_id]
  rfl

end Ticked

/-- No term of `r` is cancellable by the leading term of `g`. -/
def ReducedBy (r g : MvPoly n R cmp) : Prop :=
  ∀ m ∈ r.monomials,
    match g.leadingTerm with
    | none => True
    | some (mg, cg) =>
        match Mono.div mg m with
        | none => True
        | some _ => GcdOps.exactDiv (coeff m r) cg * cg ≠ coeff m r

/-- The running dividend is strictly below every term already accumulated in
the remainder. -/
private def Above (r s : MvPoly n R cmp) : Prop :=
  ∀ {m c}, r.leadingTerm = some (m, c) →
    ∀ k ∈ s.monomials, cmp m k = .lt

omit [Dvd R] [GcdOps R] [IsMonomialOrder cmp] in
/-- A monomial of `p + q` is a monomial of `p` or of `q`. -/
private theorem mem_monomials_add {p q : MvPoly n R cmp} {m : Mono n}
    (h : m ∈ (p + q).monomials) :
    m ∈ p.monomials ∨ m ∈ q.monomials := by
  by_cases hp : m ∈ p.monomials
  · exact Or.inl hp
  · by_cases hq : m ∈ q.monomials
    · exact Or.inr hq
    · have hzero : coeff m (p + q) = 0 := by
        rw [coeff_add, coeff_eq_zero_of_not_mem m p hp,
          coeff_eq_zero_of_not_mem m q hq]
        exact Lean.Grind.AddCommMonoid.zero_add 0
      exact False.elim (((mem_monomials_iff m (p + q)).mp h) hzero)

omit [Dvd R] in
/-- Adding a term `c · m` to a remainder `s` reduced by `g`, at a monomial absent from `s`,
keeps it reduced by `g` when the leading term of `g` cannot reduce `c · m`. -/
private theorem reduced_add_monomial {g s : MvPoly n R cmp}
    {m : Mono n} {c : R} (hs : ReducedBy s g) (hsm : coeff m s = 0)
    (hterm :
      match g.leadingTerm with
      | none => True
      | some (mg, cg) =>
          match Mono.div mg m with
          | none => True
          | some _ => GcdOps.exactDiv c cg * cg ≠ c) :
    ReducedBy (s + monomial m c) g := by
  intro k hk
  by_cases hkm : k = m
  · subst k
    have hcoeff : coeff m (s + monomial m c) = c := by
      rw [coeff_add, hsm, coeff_monomial]
      rw [ite_eq_left rfl]
      exact Lean.Grind.AddCommMonoid.zero_add c
    simpa only [hcoeff] using hterm
  · have hks : k ∈ s.monomials := by
      rcases mem_monomials_add hk with hks | hkmono
      · exact hks
      · have hkcoeff := (mem_monomials_iff k
          (monomial m c : MvPoly n R cmp)).mp hkmono
        rw [coeff_monomial, ite_eq_right hkm] at hkcoeff
        exact False.elim (hkcoeff rfl)
    have hcoeff : coeff k (s + monomial m c) = coeff k s := by
      rw [coeff_add, coeff_monomial, ite_eq_right hkm,
        Lean.Grind.AddCommMonoid.add_zero]
    simpa only [hcoeff] using hs k hks

omit [DecidableEq R] [BEq R] [LawfulBEq R] [Dvd R] [GcdOps R] in
/-- `Above` is inherited by a polynomial whose leading monomial is smaller: if every monomial of
`s` lies above the leading monomial of `r` and `leadRel r' r`, then the same holds for `r'`. -/
private theorem above_of_leadRel {r r' s : MvPoly n R cmp}
    (hrel : leadRel r' r) (hs : Above r s) : Above r' s := by
  intro m' c' hr' k hk
  cases hr : r.leadingTerm with
  | none =>
      unfold leadRel at hrel
      rw [leadingMono_eq, leadingMono_eq, hr', hr] at hrel
      exact False.elim hrel
  | some term =>
      rcases term with ⟨m, c⟩
      have hm'm : cmp m' m = .lt := by
        unfold leadRel at hrel
        rw [leadingMono_eq, leadingMono_eq, hr', hr] at hrel
        exact hrel
      exact Std.TransCmp.lt_trans hm'm (hs hr k hk)

omit [DecidableEq R] [Dvd R] [GcdOps R] in
/-- Moving the leading term `c · m` of `r` into `s` keeps `s` above the next dividend `r'`
when `leadRel r' r`. -/
private theorem above_add_monomial {r r' s : MvPoly n R cmp}
    {m : Mono n} {c : R} (hr : r.leadingTerm = some (m, c))
    (hrel : leadRel r' r) (hs : Above r s) :
    Above r' (s + monomial m c) := by
  letI : DecidableEq R := instDecidableEqOfLawfulBEq
  have hs' : Above r' s := above_of_leadRel hrel hs
  intro m' c' hr' k hk
  rcases mem_monomials_add hk with hks | hkmono
  · exact hs' hr' k hks
  · have hkcoeff := (mem_monomials_iff k
      (monomial m c : MvPoly n R cmp)).mp hkmono
    rw [coeff_monomial] at hkcoeff
    have hkm : k = m := by
      by_cases heq : k = m
      · exact heq
      · rw [ite_eq_right heq] at hkcoeff
        exact False.elim (hkcoeff rfl)
    subst k
    unfold leadRel at hrel
    rw [leadingMono_eq, leadingMono_eq, hr', hr] at hrel
    exact hrel

omit [Dvd R] in
/-- Division invariant: `q * g + r + s` equals the returned quotient times `g` plus the returned
remainder. -/
private theorem divModAux_spec (g q r s : MvPoly n R cmp) :
    q * g + r + s =
      (divModAux g q r s).1 * g + (divModAux g q r s).2 := by
  revert q s
  refine leadRel_wf.induction
    (C := fun r => ∀ q s : MvPoly n R cmp,
      q * g + r + s =
        (divModAux g q r s).1 * g + (divModAux g q r s).2) r ?_
  intro r ih q s
  rw [divModAux]
  split
  next hr =>
    have hrzero := (leadingTerm_eq_none_iff r).mp hr
    subst r
    simp only [Lean.Grind.AddCommMonoid.add_zero]
  next mr cr hr =>
    split
    next hg =>
      have hgzero := (leadingTerm_eq_none_iff g).mp hg
      subst g
      simp only [Lean.Grind.Semiring.mul_zero,
        Lean.Grind.AddCommMonoid.zero_add]
      exact Lean.Grind.AddCommMonoid.add_comm r s
    next mg cg hg =>
      split
      next hmq =>
        dsimp [moveLeading]
        rw [← ih (r - monomial mr cr) (leadRel_moveLeading hr)
          q (s + monomial mr cr)]
        grind
      next mq hmq =>
        dsimp only
        split
        next hcheck =>
          rw [← ih (r - monomial mq (GcdOps.exactDiv cr cg) * g)
            (leadRel_reduce hr hg hmq hcheck)
            (q + monomial mq (GcdOps.exactDiv cr cg)) s]
          grind
        next hcheck =>
          dsimp [moveLeading]
          rw [← ih (r - monomial mr cr) (leadRel_moveLeading hr)
            q (s + monomial mr cr)]
          grind

omit [Dvd R] in
/-- For nonzero `g`, the remainder returned by division is reduced by `g`, provided the
accumulated remainder `s` is reduced and the running dividend lies above it. -/
private theorem divModAux_reduced (g q r s : MvPoly n R cmp)
    (hgzero : g ≠ 0) (hs : ReducedBy s g) (hrs : Above r s) :
    ReducedBy (divModAux g q r s).2 g := by
  revert q s
  refine leadRel_wf.induction
    (C := fun r => ∀ q s : MvPoly n R cmp,
      ReducedBy s g → Above r s →
        ReducedBy (divModAux g q r s).2 g) r ?_
  intro r ih q s hs hrs
  rw [divModAux]
  split
  next hr => exact hs
  next mr cr hr =>
    split
    next hg =>
      exact False.elim (hgzero ((leadingTerm_eq_none_iff g).mp hg))
    next mg cg hg =>
      split
      next hmq =>
        have hmnot : mr ∉ s.monomials := by
          intro hm
          have hlt := hrs hr mr hm
          have hself : cmp mr mr = .eq := Std.ReflCmp.compare_self
          rw [hself] at hlt
          contradiction
        have hs' : ReducedBy (s + monomial mr cr) g := by
          apply reduced_add_monomial hs
            (coeff_eq_zero_of_not_mem mr s hmnot)
          rw [hg]
          simp only
          rw [hmq]
          trivial
        have hrel := leadRel_moveLeading hr
        dsimp [moveLeading]
        exact ih (r - monomial mr cr) hrel q
          (s + monomial mr cr) hs'
          (above_add_monomial hr hrel hrs)
      next mq hmq =>
        dsimp only
        split
        next hcheck =>
          have hrel := leadRel_reduce hr hg hmq hcheck
          exact ih (r - monomial mq (GcdOps.exactDiv cr cg) * g) hrel
            (q + monomial mq (GcdOps.exactDiv cr cg)) s hs
            (above_of_leadRel hrel hrs)
        next hcheck =>
          have hmnot : mr ∉ s.monomials := by
            intro hm
            have hlt := hrs hr mr hm
            have hself : cmp mr mr = .eq := Std.ReflCmp.compare_self
            rw [hself] at hlt
            contradiction
          have hs' : ReducedBy (s + monomial mr cr) g := by
            apply reduced_add_monomial hs
              (coeff_eq_zero_of_not_mem mr s hmnot)
            rw [hg]
            simp only
            rw [hmq]
            exact hcheck
          have hrel := leadRel_moveLeading hr
          dsimp [moveLeading]
          exact ih (r - monomial mr cr) hrel q
            (s + monomial mr cr) hs'
            (above_add_monomial hr hrel hrs)

omit [Dvd R] in
/-- Division with remainder reconstructs its dividend. -/
theorem divMod_spec (f g : MvPoly n R cmp) :
    f = (divMod f g).1 * g + (divMod f g).2 := by
  unfold divMod
  split
  next hg =>
    subst g
    simp only [Lean.Grind.Semiring.zero_mul,
      Lean.Grind.AddCommMonoid.zero_add]
  next hg =>
    simpa only [Lean.Grind.Semiring.zero_mul,
      Lean.Grind.AddCommMonoid.zero_add,
      Lean.Grind.AddCommMonoid.add_zero] using divModAux_spec g 0 f 0

omit [Dvd R] in
/-- The returned remainder has no term reducible by the divisor's leading
term. -/
theorem divMod_reduced {f g : MvPoly n R cmp} (hg : g ≠ 0) :
    ReducedBy (divMod f g).2 g := by
  unfold divMod
  rw [ite_eq_right hg]
  apply divModAux_reduced g 0 f 0 hg
  · intro m hm
    have hmne := (mem_monomials_iff m (0 : MvPoly n R cmp)).mp hm
    exact False.elim (hmne (coeff_zero m))
  · intro m c hm k hk
    have hkne := (mem_monomials_iff k (0 : MvPoly n R cmp)).mp hk
    exact False.elim (hkne (coeff_zero k))

omit [Dvd R] in
/-- Exact division rejects a zero right argument. -/
@[simp] theorem divExact?_zero_right (f : MvPoly n R cmp) :
    divExact? f 0 = none := by
  simp [divExact?]

omit [Dvd R] in
/-- Invariant of the exact-division loop: if `divExactAux g q r` returns `out`, then
`q * g + r = out * g`. -/
private theorem divExactAux_spec (g q r out : MvPoly n R cmp)
    (hout : divExactAux g q r = some out) :
    q * g + r = out * g := by
  revert q out
  refine leadRel_wf.induction
    (C := fun r => ∀ q out : MvPoly n R cmp,
      divExactAux g q r = some out → q * g + r = out * g) r ?_
  intro r ih q out hout
  rw [divExactAux] at hout
  split at hout
  next hr =>
    have hrzero := (leadingTerm_eq_none_iff r).mp hr
    simp only [Option.some.injEq] at hout
    subst r
    subst out
    exact Lean.Grind.AddCommMonoid.add_zero (q * g)
  next mr cr hr =>
    split at hout
    next hg => contradiction
    next mg cg hg =>
      split at hout
      next hmq => contradiction
      next mq hmq =>
        dsimp only at hout
        split at hout
        next hcheck =>
          have hrec := ih
            (r - monomial mq (GcdOps.exactDiv cr cg) * g)
            (leadRel_reduce hr hg hmq hcheck)
            (q + monomial mq (GcdOps.exactDiv cr cg)) out hout
          grind
        next hcheck => contradiction

omit [Dvd R] in
/-- Every quotient returned by the checked loop reconstructs the dividend.
This direction needs no laws for `GcdOps` because each scalar quotient was
validated by multiplication. -/
theorem eq_mul_of_divExact?_eq_some {f g q : MvPoly n R cmp}
    (h : divExact? f g = some q) : f = q * g := by
  unfold divExact? at h
  split at h
  next hg => contradiction
  next hg =>
    split at h
    next hf =>
      simp only [Option.some.injEq] at h
      subst f
      subst q
      exact (Lean.Grind.Semiring.zero_mul g).symm
    next hf =>
      simpa only [Lean.Grind.Semiring.zero_mul,
        Lean.Grind.AddCommMonoid.zero_add] using
          divExactAux_spec g 0 f q h

/-- Exact division of `q * g` by a nonzero `g` succeeds and adds `q` to the accumulator. -/
private theorem divExactAux_mul [LawfulGcdOps R]
    (g q acc : MvPoly n R cmp) (hgzero : g ≠ 0) :
    divExactAux g acc (q * g) = some (acc + q) := by
  revert acc
  refine leadRel_wf.induction
    (C := fun q => ∀ acc : MvPoly n R cmp,
      divExactAux g acc (q * g) = some (acc + q)) q ?_
  intro q ih acc
  cases hq : q.leadingTerm with
  | none =>
      have hqzero := (leadingTerm_eq_none_iff q).mp hq
      subst q
      rw [Lean.Grind.Semiring.zero_mul, divExactAux]
      have hzero : (0 : MvPoly n R cmp).leadingTerm = none :=
        (leadingTerm_eq_none_iff 0).mpr rfl
      rw [hzero]
      exact congrArg some (Lean.Grind.AddCommMonoid.add_zero acc).symm
  | some term =>
      rcases term with ⟨mq, cq⟩
      cases hg : g.leadingTerm with
      | none =>
          exact False.elim (hgzero ((leadingTerm_eq_none_iff g).mp hg))
      | some term =>
          rcases term with ⟨mg, cg⟩
          have hlead := leadingTerm_mul hq hg
          rw [divExactAux, hlead]
          simp only
          rw [hg]
          simp only
          have hdiv : Mono.div mg (Mono.mul mq mg) = some mq := by
            apply (Mono.div_eq_some_iff mg (Mono.mul mq mg) mq).mpr
            exact Mono.mul_comm mg mq
          rw [hdiv]
          simp only
          have hcg : cg ≠ 0 := by
            have hlookup := (leadingTerm_eq_some_iff g mg cg).mp hg |>.1
            intro hzero
            exact g.coeff?_ne_zero mg
              (hlookup.trans (congrArg some hzero))
          rw [LawfulGcdOps.exactDiv_cancel cq cg hcg,
            ite_eq_left rfl]
          have hpoly :
              q * g - monomial mq cq * g =
                (q - monomial mq cq) * g := by
            grind
          rw [hpoly, ih (q - monomial mq cq)
            (leadRel_moveLeading hq) (acc + monomial mq cq)]
          congr 1
          grind

/-- Over a gcd domain, the product of nonzero polynomials is nonzero. -/
private theorem mul_ne_zero [LawfulGcdOps R]
    {p q : MvPoly n R cmp} (hpzero : p ≠ 0) (hqzero : q ≠ 0) :
    p * q ≠ 0 := by
  intro hzero
  cases hp : p.leadingTerm with
  | none => exact hpzero ((leadingTerm_eq_none_iff p).mp hp)
  | some pterm =>
      rcases pterm with ⟨mp, cp⟩
      cases hq : q.leadingTerm with
      | none => exact hqzero ((leadingTerm_eq_none_iff q).mp hq)
      | some qterm =>
          rcases qterm with ⟨mq, cq⟩
          have hlead := leadingTerm_mul hp hq
          rw [hzero, leadingTerm_zero] at hlead
          contradiction

/-- Under lawful coefficient division, the checked exact quotient is complete
as well as sound. -/
theorem divExact?_eq [LawfulGcdOps R] {f g q : MvPoly n R cmp}
    (hg : g ≠ 0) : divExact? f g = some q ↔ f = q * g := by
  constructor
  · exact eq_mul_of_divExact?_eq_some
  · intro hf
    subst f
    by_cases hq : q = 0
    · subst q
      rw [Lean.Grind.Semiring.zero_mul]
      simp [divExact?, hg]
    · have hprod : q * g ≠ 0 := mul_ne_zero hq hg
      unfold divExact?
      rw [ite_eq_right hg, ite_eq_right hprod]
      simpa only [Lean.Grind.AddCommMonoid.zero_add] using
        divExactAux_mul g q 0 hg

/-- A known nonzero divisor makes the exact-division loop succeed. -/
theorem divExact?_isSome_of_dvd [LawfulGcdOps R] {f g : MvPoly n R cmp}
    (hg : g ≠ 0) : g ∣ f → (divExact? f g).isSome := by
  rintro ⟨q, rfl⟩
  rw [(divExact?_eq hg).mpr rfl]
  rfl

/-- Decidable polynomial divisibility. The zero divisor is decided by equality;
the nonzero branch uses checked exact division. -/
instance instDecidableDvd [LawfulGcdOps R] (g f : MvPoly n R cmp) :
    Decidable (g ∣ f) :=
  if hg : g = 0 then
    if hf : f = 0 then
      isTrue (by
        subst g
        subst f
        exact ⟨0, by rw [Lean.Grind.Semiring.zero_mul]⟩)
    else
      isFalse (by
        rintro ⟨q, hq⟩
        rw [hg, Lean.Grind.Semiring.mul_zero] at hq
        exact hf hq)
  else
    match hq : divExact? f g with
    | some q =>
        isTrue ⟨q, (divExact?_eq hg).mp hq⟩
    | none =>
        isFalse fun hd => by
          have hs := divExact?_isSome_of_dvd hg hd
          simp [hq] at hs

/-- Total exact division. Its zero and inexact branches use the stable junk
value zero. -/
instance instDiv : Div (MvPoly n R cmp) where
  div f g := (divExact? f g).getD 0

section Ticked

universe v

variable {m : Type u → Type v} [Monad m]

/-- `f / g` in a monad, running `tick` before each monomial of the running remainder
that the heap division reads (`HeapDiv.divExactHeapM`). Between ticks it does the heap
operations at one monomial: `collect`, then for a new quotient term the coefficient check
and the reinsertion of the suspended divisor rows, each heap operation logarithmic in the
heap size. Listing the divisor's rows before the first tick and converting the quotient
after the last are linear.
On the shared host, dividing a 33149-term integer polynomial in two variables by an
8128-term one (8642 quotient terms) takes 50 to 57 s compiled, with at most about 9 ms
between ticks. -/
def divM (tick : m PUnit) (f g : MvPoly n R cmp) : m (MvPoly n R cmp) := do
  return (← HeapDiv.divExactHeapM tick f g).getD 0

omit [Dvd R] in
/-- With the trivial tick in `Id`, `divM` is `/`. -/
theorem divM_id (f g : MvPoly n R cmp) : Id.run (divM (pure PUnit.unit) f g) = f / g := by
  change _ = (divExact? f g).getD 0
  rw [HeapDiv.divExact?_eq_heap, ← HeapDiv.divExactHeapM_id]
  rfl

end Ticked

/-- Total multivariate division cancels every known nonzero exact right
factor. -/
instance instExactDivLaws [LawfulGcdOps R] : ExactDivLaws (MvPoly n R cmp) where
  mul_div_cancel_right := by
    intro a b hb
    change (divExact? (a * b) b).getD 0 = a
    have hq : divExact? (a * b) b = some a :=
      (divExact?_eq hb).mpr rfl
    simp [hq]

end Divide

end Hex.MvPoly
