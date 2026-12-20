/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexResultant.Subresultant
public import HexResultant.Collins
public meta import HexResultant.Subresultant

public section

/-!
All principal subresultant coefficients of a pair from one Brown run.

By the subresultant theorem, the principal subresultant coefficient of `f` and
`g` at a degree of Brown's chain is Brown's scale `h` there, at the smaller
input degree `n` it is `lc(g)^(m - n)`, and it is zero at every other index.
`pscs` reads them off a single run of `subresultantAux`'s recurrence, so the
whole list costs `O((m + 1) (n + 1))` coefficient operations, against one
determinant per index for `Subresultant.pscsWith`. `pscsWith_det` proves the
two equal.
-/

namespace Hex

universe u v

namespace DensePoly

variable {R : Type u} [Zero R] [DecidableEq R]

/-- Brown's recurrence from the state `prev, curr, hPrev`, as in
`subresultantAux`, listing each chain degree with its scale, and running `tick`
before every step. A constant `curr` ends the chain without the pseudo-division,
whose remainder is zero. -/
@[expose]
def pscsAuxM {m : Type u → Type v} [Monad m] [One R] [Add R] [Sub R] [Mul R] [Div R]
    (tick : m PUnit) (prev curr : DensePoly R) (hPrev : R) :
    Nat → m (List (Nat × R))
  | 0 => pure []
  | fuel + 1 => do
      tick
      let delta := prev.size - curr.size
      let hCurr := divExp curr.leadingCoeff hPrev delta
      if curr.size ≤ 1 then
        pure [(curr.size - 1, hCurr)]
      else
        let p := (pseudoDivMod prev curr).2
        if p.isZero then
          pure [(curr.size - 1, hCurr)]
        else
          let divisor := negOnePow (delta + 1) * prev.leadingCoeff * powNat hPrev delta
          let next := divScalarImpl p divisor
          let here := (curr.size - 1, hCurr)
          if next.isZero then
            pure [here]
          else
            let rest ← pscsAuxM tick curr next hCurr fuel
            pure (here :: rest)

/-- The coefficient list at indices `0, …, n` from the chain degrees and scales
`pairs`: the scale at a listed degree and zero elsewhere. -/
@[expose]
def pscsOfPairs (n : Nat) (pairs : List (Nat × R)) : List R :=
  (List.range (n + 1)).map fun j => (pairs.lookup j).getD 0

/-- The principal subresultant coefficients of nonzero `f` and `g` with
`g.size ≤ f.size`, at indices `0, …, deg g`, from one Brown run, running `tick`
before every step. -/
@[expose]
def pscsOrderedM {m : Type u → Type v} [Monad m] [One R] [Add R] [Sub R] [Mul R] [Div R]
    (tick : m PUnit) (f g : DensePoly R) : m (List R) := do
  tick
  let n := g.size - 1
  let delta := f.size - g.size
  let h₂ := powNat g.leadingCoeff delta
  if g.size ≤ 1 then
    pure [h₂]
  else
    let p := (pseudoDivMod f g).2
    if p.isZero then
      pure (pscsOfPairs n [(n, h₂)])
    else
      let g₃ := scaleImpl (negOnePow (delta + 1)) p
      if g₃.isZero then
        pure (pscsOfPairs n [(n, h₂)])
      else
        let rest ← pscsAuxM tick g g₃ h₂ (g.size + 1)
        pure (pscsOfPairs n ((n, h₂) :: rest))

/-- The principal subresultant coefficients of `f` and `g` at their actual
degrees, at indices `0, …, min (deg f) (deg g)`, from one Brown run, running
`tick` before every step. A zero input has the closed form of its coefficient
matrix: the empty determinant `1` when both degrees are zero, else a zero
column. -/
@[expose]
def pscsM {m : Type u → Type v} [Monad m] [One R] [Add R] [Sub R] [Mul R] [Div R]
    (tick : m PUnit) (f g : DensePoly R) : m (List R) :=
  if f.isZero || g.isZero then
    pure [if f.size ≤ 1 && g.size ≤ 1 then 1 else 0]
  else if f.size < g.size then do
    let ordered ← pscsOrderedM tick g f
    pure (ordered.mapIdx fun j c =>
      SubresultantMinor.sign ((f.size - 1 - j) * (g.size - 1 - j)) * c)
  else
    pscsOrderedM tick f g

/-- `pscsM` without interruption points. -/
@[expose]
def pscs [One R] [Add R] [Sub R] [Mul R] [Div R] (f g : DensePoly R) : List R :=
  Id.run (pscsM (pure PUnit.unit) f g)

/-- `pscsAuxM` read at one index `J`: the scale at `J` when `J` is a degree of Brown's chain,
else `0`. The run stops at the first polynomial of degree at most `J`, so it performs no
pseudo-division below that degree. -/
@[expose]
def pscAtAuxM {m : Type u → Type v} [Monad m] [One R] [Add R] [Sub R] [Mul R] [Div R]
    (tick : m PUnit) (J : Nat) (prev curr : DensePoly R) (hPrev : R) :
    Nat → m R
  | 0 => pure 0
  | fuel + 1 => do
      tick
      let delta := prev.size - curr.size
      if curr.size ≤ J + 1 then
        pure (if J + 1 = curr.size then divExp curr.leadingCoeff hPrev delta else 0)
      else
        let hCurr := divExp curr.leadingCoeff hPrev delta
        let p := (pseudoDivMod prev curr).2
        if p.isZero then
          pure 0
        else
          let divisor := negOnePow (delta + 1) * prev.leadingCoeff * powNat hPrev delta
          let next := divScalarImpl p divisor
          if next.isZero then
            pure 0
          else
            pscAtAuxM tick J curr next hCurr fuel

/-- `pscsOrderedM` read at one index `J`, from a Brown run stopped at degree `J`
(`pscAtAuxM`). -/
@[expose]
def pscAtOrderedM {m : Type u → Type v} [Monad m] [One R] [Add R] [Sub R] [Mul R] [Div R]
    (tick : m PUnit) (f g : DensePoly R) (J : Nat) : m R := do
  tick
  let delta := f.size - g.size
  if g.size ≤ J + 1 then
    pure (if J + 1 = g.size then powNat g.leadingCoeff delta else 0)
  else
    let p := (pseudoDivMod f g).2
    if p.isZero then
      pure 0
    else
      let g₃ := scaleImpl (negOnePow (delta + 1)) p
      if g₃.isZero then
        pure 0
      else
        pscAtAuxM tick J g g₃ (powNat g.leadingCoeff delta) (g.size + 1)

/-- `(pscs f g).getD J 0` (`pscAt_eq`): the principal subresultant coefficient of `f` and `g`
at their actual degrees and index `J ≤ min (deg f) (deg g)`, and `0` above that, where the
coefficient matrix may be empty (determinant `1`). It is computed from a Brown run from the top
down to the first chain polynomial of degree at most `J` (an index skipped by a degree drop
gives `0`), running `tick` before every step. A zero input has the closed form of `pscsM`. -/
@[expose]
def pscAtM {m : Type u → Type v} [Monad m] [One R] [Add R] [Sub R] [Mul R] [Div R]
    (tick : m PUnit) (f g : DensePoly R) (J : Nat) : m R :=
  if f.isZero || g.isZero then
    pure (if J = 0 then (if f.size ≤ 1 && g.size ≤ 1 then 1 else 0) else 0)
  else if f.size < g.size then do
    let c ← pscAtOrderedM tick g f J
    pure (SubresultantMinor.sign ((f.size - 1 - J) * (g.size - 1 - J)) * c)
  else
    pscAtOrderedM tick f g J

/-- `pscAtM` without interruption points. -/
@[expose]
def pscAt [One R] [Add R] [Sub R] [Mul R] [Div R] (f g : DensePoly R) (J : Nat) : R :=
  Id.run (pscAtM (pure PUnit.unit) f g J)

namespace Subresultant

/-- A positive-dimensional square family with zero first row has zero
determinant. -/
theorem det_firstRow_zero {S : Type u} [Lean.Grind.CommRing S] {n : Nat}
    (M : SubresultantMinor.Square S n) (hn : 0 < n)
    (hzero : ∀ j, M ⟨0, hn⟩ j = 0) : SubresultantMinor.det M = 0 := by
  cases n with
  | zero => omega
  | succ n =>
      rw [SubresultantMinor.det_firstRow M (fun j _ => hzero j), hzero]
      exact Lean.Grind.Semiring.zero_mul _

/-- A minor whose right input has formal degree `J` but no coefficient at or
above `J` vanishes: the first row of its matrix reads `h` at `J, J + 1, …`. -/
theorem coeffMinorAt_short {S : Type u} [Lean.Grind.CommRing S] [DecidableEq S]
    (dg J : Nat) (g h : DensePoly S) (hJ : J < dg) (hh : h.size ≤ J) :
    coeffMinorAt dg J J J g h = 0 := by
  unfold coeffMinorAt
  apply det_firstRow_zero _ (by omega)
  intro j
  unfold coeffMatrixAt
  simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero,
    Int.ofNat_eq_natCast]
  split
  · rename_i hsel
    rw [show (J : Int) - ((dg - J - 1 : Nat) : Int) + (j.val : Int) =
        ((J + j.val : Nat) : Int) by omega, coeffInt_natCast]
    exact coeff_eq_zero_of_size_le h (by omega)
  · rw [show (J : Int) - ((0 : Nat) : Int) + (j.val : Int) =
        ((J + j.val : Nat) : Int) by omega, coeffInt_natCast]
    exact coeff_eq_zero_of_size_le h (by omega)

/-- The principal coefficient of the `J`-th subresultant vanishes when the
pseudo-remainder of `f` by `g` has no coefficient at or above `J < deg g`. This
covers both a zero remainder and the indices strictly between the remainder's
degree and `deg g`. -/
theorem coeffMinor_eq_zero_of_prem {S : Type u}
    [Lean.Grind.CommRing S] [DecidableEq S] [Div S] [ExactDivLaws S]
    (f g : DensePoly S) (hg : g ≠ 0) (hgf : g.size ≤ f.size) (J : Nat)
    (hJ : J + 1 < g.size) (hp : (pseudoDivMod f g).2.size ≤ J) :
    coeffMinor J J f g = 0 := by
  let df := f.size - 1
  let dg := g.size - 1
  let db := f.size - g.size
  let a := g.leadingCoeff ^ (db + 1)
  let q := (pseudoDivMod f g).1
  let b := scale (0 - 1) q
  let p := (pseudoDivMod f g).2
  have hgpos : 0 < g.size := by omega
  have hglc : g.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero_of_pos_size g hgpos
  have h1 : (1 : S) ≠ 0 := one_ne_zero_of_nonzero hglc
  have ha : a ≠ 0 := pow_ne_zero h1 hglc (db + 1)
  have hbsize : b.size ≤ db + 1 := by
    have hneg : (0 - 1 : S) ≠ 0 := negOne_ne_zero_of_one h1
    rw [size_scale hneg]
    simpa only [q, db] using pseudoDivMod_quotient_size_le f g
  have hbneg : b = -q := by
    apply ext_coeff
    intro i
    simp only [b, coeff_scale_semiring, coeff_neg_ring]
    grind
  have hrem : p = scale a f + b * g := by
    rw [hbneg]
    have hrec := pseudoDivMod_reconstruct f g hg hgf
    simpa only [a, db, q, p] using (show
      (pseudoDivMod f g).2 =
        scale (g.leadingCoeff ^ (f.size - g.size + 1)) f +
          -(pseudoDivMod f g).1 * g by grind)
  have hdf : df = db + dg := by
    dsimp only [df, db, dg]
    omega
  have hfg : g.size = dg + 1 := by
    dsimp only [dg]
    omega
  have hJg : J < dg := by
    dsimp only [dg]
    omega
  have hbt := coeffMinorAt_brownTraub df dg db J J J
    (scale a f) g b p (Nat.le_refl J) hJg hdf hfg hbsize (Nat.le_succ_of_le hp) hrem
  rw [coeffMinorAt_short dg J g p hJg hp, Lean.Grind.Semiring.mul_zero,
    Lean.Grind.Semiring.mul_zero] at hbt
  have hscale := coeffMinorAt_scale_left df dg J J a f g
  rw [hbt] at hscale
  have hapow : a ^ (dg - J) ≠ 0 := pow_ne_zero h1 ha (dg - J)
  have hminor : coeffMinorAt df dg J J f g = 0 := by
    apply ExactDivLaws.mul_right_cancel hapow
    grind
  unfold coeffMinor
  have hff : formalDegree f = df := by
    simp [formalDegree, df]
  have hgg : formalDegree g = dg := by
    simp [formalDegree, dg]
  rw [hff, hgg]
  exact hminor

end Subresultant

section Theory

variable {S : Type u} [Lean.Grind.CommRing S] [DecidableEq S] [Div S] [ExactDivLaws S]

omit [Div S] [ExactDivLaws S] in
private theorem ne_zero_of_isZero_false' (p : DensePoly S) (hp : p.isZero = false) :
    p ≠ 0 := by
  intro hzero
  subst p
  change true = false at hp
  exact Bool.noConfusion hp

omit [Div S] [ExactDivLaws S] in
private theorem size_pos_of_ne_zero' (p : DensePoly S) (hp : p ≠ 0) : 0 < p.size :=
  Nat.pos_of_ne_zero fun hzero => hp ((size_eq_zero_iff p).mp hzero)

omit [ExactDivLaws S] in
/-- One step of the pure worker. -/
private theorem pscsAux_succ (prev curr : DensePoly S) (hPrev : S) (fuel : Nat) :
    Id.run (pscsAuxM (pure PUnit.unit) prev curr hPrev (fuel + 1)) =
      let delta := prev.size - curr.size
      let hCurr := divExp curr.leadingCoeff hPrev delta
      if curr.size ≤ 1 then [(curr.size - 1, hCurr)]
      else
        let p := (pseudoDivMod prev curr).2
        if p.isZero then [(curr.size - 1, hCurr)]
        else
          let divisor := negOnePow (delta + 1) * prev.leadingCoeff * powNat hPrev delta
          let next := divScalarImpl p divisor
          if next.isZero then [(curr.size - 1, hCurr)]
          else (curr.size - 1, hCurr) :: Id.run (pscsAuxM (pure PUnit.unit) curr next hCurr fuel) := by
  simp only [pscsAuxM]
  split <;> (try split) <;> (try split) <;> rfl

/-- A zero principal coefficient of an invariant state's subresultant is a zero
principal coefficient of the original pair's. -/
private theorem BrownInv.coeffMinor_eq_zero (f g prev curr : DensePoly S) (hPrev : S)
    (hinv : BrownInv f g prev curr hPrev) (J : Nat) (hJ : J < curr.size)
    (hzero : Subresultant.coeffMinor J J prev curr = 0) :
    Subresultant.coeffMinor J J f g = 0 := by
  rcases hinv with ⟨hprev, _hcurr, _hlt, hhPrev, hfamily⟩
  have hcoeff := congrArg (fun q : DensePoly S => q.coeff J) (hfamily J hJ)
  simp only [Subresultant.coeff_poly, coeff_scale_semiring,
    show J < J + 1 from Nat.lt_succ_self J, ↓reduceIte] at hcoeff
  rw [hzero] at hcoeff
  have hprevLc := leadingCoeff_ne_zero_of_pos_size prev (size_pos_of_ne_zero' prev hprev)
  have h1 : (1 : S) ≠ 0 := one_ne_zero_of_nonzero hprevLc
  have hscalar :
      prev.leadingCoeff ^ (curr.size - 1 - J) * hPrev ^ (prev.size - 2 - J) ≠ 0 :=
    ExactDivLaws.mul_ne_zero (pow_ne_zero h1 hprevLc _) (pow_ne_zero h1 hhPrev _)
  apply ExactDivLaws.mul_right_cancel hscalar
  grind

/-- The worker launched from an integral Brown invariant lists the principal
subresultant coefficients of the original pair below the current degree. -/
theorem pscsAux_lookup (f g prev curr : DensePoly S) (hPrev : S) (fuel : Nat)
    (hinv : BrownInv f g prev curr hPrev) (hfuel : curr.size ≤ fuel) : ∀ J : Nat,
    ((Id.run (pscsAuxM (pure PUnit.unit) prev curr hPrev fuel)).lookup J).getD (0 : S) =
      if J < curr.size then Subresultant.coeffMinor J J f g else 0 := by
  induction fuel generalizing prev curr hPrev with
  | zero =>
      have := size_pos_of_ne_zero' curr hinv.2.1
      omega
  | succ fuel ih =>
      intro J
      have hcurr : curr ≠ 0 := hinv.2.1
      have hlt : curr.size < prev.size := hinv.2.2.1
      have hcurrPos := size_pos_of_ne_zero' curr hcurr
      let delta := prev.size - curr.size
      let hCurr := divExp curr.leadingCoeff hPrev delta
      let p := (pseudoDivMod prev curr).2
      have hscaleRaw := BrownInv.nextScale f g prev curr hPrev hinv
      have hscale : hCurr = Subresultant.coeffMinor (curr.size - 1) (curr.size - 1) f g := by
        have h := hscaleRaw.1
        simp only [Subresultant.coeff_poly, Nat.lt_succ_self, ↓reduceIte] at h
        simpa only [hCurr, delta] using h
      -- The value at the current degree, common to every branch.
      have hhead (rest : List (Nat × S))
          (hrest : ∀ J, curr.size ≤ J → (rest.lookup J).getD (0 : S) = 0)
          (hbelow : ∀ J, J + 1 < curr.size →
            (rest.lookup J).getD (0 : S) = Subresultant.coeffMinor J J f g) :
          (((curr.size - 1, hCurr) :: rest).lookup J).getD (0 : S) =
            if J < curr.size then Subresultant.coeffMinor J J f g else 0 := by
        simp only [List.lookup]
        by_cases hJ : J = curr.size - 1
        · subst hJ
          simp only [beq_self_eq_true, Option.getD_some]
          rw [ite_eq_left (by omega)]
          exact hscale
        · have hne : (J == curr.size - 1) = false := by simpa using hJ
          rw [hne]
          by_cases hJlt : J < curr.size
          · rw [ite_eq_left hJlt]
            exact hbelow J (by omega)
          · rw [ite_eq_right hJlt]
            exact hrest J (by omega)
      rw [pscsAux_succ]
      simp only
      by_cases hc1 : curr.size ≤ 1
      · simp only [hc1, ↓reduceIte]
        apply hhead []
        · intro J _; rfl
        · intro J hJ; omega
      simp only [hc1, ↓reduceIte]
      cases hpzero : p.isZero with
      | true =>
          have hp : p = 0 := by
            apply (size_eq_zero_iff p).mp
            exact (isZero_eq_true_iff p).1 hpzero
          simp only [↓reduceIte]
          apply hhead []
          · intro J _; rfl
          · intro J hJ
            symm
            apply BrownInv.coeffMinor_eq_zero f g prev curr hPrev hinv J (by omega)
            apply Subresultant.coeffMinor_eq_zero_of_prem prev curr hcurr
              (Nat.le_of_lt hlt) J hJ
            simp only [p] at hp
            rw [hp]
            exact Nat.zero_le _
      | false =>
          have hp : p ≠ 0 := ne_zero_of_isZero_false' p hpzero
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hpRaw : (pseudoDivMod prev curr).2 ≠ 0 := by simpa only [p] using hp
          have hfactor := BrownInv.factor f g prev curr hPrev hinv hpRaw
          have hstepRaw := BrownInv.step f g prev curr hPrev hinv hpRaw
          let divisor :=
            negOnePow (R := S) (delta + 1) * prev.leadingCoeff * powNat hPrev delta
          let next := divScalar p divisor
          have hnextEq : next = divScalarImpl p divisor := divScalar_eq_divScalarImpl p divisor
          have hstep : BrownInv f g curr next hCurr := by
            simpa only [p, divisor, next, hCurr, delta] using hstepRaw
          rcases hfactor with ⟨hdiv, hpEq, hnext, _⟩
          have hpSize : p.size = next.size := by
            have h : p = scale divisor next := by simpa only [p, divisor, next, delta] using hpEq
            rw [h, size_scale (by simpa only [divisor, delta] using hdiv)]
          have hnextZero : (divScalarImpl p divisor).isZero = false := by
            rw [← hnextEq]
            cases h : next.isZero with
            | false => rfl
            | true =>
                exact (hnext (by
                  apply (size_eq_zero_iff next).mp
                  exact (isZero_eq_true_iff next).1 h)).elim
          simp only [p, divisor, delta] at hnextZero
          simp only [hnextZero, Bool.false_eq_true, ↓reduceIte]
          have hnextLt : next.size < curr.size := hstep.2.2.1
          have hrec := ih curr next hCurr hstep (by omega)
          have hnextEq' : divScalarImpl (pseudoDivMod prev curr).2
              (negOnePow (prev.size - curr.size + 1) * prev.leadingCoeff *
                powNat hPrev (prev.size - curr.size)) = next := hnextEq.symm
          rw [hnextEq']
          apply hhead
          · intro J hJ
            rw [hrec J, ite_eq_right (by omega)]
          · intro J hJ
            rw [hrec J]
            by_cases hJn : J < next.size
            · rw [ite_eq_left hJn]
            · rw [ite_eq_right hJn]
              symm
              apply BrownInv.coeffMinor_eq_zero f g prev curr hPrev hinv J (by omega)
              apply Subresultant.coeffMinor_eq_zero_of_prem prev curr hcurr
                (Nat.le_of_lt hlt) J hJ
              change p.size ≤ J
              omega

omit [DecidableEq S] [Div S] [ExactDivLaws S] in
private theorem det_eq_one_of_zero {n : Nat} (M : SubresultantMinor.Square S n) (hn : n = 0) :
    SubresultantMinor.det M = 1 := by
  subst hn
  rfl

omit [Div S] [ExactDivLaws S] in
/-- The principal coefficient at the smaller degree is `lc(g)^(deg f - deg g)`. -/
theorem coeffMinor_top (f g : DensePoly S) (hg : g ≠ 0) (hgf : g.size ≤ f.size) :
    Subresultant.coeffMinor (g.size - 1) (g.size - 1) f g =
      powNat g.leadingCoeff (f.size - g.size) := by
  have hgpos := size_pos_of_ne_zero' g hg
  unfold Subresultant.coeffMinor Subresultant.formalDegree
  by_cases heq : f.size = g.size
  · rw [heq, Nat.sub_self]
    unfold Subresultant.coeffMinorAt
    rw [powNat_eq_pow, Lean.Grind.Semiring.pow_zero]
    apply det_eq_one_of_zero
    omega
  · rw [Subresultant.coeffMinorAt_rightDegree (f.size - 1) (g.size - 1) (g.size - 1) f g
      (by omega : g.size - 1 < f.size - 1) (by omega : g.size = g.size - 1 + 1)]
    rw [← leadingCoeff_eq_coeff_last g hgpos, powNat_eq_pow,
      ← Lean.Grind.Semiring.pow_succ]
    congr 1
    omega

/-- For nonzero `f` and `g` with `g.size ≤ f.size`, one Brown run lists the
principal subresultant coefficients at indices `0, …, deg g`. -/
theorem pscsOrdered_eq (f g : DensePoly S) (hg : g ≠ 0)
    (hgf : g.size ≤ f.size) :
    Id.run (pscsOrderedM (pure PUnit.unit) f g) =
      (List.range (g.size - 1 + 1)).map fun j => Subresultant.coeffMinor j j f g := by
  have hgpos := size_pos_of_ne_zero' g hg
  have htop := coeffMinor_top f g hg hgf
  have hglc : g.leadingCoeff ≠ 0 := leadingCoeff_ne_zero_of_pos_size g hgpos
  have h1 : (1 : S) ≠ 0 := one_ne_zero_of_nonzero hglc
  -- The pairs list with the top entry: the claim at every index.
  have hassemble (rest : List (Nat × S))
      (hrest : ∀ j, j + 1 < g.size →
        (rest.lookup j).getD (0 : S) = Subresultant.coeffMinor j j f g) :
      pscsOfPairs (g.size - 1) ((g.size - 1, powNat g.leadingCoeff (f.size - g.size)) :: rest) =
        (List.range (g.size - 1 + 1)).map fun j => Subresultant.coeffMinor j j f g := by
    unfold pscsOfPairs
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    simp only [List.lookup]
    by_cases hjn : j = g.size - 1
    · subst hjn
      simp only [beq_self_eq_true, Option.getD_some]
      exact htop.symm
    · have hne : (j == g.size - 1) = false := by simpa using hjn
      rw [hne]
      exact hrest j (by omega)
  simp only [pscsOrderedM, pure_bind]
  by_cases hsmall : g.size ≤ 1
  · rw [ite_eq_left hsmall]
    have hg1 : g.size = 1 := by omega
    rw [hg1]
    simp only [Nat.sub_self, Nat.zero_add, List.range_one, List.map_cons, List.map_nil]
    have htop1 := htop
    rw [hg1, Nat.sub_self] at htop1
    show [powNat g.leadingCoeff (f.size - 1)] = _
    rw [← htop1]
  · rw [ite_eq_right hsmall]
    let p := (pseudoDivMod f g).2
    cases hpzero : p.isZero with
    | true =>
        have hp0 : p.size = 0 := (isZero_eq_true_iff p).1 hpzero
        simp only [p] at hpzero
        simp only [↓reduceIte]
        apply hassemble []
        intro j hj
        symm
        exact Subresultant.coeffMinor_eq_zero_of_prem f g hg hgf j hj (by
          change p.size ≤ j
          omega)
    | false =>
        have hp : p ≠ 0 := ne_zero_of_isZero_false' p hpzero
        simp only [p] at hpzero
        simp only [Bool.false_eq_true, ↓reduceIte]
        let sgn := negOnePow (R := S) (f.size - g.size + 1)
        have hs : sgn ≠ 0 := negOnePow_ne_zero h1 _
        let g₃ := scale sgn p
        have hg₃Eq : scaleImpl sgn p = g₃ := (scale_eq_scaleImpl sgn p).symm
        have hg₃ : g₃ ≠ 0 := scale_ne_zero hs hp
        have hg₃Size : g₃.size = p.size := size_scale hs p
        have hg₃Zero : g₃.isZero = false := by
          cases h : g₃.isZero with
          | false => rfl
          | true =>
              exact (hg₃ ((size_eq_zero_iff g₃).mp ((isZero_eq_true_iff g₃).1 h))).elim
        have hg₃Eq' : scaleImpl (negOnePow (f.size - g.size + 1)) (pseudoDivMod f g).2 = g₃ :=
          hg₃Eq
        rw [hg₃Eq']
        simp only [hg₃Zero, Bool.false_eq_true, ↓reduceIte]
        have hpRaw : (pseudoDivMod f g).2 ≠ 0 := hp
        have hinv : BrownInv f g g g₃ (powNat g.leadingCoeff (f.size - g.size)) :=
          brownInv_init f g hg hgf hpRaw
        have hlook := pscsAux_lookup f g g g₃ _ (g.size + 1) hinv
          (by have := hinv.2.2.1; omega)
        apply hassemble
        intro j hj
        refine Eq.trans (hlook j) ?_
        by_cases hj3 : j < g₃.size
        · rw [ite_eq_left hj3]
        · rw [ite_eq_right hj3]
          symm
          exact Subresultant.coeffMinor_eq_zero_of_prem f g hg hgf j hj (by
            change p.size ≤ j
            omega)

/-- For nonzero inputs in either order, one Brown run lists the principal
subresultant coefficients at indices `0, …, min (deg f) (deg g)`. -/
theorem pscs_eq (f g : DensePoly S) (hf : f ≠ 0) (hg : g ≠ 0) :
    pscs f g = (List.range (min (f.size - 1) (g.size - 1) + 1)).map fun j =>
      Subresultant.coeffMinor j j f g := by
  have hfz : f.isZero = false := by
    cases h : f.isZero with
    | false => rfl
    | true => exact (hf ((size_eq_zero_iff f).mp ((isZero_eq_true_iff f).1 h))).elim
  have hgz : g.isZero = false := by
    cases h : g.isZero with
    | false => rfl
    | true => exact (hg ((size_eq_zero_iff g).mp ((isZero_eq_true_iff g).1 h))).elim
  unfold pscs pscsM
  simp only [hfz, hgz, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : f.size < g.size
  · rw [ite_eq_left hlt]
    simp only [Id.run_bind, Id.run_pure]
    rw [pscsOrdered_eq g f hf (Nat.le_of_lt hlt)]
    rw [show min (f.size - 1) (g.size - 1) = f.size - 1 by omega]
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range]
      rw [Subresultant.coeffMinor_swap i i f g]
      rfl
  · rw [ite_eq_right hlt]
    rw [pscsOrdered_eq f g hg (by omega)]
    rw [show min (f.size - 1) (g.size - 1) = g.size - 1 by omega]

omit [Div S] [ExactDivLaws S] in
/-- With a zero input, the coefficient matrix at index `0` is empty when both
degrees are zero and otherwise has a zero first column. -/
private theorem coeffMinorAt_zero_input (f g : DensePoly S) (hz : f.size = 0 ∨ g.size = 0) :
    Subresultant.coeffMinorAt (f.size - 1) (g.size - 1) 0 0 f g =
      if f.size ≤ 1 && g.size ≤ 1 then 1 else 0 := by
  unfold Subresultant.coeffMinorAt
  by_cases hsmall : f.size ≤ 1 ∧ g.size ≤ 1
  · rw [ite_eq_left (by simp [hsmall.1, hsmall.2])]
    apply det_eq_one_of_zero
    omega
  · rw [ite_eq_right (by simpa [Bool.and_eq_true, decide_eq_true_eq] using hsmall)]
    generalize hM : Subresultant.coeffMatrixAt (f.size - 1) (g.size - 1) 0 0 f g = M
    have hn : 0 < (f.size - 1 - 0) + (g.size - 1 - 0) := by omega
    have hcol : M = SubresultantMinor.setCol M ⟨0, hn⟩ (fun _ => 0) := by
      funext i j
      unfold SubresultantMinor.setCol
      split
      · rename_i hj
        subst hj
        rw [← hM]
        unfold Subresultant.coeffMatrixAt
        simp only
        split
        · -- a column of `f`, which is then zero
          have hf0 : f.size = 0 := by omega
          split <;> (unfold Subresultant.coeffInt; split <;>
            first | rfl | exact coeff_eq_zero_of_size_le f (by omega))
        · have hg0 : g.size = 0 := by omega
          split <;> (unfold Subresultant.coeffInt; split <;>
            first | rfl | exact coeff_eq_zero_of_size_le g (by omega))
      · rfl
    rw [hcol]
    exact SubresultantMinor.det_setCol_zero M ⟨0, hn⟩

/-- `pscs` is `Subresultant.pscsWith` with the Laplace determinant, for all
inputs. -/
theorem pscsWith_det (f g : DensePoly S) :
    Subresultant.pscsWith SubresultantMinor.det f g = pscs f g := by
  unfold Subresultant.pscsWith Subresultant.pscWith
  have hpt (j : Nat) :
      SubresultantMinor.det (Subresultant.coeffMatrixAt f.natDegree g.natDegree j j f g) =
        Subresultant.coeffMinorAt (f.size - 1) (g.size - 1) j j f g := by
    change Subresultant.coeffMinorAt _ _ _ _ _ _ = _
    rw [natDegree_eq_size_sub_one f, natDegree_eq_size_sub_one g]
  simp only [hpt, natDegree_eq_size_sub_one]
  by_cases hz : f.size = 0 ∨ g.size = 0
  · have hfz : (f.isZero || g.isZero) = true := by
      rcases hz with h | h
      · simp [(isZero_eq_true_iff f).2 h]
      · simp [(isZero_eq_true_iff g).2 h]
    unfold pscs pscsM
    simp only [hfz, ↓reduceIte, Id.run_pure]
    rw [show min (f.size - 1) (g.size - 1) = 0 by omega]
    simp only [Nat.zero_add, List.range_one, List.map_cons, List.map_nil]
    rw [← coeffMinorAt_zero_input f g hz]
  · have hf : f ≠ 0 := fun h => hz (Or.inl (by rw [h]; rfl))
    have hg : g ≠ 0 := fun h => hz (Or.inr (by rw [h]; rfl))
    rw [pscs_eq f g hf hg]
    rfl

omit [Div S] [ExactDivLaws S] in
/-- Above the smaller degree, a nonempty coefficient matrix at the inputs' degrees has a zero
last column, whose entries are coefficients of one input above its degree. -/
theorem coeffMinor_above (f g : DensePoly S) (J : Nat)
    (hJ : min (f.size - 1) (g.size - 1) < J) (hn : 0 < (f.size - 1 - J) + (g.size - 1 - J)) :
    Subresultant.coeffMinor J J f g = 0 := by
  unfold Subresultant.coeffMinor Subresultant.formalDegree Subresultant.coeffMinorAt
  generalize hM : Subresultant.coeffMatrixAt (f.size - 1) (g.size - 1) J J f g = M
  have hcol : M = SubresultantMinor.setCol M ⟨(f.size - 1 - J) + (g.size - 1 - J) - 1, by omega⟩
      (fun _ => 0) := by
    funext i j
    unfold SubresultantMinor.setCol
    split
    · rename_i hj
      subst hj
      rw [← hM]
      unfold Subresultant.coeffMatrixAt
      simp only [Int.ofNat_eq_natCast]
      split
      · split <;> (unfold Subresultant.coeffInt; split <;>
          first | rfl | exact coeff_eq_zero_of_size_le f (by omega))
      · split <;> (unfold Subresultant.coeffInt; split <;>
          first | rfl | exact coeff_eq_zero_of_size_le g (by omega))
    · rfl
  rw [hcol]
  exact SubresultantMinor.det_setCol_zero M _

omit [ExactDivLaws S] in
private theorem pscAtAux_succ (J : Nat) (prev curr : DensePoly S) (hPrev : S) (fuel : Nat) :
    Id.run (pscAtAuxM (pure PUnit.unit) J prev curr hPrev (fuel + 1)) =
      let delta := prev.size - curr.size
      if curr.size ≤ J + 1 then
        (if J + 1 = curr.size then divExp curr.leadingCoeff hPrev delta else 0)
      else
        let hCurr := divExp curr.leadingCoeff hPrev delta
        let p := (pseudoDivMod prev curr).2
        if p.isZero then 0
        else
          let divisor := negOnePow (delta + 1) * prev.leadingCoeff * powNat hPrev delta
          let next := divScalarImpl p divisor
          if next.isZero then 0
          else Id.run (pscAtAuxM (pure PUnit.unit) J curr next hCurr fuel) := by
  simp only [pscAtAuxM]
  split <;> (try split) <;> (try split) <;> rfl

/-- The worker read at index `J`, launched from an integral Brown invariant, is the
principal subresultant coefficient of the original pair at `J` below the current degree. -/
theorem pscAtAux_eq (f g prev curr : DensePoly S) (hPrev : S) (J fuel : Nat)
    (hinv : BrownInv f g prev curr hPrev) (hfuel : curr.size ≤ fuel) :
    Id.run (pscAtAuxM (pure PUnit.unit) J prev curr hPrev fuel) =
      if J < curr.size then Subresultant.coeffMinor J J f g else 0 := by
  induction fuel generalizing prev curr hPrev with
  | zero =>
      have := size_pos_of_ne_zero' curr hinv.2.1
      omega
  | succ fuel ih =>
      have hcurr : curr ≠ 0 := hinv.2.1
      have hlt : curr.size < prev.size := hinv.2.2.1
      have hcurrPos := size_pos_of_ne_zero' curr hcurr
      let delta := prev.size - curr.size
      let hCurr := divExp curr.leadingCoeff hPrev delta
      let p := (pseudoDivMod prev curr).2
      have hscaleRaw := BrownInv.nextScale f g prev curr hPrev hinv
      have hscale : hCurr = Subresultant.coeffMinor (curr.size - 1) (curr.size - 1) f g := by
        have h := hscaleRaw.1
        simp only [Subresultant.coeff_poly, Nat.lt_succ_self, ↓reduceIte] at h
        simpa only [hCurr, delta] using h
      -- Below the degree of a zero pseudo-remainder every coefficient vanishes.
      have hzeroBelow (hle : p.size ≤ J) (hJ : J + 1 < curr.size) :
          Subresultant.coeffMinor J J f g = 0 :=
        BrownInv.coeffMinor_eq_zero f g prev curr hPrev hinv J (by omega)
          (Subresultant.coeffMinor_eq_zero_of_prem prev curr hcurr (Nat.le_of_lt hlt) J hJ hle)
      rw [pscAtAux_succ]
      simp only
      by_cases hstop : curr.size ≤ J + 1
      · rw [ite_eq_left hstop]
        by_cases hJ : J + 1 = curr.size
        · rw [ite_eq_left hJ, ite_eq_left (show J < curr.size by omega)]
          rw [show J = curr.size - 1 by omega]
          exact hscale
        · rw [ite_eq_right hJ, ite_eq_right (show ¬J < curr.size by omega)]
      rw [ite_eq_right hstop, ite_eq_left (show J < curr.size by omega)]
      cases hpzero : p.isZero with
      | true =>
          have hp : p.size = 0 := (isZero_eq_true_iff p).1 hpzero
          simp only [p] at hpzero
          simp only [↓reduceIte]
          exact (hzeroBelow (by omega) (by omega)).symm
      | false =>
          have hp : p ≠ 0 := ne_zero_of_isZero_false' p hpzero
          simp only [p] at hpzero
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hpRaw : (pseudoDivMod prev curr).2 ≠ 0 := hp
          have hfactor := BrownInv.factor f g prev curr hPrev hinv hpRaw
          have hstepRaw := BrownInv.step f g prev curr hPrev hinv hpRaw
          let divisor :=
            negOnePow (R := S) (delta + 1) * prev.leadingCoeff * powNat hPrev delta
          let next := divScalar p divisor
          have hnextEq : next = divScalarImpl p divisor := divScalar_eq_divScalarImpl p divisor
          have hstep : BrownInv f g curr next hCurr := by
            simpa only [p, divisor, next, hCurr, delta] using hstepRaw
          rcases hfactor with ⟨hdiv, hpEq, hnext, _⟩
          have hpSize : p.size = next.size := by
            have h : p = scale divisor next := by simpa only [p, divisor, next, delta] using hpEq
            rw [h, size_scale (by simpa only [divisor, delta] using hdiv)]
          have hnextZero : (divScalarImpl p divisor).isZero = false := by
            rw [← hnextEq]
            cases h : next.isZero with
            | false => rfl
            | true =>
                exact (hnext (by
                  apply (size_eq_zero_iff next).mp
                  exact (isZero_eq_true_iff next).1 h)).elim
          simp only [p, divisor, delta] at hnextZero
          simp only [hnextZero, Bool.false_eq_true, ↓reduceIte]
          have hnextLt : next.size < curr.size := hstep.2.2.1
          have hrec := ih curr next hCurr hstep (by omega)
          have hnextEq' : divScalarImpl (pseudoDivMod prev curr).2
              (negOnePow (prev.size - curr.size + 1) * prev.leadingCoeff *
                powNat hPrev (prev.size - curr.size)) = next := hnextEq.symm
          rw [hnextEq', hrec]
          by_cases hJn : J < next.size
          · rw [ite_eq_left hJn]
          · rw [ite_eq_right hJn]
            exact (hzeroBelow (by change p.size ≤ J; omega) (by omega)).symm

/-- For nonzero `f` and `g` with `g.size ≤ f.size`, the run stopped at index `J` is the
principal subresultant coefficient at `J`, zero above `deg g`. -/
theorem pscAtOrdered_eq (f g : DensePoly S) (hg : g ≠ 0) (hgf : g.size ≤ f.size) (J : Nat) :
    Id.run (pscAtOrderedM (pure PUnit.unit) f g J) =
      if J < g.size then Subresultant.coeffMinor J J f g else 0 := by
  have htop := coeffMinor_top f g hg hgf
  simp only [pscAtOrderedM, pure_bind]
  by_cases hstop : g.size ≤ J + 1
  · rw [ite_eq_left hstop]
    by_cases hJ : J + 1 = g.size
    · rw [ite_eq_left hJ, ite_eq_left (show J < g.size by omega), show J = g.size - 1 by omega]
      exact htop.symm
    · rw [ite_eq_right hJ, ite_eq_right (show ¬J < g.size by omega)]
      rfl
  rw [ite_eq_right hstop, ite_eq_left (show J < g.size by omega)]
  have hglc : g.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero_of_pos_size g (size_pos_of_ne_zero' g hg)
  have h1 : (1 : S) ≠ 0 := one_ne_zero_of_nonzero hglc
  let p := (pseudoDivMod f g).2
  cases hpzero : p.isZero with
  | true =>
      have hp0 : p.size = 0 := (isZero_eq_true_iff p).1 hpzero
      simp only [p] at hpzero
      simp only [↓reduceIte]
      exact (Subresultant.coeffMinor_eq_zero_of_prem f g hg hgf J (by omega) (by
        change p.size ≤ J
        omega)).symm
  | false =>
      have hp : p ≠ 0 := ne_zero_of_isZero_false' p hpzero
      simp only [p] at hpzero
      simp only [Bool.false_eq_true, ↓reduceIte]
      let sgn := negOnePow (R := S) (f.size - g.size + 1)
      have hs : sgn ≠ 0 := negOnePow_ne_zero h1 _
      let g₃ := scale sgn p
      have hg₃Eq : scaleImpl sgn p = g₃ := (scale_eq_scaleImpl sgn p).symm
      have hg₃ : g₃ ≠ 0 := scale_ne_zero hs hp
      have hg₃Size : g₃.size = p.size := size_scale hs p
      have hg₃Zero : g₃.isZero = false := by
        cases h : g₃.isZero with
        | false => rfl
        | true =>
            exact (hg₃ ((size_eq_zero_iff g₃).mp ((isZero_eq_true_iff g₃).1 h))).elim
      have hg₃Eq' : scaleImpl (negOnePow (f.size - g.size + 1)) (pseudoDivMod f g).2 = g₃ :=
        hg₃Eq
      rw [hg₃Eq']
      simp only [hg₃Zero, Bool.false_eq_true, ↓reduceIte]
      have hpRaw : (pseudoDivMod f g).2 ≠ 0 := hp
      have hinv : BrownInv f g g g₃ (powNat g.leadingCoeff (f.size - g.size)) :=
        brownInv_init f g hg hgf hpRaw
      rw [pscAtAux_eq f g g g₃ _ J (g.size + 1) hinv (by have := hinv.2.2.1; omega)]
      by_cases hj3 : J < g₃.size
      · rw [ite_eq_left hj3]
      · rw [ite_eq_right hj3]
        exact (Subresultant.coeffMinor_eq_zero_of_prem f g hg hgf J (by omega) (by
          change p.size ≤ J
          omega)).symm

/-- `pscAt` is `pscs` read at index `J`, for all inputs and indices. -/
theorem pscAt_eq (f g : DensePoly S) (J : Nat) : pscAt f g J = (pscs f g).getD J 0 := by
  by_cases hz : (f.isZero || g.isZero) = true
  · unfold pscAt pscAtM pscs pscsM
    simp only [hz, ↓reduceIte, Id.run_pure]
    cases J <;> rfl
  have hf : f ≠ 0 := by
    intro h
    apply hz
    rw [h]
    rfl
  have hg : g ≠ 0 := by
    intro h
    apply hz
    rw [h]
    simp only [Bool.or_eq_true]
    exact Or.inr rfl
  have hfpos := size_pos_of_ne_zero' f hf
  have hgpos := size_pos_of_ne_zero' g hg
  rw [pscs_eq f g hf hg, List.getD_eq_getElem?_getD, List.getElem?_map]
  unfold pscAt pscAtM
  rw [ite_eq_right hz]
  by_cases hlt : f.size < g.size
  · rw [ite_eq_left hlt]
    simp only [Id.run_bind, Id.run_pure]
    rw [pscAtOrdered_eq g f hf (Nat.le_of_lt hlt)]
    by_cases hJ : J < f.size
    · rw [ite_eq_left hJ, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some]
      rw [Subresultant.coeffMinor_swap J J f g]
      rfl
    · rw [ite_eq_right hJ, List.getElem?_eq_none (by rw [List.length_range]; omega)]
      simp only [Option.map_none, Option.getD_none]
      exact Lean.Grind.Semiring.mul_zero _
  · rw [ite_eq_right hlt, pscAtOrdered_eq f g hg (by omega)]
    by_cases hJ : J < g.size
    · rw [ite_eq_left hJ, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some]
    · rw [ite_eq_right hJ, List.getElem?_eq_none (by rw [List.length_range]; omega)]
      simp only [Option.map_none, Option.getD_none]

end Theory

end DensePoly
end Hex
