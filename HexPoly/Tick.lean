/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexPoly.Euclid.DivGcd
public import HexPoly.Charge
import all HexPoly.Euclid.DivGcd

public section

/-!
Interruptible forms of multiplication, composition, long division, the
remainder, the Euclidean gcd and the extended gcd. Each `fooM` runs in a
caller's monad and calls the caller's `tick` once per row of a product, per
Horner step, per elimination step of long division and per Euclidean step
(whose Bézout products go through `mulM`), and `fooM_id` states that at `Id`
with the trivial tick it is the pure `foo`. A tactic passes `Core.checkSystem`,
so one long polynomial operation stops at the heartbeat limit or on
cancellation. Polling is cooperative: between two ticks a row of `mulM` visits at
most `tickSpan` columns (`mulWithM` ticks before each row, and within a row only
through its coefficient products), a long-division step at most `tickSpan` indices of its
degree scan followed by at most `tickSpan` indices of its subtraction, and a Horner
step is one product with the inner polynomial; a run can exceed its budget by that
much before it stops. Array copies are not bounded this way: the first write to a
shared remainder copies it, and the pure steps around the loops (allocating the
result, normalising it, the Bézout differences) are single passes. The divisions
of `xgcdSparseM` subtract only at the nonzero coefficients of a sparse divisor,
which needs `SubMulZeroLaw`. The pure definitions, their compiled implementations and
their proofs are unchanged.
-/
namespace Hex


namespace DensePoly

variable {R : Type} [Zero R] [DecidableEq R] [Weigh R] {m : Type → Type} [Monad m] [MonadCharge m]

/-- The number of inner iterations between two ticks within one row of a product, one
elimination step or one degree scan. -/
@[irreducible] def tickSpan : Nat := 16384

section Chunks

variable {α : Type}

omit [MonadCharge m] in
/-- `f j n acc` in consecutive chunks of {name}`tickSpan` indices covering the `n` indices from
`j`, running `tick` between two chunks; the fuel bounds the number of ticks, and the last
chunk takes whatever remains. -/
def chunksM (tick : m Unit) (f : Nat → Nat → α → α) : Nat → Nat → Nat → α → m α
  | 0, j, n, acc => pure (f j n acc)
  | fuel + 1, j, n, acc =>
      if n ≤ tickSpan then pure (f j n acc)
      else do
        let acc := f j tickSpan acc
        tick
        chunksM tick f fuel (j + tickSpan) (n - tickSpan) acc

omit [Zero R] [DecidableEq R] in
/-- With the trivial tick in `Id`, {name}`chunksM` is one pass of `f` when `f` folds over the
indices it is given. -/
theorem chunksM_id (g : α → Nat → α) (f : Nat → Nat → α → α)
    (hf : ∀ j n acc, f j n acc = (List.range' j n).foldl g acc) (fuel : Nat) :
    ∀ j n acc, Id.run (chunksM (pure ()) f fuel j n acc) = f j n acc := by
  induction fuel with
  | zero => intro j n acc; rfl
  | succ fuel ih =>
      intro j n acc
      unfold chunksM
      split
      · rfl
      · rename_i hn
        simp only [pure_bind]
        rw [ih, hf, hf, hf, ← List.foldl_append, List.range'_append_1,
          Nat.add_sub_cancel' (Nat.le_of_not_le hn)]

end Chunks

omit [Weigh R] in
/-- Add `pi * q[j]` into `acc[i + j]` for the `n` indices `j` from `j₀`: part of one row of
the convolution of `mulImpl`. -/
def addRow [Add R] [Mul R] (pi : R) (q : DensePoly R) (i : Nat) :
    Nat → Nat → Array R → Array R
  | _, 0, acc => acc
  | j, n + 1, acc =>
      addRow pi q i (j + 1) n (acc.set! (i + j) (acc.getD (i + j) (Zero.zero : R) + pi * q.coeff j))

omit [Weigh R] in
private theorem addRow_eq [Add R] [Mul R] (pi : R) (q : DensePoly R) (i n : Nat) :
    ∀ j acc, addRow pi q i j n acc =
      (List.range' j n).foldl
        (fun acc j =>
          let k := i + j
          acc.set! k (acc.getD k (Zero.zero : R) + pi * q.coeff j)) acc := by
  induction n with
  | zero => intro j acc; rfl
  | succ n ih =>
      intro j acc
      rw [addRow, List.range'_succ]
      simp only [List.foldl_cons]
      exact ih _ _

/-- Rows `i` to `i + n - 1` of the convolution of `mulImpl`, running `tick` before each row and
between chunks of {name}`tickSpan` columns. Before each row it charges the row's limb products,
`weigh (p.coeff i)` times `qW`, the limbs of `q`. -/
def rowsM [Add R] [Mul R] (tick : m Unit) (p q : DensePoly R) (qW : Nat) :
    Nat → Nat → Array R → m (Array R)
  | 0, _, acc => pure acc
  | n + 1, i, acc => do
      MonadCharge.charge (Weigh.weigh (p.coeff i) * qW)
      tick
      let acc ← chunksM tick (addRow (p.coeff i) q i) q.size 0 q.size acc
      rowsM tick p q qW n (i + 1) acc

private theorem rowsM_id [Add R] [Mul R] (p q : DensePoly R) (qW n : Nat) :
    ∀ i acc, Id.run (rowsM (pure ()) p q qW n i acc) =
      (List.range' i n).foldl
        (fun acc i =>
          let pi := p.coeff i
          (List.range q.size).foldl
            (fun acc j =>
              let k := i + j
              acc.set! k (acc.getD k (Zero.zero : R) + pi * q.coeff j))
            acc) acc := by
  induction n with
  | zero => intro i acc; rfl
  | succ n ih =>
      intro i acc
      simp only [rowsM, charge_id, pure_bind, Id.run_bind]
      rw [chunksM_id _ _ (fun j n acc => addRow_eq (p.coeff i) q i n j acc), ih, List.range'_succ, List.foldl_cons,
        addRow_eq, List.range_eq_range']

/-- `p * q` by the schoolbook convolution of `mulImpl`, running `tick` before each row, between
chunks of {name}`tickSpan` columns within a row, and once after the last row. Before each row
it charges the row's limb products, `weigh (p.coeff i)` times the limbs of `q`. -/
@[expose] def mulM [Add R] [Mul R] (tick : m Unit) (p q : DensePoly R) :
    m (DensePoly R) := do
  if p.isZero || q.isZero then pure 0 else
    let qW := q.toArray.foldl (fun s a => s + Weigh.weigh a) 0
    let coeffs ← rowsM tick p q qW p.size 0
      (Array.replicate (p.size + q.size - 1) (Zero.zero : R))
    tick
    pure (ofCoeffs coeffs)

theorem mulM_id [Add R] [Mul R] (p q : DensePoly R) :
    Id.run (mulM (pure ()) p q) = p * q := by
  change _ = mul p q
  rw [mul_eq_impl]
  unfold mulM mulImpl
  split
  · rfl
  · simp only [pure_bind, Id.run_bind, Id.run_pure]
    rw [rowsM_id]
    simp only [List.range_eq_range']

omit [MonadCharge m] in
/-- `mulM` with the coefficient products through `mul`: when neither factor is zero it runs
`tick` before each row and once after the last, and `mul` runs each coefficient product
of a row, so a caller whose coefficients are polynomials can also poll within each
product. A zero factor returns `0` without ticking. -/
@[expose] def mulWithM [Add R] (tick : m Unit) (mul : R → R → m R) (p q : DensePoly R) :
    m (DensePoly R) := do
  if p.isZero || q.isZero then pure 0 else
    let size := p.size + q.size - 1
    let coeffs ← (List.range p.size).foldlM
      (fun acc i => do
        tick
        let pi := p.coeff i
        (List.range q.size).foldlM
          (fun acc j => do
            let k := i + j
            let c ← mul pi (q.coeff j)
            pure (acc.set! k (acc.getD k (Zero.zero : R) + c)))
          acc)
      (Array.replicate size (Zero.zero : R))
    tick
    pure (ofCoeffs coeffs)

omit [Weigh R] in
/-- With the trivial tick and `mul a b = pure (a * b)` in `Id`, `mulWithM` is `p * q`. -/
theorem mulWithM_pure [Add R] [Mul R] (p q : DensePoly R) :
    Id.run (mulWithM (pure ()) (fun a b => pure (a * b)) p q) = p * q := by
  change _ = mul p q
  rw [mul_eq_impl]
  unfold mulWithM mulImpl
  split
  · rfl
  · simp only [Id.run_pure, pure_bind, List.foldlM_pure]

/-- `compose p q` by Horner's rule, running `tick` before each step and once
after the last. Each step multiplies by `q`, so the work between ticks is one
product with `q`: linear in the degree for a Taylor shift. Before each step it
charges that product's limb products, the limbs of the accumulator times those of `q`. -/
@[expose] def composeM [Add R] [Mul R] (tick : m Unit) (p q : DensePoly R) :
    m (DensePoly R) := do
  let qW := q.toArray.foldl (fun s a => s + Weigh.weigh a) 0
  let r ← p.toArray.foldrM (fun coeff acc => do
    MonadCharge.charge (acc.toArray.foldl (fun s a => s + Weigh.weigh a) 0 * qW)
    tick
    pure (acc * q + C coeff)) 0
  tick
  pure r

theorem composeM_id [Add R] [Mul R] (p q : DensePoly R) :
    Id.run (composeM (pure ()) p q) = compose p q := by
  rw [compose_eq_composeImpl]
  rfl

omit [Weigh R] in
/-- The first `n` entries of `coeffs`. -/
@[expose] def takeCoeffs (coeffs : Array R) (n : Nat) : Array R := coeffs.extract 0 n

omit [Weigh R] in
/-- Runtime implementation of {name}`takeCoeffs`: the array itself when no entry goes, popped
in place when at most half of them go, and copied otherwise. For an array the caller owns,
the work beyond releasing it is at most the smaller of the kept and the dropped parts; a
shared array is copied by its first pop. -/
def takeCoeffsImpl (coeffs : Array R) (n : Nat) : Array R :=
  if coeffs.size ≤ n then coeffs
  else if coeffs.size - n ≤ n then coeffs.shrink n
  else coeffs.extract 0 n

omit [Weigh R] in
/-- {name}`takeCoeffsImpl` computes {name}`takeCoeffs`. -/
@[csimp]
theorem takeCoeffs_eq_impl : @takeCoeffs = @takeCoeffsImpl := by
  funext α coeffs n
  unfold takeCoeffs takeCoeffsImpl
  split
  · exact Array.extract_eq_self_of_le (by omega)
  · split <;> simp

omit [Weigh R] in
/-- Keeping only the first `n` coefficients does not change the polynomial when every
coefficient at or above `n` is zero. -/
theorem ofCoeffs_takeCoeffs {coeffs : Array R} {n : Nat}
    (h : ∀ i, n ≤ i → coeffs.getD i (Zero.zero : R) = (Zero.zero : R)) :
    ofCoeffs (takeCoeffs coeffs n) = ofCoeffs coeffs := by
  unfold takeCoeffs
  ext i
  rw [coeff_ofCoeffs, coeff_ofCoeffs]
  by_cases hi : i < min n coeffs.size
  · have hs : i < coeffs.size := by omega
    simp [Array.getD, hi, hs]
  · by_cases hs : i < coeffs.size
    · have hz : coeffs[i] = (Zero.zero : R) := by
        have := h i (by omega)
        rwa [Array.getD, dite_eq_left hs] at this
      simp [Array.getD, hi, hs, hz]
    · simp [Array.getD, hi, hs]

omit [Weigh R] in
/-- The highest index in `[lo, lo + n)` whose coefficient is nonzero. -/
def topNonzero (coeffs : Array R) (lo : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 =>
      if coeffs.getD (lo + n) (Zero.zero : R) = (Zero.zero : R) then topNonzero coeffs lo n
      else some (lo + n)

omit [Weigh R] in
private theorem arrayDegreeAux_add (coeffs : Array R) (lo n : Nat) :
    arrayDegreeAux coeffs (lo + n) = (topNonzero coeffs lo n).or (arrayDegreeAux coeffs lo) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [← Nat.add_assoc, arrayDegreeAux, topNonzero]
      dsimp only
      split
      · exact ih
      · rfl

omit [Weigh R] [MonadCharge m] in
/-- {name}`arrayDegreeAux` `coeffs ceil`, scanning down in chunks of {name}`tickSpan` indices and
running `tick` between two chunks; the fuel bounds the number of ticks. -/
def degreeScanM (tick : m Unit) (coeffs : Array R) : Nat → Nat → m (Option Nat)
  | 0, ceil => pure (arrayDegreeAux coeffs ceil)
  | fuel + 1, ceil =>
      if ceil ≤ tickSpan then pure (arrayDegreeAux coeffs ceil)
      else
        match topNonzero coeffs (ceil - tickSpan) tickSpan with
        | some i => pure (some i)
        | none => do
            tick
            degreeScanM tick coeffs fuel (ceil - tickSpan)

omit [Weigh R] in
private theorem degreeScanM_id (coeffs : Array R) (fuel : Nat) :
    ∀ ceil, Id.run (degreeScanM (pure ()) coeffs fuel ceil) = arrayDegreeAux coeffs ceil := by
  induction fuel with
  | zero => intro ceil; rfl
  | succ fuel ih =>
      intro ceil
      unfold degreeScanM
      generalize tickSpan = k
      split
      · rfl
      · rename_i hc
        have h := arrayDegreeAux_add coeffs (ceil - k) k
        rw [Nat.sub_add_cancel (Nat.le_of_not_le hc)] at h
        rw [h]
        split
        · rename_i i hi
          rw [hi, Option.some_or]
          rfl
        · rename_i hi
          rw [hi, Option.none_or, ← ih (ceil - k)]
          rfl

omit [Weigh R] [MonadCharge m] in
/-- `rem - coeff * xˢʰⁱᶠᵗ * q` as {name}`subtractScaledShiftImpl` computes it, running `tick`
between chunks of {name}`tickSpan` indices of `q`. -/
def subDenseM [Sub R] [Mul R] (tick : m Unit) (q : Array R) (shift : Nat) (coeff : R)
    (rem : Array R) : m (Array R) :=
  chunksM tick (subtractScaledShiftImpl q shift coeff) q.size 0 q.size rem

omit [DecidableEq R] [Weigh R] in
private theorem subDenseM_id [Sub R] [Mul R] (q : Array R) (shift : Nat) (coeff : R)
    (rem : Array R) :
    Id.run (subDenseM (pure ()) q shift coeff rem) =
      subtractScaledShiftImpl q shift coeff 0 q.size rem :=
  chunksM_id _ _ (fun j n acc => subtractScaledShiftImpl_eq_foldl q shift coeff n j acc) _ _ _ _

omit [Weigh R] in
/-- Append to `acc` the indices in `[j, j + n)` at which `q` is nonzero, in increasing order. -/
def pushSupport (q : Array R) : Nat → Nat → Array Nat → Array Nat
  | _, 0, acc => acc
  | j, n + 1, acc =>
      pushSupport q (j + 1) n
        (if q.getD j (Zero.zero : R) = (Zero.zero : R) then acc else acc.push j)

omit [Weigh R] in
private theorem pushSupport_eq (q : Array R) (n : Nat) :
    ∀ j acc, pushSupport q j n acc =
      (List.range' j n).foldl
        (fun acc j => if q.getD j (Zero.zero : R) = (Zero.zero : R) then acc else acc.push j)
        acc := by
  induction n with
  | zero => intro j acc; rfl
  | succ n ih =>
      intro j acc
      rw [pushSupport, List.range'_succ, List.foldl_cons]
      exact ih _ _

omit [Weigh R] in
private theorem toList_foldl_push (q : Array R) :
    ∀ (l : List Nat) (acc : Array Nat),
      (l.foldl
        (fun acc j => if q.getD j (Zero.zero : R) = (Zero.zero : R) then acc else acc.push j)
        acc).toList =
      acc.toList ++ l.filter (fun j => decide (q.getD j (Zero.zero : R) ≠ (Zero.zero : R))) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons j l ih =>
      intro acc
      rw [List.foldl_cons, ih, List.filter_cons]
      by_cases hj : q.getD j (Zero.zero : R) = (Zero.zero : R)
      · rw [decide_eq_false (fun h => h hj)]
        simp only [hj, ↓reduceIte, Bool.false_eq_true]
      · rw [decide_eq_true hj]
        simp only [hj, ↓reduceIte, Array.toList_push, List.append_assoc, List.singleton_append]

omit [Weigh R] [MonadCharge m] in
/-- The indices of the nonzero coefficients of `q`, in increasing order, running `tick`
between chunks of {name}`tickSpan` indices. The array is allocated with room for every index
of `q`, so it never grows. -/
def supportM (tick : m Unit) (q : Array R) : m (Array Nat) :=
  chunksM tick (pushSupport q) q.size 0 q.size (Array.emptyWithCapacity q.size)

omit [Weigh R] in
private theorem supportM_id (q : Array R) :
    (Id.run (supportM (pure ()) q)).toList =
      (List.range q.size).filter (fun j => decide (q.getD j (Zero.zero : R) ≠ (Zero.zero : R))) := by
  unfold supportM
  rw [Array.emptyWithCapacity_eq, chunksM_id _ _ (fun j n acc => pushSupport_eq q n j acc), pushSupport_eq, toList_foldl_push,
    List.range_eq_range']
  rfl

omit [Weigh R] in
/-- {name}`subtractScaledShiftStep` at the divisor indices `support[t]` for the `n` positions
`t` from `t₀`. -/
def subAt [Sub R] [Mul R] (q : Array R) (shift : Nat) (coeff : R) (support : Array Nat) :
    Nat → Nat → Array R → Array R
  | _, 0, rem => rem
  | t, n + 1, rem =>
      subAt q shift coeff support (t + 1) n
        (subtractScaledShiftStep q shift coeff rem (support.getD t 0))

omit [DecidableEq R] [Weigh R] in
private theorem subAt_eq [Sub R] [Mul R] (q : Array R) (shift : Nat) (coeff : R)
    (support : Array Nat) (n : Nat) :
    ∀ t rem, subAt q shift coeff support t n rem =
      (List.range' t n).foldl
        (fun rem t => subtractScaledShiftStep q shift coeff rem (support.getD t 0)) rem := by
  induction n with
  | zero => intro t rem; rfl
  | succ n ih =>
      intro t rem
      rw [subAt, List.range'_succ, List.foldl_cons]
      exact ih _ _

omit [Weigh R] [MonadCharge m] in
/-- `rem - coeff * xˢʰⁱᶠᵗ * q` over the divisor indices in `support` only, running `tick`
between chunks of {name}`tickSpan` of them. -/
def subSparseM [Sub R] [Mul R] (tick : m Unit) (q : Array R) (support : Array Nat)
    (shift : Nat) (coeff : R) (rem : Array R) : m (Array R) :=
  chunksM tick (subAt q shift coeff support) support.size 0 support.size rem

private theorem map_getD_range' (s : Array Nat) :
    (List.range' 0 s.size).map (fun t => s.getD t 0) = s.toList := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h2
    simp [Array.getD, h2]

omit [Zero R] [DecidableEq R] in
private theorem foldl_filter {β : Type} (g : β → Nat → β) (P : Nat → Bool)
    (hg : ∀ acc j, P j = false → g acc j = acc) :
    ∀ (l : List Nat) (acc : β), l.foldl g acc = (l.filter P).foldl g acc := by
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons j l ih =>
      intro acc
      rw [List.filter_cons]
      cases hj : P j
      · rw [List.foldl_cons, hg acc j hj, ih]
        rfl
      · rw [List.foldl_cons, ih]
        rfl

omit [DecidableEq R] [Weigh R] in
/-- An elimination step at a zero coefficient of the divisor changes nothing. -/
private theorem subtractScaledShiftStep_zero [Sub R] [Mul R] [SubMulZeroLaw R] (q : Array R)
    (shift : Nat) (coeff : R) (rem : Array R) (j : Nat)
    (hj : q.getD j (Zero.zero : R) = (Zero.zero : R)) :
    subtractScaledShiftStep q shift coeff rem j = rem := by
  unfold subtractScaledShiftStep
  dsimp only
  rw [hj, SubMulZeroLaw.sub_mul_zero]
  by_cases h : shift + j < rem.size
  · simp [Array.getD, h, Array.setIfInBounds_def]
  · simp [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt h)]

omit [Weigh R] in
private theorem subSparseM_id [Sub R] [Mul R] [SubMulZeroLaw R] (q : Array R)
    (support : Array Nat)
    (hs : support.toList =
      (List.range q.size).filter (fun j => decide (q.getD j (Zero.zero : R) ≠ (Zero.zero : R))))
    (shift : Nat) (coeff : R) (rem : Array R) :
    Id.run (subSparseM (pure ()) q support shift coeff rem) =
      subtractScaledShiftImpl q shift coeff 0 q.size rem := by
  unfold subSparseM
  rw [chunksM_id _ _ (fun j n acc => subAt_eq q shift coeff support n j acc), subAt_eq,
    ← List.foldl_map (f := fun t => support.getD t 0)
      (g := subtractScaledShiftStep q shift coeff), map_getD_range', hs,
    ← foldl_filter _ _ (fun acc j hj =>
      subtractScaledShiftStep_zero q shift coeff acc j (by simpa using hj)),
    subtractScaledShiftImpl_eq_foldl, List.range_eq_range']

/-- The ceiling-tracking long-division loop, running `tick` before each
elimination step and within its degree scan, with `sub shift coeff rem` the step's subtraction
`rem - coeff * xˢʰⁱᶠᵗ * q` ({name}`subDenseM` or {name}`subSparseM`). It charges each step's
limb products: `leadW`, the limbs of the divisor's leading coefficient, times the limbs of the
remainder's top coefficient for the division `scaleLead`, plus the quotient coefficient's limbs
times `qW`, the limbs of the coefficients `sub` visits, for the elimination. A caller whose
`scaleLead` does no big-number work passes `leadW = 0`. A step's charge is seen by the next
tick: the loop's own, within the subtraction, or the caller's after the last step. It also
returns a final ceiling: when the remainder is zero at and above
the seed ceiling, it is zero at and above the final one (`divModLoopM_zero_ge`), so the
remainder is its prefix below it. -/
def divModLoopM [Sub R] [Mul R] (tick : m Unit) (q : Array R) (leadW qW qDegree : Nat)
    (scaleLead : R → R) (sub : Nat → R → Array R → m (Array R)) :
    Nat → Nat → Array R → Array R → m (Array R × Array R × Nat)
  | 0, ceil, quot, rem => pure (quot, rem, ceil)
  | fuel + 1, ceil, quot, rem => do
      tick
      match ← degreeScanM tick rem ceil ceil with
      | none => pure (quot, rem, 0)
      | some rd =>
          if rd < qDegree then
            pure (quot, rem, rd + 1)
          else
            let shift := rd - qDegree
            let top := rem.getD rd (Zero.zero : R)
            let coeff := scaleLead top
            let quot := quot.set! shift coeff
            MonadCharge.charge (leadW * Weigh.weigh top + Weigh.weigh coeff * qW)
            let rem ← sub shift coeff rem
            divModLoopM tick q leadW qW qDegree scaleLead sub fuel
              (Nat.max (rd + 1) (shift + q.size)) quot rem

private theorem divModLoopM_id [Sub R] [Mul R] (q : Array R) (leadW qW qDegree : Nat)
    (scaleLead : R → R) (sub : Nat → R → Array R → Id (Array R))
    (hsub : ∀ shift coeff rem,
      Id.run (sub shift coeff rem) = subtractScaledShiftImpl q shift coeff 0 q.size rem)
    (fuel ceil : Nat) (quot rem : Array R) :
    ((Id.run (divModLoopM (pure ()) q leadW qW qDegree scaleLead sub fuel ceil quot rem)).1,
        (Id.run (divModLoopM (pure ()) q leadW qW qDegree scaleLead sub fuel ceil quot rem)).2.1) =
      divModArrayAuxImplGo q qDegree scaleLead fuel ceil quot rem := by
  induction fuel generalizing ceil quot rem with
  | zero => rfl
  | succ fuel ih =>
      simp only [divModLoopM, divModArrayAuxImplGo, pure_bind, Id.run_bind, degreeScanM_id]
      cases arrayDegreeAux rem ceil with
      | none => rfl
      | some rd =>
          by_cases hrd : rd < qDegree
          · simp [hrd]
          · simp only [hrd, ↓reduceIte, Id.run_bind, hsub]
            exact ih _ _ _

/-- Every remainder coefficient at or above the final ceiling of {name}`divModLoopM` is zero,
provided every coefficient at or above the seed ceiling is. -/
private theorem divModLoopM_zero_ge [Sub R] [Mul R] (q : Array R) (leadW qW qDegree : Nat)
    (scaleLead : R → R) (sub : Nat → R → Array R → Id (Array R))
    (hsub : ∀ shift coeff rem,
      Id.run (sub shift coeff rem) = subtractScaledShiftImpl q shift coeff 0 q.size rem)
    (fuel : Nat) :
    ∀ (ceil : Nat) (quot rem : Array R),
      (∀ i, ceil ≤ i → rem.getD i (Zero.zero : R) = (Zero.zero : R)) →
      ∀ i, (Id.run (divModLoopM (pure ()) q leadW qW qDegree scaleLead sub fuel ceil quot rem)).2.2 ≤ i →
        (Id.run (divModLoopM (pure ()) q leadW qW qDegree scaleLead sub fuel ceil quot rem)).2.1.getD i
          (Zero.zero : R) = (Zero.zero : R) := by
  induction fuel with
  | zero => intro ceil quot rem hzero; exact hzero
  | succ fuel ih =>
      intro ceil quot rem hzero
      have hdeg : arrayDegreeAux rem ceil = arrayDegree? rem :=
        arrayDegreeAux_eq_arrayDegree? hzero
      simp only [divModLoopM, pure_bind, Id.run_bind, degreeScanM_id]
      rw [hdeg]
      cases hd : arrayDegree? rem with
      | none => intro i _; exact arrayDegree?_none_getD_eq_zero hd
      | some rd =>
          dsimp only
          by_cases hlt : rd < qDegree
          · rw [ite_eq_left hlt]
            intro i hi
            exact arrayDegree?_some_above_eq_zero hd (by simp at hi; omega)
          · rw [ite_eq_right hlt]
            simp only [Id.run_bind]
            apply ih
            intro i hi
            rw [hsub]
            have hb1 : rd + 1 ≤ Nat.max (rd + 1) (rd - qDegree + q.size) :=
              Nat.le_max_left _ _
            have hb2 : rd - qDegree + q.size ≤ Nat.max (rd + 1) (rd - qDegree + q.size) :=
              Nat.le_max_right _ _
            rw [subtractScaledShiftImpl_eq rem q (rd - qDegree)
              (scaleLead (rem.getD rd (Zero.zero : R))),
              subtractScaledShift_getD_of_forall_ne rem q (rd - qDegree)
              (scaleLead (rem.getD rd (Zero.zero : R))) i (by intro j hj; omega)]
            exact arrayDegree?_some_above_eq_zero hd (by omega)

omit [DecidableEq R] [Weigh R] in
/-- Every coefficient of an array at or above its size is zero. -/
private theorem getD_size_le (a : Array R) :
    ∀ i, a.size ≤ i → a.getD i (Zero.zero : R) = (Zero.zero : R) := by
  intro i hi
  unfold Array.getD
  exact dite_eq_right (by omega)

/-- The pair of {name}`divModLoopM`'s quotient and remainder prefix, seeded as in
`divModM`, is {name}`divMod` for any subtraction that agrees with
{name}`subtractScaledShiftImpl`. -/
private theorem divMod_of_loop [One R] [Add R] [Sub R] [Mul R] [Div R] (p q : DensePoly R)
    (hlt : ¬p.natDegree < q.natDegree) (hq : ¬q.isZero = true) (leadW qW : Nat)
    (sub : Nat → R → Array R → Id (Array R))
    (hsub : ∀ shift coeff rem,
      Id.run (sub shift coeff rem) = subtractScaledShiftImpl q.toArray shift coeff 0 q.size rem) :
    (fun qr : Array R × Array R × Nat => (ofCoeffs qr.1, ofCoeffs (takeCoeffs qr.2.1 qr.2.2)))
        (Id.run (divModLoopM (pure ()) q.toArray leadW qW (q.size - 1) (fun coeff => coeff / q.leadingCoeff)
          sub p.size p.size (Array.replicate (p.size - (q.size - 1)) (Zero.zero : R))
          p.toArray)) = divMod p q := by
  unfold divMod divModArray
  simp only [hlt, hq, ↓reduceIte, Bool.false_eq_true]
  rw [divModArrayAux_eq_impl]
  have h := divModLoopM_id q.toArray leadW qW (q.size - 1) (fun coeff => coeff / q.leadingCoeff) sub hsub
    p.size p.size (Array.replicate (p.size - (q.size - 1)) (Zero.zero : R)) p.toArray
  have hz := divModLoopM_zero_ge q.toArray leadW qW (q.size - 1) (fun coeff => coeff / q.leadingCoeff)
    sub hsub p.size p.size (Array.replicate (p.size - (q.size - 1)) (Zero.zero : R)) p.toArray
    (getD_size_le p.toArray)
  generalize Id.run (divModLoopM (pure ()) q.toArray leadW qW (q.size - 1)
    (fun coeff => coeff / q.leadingCoeff) sub p.size p.size
    (Array.replicate (p.size - (q.size - 1)) (Zero.zero : R)) p.toArray) = r at h hz ⊢
  rw [ofCoeffs_takeCoeffs hz]
  unfold divModArrayAuxImpl
  exact congrArg (fun x : Array R × Array R => (ofCoeffs x.1, ofCoeffs x.2)) h

/-- `divMod p q`, running `tick` before each elimination step and between chunks of
{name}`tickSpan` indices within its subtraction and its degree scan. The remainder is the
prefix of the working array below the loop's final ceiling, so the zeros above it are not
scanned again. -/
@[expose] def divModM [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit)
    (p q : DensePoly R) : m (DensePoly R × DensePoly R) :=
  if p.natDegree < q.natDegree then
    pure (0, p)
  else if q.isZero then
    pure (0, p)
  else do
    let qLead := q.leadingCoeff
    let qDegree := q.size - 1
    let quot := Array.replicate (p.size - qDegree) (Zero.zero : R)
    let qW := q.toArray.foldl (fun s a => s + Weigh.weigh a) 0
    let qr ← divModLoopM tick q.toArray (Weigh.weigh qLead) qW qDegree
      (fun coeff => coeff / qLead) (subDenseM tick q.toArray) p.size p.size quot p.toArray
    pure (ofCoeffs qr.1, ofCoeffs (takeCoeffs qr.2.1 qr.2.2))

theorem divModM_id [One R] [Add R] [Sub R] [Mul R] [Div R] (p q : DensePoly R) :
    Id.run (divModM (pure ()) p q) = divMod p q := by
  unfold divModM
  by_cases hlt : p.natDegree < q.natDegree
  · unfold divMod divModArray
    simp [hlt]
  · by_cases hq : q.isZero
    · unfold divMod divModArray
      simp [hlt, hq]
    · simp only [hlt, hq, ↓reduceIte, Bool.false_eq_true]
      exact divMod_of_loop p q hlt hq _ _ _ (subDenseM_id q.toArray)

/-- {name}`divModM` with the elimination steps subtracting at the nonzero coefficients of the
divisor only, when fewer than half of its coefficients are nonzero; finding them is one more
pass over the divisor, in chunks of {name}`tickSpan`. A step by a divisor with `k` nonzero
coefficients is then `k` subtractions. -/
@[expose] def divModSparseM [One R] [Add R] [Sub R] [Mul R] [Div R] [SubMulZeroLaw R]
    (tick : m Unit) (p q : DensePoly R) : m (DensePoly R × DensePoly R) :=
  if p.natDegree < q.natDegree then
    pure (0, p)
  else if q.isZero then
    pure (0, p)
  else do
    let support ← supportM tick q.toArray
    let sub := if 2 * support.size < q.size then subSparseM tick q.toArray support
      else subDenseM tick q.toArray
    let qW := if 2 * support.size < q.size then
        support.foldl (fun s j => s + Weigh.weigh (q.toArray.getD j (Zero.zero : R))) 0
      else q.toArray.foldl (fun s a => s + Weigh.weigh a) 0
    let qLead := q.leadingCoeff
    let qDegree := q.size - 1
    let quot := Array.replicate (p.size - qDegree) (Zero.zero : R)
    let qr ← divModLoopM tick q.toArray (Weigh.weigh qLead) qW qDegree
      (fun coeff => coeff / qLead) sub p.size p.size quot p.toArray
    pure (ofCoeffs qr.1, ofCoeffs (takeCoeffs qr.2.1 qr.2.2))

theorem divModSparseM_id [One R] [Add R] [Sub R] [Mul R] [Div R] [SubMulZeroLaw R]
    (p q : DensePoly R) : Id.run (divModSparseM (pure ()) p q) = divMod p q := by
  unfold divModSparseM
  by_cases hlt : p.natDegree < q.natDegree
  · unfold divMod divModArray
    simp [hlt]
  · by_cases hq : q.isZero
    · unfold divMod divModArray
      simp [hlt, hq]
    · simp only [hlt, hq, ↓reduceIte, Bool.false_eq_true]
      refine divMod_of_loop p q hlt hq _ _ _ ?_
      intro shift coeff rem
      split
      · exact subSparseM_id q.toArray _ (supportM_id q.toArray) shift coeff rem
      · exact subDenseM_id q.toArray shift coeff rem

/-- The remainder-only long-division loop, running `tick` before each elimination step and
within its degree scan and subtraction `sub`, returning the remainder with its final ceiling
as `divModLoopM` does. -/
def modLoopM [Sub R] [Mul R] (tick : m Unit) (q : Array R) (leadW qW qDegree : Nat)
    (scaleLead : R → R) (sub : Nat → R → Array R → m (Array R)) :
    Nat → Nat → Array R → m (Array R × Nat)
  | 0, ceil, rem => pure (rem, ceil)
  | fuel + 1, ceil, rem => do
      tick
      match ← degreeScanM tick rem ceil ceil with
      | none => pure (rem, 0)
      | some rd =>
          if rd < qDegree then
            pure (rem, rd + 1)
          else
            let shift := rd - qDegree
            let top := rem.getD rd (Zero.zero : R)
            let coeff := scaleLead top
            MonadCharge.charge (leadW * Weigh.weigh top + Weigh.weigh coeff * qW)
            let rem ← sub shift coeff rem
            modLoopM tick q leadW qW qDegree scaleLead sub fuel (Nat.max (rd + 1) (shift + q.size)) rem

/-- At `Id`, {name}`modLoopM` is the remainder and ceiling of {name}`divModLoopM`, whatever
the quotient seed. -/
private theorem modLoopM_eq [Sub R] [Mul R] (q : Array R) (leadW qW qDegree : Nat)
    (scaleLead : R → R) (sub : Nat → R → Array R → Id (Array R)) (fuel ceil : Nat)
    (quot rem : Array R) :
    Id.run (modLoopM (pure ()) q leadW qW qDegree scaleLead sub fuel ceil rem) =
      (Id.run (divModLoopM (pure ()) q leadW qW qDegree scaleLead sub fuel ceil quot rem)).2 := by
  induction fuel generalizing ceil quot rem with
  | zero => rfl
  | succ fuel ih =>
      simp only [modLoopM, divModLoopM, pure_bind, Id.run_bind, degreeScanM_id]
      cases arrayDegreeAux rem ceil with
      | none => rfl
      | some rd =>
          by_cases hrd : rd < qDegree
          · simp [hrd]
          · simp only [hrd, ↓reduceIte, Id.run_bind]
            exact ih _ _ _

/-- The prefix of {name}`modLoopM`'s remainder below its final ceiling, seeded at the
dividend's size, is the remainder of the pure remainder-only loop. -/
private theorem ofCoeffs_modLoopM [Sub R] [Mul R] (q : Array R) (leadW qW qDegree : Nat)
    (scaleLead : R → R) (sub : Nat → R → Array R → Id (Array R))
    (hsub : ∀ shift coeff rem,
      Id.run (sub shift coeff rem) = subtractScaledShiftImpl q shift coeff 0 q.size rem)
    (fuel : Nat) (rem : Array R) :
    ofCoeffs (takeCoeffs
        (Id.run (modLoopM (pure ()) q leadW qW qDegree scaleLead sub fuel rem.size rem)).1
        (Id.run (modLoopM (pure ()) q leadW qW qDegree scaleLead sub fuel rem.size rem)).2) =
      ofCoeffs (modArrayAuxImplGo q qDegree scaleLead fuel rem.size rem) := by
  rw [modLoopM_eq q leadW qW qDegree scaleLead sub fuel rem.size #[] rem,
    ofCoeffs_takeCoeffs (divModLoopM_zero_ge q leadW qW qDegree scaleLead sub hsub fuel rem.size #[] rem
      (getD_size_le rem)),
    modArrayAuxImplGo_eq_divModArrayAuxImplGo_snd q qDegree scaleLead fuel rem.size #[] rem,
    ← divModLoopM_id q leadW qW qDegree scaleLead sub hsub]

/-- `p % q` without the quotient, running `tick` before each elimination step and between
chunks of {name}`tickSpan` indices within it; the remainder is the prefix below the loop's
final ceiling, as in `divModM`. -/
@[expose] def modM [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit)
    (p q : DensePoly R) : m (DensePoly R) :=
  if p.natDegree < q.natDegree then
    pure p
  else if q.isZero then
    pure p
  else do
    let qLead := q.leadingCoeff
    let qW := q.toArray.foldl (fun s a => s + Weigh.weigh a) 0
    let r ← modLoopM tick q.toArray (Weigh.weigh qLead) qW (q.size - 1) (fun coeff => coeff / qLead)
      (subDenseM tick q.toArray) p.size p.size p.toArray
    pure (ofCoeffs (takeCoeffs r.1 r.2))

theorem modM_id [One R] [Add R] [Sub R] [Mul R] [Div R] (p q : DensePoly R) :
    Id.run (modM (pure ()) p q) = mod p q := by
  rw [← modImpl_eq_mod]
  unfold modM modImpl modArray modArrayAuxImpl
  by_cases hlt : p.natDegree < q.natDegree
  · simp [hlt]
  · by_cases hq : q.isZero
    · simp [hlt, hq]
    · simp only [hlt, hq, ↓reduceIte, Bool.false_eq_true]
      exact ofCoeffs_modLoopM q.toArray _ _ (q.size - 1) (fun coeff => coeff / q.leadingCoeff)
        _ (subDenseM_id q.toArray) p.size p.toArray

/-- `modByMonic p q hq` without the quotient, running `tick` before each elimination step
and between chunks of {name}`tickSpan` indices within it, and charging its elimination products
(the quotient coefficient is the remainder's top coefficient, so there is no division to
charge); the remainder is the prefix below the loop's final ceiling. -/
@[expose] def modByMonicM [One R] [Add R] [Sub R] [Mul R] (tick : m Unit)
    (p q : DensePoly R) (_hq : Monic q) : m (DensePoly R) :=
  if q.isZero then
    pure p
  else do
    let qW := q.toArray.foldl (fun s a => s + Weigh.weigh a) 0
    let r ← modLoopM tick q.toArray 0 qW (q.size - 1) id (subDenseM tick q.toArray) p.size p.size
      p.toArray
    pure (ofCoeffs (takeCoeffs r.1 r.2))

/-- With the trivial tick in `Id`, `modByMonicM` is `modByMonic`. -/
theorem modByMonicM_id [One R] [Add R] [Sub R] [Mul R] (p q : DensePoly R)
    (hq : Monic q) : Id.run (modByMonicM (pure ()) p q hq) = modByMonic p q hq := by
  unfold modByMonic divModMonic
  rw [← modArray_eq_divModArray_snd]
  unfold modByMonicM modArray modArrayAuxImpl
  by_cases hz : q.isZero
  · simp [hz]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact ofCoeffs_modLoopM q.toArray _ _ (q.size - 1) id _ (subDenseM_id q.toArray) p.size
      p.toArray

/-- The Euclidean gcd loop, running `tick` before each step, including the
step that finds a zero remainder, and in each division. -/
@[expose] def gcdAuxM [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit) :
    DensePoly R → DensePoly R → Nat → m (DensePoly R)
  | r₀, _, 0 => pure r₀
  | r₀, r₁, fuel + 1 => do
      tick
      if r₁.isZero then
        pure r₀
      else
        let r ← modM tick r₀ r₁
        gcdAuxM tick r₁ r fuel

private theorem gcdAuxM_id [One R] [Add R] [Sub R] [Mul R] [Div R]
    (r₀ r₁ : DensePoly R) (fuel : Nat) :
    Id.run (gcdAuxM (pure ()) r₀ r₁ fuel) = gcdAux r₀ r₁ fuel := by
  rw [gcdAux_eq_impl]
  induction fuel generalizing r₀ r₁ with
  | zero => rfl
  | succ fuel ih =>
      by_cases hzero : r₁.isZero
      · simp [gcdAuxM, gcdAuxImpl, hzero]
      · simp only [gcdAuxM, gcdAuxImpl, hzero, Bool.false_eq_true, ↓reduceIte]
        rw [modImpl_eq_mod, ← modM_id r₀ r₁, ← ih]
        rfl

/-- `gcd p q`, running `tick` before each Euclidean step and each elimination
step. -/
@[expose] def gcdM [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit)
    (p q : DensePoly R) : m (DensePoly R) :=
  gcdAuxM tick p q (p.size + q.size + 1)

theorem gcdM_id [One R] [Add R] [Sub R] [Mul R] [Div R] (p q : DensePoly R) :
    Id.run (gcdM (pure ()) p q) = gcd p q :=
  gcdAuxM_id p q _

/-- The extended Euclidean loop, running `tick` before each step and in each
division and product. The tick at the step that finds a zero remainder, or at exhausted
fuel, follows the last pair of Bézout products. -/
@[expose] def xgcdAuxM [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit) :
    DensePoly R → DensePoly R → DensePoly R → DensePoly R → DensePoly R → DensePoly R →
      Nat → m (XGCDResult R)
  | r₀, s₀, t₀, _, _, _, 0 => do
      tick
      pure { gcd := r₀, left := s₀, right := t₀ }
  | r₀, s₀, t₀, r₁, s₁, t₁, fuel + 1 => do
      tick
      if r₁.isZero then
        pure { gcd := r₀, left := s₀, right := t₀ }
      else
        let qr ← divModM tick r₀ r₁
        let qs ← mulM tick qr.1 s₁
        let qt ← mulM tick qr.1 t₁
        xgcdAuxM tick r₁ s₁ t₁ qr.2 (s₀ - qs) (t₀ - qt) fuel

private theorem xgcdAuxM_id [One R] [Add R] [Sub R] [Mul R] [Div R]
    (r₀ s₀ t₀ r₁ s₁ t₁ : DensePoly R) (fuel : Nat) :
    Id.run (xgcdAuxM (pure ()) r₀ s₀ t₀ r₁ s₁ t₁ fuel) =
      xgcdAux r₀ s₀ t₀ r₁ s₁ t₁ fuel := by
  induction fuel generalizing r₀ s₀ t₀ r₁ s₁ t₁ with
  | zero => rfl
  | succ fuel ih =>
      by_cases hzero : r₁.isZero
      · simp [xgcdAuxM, xgcdAux, hzero]
      · simp only [xgcdAuxM, xgcdAux, hzero, Bool.false_eq_true, ↓reduceIte]
        rw [← divModM_id r₀ r₁, ← ih, ← mulM_id, ← mulM_id]
        rfl

/-- `xgcd p q`, running `tick` before each Euclidean step and each elimination step, and
between chunks of {name}`tickSpan` indices within a step or a row of a Bézout product. -/
@[expose] def xgcdM [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit)
    (p q : DensePoly R) : m (XGCDResult R) :=
  xgcdAuxM tick p 1 0 q 0 1 (p.size + q.size + 1)

theorem xgcdM_id [One R] [Add R] [Sub R] [Mul R] [Div R] (p q : DensePoly R) :
    Id.run (xgcdM (pure ()) p q) = xgcd p q :=
  xgcdAuxM_id p 1 0 q 0 1 _

/-- {name}`xgcdAuxM` with its divisions through {name}`divModSparseM`. -/
@[expose] def xgcdAuxSparseM [One R] [Add R] [Sub R] [Mul R] [Div R] [SubMulZeroLaw R]
    (tick : m Unit) :
    DensePoly R → DensePoly R → DensePoly R → DensePoly R → DensePoly R → DensePoly R →
      Nat → m (XGCDResult R)
  | r₀, s₀, t₀, _, _, _, 0 => do
      tick
      pure { gcd := r₀, left := s₀, right := t₀ }
  | r₀, s₀, t₀, r₁, s₁, t₁, fuel + 1 => do
      tick
      if r₁.isZero then
        pure { gcd := r₀, left := s₀, right := t₀ }
      else
        let qr ← divModSparseM tick r₀ r₁
        let qs ← mulM tick qr.1 s₁
        let qt ← mulM tick qr.1 t₁
        xgcdAuxSparseM tick r₁ s₁ t₁ qr.2 (s₀ - qs) (t₀ - qt) fuel

private theorem xgcdAuxSparseM_id [One R] [Add R] [Sub R] [Mul R] [Div R] [SubMulZeroLaw R]
    (r₀ s₀ t₀ r₁ s₁ t₁ : DensePoly R) (fuel : Nat) :
    Id.run (xgcdAuxSparseM (pure ()) r₀ s₀ t₀ r₁ s₁ t₁ fuel) =
      xgcdAux r₀ s₀ t₀ r₁ s₁ t₁ fuel := by
  induction fuel generalizing r₀ s₀ t₀ r₁ s₁ t₁ with
  | zero => rfl
  | succ fuel ih =>
      by_cases hzero : r₁.isZero
      · simp [xgcdAuxSparseM, xgcdAux, hzero]
      · simp only [xgcdAuxSparseM, xgcdAux, hzero, Bool.false_eq_true, ↓reduceIte]
        rw [← divModSparseM_id r₀ r₁, ← ih, ← mulM_id, ← mulM_id]
        rfl

/-- {name}`xgcdM` with its divisions subtracting at the nonzero coefficients of a sparse
divisor only ({name}`divModSparseM`), which needs {name}`SubMulZeroLaw`. -/
@[expose] def xgcdSparseM [One R] [Add R] [Sub R] [Mul R] [Div R] [SubMulZeroLaw R]
    (tick : m Unit) (p q : DensePoly R) : m (XGCDResult R) :=
  xgcdAuxSparseM tick p 1 0 q 0 1 (p.size + q.size + 1)

theorem xgcdSparseM_id [One R] [Add R] [Sub R] [Mul R] [Div R] [SubMulZeroLaw R]
    (p q : DensePoly R) : Id.run (xgcdSparseM (pure ()) p q) = xgcd p q :=
  xgcdAuxSparseM_id p 1 0 q 0 1 _

/-! # Ticked computations carrying their values

A `fooTicked` runs `tick` like `fooM` but returns its result together with a proof that
it is the pure `foo`, in any monad. A caller that builds a structure with proof fields
from the result, such as a polynomial known to be square-free, can then use it. -/

/-- `a`, returned after `tick`. A step that computes from the returned value depends on the
bind after the tick, so the compiler cannot evaluate it before the tick. -/
@[expose] def tickThen {α : Type} (tick : m Unit) (a : α) : m {x // x = a} := do
  tick
  pure ⟨a, rfl⟩

/-- The Euclidean gcd loop `gcdAux`, running `tick` before each Euclidean step. Each step
is one remainder-only division (`modImpl`). -/
@[expose] def gcdAuxTicked [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit) :
    (r₀ r₁ : DensePoly R) → (fuel : Nat) → m {g // g = gcdAux r₀ r₁ fuel}
  | r₀, _, 0 => pure ⟨r₀, rfl⟩
  | r₀, r₁, fuel + 1 => do
      let ⟨s, hs⟩ ← tickThen tick r₁
      if hr : s.isZero then
        pure ⟨r₀, by subst hs; simp [gcdAux, hr]⟩
      else
        have e : gcdAux s (modImpl r₀ s) fuel = gcdAux r₀ r₁ (fuel + 1) := by
          subst hs; rw [gcdAux]; simp [hr, modImpl_eq_mod, mod]
        e ▸ gcdAuxTicked tick s (modImpl r₀ s) fuel

/-- `gcd p q`, running `tick` before each Euclidean step. -/
@[expose] def gcdTicked [One R] [Add R] [Sub R] [Mul R] [Div R] (tick : m Unit)
    (p q : DensePoly R) : m {g // g = gcd p q} :=
  gcdAuxTicked tick p q (p.size + q.size + 1)

end DensePoly

end Hex
