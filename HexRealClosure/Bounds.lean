/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexSturm.Basic

public section

/-!
# Finite Cauchy bound search

The strict coefficient test needs no coefficient division. The search tries
exactly the prescribed finite dyadic candidates, then one coefficient-height
candidate, and may return no bound. Root isolation must then complete on the
whole line by sign determination.
-/

namespace Hex.RealClosure.Bounds

variable {E : Type u} [Zero E] [DecidableEq E] [One E] [Neg E]
variable [Sub E] [Mul E] [NatCast E]

/-- Absolute value using the predecessor's total sign operation. -/
@[expose] def abs (sign : E → Int) (a : E) : E :=
  if sign a < 0 then -a else a

/-- The strict Cauchy test `B > 1` and
`|aᵢ| < (B - 1) * |aₙ|` for every coefficient below the leading term. -/
@[expose] def check (sign : E → Int) (p : DensePoly E) (bound : E) : Bool :=
  !p.isZero && (0 < sign (bound - 1)) &&
    (let limit := (bound - 1) * abs sign p.leadingCoeff
     (List.range p.natDegree).all fun i => 0 < sign (limit - abs sign (p.coeff i)))

/-- A finite bound accepted for this exact stored polynomial and sign operation.
Its mathematical root bound is established in the companion. -/
structure Bound (sign : E → Int) (p : DensePoly E) where
  private mk ::
  /-- The candidate bound. -/
  value : E
  /-- `value` passes the Cauchy test `check`. -/
  accepted : check sign p value = true

namespace Bound

/-- Test one dyadic candidate without discarding its checked provenance. -/
def candidate? (sign : E → Int) (p : DensePoly E) (exponent : Nat) :
    Option (Bound sign p) :=
  let bound : E := (2 ^ exponent : Nat)
  if h : check sign p bound = true then some ⟨bound, h⟩ else none

end Bound

/-- The coefficient-height candidate `2 + Σ_{i<n} |aᵢ|`. Division-free, it
passes the strict test whenever `|aₙ| ≥ 1`, as for monic and integer
polynomials, since then `(B - 1)·|aₙ| ≥ 1 + Σ_{i<n} |aᵢ| > |aᵢ|`. -/
@[expose] def height [Add E] (sign : E → Int) (p : DensePoly E) : E :=
  ((List.range p.natDegree).map fun i => abs sign (p.coeff i)).foldl (· + ·) ((2 : Nat) : E)

namespace Bound

/-- Test the coefficient-height candidate without discarding its provenance. -/
def height? [Add E] (sign : E → Int) (p : DensePoly E) : Option (Bound sign p) :=
  let bound := height sign p
  if h : check sign p bound = true then some ⟨bound, h⟩ else none

end Bound

/-- Finite policy: exponents `1, …, 2 * (degree p + 1)`, in that order, then
the coefficient-height candidate. Coefficient absolute values are shared
across candidates. Failure requests whole-line BKR completion; it does not
mean there are no roots. -/
def find? [Add E] (sign : E → Int) (p : DensePoly E) : Option (Bound sign p) :=
  let leading := abs sign p.leadingCoeff
  let coefficients := (List.range p.natDegree).map fun i => abs sign (p.coeff i)
  let test (bound : E) : Bool := !p.isZero && (0 < sign (bound - 1)) &&
    coefficients.all (fun a => 0 < sign ((bound - 1) * leading - a))
  have tested (bound : E) (h : test bound = true) : check sign p bound = true := by
    dsimp only [test, leading, coefficients] at h
    simpa only [check, List.all_map, Function.comp_def] using h
  match (List.range (2 * (p.natDegree + 1))).findSome? fun i =>
      let bound : E := (2 ^ (i + 1) : Nat)
      if h : test bound = true then some ⟨bound, tested bound h⟩ else none with
  | some bound => some bound
  | none =>
    let bound := coefficients.foldl (· + ·) ((2 : Nat) : E)
    if h : test bound = true then some ⟨bound, tested bound h⟩ else none

/-- Sharing coefficient absolute values changes no candidate or check result. -/
theorem find?_eq [Add E] (sign : E → Int) (p : DensePoly E) :
    find? sign p = ((List.range (2 * (p.natDegree + 1))).findSome?
      (fun i => Bound.candidate? sign p (i + 1))).or (Bound.height? sign p) := by
  unfold find?
  dsimp only
  split
  · rename_i bound found
    have found' : (List.range (2 * (p.natDegree + 1))).findSome?
        (fun i => Bound.candidate? sign p (i + 1)) = some bound := by
      simp only [Bound.candidate?, check, List.all_map, Function.comp_def] at found ⊢
      exact found
    rw [found', Option.some_or]
  · rename_i found
    have found' : (List.range (2 * (p.natDegree + 1))).findSome?
        (fun i => Bound.candidate? sign p (i + 1)) = none := by
      simp only [Bound.candidate?, check, List.all_map, Function.comp_def] at found ⊢
      exact found
    rw [found', Option.none_or]
    simp only [Bound.height?, height, check, List.all_map, Function.comp_def]
    rfl

omit [NatCast E] in
/-- The coefficient test never accepts a zero polynomial. -/
theorem check_nonzero {sign : E → Int} {p : DensePoly E} {bound : E}
    (checked : check sign p bound = true) : p ≠ 0 := by
  intro h
  subst p
  have hz : (0 : DensePoly E).isZero = true :=
    (DensePoly.isZero_eq_true_iff _).mpr DensePoly.size_zero
  simp only [check, hz, Bool.not_true, Bool.false_and, Bool.false_eq_true] at checked

/-- The successful candidate retains the literal tested value. -/
theorem Bound.candidate?_value {sign : E → Int} {p : DensePoly E} {exponent : Nat}
    {bound : Bound sign p} (h : candidate? sign p exponent = some bound) :
    bound.value = ((2 ^ exponent : Nat) : E) := by
  unfold candidate? at h
  dsimp only at h
  split at h
  · cases Option.some.inj h
    rfl
  · cases h

/-- The height candidate retains the literal tested value. -/
theorem Bound.height?_value [Add E] {sign : E → Int} {p : DensePoly E} {bound : Bound sign p}
    (h : height? sign p = some bound) : bound.value = height sign p := by
  unfold height? at h
  dsimp only at h
  split at h
  · cases Option.some.inj h
    rfl
  · cases h

/-- Every successful search result is a prescribed dyadic candidate or the
coefficient-height candidate. -/
theorem find?_exponent [Add E] {sign : E → Int} {p : DensePoly E} {bound : Bound sign p}
    (h : find? sign p = some bound) :
    (∃ exponent, 1 ≤ exponent ∧ exponent ≤ 2 * (p.natDegree + 1) ∧
      bound.value = ((2 ^ exponent : Nat) : E)) ∨ bound.value = height sign p := by
  rw [find?_eq] at h
  cases hd : (List.range (2 * (p.natDegree + 1))).findSome?
      (fun i => Bound.candidate? sign p (i + 1)) with
  | some found =>
    rw [hd, Option.some_or] at h
    cases h
    obtain ⟨i, hi, hc⟩ := List.exists_of_findSome?_eq_some hd
    have hi' := List.mem_range.mp hi
    exact .inl ⟨i + 1, by omega, by omega, Bound.candidate?_value hc⟩
  | none =>
    rw [hd, Option.none_or] at h
    exact .inr (Bound.height?_value h)

/-- Candidate failure means that exact coefficient test failed. -/
theorem Bound.candidate?_none (sign : E → Int) (p : DensePoly E) (exponent : Nat) :
    candidate? sign p exponent = none ↔
      check sign p ((2 ^ exponent : Nat) : E) = false := by
  unfold candidate?
  dsimp only
  split <;> simp_all

/-- Height-candidate failure means that exact coefficient test failed. -/
theorem Bound.height?_none [Add E] (sign : E → Int) (p : DensePoly E) :
    height? sign p = none ↔ check sign p (height sign p) = false := by
  unfold height?
  dsimp only
  split <;> simp_all

/-- Search failure rejects all the finite candidates, without claiming that
the polynomial has no roots or that no larger bound could work. -/
theorem find?_none [Add E] (sign : E → Int) (p : DensePoly E) :
    find? sign p = none ↔ (∀ i < 2 * (p.natDegree + 1),
      check sign p ((2 ^ (i + 1) : Nat) : E) = false) ∧
        check sign p (height sign p) = false := by
  simp only [find?_eq, Option.or_eq_none_iff, List.findSome?_eq_none_iff, List.mem_range,
    Bound.candidate?_none, Bound.height?_none]

end Hex.RealClosure.Bounds
