/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexReflect.Convert
public import HexMvPoly.Kernel

@[expose] public section

/-!
Kernel replay of reflected ring syntax with integer coefficients.

`ringList k e` evaluates reflected commutative-ring syntax over `k` variables
directly in the canonical term-list arithmetic of `Hex.MvPoly.Kernel`: numerals
and casts become constants, a variable becomes its unit monomial, and sums,
differences, products and negations use the list operations, and a literal
power scales the exponents of a coefficient-one monomial base in one step and
otherwise squares and multiplies on the bits of the exponent.
A certificate producer supplies the expanded term list it computed; the kernel
reduces `ringList` on the same concrete syntax and compares the two lists, with
no conversion through reference polynomial trees.

Every replayed list is `Canonical k`. The interpretation theorem for
`ringList` is in `HexReflectTheory.Kernel`; it assumes every variable index of
the syntax is below `k`, since an out-of-range variable replays to the
all-zero exponent. Positive-characteristic replay is
in `HexReflect.KernelResidue`.
-/

namespace Hex.Reflect.Kernel

open Hex.MvPoly.Kernel

/-- The exponent list of an independent atom. An out-of-range index gives
all zeros; the interpretation theorem requires the reflected variable bound. -/
def unitExp : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, 0 => 1 :: zeroExp k
  | k + 1, i + 1 => 0 :: unitExp k i

/-- An integer constant in canonical list form. -/
def constant (k : Nat) (z : Int) : PolyList Int := smul z (one k)

/-- A single independent atom in canonical list form. -/
def atom (k i : Nat) : PolyList Int := [(unitExp k i, 1)]

/-- Exponentiation by squaring on the binary digits of `n`. The first
argument is fuel for structural recursion: each step halves `n`, so
`powBySq k p n n` recurses once per bit of `n`. -/
def powBySq (k : Nat) (p : PolyList Int) : Nat → Nat → PolyList Int
  | 0, _ => one k
  | fuel + 1, n =>
    if n == 0 then one k else
      let h := powBySq k p fuel (n / 2)
      if n % 2 == 0 then mul h h else mul (mul h h) p

/-- Polynomial exponentiation. A monomial with coefficient one, such as a
variable, has its exponent list scaled in one step; any other base is
powered by squaring. A zero exponent gives the identity without evaluating
the base. -/
def power (k : Nat) (p : PolyList Int) (n : Nat) : PolyList Int :=
  if n == 0 then one k else
  match p with
  | [(e, c)] => if c == 1 then [(e.map (· * n), 1)] else powBySq k p n n
  | p => powBySq k p n n

/-- Replay a reflected ring expression using only canonical term lists.
The producer independently supplies the final list and the kernel compares
it with this list computation, without converting reference polynomial trees. -/
def ringList (k : Nat) : RingExpr → PolyList Int
  | .num z | .intCast z => constant k z
  | .natCast z => constant k (Int.ofNat z)
  | .var i => atom k i
  | .add a b => add (ringList k a) (ringList k b)
  | .sub a b => sub (ringList k a) (ringList k b)
  | .mul a b => mul (ringList k a) (ringList k b)
  | .neg a => neg (ringList k a)
  | .pow a n => power k (ringList k a) n

/-- The exponent list of an atom has one entry per variable. -/
theorem length_unitExp (k i : Nat) : (unitExp k i).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => cases i <;> simp [unitExp, length_zeroExp, ih]

/-- A replayed constant is canonical. -/
theorem canonical_constant (k : Nat) (z : Int) : Canonical k (constant k z) :=
  smul_canonical z (one_canonical k)

/-- A replayed atom is canonical. -/
theorem canonical_atom (k i : Nat) : Canonical k (atom k i) := by
  simp [atom, Canonical, length_unitExp]

/-- Exponentiation by squaring preserves canonical form. -/
theorem canonical_powBySq (k : Nat) (p : PolyList Int) (fuel n : Nat) (hp : Canonical k p) :
    Canonical k (powBySq k p fuel n) := by
  induction fuel generalizing n with
  | zero => exact one_canonical k
  | succ fuel ih =>
    simp only [powBySq]
    split
    · exact one_canonical k
    · split
      · exact mul_canonical (ih _) (ih _)
      · exact mul_canonical (mul_canonical (ih _) (ih _)) hp

/-- Polynomial exponentiation preserves canonical form. -/
theorem canonical_power (k : Nat) (p : PolyList Int) (n : Nat) (hp : Canonical k p) :
    Canonical k (power k p n) := by
  unfold power
  split
  · exact one_canonical k
  split
  · split
    · obtain ⟨hlen, -, -⟩ := hp
      simp only [Canonical, List.mem_singleton, forall_eq, List.length_map,
        List.pairwise_singleton, ne_eq, Int.one_ne_zero, not_false_eq_true, and_true]
      exact hlen _ (List.mem_singleton_self _)
    · exact canonical_powBySq k _ n n hp
  · exact canonical_powBySq k _ n n hp

/-- Every replayed ring expression is canonical. -/
theorem canonical_ringList (k : Nat) (e : RingExpr) : Canonical k (ringList k e) := by
  induction e with
  | num z | intCast z => exact canonical_constant k z
  | natCast z => exact canonical_constant k (Int.ofNat z)
  | var i => exact canonical_atom k i
  | add a b ha hb => exact add_canonical ha hb
  | sub a b ha hb => exact sub_canonical ha hb
  | mul a b ha hb => exact mul_canonical ha hb
  | neg a ha => exact neg_canonical ha
  | pow a n ha => exact canonical_power k _ n ha

end Hex.Reflect.Kernel
