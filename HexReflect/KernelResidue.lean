/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexReflect.Kernel
public import HexMvPoly.KernelResidue

@[expose] public section

/-!
Kernel replay of reflected ring syntax with coefficients modulo `p`.

`ringListMod p k e` is the residue form of `ringList`: it evaluates reflected
syntax over `k` variables in the natural-residue term-list arithmetic of
`HexMvPoly.KernelResidue`, reducing every coefficient modulo `p` and never
reducing exponents. Negative integer constants are negated residues, and in
the trivial ring (`p ≤ 1`) a variable replays to the zero polynomial.
Positive-characteristic certificates compare a producer's residue term list
with this replay by kernel reduction.

Every replayed list is `CanonicalMod p k`. The interpretation theorem is in
`HexReflectTheory.KernelResidue`; it assumes `1 < p` and every variable index
of the syntax below `k`.
-/

namespace Hex.Reflect.Kernel

open Hex.MvPoly.Kernel

/-- Integer constants replay through the shared natural-residue operations. -/
def constantMod (p k : Nat) : Int → PolyList Nat
  | .ofNat n => smulMod p n (oneMod p k)
  | .negSucc n => negMod p (smulMod p (n + 1) (oneMod p k))

/-- A formal variable, including the trivial residue ring. -/
def atomMod (p k i : Nat) : PolyList Nat :=
  if Nat.blt 1 p then [(unitExp k i, 1)] else []

/-- Residue exponentiation by squaring, with the fuel convention of
`powBySq`. -/
def powBySqMod (p k : Nat) (a : PolyList Nat) : Nat → Nat → PolyList Nat
  | 0, _ => oneMod p k
  | fuel + 1, n =>
    if n == 0 then oneMod p k else
      let h := powBySqMod p k a fuel (n / 2)
      if n % 2 == 0 then mulMod p h h else mulMod p (mulMod p h h) a

/-- Residue exponentiation. A monomial with coefficient one has its exponent
list scaled in one step; any other base is powered by squaring. A zero
exponent gives the identity without evaluating the base. -/
def powerMod (p k : Nat) (a : PolyList Nat) (n : Nat) : PolyList Nat :=
  if n == 0 then oneMod p k else
  match a with
  | [(e, c)] => if c == 1 then [(e.map (· * n), 1)] else powBySqMod p k a n n
  | a => powBySqMod p k a n n

/-- Replay ring syntax with natural residues; exponents are never reduced. -/
def ringListMod (p k : Nat) : RingExpr → PolyList Nat
  | .num z | .intCast z => constantMod p k z
  | .natCast z => constantMod p k (Int.ofNat z)
  | .var i => atomMod p k i
  | .add a b => addMod p (ringListMod p k a) (ringListMod p k b)
  | .sub a b => subMod p (ringListMod p k a) (ringListMod p k b)
  | .mul a b => mulMod p (ringListMod p k a) (ringListMod p k b)
  | .neg a => negMod p (ringListMod p k a)
  | .pow a n => powerMod p k (ringListMod p k a) n

/-- A replayed residue constant is canonical modulo `p`. -/
theorem canonical_constantMod (p k : Nat) (z : Int) : CanonicalMod p k (constantMod p k z) := by
  cases z with
  | ofNat n => exact smulMod_canonical p n (oneMod_canonical p k)
  | negSucc n => exact negMod_canonical p (smulMod_canonical p (n + 1) (oneMod_canonical p k))

/-- A replayed residue atom is canonical modulo `p`. -/
theorem canonical_atomMod (p k i : Nat) : CanonicalMod p k (atomMod p k i) := by
  unfold atomMod
  split <;> simp_all [CanonicalMod, Canonical, length_unitExp, Nat.blt_eq]

/-- Residue exponentiation by squaring preserves canonical form modulo `p`. -/
theorem canonical_powBySqMod (p k : Nat) (a : PolyList Nat) (fuel n : Nat)
    (ha : CanonicalMod p k a) : CanonicalMod p k (powBySqMod p k a fuel n) := by
  induction fuel generalizing n with
  | zero => exact oneMod_canonical p k
  | succ fuel ih =>
    simp only [powBySqMod]
    split
    · exact oneMod_canonical p k
    · split
      · exact mulMod_canonical p (ih _) (ih _)
      · exact mulMod_canonical p (mulMod_canonical p (ih _) (ih _)) ha

/-- Residue exponentiation preserves canonical form modulo `p`. -/
theorem canonical_powerMod (p k : Nat) (a : PolyList Nat) (n : Nat)
    (ha : CanonicalMod p k a) : CanonicalMod p k (powerMod p k a n) := by
  unfold powerMod
  split
  · exact oneMod_canonical p k
  split
  · split
    · rename_i e c hc
      obtain ⟨⟨hlen, -, -⟩, hlt⟩ := ha
      have hc1 : c = 1 := by simpa using hc
      have hp : 1 < p := hc1 ▸ hlt _ (List.mem_singleton_self _)
      simp only [CanonicalMod, Canonical, List.mem_singleton, forall_eq, List.length_map,
        List.pairwise_singleton, ne_eq, Nat.one_ne_zero, not_false_eq_true, and_true]
      exact ⟨hlen _ (List.mem_singleton_self _), hp⟩
    · exact canonical_powBySqMod p k _ n n ha
  · exact canonical_powBySqMod p k _ n n ha

/-- Every ring expression replayed with residues is canonical modulo `p`. -/
theorem canonical_ringListMod (p k : Nat) (e : RingExpr) :
    CanonicalMod p k (ringListMod p k e) := by
  induction e with
  | num z | intCast z => exact canonical_constantMod p k z
  | natCast z => exact canonical_constantMod p k (Int.ofNat z)
  | var i => exact canonical_atomMod p k i
  | add a b ha hb => exact addMod_canonical p ha hb
  | sub a b ha hb => exact subMod_canonical p ha hb
  | mul a b ha hb => exact mulMod_canonical p ha hb
  | neg a ha => exact negMod_canonical p ha
  | pow a n ha => exact canonical_powerMod p k _ n ha

end Hex.Reflect.Kernel
