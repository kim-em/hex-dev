/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexReflect
public meta import HexReflect.Kernel
public meta import HexReflect.KernelResidue

public section

/-!
# HexReflect kernel-replay conformance

**Oracle:** none.

**Mode:** `always`.

**Covered operations:**

* `Kernel.ringList` and its parts `Kernel.constant`, `Kernel.atom`,
  `Kernel.power`;
* `Kernel.ringListMod` and its parts `Kernel.constantMod`, `Kernel.atomMod`,
  `Kernel.powerMod`;
* the certificate premise `Hex.MvPoly.Kernel.beq` and the canonical-form checks
  `Hex.MvPoly.Kernel.isCanonical` and `Hex.MvPoly.Kernel.isCanonicalMod`.

**Covered properties:**

* replay expands sums, products, negations and literal powers into canonical
  term lists in descending lexicographic order;
* like terms merge and cancelled terms are dropped;
* residue replay reduces every coefficient modulo `p`, including negative
  constants, and never reduces exponents;
* a coefficient-one monomial base is powered by scaling its exponents, and
  other bases by squaring, with the same result as repeated multiplication;
* every replayed list is canonical (`Canonical`, `CanonicalMod`), checked by
  `canonical_ringList` and `canonical_ringListMod` and by the Boolean checks;
* the `beq` premise of a certificate is decided by kernel reduction.

**Covered edge cases:**

* the zero-variable environment;
* a zero exponent, of a variable and of a non-monomial base;
* a large literal exponent of a variable, replayed by the kernel in both
  replays, beyond the depth repeated multiplication reaches;
* a complete cancellation;
* a polynomial whose every coefficient vanishes modulo `p`, and a monomial
  power whose coefficient vanishes modulo a composite `p`;
* the trivial residue ring `p = 1`;
* an out-of-range variable, which replays to the all-zero exponent as
  documented on `unitExp`.
-/

namespace Hex.ReflectKernelConformance

open Hex.Reflect Hex.Reflect.Kernel Lean.Grind.CommRing
open Hex.MvPoly.Kernel (PolyList)

/-! # Shared cases

Each case below is checked both by `#guard` and by a kernel decision. -/

/-- `(x₀ + 1)²` over two variables. -/
private def square : RingExpr := .pow (.add (.var 0) (.num 1)) 2
private def squareTerms : PolyList Int := [([2, 0], 1), ([1, 0], 2), ([0, 0], 1)]
/-- `x₀ ^ 100000`, beyond the depth repeated multiplication reaches. -/
private def bigPower : RingExpr := .pow (.var 0) 100000
private def bigPowerTerms : PolyList Int := [([100000], 1)]
/-- `(x₀ + 1)³` modulo 3, whose binomial middle terms vanish. -/
private def cube : RingExpr := .pow (.add (.var 0) (.num 1)) 3
private def cubeTermsMod3 : PolyList Nat := [([3, 0], 1), ([0, 0], 1)]

/-! # Integer replay -/

-- typical: `(x₀ + 1)²`
#guard ringList 2 square == squareTerms
-- ordering and negation: `-(x₁ + x₀)`
#guard ringList 2 (.neg (.add (.var 1) (.var 0))) == [([1, 0], -1), ([0, 1], -1)]
-- casts merge into one constant
#guard ringList 2 (.add (.natCast 3) (.intCast (-5))) == [([0, 0], -2)]
-- adversarial: complete cancellation `x₀ x₁ - x₁ x₀`
#guard ringList 2 (.sub (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))) == []
-- edge: zero exponent, zero variables, out-of-range variable
#guard ringList 2 (.pow (.var 1) 0) == [([0, 0], 1)]
#guard ringList 0 (.num 7) == [([], 7)]
#guard ringList 2 (.var 2) == [([0, 0], 1)]
-- monomial powers scale exponents; a non-unit coefficient is powered by squaring
#guard ringList 2 (.pow (.mul (.var 0) (.var 1)) 3) == [([3, 3], 1)]
#guard ringList 2 (.pow (.mul (.num 2) (.var 1)) 3) == [([0, 3], 8)]
#guard ringList 2 (.pow (.add (.var 0) (.var 1)) 0) == [([0, 0], 1)]
#guard ringList 1 bigPower == bigPowerTerms

/-- `b * b * ⋯ * b`, `n` factors, as reflected syntax. -/
private def repeated (b : RingExpr) (n : Nat) : RingExpr :=
  (List.replicate n b).foldl .mul (.num 1)

/-- Bases covering a monomial, a non-unit monomial, a sum, and a dense sum. -/
private def bases : List RingExpr :=
  [.var 0, .mul (.num 2) (.var 1), .add (.var 0) (.num 1),
    .add (.add (.var 0) (.var 1)) (.num (-1))]

-- a power replays to the same list as repeated multiplication, in both replays
#guard bases.all fun b => (List.range 13).all fun n =>
  ringList 2 (.pow b n) == ringList 2 (repeated b n)
#guard bases.all fun b => (List.range 13).all fun n =>
  [2, 3, 4, 7].all fun p => ringListMod p 2 (.pow b n) == ringListMod p 2 (repeated b n)

/-! # Residue replay -/

-- typical: `x₀ - x₁` modulo 7
#guard ringListMod 7 2 (.sub (.var 0) (.var 1)) == [([1, 0], 1), ([0, 1], 6)]
-- the binomial middle terms vanish modulo 3, the exponent is not reduced
#guard ringListMod 3 2 cube == cubeTermsMod3
-- negative constants are negated residues
#guard ringListMod 5 1 (.num (-2)) == [([0], 3)]
-- adversarial: every coefficient vanishes modulo `p`
#guard ringListMod 5 1 (.add (.mul (.num 5) (.var 0)) (.num 10)) == []
-- edge: the trivial ring
#guard ringListMod 1 1 (.add (.var 0) (.num 1)) == []
#guard ringListMod 1 1 (.pow (.var 0) 0) == []
-- monomial powers modulo `p`, including a coefficient that vanishes modulo 4
#guard ringListMod 5 2 (.pow (.mul (.var 1) (.var 0)) 4) == [([4, 4], 1)]
#guard ringListMod 4 1 (.pow (.mul (.num 2) (.var 0)) 2) == []

/-! # Canonical form -/

#guard Hex.MvPoly.Kernel.isCanonical 2 (ringList 2 (.pow (.sub (.var 0) (.var 1)) 4))
#guard !Hex.MvPoly.Kernel.isCanonical 2 [([0, 1], 1), ([1, 0], 1)]
#guard !Hex.MvPoly.Kernel.isCanonical 2 [([1, 0], 0)]
#guard Hex.MvPoly.Kernel.isCanonicalMod 7 2 (ringListMod 7 2 (.pow (.sub (.var 0) (.var 1)) 4))
#guard !Hex.MvPoly.Kernel.isCanonicalMod 7 1 [([1], 7)]
#guard Hex.MvPoly.Kernel.isCanonicalMod 7 0 []
#guard !Hex.MvPoly.Kernel.isCanonicalMod 7 2 [([1], 1)]

example : Hex.MvPoly.Kernel.Canonical 2 (ringList 2 (.pow (.add (.var 0) (.var 1)) 3)) :=
  canonical_ringList 2 _
example : Hex.MvPoly.Kernel.CanonicalMod 5 2 (ringListMod 5 2 (.pow (.add (.var 0) (.var 1)) 5)) :=
  canonical_ringListMod 5 2 _

/-! # Kernel-checked premises -/

example : Hex.MvPoly.Kernel.beq (ringList 2 square) squareTerms = true := by decide +kernel
example : Hex.MvPoly.Kernel.beq (ringList 2 square) [([2, 0], 1), ([0, 0], 1)] = false := by
  decide +kernel
example : Hex.MvPoly.Kernel.beq (ringList 1 bigPower) bigPowerTerms = true := by decide +kernel
example : Hex.MvPoly.Kernel.beq (ringListMod 7 2 (.pow (.var 0) 4096)) [([4096, 0], 1)] = true := by
  decide +kernel
example : Hex.MvPoly.Kernel.beq (ringListMod 3 2 cube) cubeTermsMod3 = true := by decide +kernel

end Hex.ReflectKernelConformance
