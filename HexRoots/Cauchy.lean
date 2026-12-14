/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRoots.Basic

public section

/-!
The starting point of the subdivision: a single square, centred at the
origin, that covers a root bound of the input polynomial. Every complex root
of `p` lies strictly inside this square, so refinement can begin from it.

The half-width is `2^{-prec}` with `prec := -(rootBoundExp p)`, the smaller of
the Cauchy exponent `cauchyExp` and the Fujiwara exponent `fujiwaraExp`. Both
are pure integer arithmetic on the coefficient magnitudes, with no floating
point. The Fujiwara bound `2·max_k |a_{n−k}/aₙ|^{1/k}` is far smaller than the
Cauchy bound `1 + max_i |aᵢ/aₙ|` when the large coefficients sit at low degree.
-/
namespace Hex

/-- Smallest `e : Nat` with `2^e ≥ 1 + max_{i<n} |aᵢ| / |aₙ|` (the Cauchy
    root bound): every complex root of `p` satisfies `|z| < 2^e`, so all
    roots lie in the square of half-width `2^e` about `0`. Pure integer
    arithmetic: with `L := |aₙ|` the leading magnitude and
    `M := max_{i<n} |aᵢ|` the largest non-leading magnitude, take
    `e := ceilLog2 ⌈(L + M) / L⌉ = ceilLog2 ((L + M + L - 1) / L)`. Junk
    `0` when `p` is the zero polynomial (no leading coefficient). -/
@[expose] def cauchyExp (p : ZPoly) : Nat :=
  let L := p.leadingCoeff.natAbs
  if L = 0 then 0
  else
    let M := (p.toArray.extract 0 (p.size - 1)).foldl
      (init := 0) fun acc a => Nat.max acc a.natAbs
    Hex.ceilLog2 ((L + M + L - 1) / L)

/-- The Fujiwara test at exponent `t`: `|aᵢ| ≤ |aₙ|·2^{(n−i)·t}` for every
    `i < n`. When it holds, every complex root satisfies `|z| < 2^{t+1}`. -/
@[expose] def fujiwaraOk (p : ZPoly) (t : Nat) : Bool :=
  let n := p.natDegree
  let L := p.leadingCoeff.natAbs
  (List.range n).all fun i => (p.coeff i).natAbs ≤ L * 2 ^ ((n - i) * t)

/-- The least `t` passing `fujiwaraOk p t`, computed in one coefficient pass
    without forming the powers: coefficient `aᵢ` needs `(n−i)·t ≥ s`, where
    `s := ceilLog2 ⌈|aᵢ| / |aₙ|⌉` is the least `s` with `|aᵢ| ≤ |aₙ|·2^s`. -/
@[expose] def fujiwaraMin (p : ZPoly) : Nat :=
  let n := p.natDegree
  let L := p.leadingCoeff.natAbs
  if L = 0 then 0
  else
    (List.range n).foldl (init := 0) fun acc i =>
      let s := Hex.ceilLog2 (((p.coeff i).natAbs + L - 1) / L)
      Nat.max acc ((s + (n - i) - 1) / (n - i))

/-- `fujiwaraMin p + 1` when that improves on `cauchyExp p` and the Fujiwara
    test confirms it, so every complex root satisfies
    `|z| < 2^{fujiwaraExp p}`; otherwise the Cauchy exponent. The confirming
    test runs only when the bound improves on Cauchy. -/
@[expose] def fujiwaraExp (p : ZPoly) : Nat :=
  let t := fujiwaraMin p
  if t < cauchyExp p && fujiwaraOk p t then t + 1 else cauchyExp p

/-- The starting root-bound exponent: the smaller of the Cauchy and Fujiwara
    exponents. Every complex root satisfies `|z| < 2^{rootBoundExp p}`. -/
@[expose] def rootBoundExp (p : ZPoly) : Nat := min (cauchyExp p) (fujiwaraExp p)

namespace Component

/-- The starting component: a single square centred at `0` covering the
    root bound, with `candidateK = deg p`. Its half-width is
    `2^{-prec}` with `prec = -(rootBoundExp p)`, so its closed square
    contains every complex root of `p`. The name is retained from the
    Cauchy-only start. -/
@[expose] def cauchy (p : ZPoly) (_h : 0 < p.natDegree) : Component :=
  { squares := #[⟨0, 0, -(rootBoundExp p : Int)⟩], candidateK := p.natDegree }

end Component

end Hex
