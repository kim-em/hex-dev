/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRoots.Taylor

public section

/-!
The speculative Newton step for complex root refinement. From the centre
of a square `s`, one Newton (or `k`-order cluster) step produces a
recentred, much smaller candidate square at

```
x' = x − k · c₀ / c₁ ,
```

where `c₀, c₁` are the first two exact Gaussian-dyadic Taylor coefficients
of `p` at the centre. The Gaussian inversion `1/c₁ = conj(c₁)/|c₁|²` uses
one real reciprocal `Dyadic.invAtPrec (|c₁|²)`, reused by both centre
components, rather than two separate divisions.

The step is purely speculative: it checks no "Newton readiness"
precondition. The caller must re-certify the result and apply the coverage
guard (implemented in `Bisection.lean`); a step that fails to certify is
discarded and subdivision proceeds. Soundness never depends on the
precision choices here, only the success rate does.
-/
namespace Hex

namespace TaylorShift

/-- An upper bound `L` on `log₂ |c₂/c₁|` from the Taylor coefficients `cs` at
    the centre, or `0` when `c₁ = 0` or there is no `c₂`. Near a simple root
    with centre error `e`, the Newton step leaves error about `|c₂/c₁|·e²`, so
    from a square of precision `prec` it reaches about `2·prec − L` bits. The
    bound uses `|c₂| ≤ |Re c₂| + |Im c₂|` and `log₂ |c₁| ≥ (⌈log₂ |c₁|²⌉ − 1)/2`. -/
@[expose] def contraction (cs : Array GaussDyadic) : Int :=
  if cs.size < 3 then 0 else
  let c1 := cs.getD 1 (0, 0)
  let c2 := cs.getD 2 (0, 0)
  let d := GaussDyadic.normSq c1
  if d = 0 then 0 else
  Hex.Dyadic.ceilLog2 (Hex.Dyadic.abs c2.1 + Hex.Dyadic.abs c2.2) -
    (Hex.Dyadic.ceilLog2 d - 1) / 2

/-- Speculative Newton step from already-computed Taylor coefficients. The
    caller is responsible for supplying the shift at `s.center`; this kernel
    exists so certification can reuse the shift that established its base
    witness. -/
@[expose] def newtonSquare {p : ZPoly} (s : DyadicSquare)
    (shift : TaylorShift p s.center) (k : Nat) : DyadicSquare :=
  let cs := shift.coeffs
  if cs.size < 2 then s else
  let c0 := cs.getD 0 (0, 0)
  let c1 := cs.getD 1 (0, 0)
  let d  := GaussDyadic.normSq c1                        -- |c₁|², exact
  let t  := GaussDyadic.mul (GaussDyadic.ofInt (k : Int))
              (GaussDyadic.mul c0 (GaussDyadic.conj c1)) -- k·c₀·conj(c₁), exact
  let shrink := if k = 1 then max 0 (contraction cs) else 0
  let prec' := max (s.prec + 2) (2 * s.prec - shrink)
  -- Magnitude bound `|t| ≤ tb := |Re t| + |Im t|`, inlined here rather than
  -- pulled from `GaussDyadic.hi` (which lives in the sibling `Pellet.lean`,
  -- deliberately not imported).
  let tb := Hex.Dyadic.abs t.1 + Hex.Dyadic.abs t.2
  let q := prec' + 2 + max 0 (Hex.Dyadic.ceilLog2 tb)
  let inv := d.invAtPrec q                               -- ONE real reciprocal 1/|c₁|²
  -- `invAtPrec` floors at precision `q` (error `< 2^{−q}` toward zero), so each
  -- centre component's reciprocal error is `< |tᵢ|·2^{−q} ≤ tb·2^{−q} ≤ 2^{−(prec'+2)}`
  -- (strictness from the reciprocal rounding error). The final `roundDown` at
  -- `prec' + 3` adds at most `2^{−(prec'+3)}` per component, for a total under
  -- `3·2^{−(prec'+3)} < 2^{−(prec'+1)}`, half of the new half-width `2^{−prec'}`: a genuinely converged Newton
  -- step keeps the root inside the new square. The rounding also pins the
  -- centre's bit-length to about `prec' + 3` plus its magnitude, keeping every
  -- downstream Taylor shift on `B`-bit values per the complexity contract;
  -- without it, exact recentring compounds (each jump multiplies centre bits
  -- by about `2·deg p`), which measured as 30k-digit centres by the fourth
  -- jump on a degree-4 input. Certification never trusts the centre's
  -- provenance, so rounding is harmless to soundness. For the atom step `k = 1` the
  -- target `prec' = max (prec+2) (2·prec − max 0 L)`, with `L = contraction cs`, asks
  -- for the bits a converged step can reach: requesting `2·prec` when
  -- `|c₂/c₁|` is large overshoots by about `L` bits and never certifies. It
  -- gives at least a quarter-size square always (also for `prec ≤ 0`), and
  -- precision doubling once `prec ≥ 2` when `L ≤ 0`. When `L ≥ prec − 2` the
  -- step is outside the quadratic regime and `prec + 2` is only a request.
  -- Cluster steps `k > 1` keep `max (prec+2) (2·prec)`.
  -- The target is a schedule: the caller's certification decides acceptance,
  -- and only success rate, never soundness, depends on this choice. `Dyadic.invAtPrec` returns `0` for a zero argument
  -- (`Init.Data.Dyadic.Inv.lean`: the `.zero` case), so `c₁ = 0` yields
  -- `inv = 0` and `x' = x` harmlessly.
  { re := (s.re - t.1 * inv).roundDown (prec' + 3),
    im := (s.im - t.2 * inv).roundDown (prec' + 3),
    prec := prec' }

end TaylorShift

/-- Speculative Newton step `x' = x − k·c₀/c₁` from the centre of `s`,
    returning the recentred, smaller square at the requested
    `prec' = max (s.prec + 2) (2·s.prec − max 0 L)`, where `L` is
    `TaylorShift.contraction`'s bound on `log₂ |c₂/c₁|` for `k = 1` and `0`
    for `k > 1`. `k = 1` is the atom form; general
    `k` is the `k`-order cluster step (BSSY §5). Purely speculative: the
    caller must re-certify and apply the coverage guard. Degree `< 1`
    (`cs.size < 2`) returns `s` unchanged; `c₁ = 0` gives `1/|c₁|² = 0`, so
    the centre is returned unchanged (`x' = x`) at the finer `prec'`. Either
    way the degenerate result is rejected by the re-check. -/
@[expose] def newtonSquare (p : ZPoly) (s : DyadicSquare) (k : Nat) : DyadicSquare :=
  TaylorShift.newtonSquare s (TaylorShift.compute p s.center) k

/-- The centre-indexed coefficient kernel is exactly the public polynomial
    Newton step. -/
@[simp] theorem TaylorShift.newtonSquare_eq {p : ZPoly} (s : DyadicSquare)
    (shift : TaylorShift p s.center) (k : Nat) :
    TaylorShift.newtonSquare s shift k = _root_.Hex.newtonSquare p s k := by
  rw [TaylorShift.newtonSquare, _root_.Hex.newtonSquare, shift.valid]
  rfl

/-- The square concentric with `s`, one level coarser (half-width doubled).
    The Newton-Kantorovich certification convention tests and stores this. -/
@[expose] def DyadicSquare.doubled (s : DyadicSquare) : DyadicSquare :=
  { s with prec := s.prec - 1 }

end Hex
