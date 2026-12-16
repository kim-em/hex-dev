/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealRoots.Basic

@[expose] public section

/-!
The sign of an integer polynomial `r` at the unique root `θ` of `m` in a dyadic
interval `(lower, upper)`, by bisection and a Taylor bound.

The interval is bisected by the sign of `m` to `J = [lo/2^k, hi/2^k]`, keeping a
strict sign change of `m` across `J`, so `J` contains `θ`. With `N = 2^(k+1)`,
`C = lo + hi` and `P = hi - lo`, every `x ∈ J` has `N x - C ∈ [-P, P]`. The
coefficients `b₀, b₁, …` of `N^d r((C + Y)/N)` in `Y` (a Taylor expansion of
`r` at the midpoint of `J`, scaled to integers) then fix the sign of `r` on `J`
when `|b₀| > Σ_{i ≥ 1} |bᵢ| Pⁱ`: it is the sign of `b₀`. Everything is integer
arithmetic on coefficient lists, lowest degree first, by structural recursion,
so the kernel evaluates it directly. The search reports `0` when it does not
settle the sign within `fuel` bisections; it never reports a zero sign.
-/

namespace Hex.Coverings.Enclose

/-- `hom a N cs = (v, N^|cs|)` with `N v = N^|cs| p(a/N)` for the polynomial
`p` with coefficients `cs`. -/
def hom (a N : Int) : List Int → Int × Int
  | [] => (0, 1)
  | c :: cs => let p := hom a N cs; (c * p.2 + a * p.1, p.2 * N)

/-- Coefficientwise sum. -/
def addL : List Int → List Int → List Int
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addL p q

/-- Multiplication by `C + Y`. -/
def mulLin (C : Int) (q : List Int) : List Int := addL (q.map (C * ·)) (0 :: q)

/-- `taylor C N cs = (b, N^|cs|)` with `N b(Y) = N^|cs| p((C + Y)/N)`. -/
def taylor (C N : Int) : List Int → List Int × Int
  | [] => ([], 1)
  | c :: cs => let p := taylor C N cs; (addL [c * p.2] (mulLin C p.1), p.2 * N)

/-- `Σ |bᵢ| Pⁱ`. -/
def absSum (P : Int) : List Int → Int
  | [] => 0
  | b :: bs => (b.natAbs : Int) + P * absSum P bs

/-- The sign of the polynomial with coefficients `cs` on `[lo/2^k, hi/2^k]`
when the Taylor bound at the midpoint proves it, and `0` otherwise. -/
def signOn (cs : List Int) (lo hi : Int) (k : Nat) : Int :=
  match (taylor (lo + hi) (Int.ofNat (2 ^ (k + 1))) cs).1 with
  | [] => 0
  | b :: bs => if (hi - lo) * absSum (hi - lo) bs < (b.natAbs : Int) then b.sign else 0

/-- Bisect `[lo/2^k, hi/2^k]`, across which `m` (coefficients `ms`) changes sign
and has sign `sHi` at the right end, until `signOn` settles the sign of `cs`. -/
def bisect (ms cs : List Int) (sHi : Int) : Nat → Int → Int → Nat → Int
  | 0, _, _, _ => 0
  | fuel + 1, lo, hi, k =>
    let s := signOn cs lo hi k
    if s != 0 then s else
    let sm := (hom (lo + hi) (Int.ofNat (2 ^ (k + 1))) ms).1.sign
    if sm == 0 then 0
    else if sm == sHi then bisect ms cs sHi fuel (2 * lo) (lo + hi) (k + 1)
    else bisect ms cs sHi fuel (lo + hi) (2 * hi) (k + 1)

/-- Numerator and exponent, `d = n · 2^(-e)`. -/
def numExp : Dyadic → Int × Int
  | .zero => (0, 0)
  | .ofOdd n e _ => (n, e)

/-- The bisection budget. -/
def fuel : Nat := 128

/-- A sign of `r` at a root of `m` in the open interval `I`, or `0` when the
bisection does not settle it. The enclosing interval has a root of `m`, and `r`
has this sign on all of it; when `θ` is the only root of `m` in `I` (as for a
checked sample), it is the sign of `r(θ)`. The `0` is a failure value, not a sign: every
caller treats it as unsettled (`LiteralSample.remainderOK` requires a nonzero sign before using it;
`valueWitness` and `signWitness` fall back to a Tarski certificate). -/
def sign (m r : ZPoly) (I : DyadicInterval) : Int :=
  let (nl, el) := numExp I.lower
  let (nh, eh) := numExp I.upper
  let k := (max (max el eh) 0).toNat
  let lo := nl * Int.ofNat (2 ^ ((k : Int) - el).toNat)
  let hi := nh * Int.ofNat (2 ^ ((k : Int) - eh).toNat)
  let ms := m.toArray.toList
  let sLo := (hom lo (Int.ofNat (2 ^ k)) ms).1.sign
  let sHi := (hom hi (Int.ofNat (2 ^ k)) ms).1.sign
  if Dyadic.ble I.lower (Dyadic.ofIntWithPrec lo k) && Dyadic.ble (Dyadic.ofIntWithPrec hi k) I.upper &&
      decide (lo < hi) && sLo * sHi == -1 then
    bisect ms r.toArray.toList sHi fuel lo hi k
  else 0

/-! Sanity checks: `x - 1` is positive at `√2 ∈ (1, 2)`; at the root `1` of
`x² - 1` in `(0, 2)` the first midpoint is the root itself, so the bisection
gives up and leaves the sign to the Tarski certificate. -/

example : sign (DensePoly.ofCoeffs #[-2, 0, 1]) (DensePoly.ofCoeffs #[-1, 1])
    ⟨1, 2, by decide⟩ = 1 := by decide

example : sign (DensePoly.ofCoeffs #[-1, 0, 1]) (DensePoly.ofCoeffs #[-1, 2])
    ⟨0, 2, by decide⟩ = 0 := by decide

end Hex.Coverings.Enclose
