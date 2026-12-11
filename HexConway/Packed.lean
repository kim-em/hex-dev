/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public section

/-!
Kernel-friendly arithmetic in `F_p[x] / (g)` on packed natural numbers.

The minimality certificates replay many small modular powers in the kernel.
The kernel evaluates `Nat` multiplication, shifts and bitwise operations on
literals with GMP, while each reduction step through structures, arrays and
type-class instances costs far more than the arithmetic itself. This module
therefore stores a polynomial `Σ a_i x^i` as the single natural number
`Σ a_i 2^(W i)` (Kronecker substitution) and performs every operation as a
fixed, loop-free sequence of `Nat` primitives, called directly rather than
through `HMul`, `HShiftRight` and similar instances.

# Normalization

A packed value is *canonical* when every digit is below `p`. Products of
canonical values have digits below `n * p^2`, so `W` leaves room for one
product and a few additions before every digit is reduced modulo `p` at once
by Barrett's method: with `μ = ⌈2^s / p⌉`, the digitwise quotients are
`⌊d μ / 2^s⌋ = ⌊d / p⌋`. Multiplying the packed value by `μ`, clearing the low
`s` bits of every digit and shifting by `s` computes all quotients in three
operations, and one multiply-subtract leaves the remainders.

# Reduction modulo `g`

For monic `g` of degree `n ≥ 2` and `μ_g = ⌊x^(2n-2) / g⌋`, polynomial
Barrett reduction is exact: if `P = A x^n + B` with `deg A ≤ n - 2` and
`deg B < n`, then `Q = ⌊A μ_g / x^(n-2)⌋` is the quotient of `P` by `g`. The
packed remainder is `P + Q · (-g)`, normalized; `-g` is stored with digits
`(p - g_i) % p`, so no subtraction is needed. `ctx` computes `μ_g` by
untrusted long division and `muOk` checks it, so a replayed certificate never
depends on the division being correct.

The semantic theorems connecting these operations to `F_p[x] / (g)` are in
`HexGFqTheory.Minimality`.
-/

namespace Hex

namespace Conway

namespace Packed

/-- A strict upper bound on every digit passed to `Ctx.norm`. -/
@[expose]
def bound (p n : Nat) : Nat :=
  n * n * p * p * p

/-- Number of bits holding a digit before normalization. -/
@[expose]
def bits (p n : Nat) : Nat :=
  Nat.log2 (bound p n) + 1

/-- Barrett shift: `2^s > 2^bits * p`. -/
@[expose]
def shift (p n : Nat) : Nat :=
  bits p n + Nat.log2 p + 1

/-- Digit width. -/
@[expose]
def width (p n : Nat) : Nat :=
  bits p n + shift p n

/-- The Barrett multiplier `⌈2^s / p⌉`. -/
@[expose]
def mu (p n : Nat) : Nat :=
  (2 ^ shift p n + p - 1) / p

/-- The packed number whose first `2n` digits are all `d`. -/
@[expose]
def spread (p n d : Nat) : Nat :=
  d * ((2 ^ (width p n * (2 * n)) - 1) / (2 ^ width p n - 1))

/-- Bits `s` and above of each of the first `2n` digits. -/
@[expose]
def mask (p n : Nat) : Nat :=
  spread p n (2 ^ width p n - 2 ^ shift p n)

/-- Bits `bits` and above of each of the first `2n` digits: a value of at most
`2n` digits is below `2^bits` in every digit exactly when it has no bit here. -/
@[expose]
def over (p n : Nat) : Nat :=
  spread p n (2 ^ width p n - 2 ^ bits p n)

/-- Arithmetic context for one modulus `g` of degree `n ≥ 2`. -/
structure Ctx where
  /-- The characteristic. -/
  p : Nat
  /-- The degree of the modulus. -/
  n : Nat
  /-- Digit width. -/
  W : Nat
  /-- Barrett shift. -/
  s : Nat
  /-- Barrett multiplier. -/
  mu : Nat
  /-- Digit quotient mask. -/
  mask : Nat
  /-- Digit overflow mask. -/
  over : Nat
  /-- The packed negated modulus, digits `(p - g_i) % p` for `i ≤ n`. -/
  neg : Nat
  /-- The packed `⌊x^(2n-2) / g⌋`. -/
  quo : Nat

/-- Reduce every digit modulo `p`. -/
@[expose, inline]
def Ctx.norm (c : Ctx) (x : Nat) : Nat :=
  Nat.sub x (Nat.mul c.p (Nat.shiftRight (Nat.land (Nat.mul x c.mu) c.mask) c.s))

/-- `x` has at most `k` digits, each below `p`. -/
@[expose]
def Ctx.canon (c : Ctx) (k x : Nat) : Bool :=
  Nat.beq (Nat.shiftRight x (Nat.mul c.W k)) 0 && Nat.beq (Nat.land x c.over) 0 &&
    Nat.beq (c.norm x) x

/-- Product modulo `g` of canonical reduced values. -/
@[expose]
def Ctx.mul (c : Ctx) (x y : Nat) : Nat :=
  let P := Nat.mul x y
  let Q := c.norm (Nat.shiftRight
    (Nat.mul (Nat.shiftRight P (Nat.mul c.W c.n)) c.quo) (Nat.mul c.W (Nat.sub c.n 2)))
  c.norm (Nat.add P (Nat.mul Q c.neg))

/-- `quo` is reduced of degree below `n - 1` and `x^(2n-2) - quo * g` has degree
below `n`, so `quo` is the Barrett multiplier. -/
@[expose]
def Ctx.muOk (c : Ctx) : Bool :=
  c.canon (Nat.sub c.n 1) c.quo &&
    Nat.beq (Nat.shiftRight
      (c.norm (Nat.add (Nat.shiftLeft 1 (Nat.mul c.W (Nat.sub (Nat.mul 2 c.n) 2)))
        (Nat.mul c.quo c.neg)))
      (Nat.mul c.W c.n)) 0

/-- Square-and-multiply on the low `fuel` bits of `e`. -/
@[expose]
def Ctx.powAux (c : Ctx) (fuel : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ acc => acc)
    (fun _ ih e base acc =>
      cond (Nat.beq e 0) acc
        (ih (Nat.shiftRight e 1) (c.mul base base)
          (cond (Nat.beq (Nat.land e 1) 0) acc (c.mul acc base)))) fuel

/-- The packed residue of `x^e`. -/
@[expose]
def Ctx.powX (c : Ctx) (e : Nat) : Nat :=
  c.powAux (Nat.add (Nat.log2 e) 1) e (Nat.shiftLeft 1 c.W) 1

/-- Horner evaluation at `x` of the polynomial with coefficients `cs`, listed
from the leading coefficient down. -/
@[expose]
def Ctx.eval (c : Ctx) (x : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | a :: as, acc => c.eval x as (c.norm (Nat.add (c.mul acc x) a))

/-- Untrusted long division: the packed quotient of `x^(2n-2)` by the monic
polynomial whose negated packed form is `neg`. `ctx` checks the result. -/
@[expose]
def divGo (p n W neg : Nat) : Nat → Nat → Nat → Nat
  | 0, _, q => q
  | j + 1, r, q =>
      -- `r` holds the remainder with digits possibly above `p`; its digit at
      -- position `n + j` is the next quotient digit.
      let t := Nat.mod (Nat.land (Nat.shiftRight r (Nat.mul W (Nat.add n j)))
        (Nat.sub (Nat.shiftLeft 1 W) 1)) p
      divGo p n W neg j
        (Nat.add (Nat.land r (Nat.sub (Nat.shiftLeft 1 (Nat.mul W (Nat.add n j))) 1))
          (Nat.shiftLeft (Nat.mul t (Nat.land neg (Nat.sub (Nat.shiftLeft 1 (Nat.mul W n)) 1)))
            (Nat.mul W j)))
        (Nat.add q (Nat.shiftLeft t (Nat.mul W j)))

/-- The context for the monic modulus with packed negation `neg`. -/
@[expose]
def ctx (p n neg : Nat) : Ctx :=
  let W := width p n
  { p, n, W, s := shift p n, mu := mu p n, mask := mask p n, over := over p n, neg,
    quo := divGo p n W neg (Nat.sub n 1) (Nat.shiftLeft 1 (Nat.mul W (Nat.sub (Nat.mul 2 n) 2))) 0 }

end Packed

end Conway

end Hex
