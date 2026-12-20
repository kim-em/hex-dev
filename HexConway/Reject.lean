/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexConway.Order
public import HexConway.Packed

public section

/-!
Rejection certificates for Conway minimality.

To prove that `C(p, n)` has least rank among the admissible polynomials, every
earlier candidate `ofRank p n k` must fail some Conway condition. An offline
search (`scripts/conway/minimality.py`) picks the cheapest reason for each
candidate and records it as a code; the checkers here replay the codes on
packed arithmetic (`HexConway.Packed`). The generator is untrusted: a wrong
code makes the check return `false`.

A code is `tag + 8 * payload`:

* tag 0, payload `a`: `a` is a root, so a candidate of degree at least two is
  reducible;
* tag 1, payload `q`: `x^((p^n - 1) / q) = 1` for a proper divisor exponent,
  so `x` is not primitive;
* tag 2, degree one only: `x^(p - 1) ≠ 1`, so `x` is not primitive;
* tag 3, payload `i`: the candidate is incompatible with the `i`-th divisor
  entry `(m, r)`, the polynomial `ofRank p m r`;
* tag 4, payload `h + 2^(W n) q`: the packed factors `h` and `q` multiply to
  the candidate and are both nonconstant.

An irreducible candidate of degree at least two has `x^(p^n - 1) = 1`, so tag 2
cannot occur there.

Codes for ranks `r₀, r₀ + step, r₀ + 2 step, …` are checked by `checkRange`.
With `step = p` and `r₀` the rank of `C(p, 1)` this enumerates exactly the
candidates allowed by the norm constraint on the constant coefficient.
-/

namespace Hex

namespace Conway

namespace Reject

open Packed

/-- The packed negation of the rank-`k` candidate of degree `n`: digit `i < n`
is `(p - g_i) % p` and digit `n` is `p - 1`. -/
@[expose]
def negOf (p n W k : Nat) : Nat :=
  go n 0 k 0
where
  /-- Digits `i, i+1, …` from the remaining base-`p` digits `k`. -/
  go : Nat → Nat → Nat → Nat → Nat
    | 0, i, _, acc => Nat.add acc (Nat.shiftLeft (Nat.sub p 1) (Nat.mul W i))
    | j + 1, i, k, acc =>
        let c := Nat.mod k p
        let d := cond (Nat.beq (Nat.mod (Nat.sub n i) 2) 0) (Nat.mod (Nat.sub p c) p) c
        go j (Nat.add i 1) (Nat.div k p) (Nat.add acc (Nat.shiftLeft d (Nat.mul W i)))

/-- The packed rank-`k` candidate of degree `n`, digits `g_i` and a leading `1`. -/
@[expose]
def packOf (p n W k : Nat) : Nat :=
  go n 0 k 0
where
  /-- Digits `i, i+1, …` from the remaining base-`p` digits `k`. -/
  go : Nat → Nat → Nat → Nat → Nat
    | 0, i, _, acc => Nat.add acc (Nat.shiftLeft 1 (Nat.mul W i))
    | j + 1, i, k, acc =>
        let c := Nat.mod k p
        let d := cond (Nat.beq (Nat.mod (Nat.sub n i) 2) 0) c (Nat.mod (Nat.sub p c) p)
        go j (Nat.add i 1) (Nat.div k p) (Nat.add acc (Nat.shiftLeft d (Nat.mul W i)))

/-- The value modulo `p` at `a` of the rank-`k` candidate of degree `n`. -/
@[expose]
def evalRank (p n k a : Nat) : Nat :=
  go n 0 k 1 0
where
  /-- Accumulate `Σ g_i a^i` with `pw = a^i mod p`. -/
  go : Nat → Nat → Nat → Nat → Nat → Nat
    | 0, _, _, pw, acc => Nat.mod (Nat.add acc pw) p
    | j + 1, i, k, pw, acc =>
        let c := Nat.mod k p
        let d := cond (Nat.beq (Nat.mod (Nat.sub n i) 2) 0) c (Nat.mod (Nat.sub p c) p)
        go j (Nat.add i 1) (Nat.div k p) (Nat.mod (Nat.mul pw a) p)
          (Nat.add acc (Nat.mul d pw))

/-- Coefficients of the rank-`k` polynomial of degree `m`, leading coefficient
first, as Horner input. -/
@[expose]
def coeffsTop (p m k : Nat) : List Nat :=
  go m 0 k []
where
  /-- Prepend coefficients `i, i+1, …`, then the leading `1`. -/
  go : Nat → Nat → Nat → List Nat → List Nat
    | 0, _, _, acc => List.cons 1 acc
    | j + 1, i, k, acc =>
        let c := Nat.mod k p
        let d := cond (Nat.beq (Nat.mod (Nat.sub m i) 2) 0) c (Nat.mod (Nat.sub p c) p)
        go j (Nat.add i 1) (Nat.div k p) (List.cons d acc)

/-- Replay one code against the rank-`k` candidate of degree `n ≥ 2`. `lower`
lists the divisor entries `(m, rank)`. -/
@[expose]
def checkOne (p n : Nat) (lower : List (Nat × Nat)) (k code : Nat) : Bool :=
  let tag := Nat.mod code 8
  let pay := Nat.div code 8
  let W := width p n
  let N := Nat.sub (Nat.pow p n) 1
  if tag = 0 then
    Nat.ble 2 n && Nat.blt pay p && Nat.beq (evalRank p n k pay) 0
  else if tag = 4 then
    let c := ctx p n 0
    let top := Nat.mul W n
    let h := Nat.land pay (Nat.sub (Nat.shiftLeft 1 top) 1)
    let q := Nat.shiftRight pay top
    c.canon (Nat.mul 2 n) pay &&
      Nat.ble (Nat.shiftLeft 1 W) h && Nat.ble (Nat.shiftLeft 1 W) q &&
      Nat.beq (c.norm (Nat.mul h q)) (packOf p n W k)
  else
    let c := ctx p n (negOf p n W k)
    c.muOk && Nat.ble 2 n &&
      if tag = 1 then
        let d := Nat.div N pay
        Nat.blt 0 d && Nat.blt d N && Nat.beq (c.powX d) 1
      else if tag = 3 then
        match lower[pay]? with
        | some (m, r) =>
            !Nat.beq (c.eval (c.powX (Nat.div N (Nat.sub (Nat.pow p m) 1))) (coeffsTop p m r) 0) 0
        | none => false
      else false

/-- Replay one code against the degree-one candidate `x - k`, by arithmetic
modulo `p`. -/
@[expose]
def checkLinear (p k code : Nat) : Bool :=
  let tag := Nat.mod code 8
  let pay := Nat.div code 8
  let N := Nat.sub p 1
  Nat.blt k p &&
    if tag = 1 then
      let d := Nat.div N pay
      Nat.blt 0 d && Nat.blt d N && Nat.beq (Nat.mod (Nat.pow k d) p) 1
    else if tag = 2 then
      !Nat.beq (Nat.mod (Nat.pow k N) p) 1
    else false

/-- Replay `codes` against the candidates of ranks `r₀ + step * j`, for
`j = j₀, j₀ + 1, …`. -/
@[expose]
def checkRange (p n : Nat) (lower : List (Nat × Nat)) (r₀ step : Nat) :
    Nat → List Nat → Bool
  | _, [] => true
  | j, code :: codes =>
      (if n = 1 then checkLinear p (Nat.add r₀ (Nat.mul step j)) code
        else checkOne p n lower (Nat.add r₀ (Nat.mul step j)) code) &&
        checkRange p n lower r₀ step (Nat.add j 1) codes

/-- Negative control: no code of any tag rejects `C(5, 2)` itself (rank 7),
including the code that rejects the earlier candidate of rank 2. -/
theorem not_checkOne_5_2 :
    ([25, 17, 0, 8, 16, 24, 32, 3, 11, 19, 4].all fun c => !checkOne 5 2 [(1, 2)] 7 c) = true := by
  decide +kernel

/-- Negative control: the factor code of the rank-57 quartic over `F_5` does not
transfer to the next candidate, nor to `C(5, 4)` (rank 107). -/
theorem not_checkOne_5_4 :
    ([62, 107].all fun k => !checkOne 5 4 [(1, 2), (2, 7)] k
      11417981881930066251814354870649999670409953292) = true := by
  decide +kernel

end Reject

end Conway

end Hex
