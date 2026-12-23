/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormula.Kernel
public import HexRealRoots.Tarski
public import HexCoverings.Enclose

@[expose] public section

/-!
Literal sample tuples and checked signs of integer polynomials at them.

A literal sample of length `k` is a nonzero `m ∈ ℤ[t]` (export makes it squarefree; the
check does not require it, since the Sturm–Tarski count is of distinct roots), a dyadic
open interval `(lo, hi)` containing exactly one root `θ` of `m`, and
coordinates `xᵢ = aᵢ(θ) / dᵢ` with `aᵢ ∈ ℤ[t]` and positive integers `dᵢ`.
Irreducibility is not required. The root count is a Sturm–Tarski query
`TaQ(m, 1; lo, hi) = 1`; as in `HexRealRoots`, the endpoints must not be
roots of `m`.

The sign of `f ∈ ℤ[x₀, …, x_{k-1}]` at the sample is reduced to the sign of
`r(θ)` for an integer polynomial `r`. With `Eᵢ` the degree of `f` in `xᵢ`,
the *cleared substitution*

`F(t) = Σ_e c_e ∏ᵢ aᵢ(t)^{eᵢ} dᵢ^{Eᵢ - eᵢ}`

satisfies `F(θ) = (∏ᵢ dᵢ^{Eᵢ}) · f(x)`. A sign witness supplies `c > 0`,
`q` and `r` with `c · F = m · q + r`, so `sign f(x) = sign r(θ)`, and the
sign of `r(θ)`. A zero or nonzero constant remainder has its own sign; any
other remainder's sign is settled by bisecting the interval with a Taylor bound
(`Enclose.sign`) when that succeeds, and otherwise by a Tarski certificate for
`TaQ(m, r; lo, hi) = sign r(θ)`. Every check multiplies and compares;
none divides.

Polynomials are the canonical kernel term lists of `HexRealFormula.Kernel`,
so the checkers run on the same data as the reified formula.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

/-- Kernel term lists with integer coefficients. -/
abbrev KPoly := MvPoly.Kernel.PolyList Int

/-- A literal sample tuple. -/
structure LiteralSample where
  /-- Nonzero defining polynomial of `θ`; squarefree as exported, not required by `check`. -/
  m : ZPoly
  /-- The lower excluded endpoint; `θ` is the only root of `m` between `lo` and `hi`. -/
  lo : Dyadic
  /-- The upper excluded endpoint; `check` requires `lo < hi`. -/
  hi : Dyadic
  /-- Coordinates `aᵢ(θ) / dᵢ`. -/
  coords : List (ZPoly × Nat)
  /-- Certificate for `TaQ(m, 1; lo, hi) = 1`. -/
  count : IntTarskiCertificate

/-- Evidence for the sign of one polynomial at a literal sample. -/
structure SignWitness where
  /-- Positive scale `c` in `c · F = m · q + r`. -/
  scale : Int
  /-- The quotient `q` in `c · F = m · q + r`. -/
  quotient : ZPoly
  /-- The remainder `r` in `c · F = m · q + r`, whose sign at `θ` is that of `F`. -/
  remainder : ZPoly
  /-- Claimed sign of the polynomial at the sample. -/
  sign : Int
  /-- Certificate for `TaQ(m, remainder; lo, hi) = sign`, unused for a zero
  remainder. -/
  cert : IntTarskiCertificate

/-- `k v`, with `v` first reduced to a literal. The kernel evaluates its argument here, so a
fold that passes its accumulator through `force` keeps no chain of pending operations. -/
noncomputable def force {β : Sort _} (v : Int) (k : Int → β) : β :=
  Int.rec (motive := fun _ => β)
    (fun m => Nat.rec (motive := fun _ => β) (k (Int.ofNat 0))
      (fun m _ => k (Int.ofNat (Nat.succ m))) m)
    (fun m => Nat.rec (motive := fun _ => β) (k (Int.negSucc 0))
      (fun m _ => k (Int.negSucc (Nat.succ m))) m) v

/-- `force` on every coefficient of a list. -/
noncomputable def forceList {β : Sort _} (l : List Int) : (List Int → β) → β :=
  List.rec (motive := fun _ => (List Int → β) → β) (fun k => k [])
    (fun c _ ih k => force c fun c' => ih fun l => k (c' :: l)) l

/-- `k p`, with the coefficients of `p` first reduced to literals. -/
noncomputable def forcePoly {β : Sort _} (p : ZPoly) (k : ZPoly → β) : β :=
  forceList p.toArray.toList fun l => k (DensePoly.ofCoeffs l.toArray)

/-- `force v k` is `k v`. -/
theorem force_eq {β : Sort _} (v : Int) (k : Int → β) : force v k = k v := by
  rcases v with (_ | m) | (_ | m) <;> rfl

/-- `forceList l k` is `k l`. -/
theorem forceList_eq {β : Sort _} (l : List Int) (k : List Int → β) : forceList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons c l ih => simp only [forceList, force_eq] at ih ⊢; rw [ih]

/-- `forcePoly p k` is `k p`. -/
theorem forcePoly_eq {β : Sort _} (p : ZPoly) (k : ZPoly → β) : forcePoly p k = k p := by
  rw [forcePoly, forceList_eq, Array.toArray_toList, DensePoly.ofCoeffs_toArray]

namespace LiteralSample

/-- The interval, when its endpoints are ordered. -/
def interval? (s : LiteralSample) : Option DyadicInterval :=
  if h : s.lo < s.hi then some ⟨s.lo, s.hi, h⟩ else none

/-- The constant integer polynomial. -/
def constZ (c : Int) : ZPoly := DensePoly.C c

/-- Componentwise maximum of two exponent lists. -/
def maxExps : List Nat → List Nat → List Nat
  | a :: as, b :: bs => max a b :: maxExps as bs
  | as, [] => as
  | [], bs => bs

/-- Degrees of a term list in every coordinate, in one pass. -/
def degrees (f : KPoly) : List Nat :=
  f.foldl (fun d t => maxExps d t.1) []

/-- `clearedPowers.go a d n x = [x d^n, x a d^{n-1}, …, x a^n]`. -/
def clearedPowers.go (a : ZPoly) (d : Nat) : Nat → ZPoly → List ZPoly
  | 0, x => [x]
  | n + 1, x => constZ ((d ^ (n + 1) : Nat) : Int) * x :: go a d n (x * a)

/-- `clearedPowers.go` with each power `x a` forced before it is passed on. Without it the
entry `x a^n` is a chain of `n` pending products, which the kernel evaluates in recursion depth
`n`. Only the tail waits for the force; the head is exposed as in `go`. -/
noncomputable def clearedPowers.loop (a : ZPoly) (d : Nat) : Nat → ZPoly → List ZPoly
  | 0, x => [x]
  | n + 1, x => constZ ((d ^ (n + 1) : Nat) : Int) * x :: forcePoly (x * a) (loop a d n)

/-- `clearedPowers` for compiled code, by `clearedPowers.go`. -/
def clearedPowersImpl (a : ZPoly) (d : Nat) (E : Nat) : List ZPoly :=
  clearedPowers.go a d E (constZ 1)

/-- The cleared powers `[a⁰ d^E, a¹ d^{E-1}, …, a^E d⁰]` of one coordinate `a / d` up to
degree `E`, with `E` multiplications by `a` (`clearedPowers_eq`). The kernel runs
`clearedPowers.loop`, whose recursion depth does not grow with `E` (it still grows with the
sizes of the powers); compiled code runs `clearedPowersImpl` (`clearedPowers_eq_impl`). -/
noncomputable def clearedPowers (a : ZPoly) (d : Nat) (E : Nat) : List ZPoly :=
  clearedPowers.loop a d E (constZ 1)

/-- `clearedPowers.loop` computes the same list as `clearedPowers.go`. -/
theorem clearedPowers.loop_eq (a : ZPoly) (d : Nat) :
    ∀ (n : Nat) (x : ZPoly), loop a d n x = go a d n x
  | 0, _ => rfl
  | n + 1, x => by rw [loop, forcePoly_eq, go, loop_eq a d n]

/-- `clearedPowers a d E` is `clearedPowers.go a d E (constZ 1)`. -/
theorem clearedPowers_eq (a : ZPoly) (d : Nat) (E : Nat) :
    clearedPowers a d E = clearedPowers.go a d E (constZ 1) :=
  clearedPowers.loop_eq a d E _

/-- `clearedPowers` is `clearedPowersImpl`; used to compile `clearedPowers`. -/
@[csimp]
theorem clearedPowers_eq_impl : @clearedPowers = @clearedPowersImpl := by
  funext a d E; exact clearedPowers_eq a d E

/-- One table of cleared powers per coordinate, up to its degree `Eᵢ`. -/
def powerTables : List (ZPoly × Nat) → List Nat → List (List ZPoly)
  | c :: cs, E :: Es => clearedPowers c.1 c.2 E :: powerTables cs Es
  | [], _ => []
  | _ :: _, [] => []

/-- `∏ᵢ aᵢ^{eᵢ} dᵢ^{Eᵢ - eᵢ}` for one exponent list `e`, read off the tables (`powerTables`).
Exponents beyond the tables must be zero, otherwise the value is zero; each `eᵢ` must be at
most `Eᵢ`. -/
def termValue : List (List ZPoly) → List Nat → ZPoly
  | t :: ts, e => t.getD (e.headD 0) 0 * termValue ts e.tail
  | [], e => if e.all (· == 0) then constZ 1 else 0

/-- `termValue` over array tables, for compiled code: each table read takes constant time,
where `List.getD` walks `eᵢ` cells (`termValueArr_eq`). -/
def termValueArr : List (Array ZPoly) → List Nat → ZPoly
  | t :: ts, e => t[e.headD 0]?.getD 0 * termValueArr ts e.tail
  | [], e => if e.all (· == 0) then constZ 1 else 0

/-- `termValueArr` on the tables converted to arrays is `termValue`. -/
theorem termValueArr_eq : ∀ (tables : List (List ZPoly)) (e : List Nat),
    termValueArr (tables.map List.toArray) e = termValue tables e
  | t :: ts, e => by
    simp only [List.map_cons, termValueArr, termValue, termValueArr_eq ts e.tail,
      List.getElem?_toArray, List.getD_eq_getElem?_getD]
  | [], e => by simp only [List.map_nil, termValueArr, termValue]

/-- `clearedSubst` for compiled code: the tables are converted to arrays once and every term
reads them by `termValueArr` (`clearedSubst_eq_impl`). -/
def clearedSubstImpl (coords : List (ZPoly × Nat)) (f : KPoly) : ZPoly :=
  let tables := (powerTables coords (degrees f)).map List.toArray
  f.foldl (fun acc t => acc + constZ t.2 * termValueArr tables t.1) 0

/-- The cleared substitution `F` of `f` at the coordinates. The powers of each coordinate are
computed once, in `powerTables`, and shared by the terms. Compiled code runs
`clearedSubstImpl` (`clearedSubst_eq_impl`). -/
def clearedSubst (coords : List (ZPoly × Nat)) (f : KPoly) : ZPoly :=
  let tables := powerTables coords (degrees f)
  f.foldl (fun acc t => acc + constZ t.2 * termValue tables t.1) 0

/-- `clearedSubst` is `clearedSubstImpl`; used to compile `clearedSubst`. -/
@[csimp]
theorem clearedSubst_eq_impl : @clearedSubst = @clearedSubstImpl := by
  funext coords f; simp only [clearedSubst, clearedSubstImpl, termValueArr_eq]

/-- The sample is well formed and `θ` is the only root of `m` in the
interval. -/
def check (s : LiteralSample) : Bool :=
  !s.m.isZero && s.coords.all (fun c => decide (0 < c.2)) &&
  match s.interval? with
  | some I => IntTarskiCertificate.check s.m (constZ 1) I 1 s.count
  | none => false

/-- `sign r(θ) = sign` at the (checked) sample: zero for the zero polynomial,
the sign of the constant for a nonzero constant, and otherwise by bisection
(`Enclose.sign`) or, failing that, the Tarski certificate
`TaQ(m, r; lo, hi) = sign`. -/
def remainderOK (s : LiteralSample) (r : ZPoly) (sign : Int) (cert : IntTarskiCertificate) :
    Bool :=
  if r.isZero then sign == 0 else
  if r.size == 1 then sign == (r.coeff 0).sign else
  match s.interval? with
  | some I => (sign != 0 && Enclose.sign s.m r I == sign) ||
      IntTarskiCertificate.check s.m r I sign cert
  | none => false

/-- The witness establishes `sign f(x) = w.sign` at the (checked) sample. -/
def checkSign (s : LiteralSample) (f : KPoly) (w : SignWitness) : Bool :=
  decide (0 < w.scale) &&
  DensePoly.beqCoeffs (DensePoly.scale w.scale (clearedSubst s.coords f))
    (s.m * w.quotient + w.remainder) &&
  s.remainderOK w.remainder w.sign w.cert

end LiteralSample

end Hex.Coverings
