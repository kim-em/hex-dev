/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvPoly

@[expose] public section

/-!
Direct conversion of reflected commutative-ring syntax to `Hex.MvPoly`.

The conversion consumes `Lean.Grind.CommRing.Expr` directly. It normalizes
with `toPoly`, or with `toPolyC c` when characteristic evidence is available
(core's `Expr.toPoly` and `Expr.toPolyC c` with powers computed by `powPoly`),
traverses the resulting `Lean.Grind.CommRing.Poly`, translates each
ordered variable and exponent to a `Hex.Mono n`, maps every integer
coefficient through the requested coefficient map, and builds the polynomial
with `Hex.MvPoly.ofTerms` under the requested monomial comparator. Every
variable bound is checked; an identifier outside the sealed size is reported
as `none` rather than reduced modulo the size.
-/

namespace Hex.Reflect

open Lean.Grind.CommRing

/-- Reflected commutative-ring syntax, shared with `Lean.Meta.Sym.Arith`. -/
abbrev RingExpr := Lean.Grind.CommRing.Expr

namespace RingExpr

/-- Number of reflected syntax nodes. -/
def size : RingExpr → Nat
  | .num _ | .natCast _ | .intCast _ | .var _ => 1
  | .neg a => size a + 1
  | .pow a _ => size a + 1
  | .add a b | .sub a b | .mul a b => size a + size b + 1

/-- One more than the largest variable identifier, or zero without
variables. -/
def varBound : RingExpr → Nat
  | .num _ | .natCast _ | .intCast _ => 0
  | .var i => i + 1
  | .neg a => varBound a
  | .pow a _ => varBound a
  | .add a b | .sub a b | .mul a b => Nat.max (varBound a) (varBound b)

/-- `b ^ k` saturating at `cap`, by square and multiply on saturated values,
so it performs `O(log k)` multiplications and never computes a value larger
than `cap * cap`. Bases `0` and `1` are answered without the loop. -/
def satPow (cap b k : Nat) : Nat :=
  if k = 0 then Nat.min 1 cap else if b ≤ 1 then Nat.min b cap else go (Nat.min b cap) k 1
where
  /-- `acc * base ^ k`, saturating at `cap`. -/
  go (base k acc : Nat) : Nat :=
    if acc ≥ cap then cap
    else if _h : k = 0 then acc
    else
      go (Nat.min (base * base) cap) (k / 2)
        (if k % 2 = 1 then Nat.min (acc * base) cap else acc)
  termination_by k
  decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by decide)

/-- Upper bounds on the number of monomials and on the bit size of any
coefficient produced by expansion, in one pass, saturating at `cap`. Sums add
term counts and products multiply them; a literal power raises the count to
that power. Collecting `t` like products grows a coefficient by `⌈log2 t⌉`
bits, nothing for a single term; the bit bound charges one bit per addition,
sums bits across products, and multiplies bits by a literal exponent. Each
component is `min cap bound`: it is an upper bound only while it is below
`cap`, and equals `cap` otherwise. -/
def sizeBound (cap : Nat) : RingExpr → Nat × Nat
  | .num k | .intCast k => (Nat.min 1 cap, Nat.min (Nat.log2 k.natAbs + 1) cap)
  | .natCast k => (Nat.min 1 cap, Nat.min (Nat.log2 k + 1) cap)
  | .var _ => (Nat.min 1 cap, Nat.min 1 cap)
  | .neg a => sizeBound cap a
  | .pow a k =>
    let (t, b) := sizeBound cap a
    if k = 0 then (Nat.min 1 cap, Nat.min 1 cap)
    else (satPow cap t k, Nat.min ((b + growth t) * k) cap)
  | .add a b | .sub a b =>
    let (ta, ba) := sizeBound cap a
    let (tb, bb) := sizeBound cap b
    (Nat.min (ta + tb) cap, Nat.min (Nat.max ba bb + 1) cap)
  | .mul a b =>
    let (ta, ba) := sizeBound cap a
    let (tb, bb) := sizeBound cap b
    (Nat.min (ta * tb) cap, Nat.min (ba + bb + growth ta) cap)
where
  /-- Extra bits from collecting up to `t` like monomials: a sum of `t`
  coefficients below `2 ^ b` is below `2 ^ (b + ⌈log2 t⌉)`. -/
  growth (t : Nat) : Nat := if t ≤ 1 then 0 else Nat.log2 (t - 1) + 1

/-- The first component of `sizeBound`: the number of monomials produced by
expansion, saturating at `cap`. Unused; scheduled for removal. -/
@[deprecated "unused; use `(sizeBound cap e).1`" (since := "2026-12-18")]
def termBound (cap : Nat) (e : RingExpr) : Nat := (sizeBound cap e).1

/-- The bit size of any coefficient produced by expansion is at most
`coeffBitBound cap e` whenever that value is below `cap`; the result saturates,
so it is `min cap bound` for the structural bound `bound`. -/
def coeffBitBound (cap : Nat) (e : RingExpr) : Nat := (sizeBound cap e).2

end RingExpr

/-- The exponent list of an ordered Grind monomial over `n` variables, or
`none` when a variable is out of range: every power adds its exponent to one
entry of the all-zero list. This is the specification of `expsFrom`, which
builds the same list in one pass. -/
def monoExps? (n : Nat) : Mon → Option (List Nat)
  | .unit => some (List.replicate n 0)
  | .mult pw m => if pw.x < n then (monoExps? n m).map (·.modify pw.x (· + pw.k)) else none

/-- A specification exponent list has one entry per variable. -/
theorem length_monoExps {n : Nat} : ∀ {m : Mon} {l : List Nat}, monoExps? n m = some l → l.length = n
  | .unit, l, h => by simp only [monoExps?, Option.some.injEq] at h; subst h; simp
  | .mult pw m, l, h => by
    simp only [monoExps?] at h
    split at h
    · obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.mp h
      rw [List.length_modify, length_monoExps h']
    · cases h

/-- The exponents at positions `pos, …, n - 1` of a Grind monomial whose
variables strictly increase from `pos` and stay below `n`, or `none`
otherwise. Normalized Grind monomials list their variables in strictly
increasing order, so one pass over the monomial and the exponent list
suffices: `O(n + v)` for a monomial in `v` variables. -/
def expsFrom (n : Nat) : Nat → Mon → Option (List Nat)
  | pos, .unit => some (List.replicate (n - pos) 0)
  | pos, .mult pw m =>
    if Nat.ble pos pw.x && Nat.blt pw.x n then
      (expsFrom n (pw.x + 1) m).map fun rest => List.replicate (pw.x - pos) 0 ++ pw.k :: rest
    else none

private theorem modify_replicate_append (k : Nat) (rest : List Nat) : ∀ x : Nat,
    (List.replicate (x + 1) 0 ++ rest).modify x (· + k) = List.replicate x 0 ++ k :: rest
  | 0 => by simp
  | x + 1 => by
    rw [List.replicate_succ, List.cons_append, List.modify_succ_cons,
      modify_replicate_append k rest x]
    simp [List.replicate_succ]

/-- The one-pass exponent list agrees with its specification. -/
theorem monoExps_of_expsFrom {n : Nat} : ∀ {m : Mon} {pos : Nat} {l : List Nat},
    pos ≤ n → expsFrom n pos m = some l → monoExps? n m = some (List.replicate pos 0 ++ l)
  | .unit, pos, l, hpos, h => by
    simp only [expsFrom, Option.some.injEq] at h
    subst h
    simp only [monoExps?, Option.some.injEq, List.replicate_append_replicate]
    congr 1
    omega
  | .mult pw m, pos, l, hpos, h => by
    simp only [expsFrom] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hc
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := monoExps_of_expsFrom (by omega) hrest
      simp only [monoExps?, hc.2, ite_true, ih, Option.map_some, Option.some.injEq]
      rw [modify_replicate_append, ← List.append_assoc, List.replicate_append_replicate]
      congr 2
      omega
    · cases h

/-- The one-pass exponent list from position `0` has one entry per variable. -/
theorem length_expsFrom {n : Nat} {m : Mon} {l : List Nat} (h : expsFrom n 0 m = some l) :
    l.length = n := by
  simpa using length_monoExps (monoExps_of_expsFrom (Nat.zero_le n) h)

/-- An exponent list of length `n` as a monomial (the zero monomial for any
other length, which `monoExps?` never produces). -/
def toMono (n : Nat) (l : List Nat) : Mono n :=
  if h : l.length = n then ⟨⟨l⟩, h⟩ else Mono.zero

/-- The monomial of the specification `monoExps?`. -/
def monoSpec? (n : Nat) (m : Mon) : Option (Mono n) :=
  (monoExps? n m).map (toMono n)

/-- Translate a Grind monomial into an exponent vector, checking every
variable against the sealed size `n`. A monomial with strictly increasing
variables, the form Grind's normalizers produce, is translated in one pass;
any other monomial falls back to the specification `monoSpec?`. -/
def monoOfMon? (n : Nat) (m : Mon) : Option (Mono n) :=
  match h : expsFrom n 0 m with
  | some l => some ⟨⟨l⟩, length_expsFrom h⟩
  | none => monoSpec? n m

/-- The one-pass translation agrees with the specification on every monomial. -/
theorem monoOfMon_eq (n : Nat) (m : Mon) : monoOfMon? n m = monoSpec? n m := by
  unfold monoOfMon?
  split
  · next l hl =>
    have hs := monoExps_of_expsFrom (Nat.zero_le n) hl
    simp only [List.replicate_zero, List.nil_append] at hs
    simp [monoSpec?, hs, toMono, length_expsFrom hl]
  · rfl

/-- The unit monomial is the zero exponent vector. -/
theorem monoSpec?_unit (n : Nat) : monoSpec? n .unit = some Mono.zero := by
  simp only [monoSpec?, monoExps?, Option.map_some, Option.some.injEq, toMono,
    List.length_replicate, dite_true]
  apply Vector.ext
  intro i hi
  change (List.replicate n 0)[i]'(by simpa using hi) = _
  simp [Mono.zero]

/-- Adding `k` to entry `x` of an exponent list of length `n` multiplies its
monomial by the `k`-th power of variable `x`. -/
theorem toMono_modify {n : Nat} (x k : Nat) (hx : x < n) (l : List Nat) (hl : l.length = n) :
    toMono n (l.modify x (· + k)) = Mono.mul (Mono.scale k (Mono.unit ⟨x, hx⟩)) (toMono n l) := by
  have hb : (l.modify x (· + k)).length = n := by rw [List.length_modify, hl]
  simp only [toMono, hb, hl, dite_true]
  apply Vector.ext
  intro i hi
  change (l.modify x (· + k))[i]'(by rw [hb]; exact hi) = _
  rw [List.getElem_modify]
  have := Mono.getElem_mul (Mono.scale k (Mono.unit ⟨x, hx⟩)) ⟨⟨l⟩, hl⟩ ⟨i, hi⟩
  simp only [Fin.getElem_fin] at this
  rw [this]
  have hs := Mono.getElem_scale k (Mono.unit ⟨x, hx⟩ : Mono n) ⟨i, hi⟩
  have hu := Mono.getElem_unit (⟨x, hx⟩ : Fin n) ⟨i, hi⟩
  simp only [Fin.getElem_fin] at hs hu
  rw [hs, hu]
  change _ = k * _ + l[i]
  simp only [Fin.mk.injEq]
  by_cases h : x = i
  · subst h; simp; omega
  · simp [h, Ne.symm h]

/-- The specification of a product monomial: the power of an in-range variable
times the specification of the rest, and `none` for an out-of-range variable. -/
theorem monoSpec?_mult (n : Nat) (pw : Power) (m : Mon) :
    monoSpec? n (.mult pw m) =
      if h : pw.x < n then
        (monoSpec? n m).map fun rest => Mono.mul (Mono.scale pw.k (Mono.unit ⟨pw.x, h⟩)) rest
      else none := by
  unfold monoSpec?
  by_cases hx : pw.x < n
  · simp only [monoExps?, hx, ite_true, dite_true]
    cases hm : monoExps? n m with
    | none => rfl
    | some l =>
      simp only [Option.map_some, Option.some.injEq]
      exact toMono_modify _ _ hx l (length_monoExps hm)
  · simp [monoExps?, hx]

/-- Translate a Grind polynomial into a term list over exponent vectors,
checking every variable against the sealed size `n`. Monomials in Grind's
increasing variable order take the one-pass path of `monoOfMon?`. -/
def polyTerms? (n : Nat) : Poly → Option (List (Mono n × Int))
  | .num k => some (if k = 0 then [] else [(Mono.zero, k)])
  | .add k m p => do
    let mo ← monoOfMon? n m
    let rest ← polyTerms? n p
    return (mo, k) :: rest

/-- Every variable of a Grind monomial is below `n`. -/
def monVarsBelow (n : Nat) : Mon → Bool
  | .unit => true
  | .mult pw m => Nat.blt pw.x n && monVarsBelow n m

/-- Every variable of a Grind polynomial is below `n`. The check reads the
sparse polynomial once, so it costs time proportional to its size rather than
to `n` times its number of terms. -/
def varsBelow (n : Nat) : Poly → Bool
  | .num _ => true
  | .add _ m p => monVarsBelow n m && varsBelow n p

/-- A monomial whose variables are all below `n` has a specification. -/
theorem monoSpec?_isSome {n : Nat} : ∀ {m : Mon}, monVarsBelow n m = true →
    (monoSpec? n m).isSome
  | .unit, _ => by simp [monoSpec?_unit]
  | .mult pw m, h => by
    simp only [monVarsBelow, Bool.and_eq_true, Nat.blt_eq] at h
    rw [monoSpec?_mult, dif_pos h.1, Option.isSome_map]
    exact monoSpec?_isSome h.2

/-- A polynomial whose variables are all below `n` translates to a term list. -/
theorem polyTerms?_isSome {n : Nat} : ∀ {p : Poly}, varsBelow n p = true →
    (polyTerms? n p).isSome
  | .num _, _ => rfl
  | .add k m p, h => by
    simp only [varsBelow, Bool.and_eq_true] at h
    have hm : (monoOfMon? n m).isSome := by rw [monoOfMon_eq]; exact monoSpec?_isSome h.1
    obtain ⟨mo, hmo⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨rest, hrest⟩ := Option.isSome_iff_exists.mp (polyTerms?_isSome h.2)
    simp [polyTerms?, hmo, hrest]

/-! # Powers with bounded kernel recursion

Core's `Poly.pow p k` is `p.mul (p.pow (k - 1))`. The kernel evaluates it lazily,
so a proof that replays it nests `k` products and stops with a deep-recursion
error once `k` passes a few hundred. `powPoly` computes the same powers without
that nesting. A power of a polynomial with one term is computed by squaring on
the bits of the exponent, which costs `log k` products of single terms and
nests one level per bit. Any other base is multiplied by `p` the same
`k - 1` times as `Poly.pow`, in the same order, so the result is `Poly.pow p k`
(`mulRuns_eq_pow`); the products are grouped in runs of `powRun` steps, and the
accumulator is evaluated in full between runs, so the kernel never nests more
than one run of unevaluated products, whatever the exponent. -/

/-- The number of products by the base between two full evaluations of the
accumulator. A run of `64` keeps the kernel's recursion depth well below the
default `maxRecDepth`, and its kernel time is within the measurement spread of
core's `Poly.pow` (`reports/hex-reflect-performance.md`, "Kernel replay of
powers in normalization"). -/
def powRun : Nat := 64

/-- A sum over every coefficient, variable and exponent of a monomial. -/
def monWeight : Mon → Nat
  | .unit => 0
  | .mult pw m => pw.x + pw.k + monWeight m

/-- A sum over every coefficient, variable and exponent of a polynomial.
Reducing it to a numeral evaluates the whole polynomial. -/
def weight : Poly → Nat
  | .num k => k.natAbs
  | .add k m p => k.natAbs + monWeight m + weight p

/-- `j` products by `p` into `acc`: `p * (p * ⋯ (p * acc))`. -/
def mulRun (mul : Poly → Poly → Poly) (p : Poly) : Nat → Poly → Poly
  | 0, acc => acc
  | j + 1, acc => mulRun mul p j (mul p acc)

/-- `r` products by `p` into `acc`, in runs of `powRun` products with the
accumulator evaluated in full between runs. `fuel` bounds the number of runs;
the result does not depend on it (`mulRuns_eq_mulRun`). -/
def mulRuns (mul : Poly → Poly → Poly) (p : Poly) : Nat → Nat → Poly → Poly
  | 0, r, acc => mulRun mul p r acc
  | fuel + 1, r, acc =>
    if Nat.ble r powRun then mulRun mul p r acc else
      let a := mulRun mul p powRun acc
      match weight a with
      | 0 => mulRuns mul p fuel (r - powRun) a
      | _ + 1 => mulRuns mul p fuel (r - powRun) a

/-- `p ^ n` by squaring on the binary digits of `n`. The first argument is fuel
for structural recursion: each step halves `n`, so `powSq mul p n n` recurses
once per bit of `n`. -/
def powSq (mul : Poly → Poly → Poly) (p : Poly) : Nat → Nat → Poly
  | 0, _ => .num 1
  | fuel + 1, n =>
    if n == 0 then .num 1 else if n == 1 then p else
      let h := powSq mul p fuel (n / 2)
      if n % 2 == 0 then mul h h else mul p (mul h h)

/-- Whether a polynomial has a single term, a constant or one monomial. -/
def isTerm : Poly → Bool
  | .num _ => true
  | .add _ _ (.num c) => c == 0
  | _ => false

/-- The coefficient of the first term. -/
def headCoeff : Poly → Int
  | .num k | .add k _ _ => k

/-- `p ^ n` for the product `mul`: by squaring when `p` has one term, and by
`n - 1` products by `p` in runs otherwise. -/
def powPoly (mul : Poly → Poly → Poly) (p : Poly) (n : Nat) : Poly :=
  if n == 0 then .num 1
  else if isTerm p then powSq mul p n n
  else mulRuns mul p n (n - 1) p

/-- `m ^ k` by squaring with `Nat.mul`, for `k < 2 ^ fuel` (`sqPow_eq`). -/
def sqPow (m : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, k =>
    bif k == 0 then 1 else
      let h := sqPow m fuel (k / 2)
      bif k % 2 == 0 then h * h else h * h * m

/-- `m ^ k`. A base of `0` or `1` is its own power at `k ≠ 0`; any other base
uses `Nat.pow` up to the exponent `2 ^ 24` and squaring by `Nat.mul` above it
(`natPow_eq`). The kernel evaluates `Nat.pow` of a base above `1` only while
the base's size in bytes times the exponent is at most `2 ^ 27` (the exponent
`2 ^ 24` for a one-word base; the `kernelNumeralBits` guard keeps a larger base
within it) and refuses it from `2 ^ 32` even at base `1`, and Lean's native
`Nat.pow` aborts from the exponent `2 ^ 32` at a base above `1`; `Nat.mul` has
neither limit. -/
def natPow (m k : Nat) : Nat :=
  bif Nat.ble m 1 then (bif k == 0 then 1 else m)
  else bif Nat.ble k 16777216 then m ^ k else sqPow m (Nat.log2 k + 1) k

/-- The power `n ^ k` of an integer literal: `Int.pow` with `natPow` for
`Nat.pow`: at a nonzero exponent, however large, a power of `0` or `1` is the
base itself and a power of `-1` follows the parity of `k` (`litPow_eq`). -/
def litPow : Int → Nat → Int
  | .ofNat m, k => .ofNat (natPow m k)
  | .negSucc m, k =>
    bif k % 2 == 0 then .ofNat (natPow (m + 1) k) else -.ofNat (natPow (m + 1) k)

/-- `sqPow` is `Nat.pow`. -/
theorem sqPow_eq (m : Nat) : ∀ fuel k, k < 2 ^ fuel → sqPow m fuel k = m ^ k
  | 0, k, h => by simp at h; subst h; rfl
  | fuel + 1, k, h => by
    unfold sqPow
    cases hk : k == 0
    · have hk : k ≠ 0 := by simpa using hk
      have ih := sqPow_eq m fuel (k / 2) (by rw [Nat.pow_succ] at h; omega)
      simp only [ih, Bool.cond_false]
      cases h2 : k % 2 == 0
      · have : k % 2 = 1 := by simp at h2; omega
        simp only [Bool.cond_false]
        rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_succ]
        congr 1; omega
      · have : k % 2 = 0 := by simpa using h2
        simp only [Bool.cond_true]
        rw [← Nat.pow_two, ← Nat.pow_mul]
        congr 1; omega
    · obtain rfl : k = 0 := by simpa using hk
      rfl

/-- `natPow` is `Nat.pow`. -/
theorem natPow_eq (m k : Nat) : natPow m k = m ^ k := by
  unfold natPow
  cases h : Nat.ble m 1
  · cases Nat.ble k 16777216
    · exact sqPow_eq m _ k Nat.lt_log2_self
    · rfl
  · have hm : m ≤ 1 := Nat.le_of_ble_eq_true h
    cases hk : k == 0
    · have hk : k ≠ 0 := by simpa using hk
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · exact (Nat.zero_pow (Nat.pos_of_ne_zero hk)).symm
      · exact (Nat.one_pow k).symm
    · obtain rfl : k = 0 := by simpa using hk
      simp

/-- `litPow` is `Int.pow`. -/
theorem litPow_eq (n : Int) (k : Nat) : litPow n k = n ^ k := by
  cases n with
  | ofNat m => show Int.ofNat (natPow m k) = Int.pow (Int.ofNat m) k; rw [natPow_eq]; rfl
  | negSucc m =>
    show _ = Int.pow (Int.negSucc m) k
    simp only [litPow, Int.pow, natPow_eq, Int.natAbs]
    cases h : k % 2 == 0 <;> simp_all

/-- Core's `Expr.toPoly`, with every power other than one of a numeral or a
variable computed by `powPoly`. -/
def toPoly : RingExpr → Poly
  | .num k => .num k
  | .intCast k => .num k
  | .natCast k => .num k
  | .var x => Poly.ofVar x
  | .add a b => (toPoly a).combine (toPoly b)
  | .mul a b => (toPoly a).mul (toPoly b)
  | .neg a => (toPoly a).mulConst (-1)
  | .sub a b => (toPoly a).combine ((toPoly b).mulConst (-1))
  | .pow a k =>
    bif k == 0 then
      .num 1
    else match a with
    | .num n => .num (litPow n k)
    | .intCast n => .num (litPow n k)
    | .natCast n => .num (litPow n k)
    | .var x => Poly.ofMon (.mult {x, k} .unit)
    | a => powPoly Poly.mul (toPoly a) k

/-- Core's `Expr.toPolyC c`, with every power other than one of a numeral or a
variable computed by `powPoly`. -/
def toPolyC (c : Nat) : RingExpr → Poly
  | .num k => .num (k % c)
  | .natCast k => .num (k % c)
  | .intCast k => .num (k % c)
  | .var x => Poly.ofVar x
  | .add a b => (toPolyC c a).combineC (toPolyC c b) c
  | .mul a b => (toPolyC c a).mulC (toPolyC c b) c
  | .neg a => (toPolyC c a).mulConstC (-1) c
  | .sub a b => (toPolyC c a).combineC ((toPolyC c b).mulConstC (-1) c) c
  | .pow a k =>
    bif k == 0 then
      .num 1
    else match a with
    | .num n => .num (litPow n k % c)
    | .var x => Poly.ofMon (.mult {x, k} .unit)
    | a => powPoly (fun p q => p.mulC q c) (toPolyC c a) k

/-- `j` products by `p` from `p.pow (i + 1)` reach `p.pow (i + 1 + j)`. -/
theorem mulRun_pow (p : Poly) : ∀ j i, mulRun Poly.mul p j (p.pow (i + 1)) = p.pow (i + 1 + j)
  | 0, _ => rfl
  | j + 1, i => by
    show mulRun Poly.mul p j (p.mul (p.pow (i + 1))) = _
    rw [show p.mul (p.pow (i + 1)) = p.pow (i + 1 + 1) from rfl, mulRun_pow p j (i + 1)]
    congr 1
    omega

/-- `j` products by `p` from `p.powC (i + 1) c` reach `p.powC (i + 1 + j) c`. -/
theorem mulRun_powC (c : Nat) (p : Poly) :
    ∀ j i, mulRun (fun p q => p.mulC q c) p j (p.powC (i + 1) c) = p.powC (i + 1 + j) c
  | 0, _ => rfl
  | j + 1, i => by
    show mulRun (fun p q => p.mulC q c) p j (p.mulC (p.powC (i + 1) c) c) = _
    rw [show p.mulC (p.powC (i + 1) c) c = p.powC (i + 1 + 1) c from rfl,
      mulRun_powC c p j (i + 1)]
    congr 1
    omega

/-- Runs of products compose. -/
theorem mulRun_add (mul : Poly → Poly → Poly) (p : Poly) :
    ∀ i j acc, mulRun mul p (i + j) acc = mulRun mul p j (mulRun mul p i acc)
  | 0, j, acc => by simp [mulRun]
  | i + 1, j, acc => by
    rw [show i + 1 + j = (i + j) + 1 by omega]
    exact mulRun_add mul p i j (mul p acc)

/-- Grouping the products into runs does not change them. -/
theorem mulRuns_eq_mulRun (mul : Poly → Poly → Poly) (p : Poly) :
    ∀ fuel r acc, mulRuns mul p fuel r acc = mulRun mul p r acc
  | 0, _, _ => rfl
  | fuel + 1, r, acc => by
    unfold mulRuns
    split
    · rfl
    · rename_i h
      have hr : powRun ≤ r := by simp [Nat.ble_eq] at h; omega
      have := mulRun_add mul p powRun (r - powRun) acc
      rw [show powRun + (r - powRun) = r by omega] at this
      rw [this]
      dsimp only
      split <;> exact mulRuns_eq_mulRun mul p fuel _ _

/-- Runs of integer products from `p` compute core's `Poly.pow`. -/
theorem mulRuns_eq_pow (p : Poly) (n : Nat) (hn : n ≠ 0) :
    mulRuns Poly.mul p n (n - 1) p = p.pow n := by
  rw [mulRuns_eq_mulRun]
  have := mulRun_pow p (n - 1) 0
  rw [show p.pow (0 + 1) = p from rfl, show 0 + 1 + (n - 1) = n by omega] at this
  exact this

/-- Runs of products modulo `c` from `p` compute core's `Poly.powC`. -/
theorem mulRuns_eq_powC (c : Nat) (p : Poly) (n : Nat) (hn : n ≠ 0) :
    mulRuns (fun p q => p.mulC q c) p n (n - 1) p = p.powC n c := by
  rw [mulRuns_eq_mulRun]
  have := mulRun_powC c p (n - 1) 0
  rw [show p.powC (0 + 1) c = p from rfl, show 0 + 1 + (n - 1) = n by omega] at this
  exact this

/-- Normalize reflected syntax, modulo the characteristic when evidence is
available. -/
def normalize (char? : Option Nat) (e : RingExpr) : Poly :=
  match char? with
  | none => toPoly e
  | some c => toPolyC c e

/-! # Interruptible normalization

`normalize` runs `toPoly` or `toPolyC` as one native call, which neither
heartbeats nor cancellation can stop. `normalizeM` computes the same polynomial
step by step: it runs the same `Poly` operations (`combine`, `mulConst`,
`mulMon` and their characteristic forms) in the same order and calls `tick` at
every term of the first factor of every product, at every step of every power
(a product by a base with several terms, or one bit of the exponent of a base
with one term, which it squares), and before every power of a numeral literal
or of a base with one term. Powers of polynomials are computed by loops rather
than by recursive descent, so their stack depth does not grow with the
exponent; a literal power of a base other than `0`, `1` or `-1` above the
exponent `2 ^ 24` squares recursively, one level per bit of the exponent. Each
remaining native call costs time proportional to its operands, which earlier
ticked steps built, except two whose coefficient can be exponentially larger
than the syntax: a power of a numeral literal, which for a base other than `0`,
`1` or `-1` is one native power (a chain of squarings above the exponent
`2 ^ 24`, `natPow`), and a squaring of a base with one term. Each such power is
passed to `guard` before it runs (`NativeStep.power`). Two cases of a base with
one term are exempt: modulo a positive characteristic its coefficients stay
reduced, and with exponent `1` it computes nothing. The squaring of a base with
one term at an exponent `k ≥ 2` is also passed to `guard` (`NativeStep.squaring`)
in every mode, since the kernel replays it one level of recursion per bit of
`k`. With `tick` and `guard` pure,
`normalizeM` is `normalize` (`normalizeM_pure`), and the kernel replays
`normalize` on the result in every proof. -/

/-- Bits of an integer: `Nat.log2 |k| + 1`. -/
def intBits (k : Int) : Nat := Nat.log2 k.natAbs + 1

/-- A power whose coefficient can be exponentially larger than the syntax: a
power of a numeral literal, which normalization evaluates natively (`natPow`),
or the power of the coefficient that squaring a base with one term reaches. -/
structure LiteralPower where
  /-- Bits of the literal or coefficient. -/
  base : Nat
  /-- The exponent. -/
  exponent : Nat
  /-- Whether the base is a numeral literal, rather than the coefficient of a
  base with one term. -/
  literal : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- An upper bound on the bits of the result. A literal of at most one bit
(`0`, `1` or `-1`) keeps one bit at any power. -/
def LiteralPower.bits (s : LiteralPower) : Nat :=
  if s.base ≤ 1 then 1 else s.base * s.exponent

/-- The largest size bound, in bits, of one literal power that normalization
produces for the kernel to check: `2 ^ 29`, a conservative bound below the
kernel's limit (it bounds each power, not the products of powers). The kernel of
Lean 4.37 refuses a numeral above its `LEAN_NAT_MAX_SIZE` limit ("the kernel
refused a `Nat` numeral because its size exceeds the maximum"); at the default
setting a product of `2 ^ 29 + 1` bits is accepted and one of `2 ^ 30 + 1` bits
refused (`reports/bench-results/hex-reflect-kernel-limits/`). The session
declines a literal power whose size bound is above it by name whatever the
budget, since its proof may be refused. -/
def kernelNumeralBits : Nat := 2 ^ 29

/-- A lower bound on the bits of the result: a base of `b ≥ 2` bits is at
least `2 ^ (b - 1)`. -/
def LiteralPower.minBits (s : LiteralPower) : Nat :=
  if s.base ≤ 1 then 1 else (s.base - 1) * s.exponent + 1

/-- The most bits of a numeral the kernel of Lean 4.37 accepts at its default
`LEAN_NAT_MAX_SIZE`: it accepts a numeral of `2 ^ 29 + 1` bits and refuses one
of `2 ^ 30 + 1` bits ("the kernel refused a `Nat` numeral because its size
exceeds the maximum"), so a numeral of more bits than this is refused. -/
def kernelMaxBits : Nat := 2 ^ 30

/-- The most bits of an exponent at which the session lets the kernel replay
the squaring of a base with one term (`powSq`, one level of recursion per bit
and one more per set bit) within a `maxRecDepth` of `depth`: `depth`, a
conservative bound for every bit pattern. Measured on Lean 4.37 with `((1 ^ 1) ^ k) * x`
under `checkProofs` at `depth` 128, 512 and 2048, the last exponent replayed has
about `1.1 * depth` to `1.2 * depth` bits when every bit is set (each set bit
adds a product by the base) and about `3.2 * depth` bits when only the leading
bit is set (`reports/bench-results/hex-reflect-kernel-limits/`); past it the
kernel stops with "deep recursion detected". -/
def squaringBits (depth : Nat) : Nat := depth

/-- The power and its operand sizes, for a decline. -/
def LiteralPower.describe (s : LiteralPower) : String :=
  s!"a power of a {s.base}-bit {if s.literal then "literal" else "coefficient"} \
    to the exponent {s.exponent}"

/-- A step of normalization that is passed to the guard before it runs. -/
inductive NativeStep where
  /-- A power whose coefficient can be exponentially larger than the syntax. -/
  | power (p : LiteralPower)
  /-- The squaring of a base with one term on the bits of `exponent`, which the
  kernel replays one level of recursion per bit (`powSq`). -/
  | squaring (exponent : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The `Poly` operations of one normalization mode: core's integer operations,
or their forms modulo a characteristic. -/
structure PolyOps where
  /-- Sum of two polynomials. -/
  combine : Poly → Poly → Poly
  /-- Product of an integer constant and a polynomial. -/
  mulConst : Int → Poly → Poly
  /-- Product of a coefficient times a monomial and a polynomial. -/
  mulMon : Int → Mon → Poly → Poly

/-- The operations of `toPoly`. -/
def PolyOps.int : PolyOps where
  combine := Poly.combine
  mulConst := Poly.mulConst
  mulMon := Poly.mulMon

/-- The operations of `toPolyC c`. -/
def PolyOps.mod (c : Nat) : PolyOps where
  combine p q := p.combineC q c
  mulConst k p := p.mulConstC k c
  mulMon k m p := p.mulMonC k m c

section NormalizeM

variable {m : Type → Type} [Monad m] (tick : m Unit) (guard : NativeStep → m Unit)

/-- `Poly.mul` (or `Poly.mulC`) of `p₁` and `p₂`, calling `tick` at every term
of `p₁`. -/
def mulM (o : PolyOps) (p₁ p₂ : Poly) : m Poly :=
  go p₁ (.num 0)
where
  /-- Add `p₂` times every term of the first argument to the accumulator, calling
  `tick` at every term. -/
  go : Poly → Poly → m Poly
    | .num k, acc => do
      tick
      pure (o.combine acc (o.mulConst k p₂))
    | .add k mo p, acc => do
      tick
      go p (o.combine acc (o.mulMon k mo p₂))

/-- `Poly.pow` (or `Poly.powC`) by a loop of `k - 1` products, each `p` times
the previous power, calling `tick` at every step. -/
def powM (o : PolyOps) (p : Poly) : Nat → m Poly
  | 0 => pure (.num 1)
  | k + 1 => loop k p
where
  /-- Multiply the accumulator by `p` the given number of times, calling `tick`
  at every step. -/
  loop : Nat → Poly → m Poly
    | 0, acc => pure acc
    | j + 1, acc => do
      tick
      let acc ← mulM tick o p acc
      loop j acc

/-- `powSq mul p n n` for `n ≠ 0` by a loop over the bits of `n` below the
leading one, from the top, calling `tick` at every bit: square, then multiply
by `p` when the bit is set (`Nat.testBit`). It performs the products of `powSq` in the same
order (`powSqM_pure`), at constant stack depth. -/
def powSqM (mul : Poly → Poly → Poly) (p : Poly) (n : Nat) : m Poly :=
  loop (Nat.log2 n) p
where
  /-- Process the bits `i - 1, …, 0` of `n` into the accumulator. -/
  loop : Nat → Poly → m Poly
    | 0, acc => pure acc
    | i + 1, acc => do
      tick
      let sq := mul acc acc
      loop i (if n.testBit i then mul p sq else sq)

/-- `powPoly Poly.mul p k` for `k ≠ 0`, step by step. A base with one term is
squared on the bits of `k`, after the power of its coefficient is passed to
`guard` when `k ≥ 2`, since the last product of the squaring (a square, or the
product by the base after it) is one bignum product whose result has that size,
and then the squaring itself, which the kernel replays one level per bit of `k`;
any other base is the loop `powM`. -/
def powPolyM (p : Poly) (k : Nat) : m Poly :=
  if isTerm p then do
    tick
    unless k == 1 do
      guard (.power ⟨intBits (headCoeff p), k, false⟩)
      guard (.squaring k)
    powSqM tick Poly.mul p k
  else powM tick .int p k

/-- `powPoly` modulo `c` for `k ≠ 0`, step by step. Modulo a positive `c` the
coefficients stay reduced, so the power of the coefficient of a base with one
term is not guarded; modulo `0` nothing is reduced, and it is passed to `guard`
when `k ≥ 2`, as in `powPolyM`. In every mode the squaring is then passed to
`guard` when `k ≥ 2`, as in `powPolyM`. -/
def powPolyCM (c : Nat) (p : Poly) (k : Nat) : m Poly :=
  if isTerm p then do
    tick
    unless k == 1 do
      unless c != 0 do guard (.power ⟨intBits (headCoeff p), k, false⟩)
      guard (.squaring k)
    powSqM tick (fun p q => p.mulC q c) p k
  else powM tick (.mod c) p k

/-- `toPoly`, step by step. -/
def toPolyM : RingExpr → m Poly
  | .num k => pure (.num k)
  | .intCast k => pure (.num k)
  | .natCast k => pure (.num k)
  | .var x => pure (Poly.ofVar x)
  | .add a b => return (← toPolyM a).combine (← toPolyM b)
  | .mul a b => do mulM tick .int (← toPolyM a) (← toPolyM b)
  | .neg a => return (← toPolyM a).mulConst (-1)
  | .sub a b => return (← toPolyM a).combine ((← toPolyM b).mulConst (-1))
  | .pow a k =>
    bif k == 0 then
      pure (.num 1)
    else match a with
    | .num n => do tick; guard (.power ⟨intBits n, k, true⟩); pure (.num (litPow n k))
    | .intCast n => do tick; guard (.power ⟨intBits n, k, true⟩); pure (.num (litPow n k))
    | .natCast n => do tick; guard (.power ⟨intBits n, k, true⟩); pure (.num (litPow n k))
    | .var x => pure (Poly.ofMon (.mult {x, k} .unit))
    | a => do powPolyM tick guard (← toPolyM a) k

/-- `toPolyC c`, step by step. -/
def toPolyCM (c : Nat) : RingExpr → m Poly
  | .num k => pure (.num (k % c))
  | .natCast k => pure (.num (k % c))
  | .intCast k => pure (.num (k % c))
  | .var x => pure (Poly.ofVar x)
  | .add a b => return (← toPolyCM c a).combineC (← toPolyCM c b) c
  | .mul a b => do mulM tick (.mod c) (← toPolyCM c a) (← toPolyCM c b)
  | .neg a => return (← toPolyCM c a).mulConstC (-1) c
  | .sub a b => return (← toPolyCM c a).combineC ((← toPolyCM c b).mulConstC (-1) c) c
  | .pow a k =>
    bif k == 0 then
      pure (.num 1)
    else match a with
    | .num n => do tick; guard (.power ⟨intBits n, k, true⟩); pure (.num (litPow n k % c))
    | .var x => pure (Poly.ofMon (.mult {x, k} .unit))
    | a => do powPolyCM tick guard c (← toPolyCM c a) k

/-- `normalize`, step by step: `toPoly`, or `toPolyC c` when `char? = some c`,
computed with the same `Poly` operations in the same order. `tick` runs at
every term of the first factor of every product, at every step of every power
and before every power of a numeral literal or of a base with one term; `guard`
receives every power of a numeral literal, every power above `1` of the
coefficient of a base with one term except modulo a positive characteristic,
and every squaring of a base with one term at an exponent above `1`, before it
runs. With both pure
it is `normalize` (`normalizeM_pure`). -/
def normalizeM (char? : Option Nat) (e : RingExpr) : m Poly :=
  match char? with
  | none => toPolyM tick guard e
  | some c => toPolyCM tick guard c e

end NormalizeM

/-- With a pure `tick`, `mulM` with core's integer operations is `Poly.mul`. -/
theorem mulM_int (p₁ p₂ : Poly) :
    mulM (m := Id) (pure ()) .int p₁ p₂ = p₁.mul p₂ := by
  unfold mulM Poly.mul
  generalize Poly.num 0 = acc
  induction p₁ generalizing acc with
  | num k => rfl
  | add k mo p ih => exact ih _

/-- With a pure `tick`, `mulM` with the operations modulo `c` is `Poly.mulC`. -/
theorem mulM_mod (c : Nat) (p₁ p₂ : Poly) :
    mulM (m := Id) (pure ()) (.mod c) p₁ p₂ = p₁.mulC p₂ c := by
  unfold mulM Poly.mulC
  generalize Poly.num 0 = acc
  induction p₁ generalizing acc with
  | num k => rfl
  | add k mo p ih => exact ih _

/-- With a pure `tick` and integer operations, `j` steps of the power loop from
`p.pow (i + 1)` reach `p.pow (i + 1 + j)`. -/
theorem powM_loop_int (p : Poly) :
    ∀ j i, powM.loop (m := Id) (pure ()) .int p j (p.pow (i + 1)) =
      p.pow (i + 1 + j)
  | 0, _ => rfl
  | j + 1, i => by
    show powM.loop (m := Id) (pure ()) .int p j
      (mulM (m := Id) (pure ()) .int p (p.pow (i + 1))) = _
    rw [mulM_int, show p.mul (p.pow (i + 1)) = p.pow (i + 1 + 1) from rfl,
      powM_loop_int p j (i + 1)]
    congr 1
    omega

/-- With a pure `tick` and the operations modulo `c`, `j` steps of the power loop
from `p.powC (i + 1) c` reach `p.powC (i + 1 + j) c`. -/
theorem powM_loop_mod (c : Nat) (p : Poly) :
    ∀ j i, powM.loop (m := Id) (pure ()) (.mod c) p j (p.powC (i + 1) c) =
      p.powC (i + 1 + j) c
  | 0, _ => rfl
  | j + 1, i => by
    show powM.loop (m := Id) (pure ()) (.mod c) p j
      (mulM (m := Id) (pure ()) (.mod c) p (p.powC (i + 1) c)) = _
    rw [mulM_mod, show p.mulC (p.powC (i + 1) c) c = p.powC (i + 1 + 1) c from rfl,
      powM_loop_mod c p j (i + 1)]
    congr 1
    omega

/-- With a pure `tick`, `powM` with core's integer operations is `Poly.pow`. -/
theorem powM_int (p : Poly) (k : Nat) :
    powM (m := Id) (pure ()) .int p k = p.pow k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h := powM_loop_int p k 0
    rw [show p.pow (0 + 1) = p from rfl, show 0 + 1 + k = k + 1 by omega] at h
    exact h

/-- With a pure `tick`, `powM` with the operations modulo `c` is `Poly.powC`. -/
theorem powM_mod (c : Nat) (p : Poly) (k : Nat) :
    powM (m := Id) (pure ()) (.mod c) p k = p.powC k c := by
  cases k with
  | zero => rfl
  | succ k =>
    have h := powM_loop_mod c p k 0
    rw [show p.powC (0 + 1) c = p from rfl, show 0 + 1 + k = k + 1 by omega] at h
    exact h

/-- Squaring with more fuel than the exponent does not depend on the fuel. -/
theorem powSq_fuel (mul : Poly → Poly → Poly) (p : Poly) :
    ∀ fuel n, n ≤ fuel → powSq mul p fuel n = powSq mul p n n := by
  suffices h : ∀ fuel₁ fuel₂ n, n ≤ fuel₁ → n ≤ fuel₂ →
      powSq mul p fuel₁ n = powSq mul p fuel₂ n from
    fun fuel n hn => h fuel n n hn (Nat.le_refl n)
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ n h₁ h₂
    obtain rfl : n = 0 := by omega
    cases fuel₂ <;> simp [powSq]
  | succ f₁ ih =>
    intro fuel₂ n h₁ h₂
    cases fuel₂ with
    | zero => obtain rfl : n = 0 := by omega
              simp [powSq]
    | succ f₂ =>
      simp only [powSq]
      split
      · rfl
      split
      · rfl
      · next h0 h1 =>
        have : n ≠ 0 := by simpa using h0
        rw [ih f₂ (n / 2) (by omega) (by omega)]

/-- One step of squaring: `p ^ n` from `p ^ (n / 2)` for `n ≥ 2`. -/
theorem powSq_step (mul : Poly → Poly → Poly) (p : Poly) (n : Nat) (hn : 2 ≤ n) :
    powSq mul p n n =
      if n % 2 == 0 then mul (powSq mul p (n / 2) (n / 2)) (powSq mul p (n / 2) (n / 2))
      else mul p (mul (powSq mul p (n / 2) (n / 2)) (powSq mul p (n / 2) (n / 2))) := by
  obtain ⟨f, rfl⟩ : ∃ f, n = f + 1 := ⟨n - 1, by omega⟩
  conv => lhs; unfold powSq
  have h0 : (f + 1 == 0) = false := by simp
  have h1 : (f + 1 == 1) = false := by simp; omega
  simp only [h0, h1, Bool.false_eq_true, ite_false]
  rw [powSq_fuel mul p f ((f + 1) / 2) (by omega)]

/-- `n / 2 ^ i` is at least `2` below the leading bit. -/
private theorem two_le_div_pow (n i : Nat) (hi : i < Nat.log2 n) : 2 ≤ n / 2 ^ i := by
  have hn : n ≠ 0 := by intro h; subst h; simp at hi
  have hlog := Nat.log2_self_le hn
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos i)]
  calc 2 * 2 ^ i = 2 ^ (i + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right (by decide) hi
    _ ≤ n := hlog

/-- The bit loop from `p ^ (n / 2 ^ i)` reaches `p ^ n`. -/
theorem powSqM_loop_pure (mul : Poly → Poly → Poly) (p : Poly) (n : Nat) :
    ∀ i, i ≤ Nat.log2 n →
      powSqM.loop (m := Id) (pure ()) mul p n i (powSq mul p (n / 2 ^ i) (n / 2 ^ i)) =
        powSq mul p n n
  | 0, _ => by simp only [powSqM.loop, Nat.pow_zero, Nat.div_one]; rfl
  | i + 1, hi => by
    show powSqM.loop (m := Id) (pure ()) mul p n i
      (if n.testBit i then mul p (mul _ _) else mul _ _) = _
    have hdiv : n / 2 ^ (i + 1) = n / 2 ^ i / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hstep := powSq_step mul p (n / 2 ^ i) (two_le_div_pow n i (by omega))
    rw [hdiv, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;>
      simp only [h, beq_self_eq_true, ite_true, decide_true, decide_false,
        Nat.zero_ne_one, Nat.reduceBEq, Bool.false_eq_true, ite_false] at hstep ⊢ <;>
      rw [← hstep] <;> exact powSqM_loop_pure mul p n i (by omega)

/-- With a pure `tick`, `powSqM` is `powSq`. -/
theorem powSqM_pure (mul : Poly → Poly → Poly) (p : Poly) (n : Nat) (hn : n ≠ 0) :
    powSqM (m := Id) (pure ()) mul p n = powSq mul p n n := by
  have h1 : n / 2 ^ Nat.log2 n = 1 := by
    have hlo := Nat.log2_self_le hn
    have hhi := Nat.lt_log2_self (n := n)
    apply Nat.le_antisymm
    · have : n < 2 * 2 ^ Nat.log2 n := by rw [← Nat.pow_succ']; exact hhi
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega))
    · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by omega)
  have := powSqM_loop_pure mul p n (Nat.log2 n) (Nat.le_refl _)
  rw [h1] at this
  have hp : powSq mul p 1 1 = p := by simp [powSq]
  rw [hp] at this
  exact this

/-- With pure `tick` and `guard`, `powPolyM` is `powPoly Poly.mul`. -/
theorem powPolyM_int (p : Poly) (k : Nat) :
    powPolyM (m := Id) (pure ()) (fun _ => pure ()) p (k + 1) = powPoly Poly.mul p (k + 1) := by
  unfold powPolyM powPoly
  simp only [Nat.add_one_ne_zero, beq_iff_eq, ite_false]
  split
  · split <;> exact powSqM_pure _ _ _ (Nat.add_one_ne_zero k)
  · rw [powM_int, mulRuns_eq_pow p _ (Nat.add_one_ne_zero k)]

/-- With pure `tick` and `guard`, `powPolyCM c` is `powPoly` modulo `c`. -/
theorem powPolyCM_mod (c : Nat) (p : Poly) (k : Nat) :
    powPolyCM (m := Id) (pure ()) (fun _ => pure ()) c p (k + 1) =
      powPoly (fun p q => p.mulC q c) p (k + 1) := by
  unfold powPolyCM powPoly
  simp only [Nat.add_one_ne_zero, beq_iff_eq, ite_false]
  split
  · split <;> (try split) <;> exact powSqM_pure _ _ _ (Nat.add_one_ne_zero k)
  · rw [powM_mod, mulRuns_eq_powC c p _ (Nat.add_one_ne_zero k)]

/-- With pure `tick` and `guard`, `toPolyM` is `toPoly`. -/
theorem toPolyM_pure (e : RingExpr) :
    toPolyM (m := Id) (pure ()) (fun _ => pure ()) e = toPoly e := by
  induction e with
  | num | intCast | natCast | var => rfl
  | add a b iha ihb => simp only [toPolyM, iha, ihb]; rfl
  | mul a b iha ihb =>
    simp only [toPolyM, iha, ihb]
    exact mulM_int _ _
  | neg a ih => simp only [toPolyM, ih]; rfl
  | sub a b iha ihb => simp only [toPolyM, iha, ihb]; rfl
  | pow a k ih =>
    cases k with
    | zero => rw [toPolyM.eq_def]; rfl
    | succ k =>
      cases a <;> first
        | rfl
        | (simp only [toPolyM] at ih ⊢; rw [ih]; simp only [powPolyM_int]; rfl)

/-- With pure `tick` and `guard`, `toPolyCM c` is `toPolyC c`. -/
theorem toPolyCM_pure (c : Nat) (e : RingExpr) :
    toPolyCM (m := Id) (pure ()) (fun _ => pure ()) c e = toPolyC c e := by
  induction e with
  | num | intCast | natCast | var => rfl
  | add a b iha ihb => simp only [toPolyCM, iha, ihb]; rfl
  | mul a b iha ihb =>
    simp only [toPolyCM, iha, ihb]
    exact mulM_mod _ _ _
  | neg a ih => simp only [toPolyCM, ih]; rfl
  | sub a b iha ihb => simp only [toPolyCM, iha, ihb]; rfl
  | pow a k ih =>
    cases k with
    | zero => rw [toPolyCM.eq_def]; rfl
    | succ k =>
      cases a <;> first
        | rfl
        | (simp only [toPolyCM] at ih ⊢; rw [ih]; simp only [powPolyCM_mod]; rfl)

/-- With pure `tick` and `guard`, `normalizeM` is `normalize`. -/
theorem normalizeM_pure (char? : Option Nat) (e : RingExpr) :
    normalizeM (m := Id) (pure ()) (fun _ => pure ()) char? e = normalize char? e := by
  cases char? with
  | none => exact toPolyM_pure e
  | some c => exact toPolyCM_pure c e

/-- The term list of a reflected expression over a sealed environment of size
`n`, or `none` when the syntax mentions a variable outside it, even one that
normalization cancels. -/
def convertTerms? (n : Nat) (char? : Option Nat) (e : RingExpr) :
    Option (List (Mono n × Int)) :=
  if Nat.ble (RingExpr.varBound e) n then polyTerms? n (normalize char? e) else none

/-- A successful `convertTerms?` is the term list `polyTerms?` reads off the
normalized polynomial. -/
theorem polyTerms_of_convertTerms {n : Nat} {char? : Option Nat} {e : RingExpr}
    {ts : List (Mono n × Int)} (h : convertTerms? n char? e = some ts) :
    polyTerms? n (normalize char? e) = some ts := by
  unfold convertTerms? at h
  split at h
  · exact h
  · cases h

/-- Build the polynomial from integer-coefficient terms through a coefficient
map, merging monomials that became equal and dropping coefficients mapped to
zero. -/
def ofIntTerms {n : Nat} {C : Type} [Zero C] [Add C] [BEq C] [LawfulBEq C]
    {cmp : Mono n → Mono n → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (ofInt : Int → C) (ts : List (Mono n × Int)) : MvPoly n C cmp :=
  MvPoly.ofTerms (ts.map fun t => (t.1, ofInt t.2))

/-- Direct conversion of reflected syntax to a polynomial over a sealed
environment of size `n`. Use `convertTerms?` followed by `ofIntTerms`. -/
@[deprecated "unused; use `convertTerms?` then `ofIntTerms`" (since := "2026-12-18")]
def convert? {C : Type} [Zero C] [Add C] [BEq C] [LawfulBEq C]
    (n : Nat) (char? : Option Nat) (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (ofInt : Int → C) (e : RingExpr) : Option (MvPoly n C cmp) :=
  (convertTerms? n char? e).map (ofIntTerms ofInt)

end Hex.Reflect
