/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvFactor

public section

/-!
Deterministic inputs for the ten `hex-mv-factor` benchmark families, and the
canonical answer form shared by the Hex and FLINT arms.

Every subject is the product of known factors. `canonical` turns any
factorization into one comparable value: each factor's lexicographically
leading coefficient is made positive (moving the sign into the content), and
the factors are sorted by their term lists, so two systems that agree up to
units and order produce the same value and hence the same hash.
-/

namespace Hex.MvFactorBench

open Hex
open Hex.MvPoly
open Hex.MvFactor

abbrev P (n : Nat) := MvPoly n Int Mono.lex

abbrev Terms := List (List Nat × Int)

/-- Content and `(factor terms, multiplicity)` pairs in canonical form. -/
structure Answer where
  content : Int
  factors : List (Terms × Nat)
  deriving BEq, Repr

/-- Hash of an integer that sees every digit. `Hashable Int` reduces modulo
`2^64`, which would identify the coefficient-size rungs' large coefficients. -/
def intHash (c : Int) : UInt64 :=
  if c.natAbs < 2 ^ 62 then hash c else hash (toString c)

def termsHash (t : Terms) (seed : UInt64) : UInt64 :=
  t.foldl (fun acc term => mixHash (mixHash acc (hash term.1)) (intHash term.2)) seed

instance : Hashable Answer where
  hash a := a.factors.foldl (fun acc entry => mixHash (termsHash entry.1 acc) (hash entry.2))
    (intHash a.content)

/-- Tag for scientific targets left out of the merge-gated `verify` smoke. -/
def scheduledHardwareTag : String := "scheduled-hardware"

def termsOf {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (p : MvPoly n Int cmp) : Terms :=
  p.termsList.map fun term => (term.1.toList, term.2)

/-- Lexicographic order on exponent vectors, as `Mono.lex` orders them. -/
def lexLt : List Nat → List Nat → Bool
  | a :: as, b :: bs => a < b || (a == b && lexLt as bs)
  | _, _ => false

/-- Total order on canonical term lists used only to sort factors. -/
def termsLt : Terms → Terms → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | (e, c) :: ts, (e', c') :: ts' =>
      if lexLt e e' then true
      else if lexLt e' e then false
      else if c < c' then true
      else if c' < c then false
      else termsLt ts ts'

/-- Sort terms by exponent and make the leading coefficient positive.
Returns the normalized term list and whether it was negated. -/
def normalizeTerms (t : Terms) : Terms × Bool :=
  let sorted := t.mergeSort fun a b => !lexLt b.1 a.1
  match sorted.getLast? with
  | some (_, c) =>
      if c < 0 then (sorted.map fun (e, c) => (e, -c), true) else (sorted, false)
  | none => (sorted, false)

def canonical (content : Int) (factors : List (Terms × Nat)) : Answer :=
  let step := fun (acc : Int × List (Terms × Nat)) (entry : Terms × Nat) =>
    let (t, negated) := normalizeTerms entry.1
    let sign : Int := if negated && entry.2 % 2 == 1 then -1 else 1
    (acc.1 * sign, (t, entry.2) :: acc.2)
  let (content, factors) := factors.foldl step (content, [])
  ⟨content, factors.mergeSort fun a b => !termsLt b.1 a.1⟩

/-- The canonical answer of a Hex decomposition. -/
def answerOf {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (D : Decomp n cmp) : Answer :=
  canonical D.content (D.factors.map fun e => (termsOf e.factor, e.multiplicity))

/-- Hash of `factor?`: the canonical answer, or `0` if the search stopped. -/
def factorHash {n : Nat} (f : P n) : UInt64 :=
  match factor? f with
  | .ok D => hash (answerOf D.raw)
  | .error _ => 0

/-- Deterministic small coefficient in `[-9, 9]`, never zero for odd salts. -/
def smallCoeff (salt k : Nat) : Int :=
  Int.ofNat ((k * 7919 + salt * 104729 + 13) % 19) - 9

/-- Exponent vector number `code` of the box `[0, e]^n`. -/
def boxMono (n e code : Nat) : Mono n :=
  Hex.Vector.ofFn' fun i => code / (e + 1) ^ i.val % (e + 1)

/-- A dense factor of degree `e` in every variable whose leading coefficient
in `x₀` is the constant `lead`: `lead·x₀^e` plus every box monomial of
`x₀`-degree below `e`, with coefficients in `[-9, 9]` scaled by `scale`. -/
def denseFactor (n e salt : Nat) (lead scale : Int := 1) : P (n + 1) :=
  let lower := (List.range ((e + 1) ^ (n + 1))).filterMap fun code =>
    let m := boxMono (n + 1) e code
    if m.toList.head? = some e then none
    else some (m, scale * smallCoeff salt code)
  ofTerms ((Hex.Vector.ofFn' fun i => if i.val = 0 then e else 0, lead) :: lower)

/-! # Dense EEZ

`r` dense factors of degree `e` in each of `n + 1` variables, constant leading
coefficient in `x₀`. The target has degree `r·e` in every variable. -/
def denseEez (n r e : Nat) : P (n + 1) :=
  (List.range r).foldl (fun acc j => acc * denseFactor n e (2 * j + 1)) 1

/-! # Nonconstant leading coefficients

Two factors in `n + 1` variables whose leading coefficients in `x₀` are
products of distinct linear forms in the other variables, so that
`lcIn 0 f` has several irreducible factors to distribute:
`(y₁ + 1)(y₁ + 2)·x₀^e + …` and `(y₁ + 3)·x₀^e + …`, with dense lower parts. -/
def leadingFactor (n e salt : Nat) (lead : P (n + 1)) : P (n + 1) :=
  lead * X 0 ^ e + (denseFactor n e salt - X 0 ^ e)

def nonconstantLeading (n e : Nat) : P (n + 1) :=
  let y : P (n + 1) := X 1
  leadingFactor n e 1 ((y + 1) * (y + 2)) * leadingFactor n e 3 (y + 3)

/-! # Factor count

`r` factors `x + j·y + j²` (for `j = 1 … r`) in `ℤ[x, y]`. -/
def factorCount (r : Nat) : P 2 :=
  (List.range r).foldl (fun acc j =>
    let c : Int := Int.ofNat (j + 1)
    acc * (X 0 + C c * X 1 + C (c * c))) 1

/-! # Recombination stress

The default scouting keeps four admissible points from the first three
shells, `y ∈ {-2, …, 2}`, and prefers the image with the fewest factors. Each
factor `x² - g_j(y)·x - c_j` is irreducible (its discriminant is not a
square) and its image splits in two exactly where `g_j` vanishes:

* `x² - (y³ - y)·x - 1` splits at `0, ±1`;
* `x² - 2(y² - 4)·x - 4` splits at `±2`;
* `x² - 3(y² - 1)·x - 9` splits at `±1`.

At every shell point some factor splits, so for `r ≥ 2` every shell image
of the product of the first `r` has more than `r` factors. The rungs run
with `primePoints := 0`, so only the recombination search assembles the
factors; at the default configuration a prime-coordinate point with exactly
`r` images is lifted instead (`runRecomb3Default`). The
leading coefficient in `x` is constant and the one in `y` is not, so the rule
picks `x`. -/
def recombinationFactors : List (P 2) :=
  let x : P 2 := X 0
  let y : P 2 := X 1
  [x ^ 2 - (y ^ 3 - y) * x - 1,
   x ^ 2 - C 2 * (y ^ 2 - 4) * x - 4,
   x ^ 2 - C 3 * (y ^ 2 - 1) * x - 9]

def recombination (r : Nat) : P 2 :=
  (recombinationFactors.take r).foldl (· * ·) 1

/-! # Point difficulty

`((x + 1)² + g(y)·(x + 3))·(x + y + 2)` with
`g(y) = y·∏_{k=1}^{6} (y² - k²)`. At every `|y| ≤ 6`, thirteen of the
seventeen points in the default eight shells, `g` vanishes and the image has
the square factor `(x + 1)²`, so only the four points with `|y| ∈ {7, 8}` are
admissible. The first factor is irreducible: its discriminant in `x` is
`g(g - 8)`, not a square. Leading coefficients: `1` in `x` and `x + 3` in
`y`, so the rule picks `x`. -/
def pointDifficulty : P 2 :=
  let x : P 2 := X 0
  let y : P 2 := X 1
  let g := (List.range 6).foldl
    (fun acc k => acc * (y * y - C (Int.ofNat ((k + 1) * (k + 1))))) y
  ((x + 1) ^ 2 + g * (x + 3)) * (x + y + 2)

/-! # Coefficient size

The dense two-variable, two-factor shape with every non-leading coefficient
scaled by `2^bits`. -/
def coefficientSize (bits : Nat) : P 2 :=
  let scale : Int := 2 ^ bits
  denseFactor 1 3 1 1 scale * denseFactor 1 3 3 1 (scale + 1)

/-! # Main-variable choice

Both variables have constant leading coefficients with one term, so the rule
falls through to its last criterion and picks the larger degree, `x`
(degree 10) over `y` (degree 5). -/
def mainChoice : P 2 :=
  let x : P 2 := X 0
  let y : P 2 := X 1
  (x ^ 6 + y ^ 2 + x * y + 1) * (x ^ 4 + y ^ 3 + C 2 * x * y + 3)

/-! # Irreducible inputs

`denseFactor` is irreducible at the points tried, so the `image` route
certifies it. `kronOnly` is `x² - h(y)·x - 1` with
`h(y) = y(y² - 1)(y² - 4)`: irreducible (discriminant `h² + 4`), but its image
is `x² - 1` at every point of the first three shells, which are all the image
route scouts, so only `kronecker` can certify it. -/
def irreducibleDense (n e : Nat) : P (n + 1) := denseFactor n e 5

def kronOnly : P 2 :=
  let x : P 2 := X 0
  let y : P 2 := X 1
  x ^ 2 - y * (y * y - 1) * (y * y - 4) * x - 1

/-! # Repeated factors

`∏ f_j ^ m_j` for distinct dense factors `f_j = denseFactor n e (2j + 1)`
with the multiplicities `m_j`. The other families are squarefree, so in the
squarefree decomposition `gcd(f, ∂f)` is coprime there; here it is the
nontrivial `∏ f_j ^ (m_j - 1)`. -/
def repeated (n e : Nat) (multiplicities : List Nat) : P (n + 1) :=
  multiplicities.zipIdx.foldl
    (fun acc entry => acc * denseFactor n e (2 * entry.2 + 1) ^ entry.1) 1

/-! # Sparse targets

`(x + y^k + z^k + 1)(x - y^k - z^k + 2)`: nine terms, but the lift's
intermediates at a nonzero point fill the `k × k` box. -/
def sparse (k : Nat) : P 3 :=
  let x : P 3 := X 0
  let y : P 3 := X 1
  let z : P 3 := X 2
  (x + y ^ k + z ^ k + 1) * (x - y ^ k - z ^ k + 2)

end Hex.MvFactorBench
