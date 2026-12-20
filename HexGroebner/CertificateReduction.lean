/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificatePair
public import HexGroebner.CertificateCombination

@[expose] public section

namespace Hex.Groebner.Certificate

/-- Compare polynomial degrees with a separate bottom value for zero. -/
def degreeLE (order : TermOrder) (f g : Polynomial) : Bool :=
  match leading order f, leading order g with
  | none, _ => true
  | some _, none => false
  | some a, some b => (compare order a.1 b.1).isLE

/-- Degree comparison with a previously computed target leading term. -/
def degreeLELeading (order : TermOrder) (head target : Option (List Nat × Nat)) : Bool :=
  match head,target with
  | none,_ => true
  | some _,none => false
  | some a,some b => (compare order a.1 b.1).isLE

theorem degreeLELeading_eq (order : TermOrder) (f g : Polynomial) :
    degreeLELeading order (leading order f) (leading order g) = degreeLE order f g := rfl

/-- Actual products for a cofactor representation, in basis order. Missing
cofactors denote zero internally; the checker rejects a mismatched array size. -/
def products (C : Coefficients) (basis cofactors : Array Polynomial) : List Polynomial :=
  List.ofFn fun i : Fin basis.size =>
    C.mulPoly (cofactors[i.val]?.getD []) basis[i]

/-- Check an exact zero-remainder representation, including the essential
degree bound on every cofactor-times-divisor product. Unlike unrestricted
ideal membership, this is suitable for Buchberger's criterion. This pure
predicate performs no candidate production or native-only operation. -/
def checkReduction (C : Coefficients) (n : Nat) (order : TermOrder) (basis cofactors : Array Polynomial)
    (target : Polynomial) : Bool :=
  if basis.size != cofactors.size ||
      !basis.toList.all (C.isCanonical n) ||
      !cofactors.toList.all (C.isCanonical n) ||
      !C.isCanonical n target then false else
    let rows := products C basis cofactors
    let targetHead := leading order target
    rows.all (fun row => degreeLELeading order (leading order row) targetHead) &&
      Hex.MvPoly.Kernel.beq (sum C rows) target

/-- Exact pointwise coprimality of exponent lists of equal length. -/
def coprime : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == 0 || b == 0) && coprime as bs
  | _, _ => false

/-- The product `q·basis[k]` of a quotient entry has every monomial strictly
below `bound`: its leading monomial is at most `lm q · lm basis[k]`, which is
compared directly. `heads` caches the basis leading terms. -/
def productBelow (order : TermOrder) (heads : Array (Option (List Nat × Nat)))
    (bound : List Nat) (entry : Nat × Polynomial) : Bool :=
  match leading order entry.2, heads[entry.1]? with
  | none, _ => true
  | some a, some (some b) => compare order (Hex.MvPoly.Kernel.addExp a.1 b.1) bound == .lt
  | some _, _ => false

/-- Check a sparse quotient row: canonical quotients, every product strictly
below `bound` by its leading monomials, valid basis indices and the exact
identity `∑ q·basis[k] = target`. Only nonzero quotients need to be listed; an
index may repeat, but a row has at most one entry per basis member, which bounds
the recursion depth of compiled replay. The identity is decided by
`combination`, whose specification is the canonical sum of the actual products. -/
def checkQuotients (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (quotients : List (Nat × Polynomial))
    (bound : List Nat) (target : Polynomial) : Bool :=
  decide (quotients.length ≤ basis.size) &&
  quotients.all (fun entry => C.isCanonical n entry.2 &&
      productBelow order heads bound entry) &&
    combination C n basis quotients target

/-- The first basis index whose leading monomial divides `m`. -/
def divisor (heads : Array (Option (List Nat × Nat))) (m : List Nat) : Option Nat :=
  (List.range heads.size).find? fun k => match heads[k]? with
    | some (some a) => divides a.1 m
    | _ => false

/-- Divide `r` by the basis for at most `fuel` steps: the largest remaining
term `c·m` is cancelled by `c·(m / lm gₖ)·gₖ` for the first `gₖ` whose monic
leading monomial divides `m`, and `(m / lm gₖ, c)` is added to the quotient
`q[k]`. Returns the quotients when the remainder reaches zero, or none when no
leading monomial divides the largest remaining one or the steps run out,
together with the number of steps taken. -/
def divideLoop (C : Coefficients) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) :
    Nat → Polynomial → Array Polynomial → Nat → Option (Array Polynomial) × Nat
  | 0, r, q, used => (if r.isEmpty then some q else none, used)
  | fuel + 1, r, q, used =>
    match leading order r with
    | none => (some q, used)
    | some (m, c) =>
      match divisor heads m with
      | none => (none, used)
      | some k =>
        match heads[k]?, basis[k]? with
        | some (some a), some g =>
          let s := difference m a.1
          divideLoop C order basis heads fuel (C.subPoly r (C.mulPoly [(s, c)] g))
            (q.modify k fun p => C.addPoly p [(s, c)]) (used + 1)
        | _, _ => (none, used)

/-- The nonzero quotients of a division, in basis order. -/
def quotientRows (q : Array Polynomial) : List (Nat × Polynomial) :=
  (List.range q.size).filterMap fun k => match q[k]? with
    | some (t :: ts) => some (k, t :: ts)
    | _ => none

/-- The division of the S-polynomial of members `i` and `j` by the basis, for at
most `fuel` steps (`divideLoop`), and the steps it takes. -/
def divideRun (C : Coefficients) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (i j fuel : Nat) :
    Option (List (Nat × Polynomial)) × Nat :=
  match basis[i]?, basis[j]?, heads[i]?, heads[j]? with
  | some f, some g, some (some a), some (some b) =>
    let (q, used) := divideLoop C order basis heads fuel (sPolynomialHeads C f g (some a) (some b))
      (Array.replicate basis.size []) 0
    (q.map quotientRows, used)
  | _, _, _, _ => (none, 0)

/-- The quotient row of a division of the S-polynomial of members `i` and `j`
that reaches zero within `fuel` steps. -/
def divideQuotients (C : Coefficients) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (i j fuel : Nat) : Option (List (Nat × Polynomial)) :=
  (divideRun C order basis heads i j fuel).1

/-- One S-pair justification, addressed by indices into the proposed basis.
Pairs whose leading monomials are coprime need no entry (Buchberger's product
criterion), and neither do diagonal pairs. -/
inductive Pair where
  /-- A sparse quotient row: `S(gₗ, gᵣ) = ∑ q · gₖ` over the listed `(k, q)`,
  each product strictly below `lcm(lm gₗ, lm gᵣ)`. A zero-remainder division
  of the S-polynomial is such a row. -/
  | reduce (left right : Nat) (quotients : List (Nat × Polynomial))
  /-- Buchberger's chain criterion: `lm gₘ` divides `lcm(lm gₗ, lm gᵣ)` and the
  pairs `(l, m)` and `(m, r)` are already justified. -/
  | chain (left right middle : Nat)
  /-- The quotient row computed by the checker itself: the division of
  `S(gₗ, gᵣ)` by the basis (`divideQuotients`) must reach zero within `steps`
  steps, and its quotients are then checked as a `reduce` row. -/
  | divide (left right steps : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Whether the unordered pair `(i, j)` is justified by `table`, by the product
criterion, or by being diagonal. The table is a bitset with bit
`i * heads.size + j` for each recorded pair: kernel reduction decides each
`Nat` bit operation in one step, whereas every `Array.set!` would have to be
reduced through again by each later lookup. Compiled replay uses an
`Array Bool` twin (`checkPairsBatched`). -/
def known (heads : Array (Option (List Nat × Nat))) (table : Nat) (i j : Nat) : Bool :=
  i == j || table.testBit (i * heads.size + j) ||
    match heads[i]?, heads[j]? with
    | some (some a), some (some b) => coprime a.1 b.1
    | _, _ => false

/-- Record a justified pair in both orientations. -/
def record (s : Nat) (table : Nat) (i j : Nat) : Nat :=
  table ||| 1 <<< (i * s + j) ||| 1 <<< (j * s + i)

/-- Check a quotient row for the S-pair `(i, j)` against the pairs justified by
earlier entries. -/
def checkReduce (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (table i j : Nat)
    (quotients : List (Nat × Polynomial)) : Option Nat :=
  match basis[i]?, basis[j]?, heads[i]?, heads[j]? with
  | some f, some g, some (some a), some (some b) =>
    match lcm a.1 b.1 with
    | none => none
    | some bound =>
      if checkQuotients C n order basis heads quotients bound
          (sPolynomialHeads C f g (some a) (some b)) then
        some (record basis.size table i j)
      else none
  | _, _, _, _ => none

/-- Check one entry against the pairs justified by earlier entries. -/
def checkPair (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (table : Nat) : Pair → Option Nat
  | .reduce i j quotients => checkReduce C n order basis heads table i j quotients
  | .divide i j steps =>
    match divideQuotients C order basis heads i j steps with
    | none => none
    | some quotients => checkReduce C n order basis heads table i j quotients
  | .chain i j k =>
    match heads[i]?, heads[j]?, heads[k]? with
    | some (some a), some (some b), some (some c) =>
      match lcm a.1 b.1 with
      | none => none
      | some bound =>
        if divides c.1 bound && known heads table i k && known heads table k j then
          some (record basis.size table i j)
        else none
    | _, _, _ => none

/-- Replay pair justifications in order. -/
def checkPairList (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) : Nat → List Pair → Option Nat
  | table, [] => some table
  | table, pair :: pairs => do
    let table ← checkPair C n order basis heads table pair
    checkPairList C n order basis heads table pairs

/-- Every S-pair of a canonical, nonzero, monic basis is justified: by an
explicit sparse quotient row, by the quotient row of the checker's own
division, by the chain criterion through earlier justified pairs, or by coprime
leading monomials. This pure predicate performs no
candidate production or native-only operation. -/
def checkPairs (C : Coefficients) (n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (pairs : List Pair) : Bool :=
  let heads := basis.map (leading order)
  basis.toList.all (C.isCanonical n) &&
    heads.toList.all (fun head => match head with
      | some term => term.2 == 1
      | none => false) &&
    match checkPairList C n order basis heads 0 pairs with
    | none => false
    | some table => (List.range basis.size).all fun i => (List.range basis.size).all fun j =>
        known heads table i j

end Hex.Groebner.Certificate
