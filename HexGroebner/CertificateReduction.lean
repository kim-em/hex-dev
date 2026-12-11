/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.CertificatePair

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

/-- Sum canonical residue polynomials with a tail-recursive accumulator,
without changing their storage order. -/
def sum (p : Nat) (rows : List Polynomial) : Polynomial :=
  rows.foldl (Hex.MvPoly.Kernel.addMod p) []

/-- Actual products for a cofactor representation, in basis order. Missing
cofactors denote zero internally; the checker rejects a mismatched array size. -/
def products (p : Nat) (basis cofactors : Array Polynomial) : List Polynomial :=
  List.ofFn fun i : Fin basis.size =>
    Hex.MvPoly.Kernel.mulMod p (cofactors[i.val]?.getD []) basis[i]

/-- Check an exact zero-remainder representation, including the essential
degree bound on every cofactor-times-divisor product. Unlike unrestricted
ideal membership, this is suitable for Buchberger's criterion. This pure
predicate performs no candidate production or native-only operation. -/
def checkReduction (p n : Nat) (order : TermOrder) (basis cofactors : Array Polynomial)
    (target : Polynomial) : Bool :=
  if basis.size != cofactors.size ||
      !basis.toList.all (Hex.MvPoly.Kernel.isCanonicalMod p n) ||
      !cofactors.toList.all (Hex.MvPoly.Kernel.isCanonicalMod p n) ||
      !Hex.MvPoly.Kernel.isCanonicalMod p n target then false else
    let rows := products p basis cofactors
    let targetHead := leading order target
    rows.all (fun row => degreeLELeading order (leading order row) targetHead) &&
      Hex.MvPoly.Kernel.beq (sum p rows) target

/-- Exact pointwise coprimality of exponent lists of equal length. -/
def coprime : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => (a == 0 || b == 0) && coprime as bs
  | _, _ => false

/-- A product row is zero or has leading exponent strictly below `bound`. -/
def below (order : TermOrder) (bound : List Nat) (row : Polynomial) : Bool :=
  match leading order row with
  | none => true
  | some term => compare order term.1 bound == .lt

/-- Products of a sparse quotient row with the addressed basis members, or none
for an out-of-range index. -/
def sparseProducts (p : Nat) (basis : Array Polynomial) :
    List (Nat × Polynomial) → Option (List Polynomial)
  | [] => some []
  | (k, q) :: rest => do
    let g ← basis[k]?
    let rows ← sparseProducts p basis rest
    return Hex.MvPoly.Kernel.mulMod p q g :: rows

/-- Check a sparse quotient row: canonical quotients, valid basis indices, every
product strictly below `bound`, and exact sum equal to `target`. Only nonzero
quotients need to be listed; an index may repeat, but a row has at most one entry
per basis member, which bounds the recursion depth of compiled replay. -/
def checkQuotients (p n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (quotients : List (Nat × Polynomial)) (bound : List Nat) (target : Polynomial) : Bool :=
  decide (quotients.length ≤ basis.size) &&
  quotients.all (fun entry => Hex.MvPoly.Kernel.isCanonicalMod p n entry.2) &&
    match sparseProducts p basis quotients with
    | none => false
    | some rows => rows.all (below order bound) && Hex.MvPoly.Kernel.beq (sum p rows) target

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
  deriving Repr, BEq, Inhabited

/-- Whether the unordered pair `(i, j)` is justified by `table`, by the product
criterion, or by being diagonal. -/
def known (heads : Array (Option (List Nat × Nat))) (table : Array Bool) (i j : Nat) : Bool :=
  i == j || table[i * heads.size + j]?.getD false ||
    match heads[i]?, heads[j]? with
    | some (some a), some (some b) => coprime a.1 b.1
    | _, _ => false

/-- Record a justified pair in both orientations. -/
def record (s : Nat) (table : Array Bool) (i j : Nat) : Array Bool :=
  (table.set! (i * s + j) true).set! (j * s + i) true

/-- Check one entry against the pairs justified by earlier entries. -/
def checkPair (p n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) (table : Array Bool) : Pair → Option (Array Bool)
  | .reduce i j quotients =>
    match basis[i]?, basis[j]?, heads[i]?, heads[j]? with
    | some f, some g, some (some a), some (some b) =>
      match lcm a.1 b.1 with
      | none => none
      | some bound =>
        if checkQuotients p n order basis quotients bound
            (sPolynomialHeads p f g (some a) (some b)) then
          some (record basis.size table i j)
        else none
    | _, _, _, _ => none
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
def checkPairList (p n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (heads : Array (Option (List Nat × Nat))) : Array Bool → List Pair → Option (Array Bool)
  | table, [] => some table
  | table, pair :: pairs => do
    let table ← checkPair p n order basis heads table pair
    checkPairList p n order basis heads table pairs

/-- Every S-pair of a canonical, nonzero, monic basis is justified: by an
explicit sparse quotient row, by the chain criterion through earlier justified
pairs, or by coprime leading monomials. This pure predicate performs no
candidate production or native-only operation. -/
def checkPairs (p n : Nat) (order : TermOrder) (basis : Array Polynomial)
    (pairs : List Pair) : Bool :=
  let heads := basis.map (leading order)
  basis.toList.all (Hex.MvPoly.Kernel.isCanonicalMod p n) &&
    heads.toList.all (fun head => match head with
      | some term => term.2 == 1
      | none => false) &&
    match checkPairList p n order basis heads (Array.replicate (basis.size * basis.size) false) pairs with
    | none => false
    | some table => (List.range basis.size).all fun i => (List.range basis.size).all fun j =>
        known heads table i j

end Hex.Groebner.Certificate
