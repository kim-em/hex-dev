/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Gauss

@[expose] public section

/-!
Elimination order within a block of like quantifiers.

Adjacent quantifiers of one kind commute, so the eliminator may eliminate any
coordinate of the innermost block first by exchanging it with the innermost
coordinate. Candidates are ranked: a coordinate with a Gauss pivot first, then
one of least degree, then the innermost source binder.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula

/-- The image of position `i` under the exchange of positions `j` and `k`. -/
def swapIndex (j k i : Nat) : Nat := if i = j then k else if i = k then j else i

/-- `l` with entries `j` and `k` exchanged, reading `d` past its end. -/
def swapList {α : Type} (d : α) (j k : Nat) (l : List α) : List α :=
  (l.set j (l.getD k d)).set k (l.getD j d)

/-- Exchange coordinates `j` and `k` in every term. -/
def ListPoly.swap (j k : Nat) (p : ListPoly) : ListPoly :=
  p.map fun t => (swapList 0 j k t.1, t.2)

namespace Formula

/-- Exchange coordinates `j` and `k` in every atom. -/
def swap (j k : Nat) : Formula → Formula
  | .atom p c => .atom (ListPoly.swap j k p) c
  | .tt => .tt
  | .ff => .ff
  | .not p => .not (swap j k p)
  | .and p q => .and (swap j k p) (swap j k q)
  | .or p q => .or (swap j k p) (swap j k q)

/-- Move coordinate `j` to `m` by an exchange, or leave `φ` when they agree. -/
def swapTo (j m : Nat) (φ : Formula) : Formula := if j = m then φ else swap j m φ

end Formula

namespace Order

/-- Whether coordinate `j` of `φ`, moved to coordinate `m` and eliminated by
`q`, has a Gauss pivot. -/
def pivot (q : Quantifier) (j m : Nat) (φ : Formula) : Bool :=
  (Gauss.equations (q == .forallReal) φ).any fun p =>
    (Gauss.linear? m (MvPoly.Kernel.normalize (ListPoly.swap j m p))).isSome

/-- The order on ranks `(no pivot, degree, source binder)`: lexicographic,
the larger source binder (the more inner one) first. -/
def lt (a b : Nat × Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && b.2.2 < a.2.2)))

/-- Insert before the first entry of no lesser rank. -/
def insert (x : (Nat × Nat × Nat) × Nat) :
    List ((Nat × Nat × Nat) × Nat) → List ((Nat × Nat × Nat) × Nat)
  | [] => [x]
  | y :: ys => if lt y.1 x.1 then y :: insert x ys else x :: y :: ys

/-- The coordinates `n, …, n + b` of a block, for eliminating coordinate
`n + b` of the normalized matrix `φ` by `q`, best first: a Gauss pivot, then the least degree, then
the innermost source binder, where `slots[i]` is the source binder of
coordinate `n + i`. The degree of coordinate `j` is `deg j`. -/
def orderBy (q : Quantifier) (n b : Nat) (slots : List Nat) (φ : Formula) (deg : Nat → Nat) :
    List Nat :=
  let m := n + b
  let rank j : Nat × Nat × Nat :=
    (if pivot q j m φ then 0 else 1, deg j, slots.getD (j - n) j)
  (((List.range (b + 1)).map (n + ·)).foldr (fun j acc => insert (rank j, j) acc) []).map (·.2)

/-- `orderBy` with the degrees of `φ`. -/
def order (q : Quantifier) (n b : Nat) (slots : List Nat) (φ : Formula) : List Nat :=
  orderBy q n b slots φ (Formula.lastDegree · φ)

end Order

end Hex.VirtualSubst
