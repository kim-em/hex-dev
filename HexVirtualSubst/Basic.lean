/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormula

@[expose] public section

/-!
List-form polynomials in the eliminated coordinate, and folding formula
constructors.

Virtual substitution runs on the kernel form of `Hex.RealFormula`: atoms are
`Hex.MvPoly.Kernel.PolyList Int` term lists with ordinary list arithmetic, so
the same definitions are evaluated by compiled code and by `decide +kernel`.
The eliminated variable is always the last coordinate `n` of an arity-`n+1`
formula.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula

/-- An integer polynomial as a sparse kernel term list. -/
abbrev ListPoly := MvPoly.Kernel.PolyList Int

namespace ListPoly

/-- Sum of canonical term lists. -/
def add (p q : ListPoly) : ListPoly := MvPoly.Kernel.add p q
/-- Product of canonical term lists. -/
def mul (p q : ListPoly) : ListPoly := MvPoly.Kernel.mul p q
/-- Negation. -/
def neg (p : ListPoly) : ListPoly := MvPoly.Kernel.neg p
/-- Difference. -/
def sub (p q : ListPoly) : ListPoly := MvPoly.Kernel.sub p q
/-- Integer scalar multiple. -/
def smul (c : Int) (p : ListPoly) : ListPoly := MvPoly.Kernel.smul c p

/-- The constant `c` in `n` coordinates. -/
def const (n : Nat) (c : Int) : ListPoly :=
  if c = 0 then [] else [(MvPoly.Kernel.zeroExp n, c)]

/-- The value of a polynomial all of whose exponents vanish. -/
def constVal? (p : ListPoly) : Option Int :=
  if p.all (fun t => t.1.all (· == 0)) then some (p.foldr (fun t s => t.2 + s) 0)
  else none

/-- Exponent of the eliminated coordinate `n` in an exponent list. -/
def lastExp (n : Nat) (e : List Nat) : Nat := e.getD n 0

/-- Maximum exponent of coordinate `n`. -/
def lastDegree (n : Nat) (p : ListPoly) : Nat :=
  p.foldr (fun t d => max (lastExp n t.1) d) 0

/-- Coefficient of `x^k`, where `x` is coordinate `n`, as a polynomial in the
first `n` coordinates. -/
def coeff (n k : Nat) (p : ListPoly) : ListPoly :=
  MvPoly.Kernel.normalize
    (p.filterMap fun t => if lastExp n t.1 = k then some (t.1.take n, t.2) else none)

/-- The three coefficients `(α, β, γ)` of `α*x² + β*x + γ`. -/
structure Quadratic where
  a : ListPoly
  b : ListPoly
  c : ListPoly
  deriving DecidableEq, Repr

/-- Coefficients of a polynomial of degree at most two in coordinate `n`. -/
def quadratic (n : Nat) (p : ListPoly) : Quadratic :=
  ⟨coeff n 2 p, coeff n 1 p, coeff n 0 p⟩

/-- Number of terms. -/
def termCount (p : ListPoly) : Nat := p.length

end ListPoly

open ListPoly

/-- Exact integer comparison with zero. -/
def evalCmp (c : Cmp) (v : Int) : Bool :=
  match c with
  | .eq => v == 0 | .ne => v != 0
  | .lt => decide (v < 0) | .le => decide (v ≤ 0)
  | .gt => decide (0 < v) | .ge => decide (0 ≤ v)

/-- The comparison obtained by negating the compared value. -/
def negCmp : Cmp → Cmp
  | .eq => .eq | .ne => .ne | .lt => .gt | .le => .ge | .gt => .lt | .ge => .le

/-- Formula syntax in kernel form. -/
abbrev Formula := Kernel.Body

/-- An atom, folded to a truth value when its polynomial is constant. -/
def mkAtom (p : ListPoly) (c : Cmp) : Formula :=
  match constVal? p with
  | some v => if evalCmp c v then .tt else .ff
  | none => .atom p c

/-- Negation with constant folding. -/
def mkNot : Formula → Formula
  | .tt => .ff
  | .ff => .tt
  | p => .not p

/-- Conjunction with constant folding. -/
def mkAnd (p q : Formula) : Formula :=
  match p, q with
  | .ff, _ => .ff
  | _, .ff => .ff
  | .tt, q => q
  | p, .tt => p
  | p, q => .and p q

/-- Disjunction with constant folding. -/
def mkOr (p q : Formula) : Formula :=
  match p, q with
  | .tt, _ => .tt
  | _, .tt => .tt
  | .ff, q => q
  | p, .ff => p
  | p, q => .or p q

/-- The literal `false`. -/
def isFalse : Formula → Bool
  | .ff => true
  | _ => false

theorem isFalse_iff (p : Formula) : isFalse p = true ↔ p = .ff := by
  cases p <;> simp [isFalse]

/-- Disjunction of a list. -/
def mkOrList : List Formula → Formula
  | [] => .ff
  | p :: ps => mkOr p (mkOrList ps)

namespace Formula

/-- Number of nodes in the expanded tree. -/
def nodeCount : Formula → Nat
  | .atom _ _ | .tt | .ff => 1
  | .not p => 1 + nodeCount p
  | .and p q | .or p q => 1 + nodeCount p + nodeCount q

/-- Total number of polynomial terms over all atom occurrences. -/
def termCount : Formula → Nat
  | .atom p _ => p.length
  | .tt | .ff => 0
  | .not p => termCount p
  | .and p q | .or p q => termCount p + termCount q

/-- Atom polynomials in left-to-right order, with repetitions, prepended to `acc`. -/
def polysOnto : Formula → List ListPoly → List ListPoly
  | .atom p _, acc => p :: acc
  | .tt, acc | .ff, acc => acc
  | .not p, acc => polysOnto p acc
  | .and p q, acc | .or p q, acc => polysOnto p (polysOnto q acc)

/-- Atom polynomials in left-to-right order, with repetitions, in time linear in the
formula. -/
def polys (φ : Formula) : List ListPoly := polysOnto φ []

theorem polysOnto_eq (φ : Formula) (acc : List ListPoly) : polysOnto φ acc = polys φ ++ acc := by
  induction φ generalizing acc with
  | atom p c => rfl
  | tt | ff => rfl
  | not p ih => exact ih acc
  | and p q ihp ihq | or p q ihp ihq =>
    show polysOnto p (polysOnto q acc) = polysOnto p (polysOnto q []) ++ acc
    simp only [ihp, ihq, List.append_nil, List.append_assoc]

@[simp] theorem polys_atom (p : ListPoly) (c : Cmp) : polys (.atom p c) = [p] := rfl
@[simp] theorem polys_tt : polys .tt = [] := rfl
@[simp] theorem polys_ff : polys .ff = [] := rfl
@[simp] theorem polys_not (p : Formula) : polys (.not p) = polys p := rfl
@[simp] theorem polys_and (p q : Formula) : polys (.and p q) = polys p ++ polys q := by
  show polysOnto p (polysOnto q []) = _
  rw [polysOnto_eq, polysOnto_eq, List.append_nil]
@[simp] theorem polys_or (p q : Formula) : polys (.or p q) = polys p ++ polys q := by
  show polysOnto p (polysOnto q []) = _
  rw [polysOnto_eq, polysOnto_eq, List.append_nil]

/-- Maximum exponent of coordinate `n` over all atoms. -/
def lastDegree (n : Nat) : Formula → Nat
  | .atom p _ => ListPoly.lastDegree n p
  | .tt | .ff => 0
  | .not p => lastDegree n p
  | .and p q | .or p q => max (lastDegree n p) (lastDegree n q)

/-- Canonicalize every atom polynomial, combining repeated exponents and
removing zero terms. -/
def normalizeAtoms : Formula → Formula
  | .atom p c => .atom (MvPoly.Kernel.normalize p) c
  | .tt => .tt
  | .ff => .ff
  | .not p => .not (normalizeAtoms p)
  | .and p q => .and (normalizeAtoms p) (normalizeAtoms q)
  | .or p q => .or (normalizeAtoms p) (normalizeAtoms q)

/-- The first atom polynomial whose degree in coordinate `n` exceeds `bound`. -/
def offending? (n bound : Nat) (p : Formula) : Option (ListPoly × Nat) :=
  (polys p).find? (fun q => bound < ListPoly.lastDegree n q) |>.map
    fun q => (q, ListPoly.lastDegree n q)

end Formula

/-- Remove repeated entries, keeping last occurrences. Each entry is compared with the
distinct entries after it, `O(m²)` comparisons for `m` entries. Replacing this, together
with `ListPoly.distinct`, the literal grouping and `Order.orderBy` insertion, by merge-sort
forms measured slower under `decide +kernel` on the replay probes, so the kernel paths keep
the quadratic forms. -/
def dedup [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => let r := dedup as; if a ∈ r then r else a :: r

theorem mem_dedup [DecidableEq α] {a : α} {l : List α} : a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons b bs ih =>
    simp only [dedup]
    split
    · rename_i h
      constructor
      · intro ha; exact List.mem_cons_of_mem _ (ih.mp ha)
      · intro ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact h
        · exact ih.mpr ha
    · simp [ih]

namespace ListPoly

/-- Lexicographic comparison of exponent vectors. -/
def cmpExps : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => cmpExps as bs
    | o => o

/-- Lexicographic comparison of polynomials in list form, term by term. -/
def cmp : ListPoly → ListPoly → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | s :: ss, t :: ts =>
    match cmpExps s.1 t.1 with
    | .eq =>
      match compare s.2 t.2 with
      | .eq => cmp ss ts
      | o => o
    | o => o

/-- A binary tree of polynomials. Built by `Tree.insert` from `.leaf`, it is a
search tree ordered by `cmp`, and `Tree.toList` lists its entries in that
order. -/
inductive Tree where
  | leaf
  | node (l : Tree) (p : ListPoly) (r : Tree)

/-- Insert `p` unless it is already present. -/
def Tree.insert (p : ListPoly) : Tree → Tree
  | .leaf => .node .leaf p .leaf
  | .node l q r =>
    match cmp p q with
    | .lt => .node (l.insert p) q r
    | .gt => .node l q (r.insert p)
    | .eq => .node l q r

/-- The entries in order, prepended to `acc`. -/
def Tree.toList : Tree → List ListPoly → List ListPoly
  | .leaf, acc => acc
  | .node l p r, acc => l.toList (p :: r.toList acc)

/-- The distinct entries of `ps`, in `cmp` order. Each entry costs comparisons
along one path of the tree, rather than against every distinct entry as in
`dedup`; the tree is not rebalanced, so on adversarial orders a path can be as
long as the number of distinct entries. -/
def distinct (ps : List ListPoly) : List ListPoly :=
  (ps.foldl (fun (t : Tree) p => t.insert p) .leaf).toList []

end ListPoly

namespace Formula

/-- The position of a comparison in a fixed order. -/
def cmpRank : Cmp → Nat
  | .eq => 0 | .ne => 1 | .lt => 2 | .le => 3 | .gt => 4 | .ge => 5

/-- The position of a formula's constructor in a fixed order. -/
def ctorRank : Formula → Nat
  | .atom .. => 0 | .tt => 1 | .ff => 2 | .not _ => 3 | .and .. => 4 | .or .. => 5

/-- A lexicographic total order on formulas: constructors, then their fields. -/
def cmp : Formula → Formula → Ordering
  | .atom p c, .atom q d => (ListPoly.cmp p q).then (compare (cmpRank c) (cmpRank d))
  | .not p, .not q => cmp p q
  | .and p q, .and r s => (cmp p r).then (cmp q s)
  | .or p q, .or r s => (cmp p r).then (cmp q s)
  | φ, ψ => compare (ctorRank φ) (ctorRank ψ)

/-- Remove repeated formulas, keeping last occurrences in their order, in `O(m log m)`
comparisons: a stable sort by `cmp`, the first entry of each run of equal formulas, and a
sort back by position. `cmp` is a lexicographic total order whose `.eq` is equality, so
this agrees with `VirtualSubst.dedup`. Compiled code only; kernel paths use `dedup`. -/
def dedup (φs : List Formula) : List Formula :=
  let tagged := φs.reverse.zipIdx
  let sorted := tagged.mergeSort fun a b => cmp a.1 b.1 != .gt
  let firsts := sorted.foldr (init := []) fun a acc => match acc with
    | b :: rest => if cmp a.1 b.1 == .eq then a :: rest else a :: b :: rest
    | [] => [a]
  ((firsts.mergeSort fun a b => a.2 ≤ b.2).map (·.1)).reverse

end Formula

end Hex.VirtualSubst
