/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Basic

@[expose] public section

/-!
Simplification of eliminated formulas.

Each elimination step substitutes test points into every atom, so its output
repeats the same polynomials, up to a constant factor, across many branches.
`Formula.simplify` rewrites a formula into an equivalent one in negation normal form:

* every atom polynomial is normalized, divided by the gcd of its
  coefficients and given a positive leading coefficient, with the comparison
  adjusted to match;
* each comparison becomes its sign condition, the set of signs (`<0`, `=0`,
  `>0`) it allows;
* within a flattened conjunction (disjunction), atoms over the same
  polynomial merge by intersecting (uniting) their sign conditions, constants
  fold, and repeated children are dropped.

The recursion is structural on a fuel argument equal to the node count, so
the kernel reduces it directly; exhausted fuel returns the formula unchanged.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula

/-- A sign condition: the signs `<0`, `=0`, `>0` a value may take. -/
structure SignSet where
  neg : Bool
  zero : Bool
  pos : Bool
  deriving DecidableEq, Repr

namespace SignSet

/-- Both conditions. -/
def inter (s t : SignSet) : SignSet := ⟨s.neg && t.neg, s.zero && t.zero, s.pos && t.pos⟩

/-- Either condition. -/
def union (s t : SignSet) : SignSet := ⟨s.neg || t.neg, s.zero || t.zero, s.pos || t.pos⟩

/-- The complementary condition. -/
def compl (s : SignSet) : SignSet := ⟨!s.neg, !s.zero, !s.pos⟩

/-- The condition on `-x` equivalent to `s` on `x`. -/
def flip (s : SignSet) : SignSet := ⟨s.pos, s.zero, s.neg⟩

/-- The sign condition of a comparison with zero. -/
def ofCmp : Cmp → SignSet
  | .eq => ⟨false, true, false⟩
  | .ne => ⟨true, false, true⟩
  | .lt => ⟨true, false, false⟩
  | .le => ⟨true, true, false⟩
  | .gt => ⟨false, false, true⟩
  | .ge => ⟨false, true, true⟩

/-- Whether an integer satisfies the condition. -/
def test (s : SignSet) (v : Int) : Bool :=
  if v < 0 then s.neg else if v = 0 then s.zero else s.pos

/-- The atom expressing the condition on `p`; the empty and the full
condition are `false` and `true`. -/
def atom (s : SignSet) (p : ListPoly) : Formula :=
  match s.neg, s.zero, s.pos with
  | false, false, false => .ff
  | true, true, true => .tt
  | false, true, false => .atom p .eq
  | true, false, true => .atom p .ne
  | true, false, false => .atom p .lt
  | true, true, false => .atom p .le
  | false, false, true => .atom p .gt
  | false, true, true => .atom p .ge

end SignSet

namespace Simplify

/-- The gcd of the absolute values of the coefficients. -/
def content (p : ListPoly) : Nat := p.foldr (fun t g => Nat.gcd t.2.natAbs g) 0

/-- `q` with a positive leading coefficient, and whether it was negated. -/
def orient (q : ListPoly) : ListPoly × Bool :=
  match q with
  | t :: _ => if t.2 < 0 then (ListPoly.neg q, true) else (q, false)
  | [] => (q, false)

/-- The primitive representative of a normalized nonconstant polynomial and
whether it was negated: divided by its content, with a positive leading
coefficient. -/
def primitive (p : ListPoly) : ListPoly × Bool :=
  let g := content p
  orient (if g ≤ 1 then p else MvPoly.Kernel.mapCoeffs (fun c => c / (g : Int)) p)

/-- The literal for the condition `s` on the value of `p`, folded when `p`
is constant. -/
def literal (p : ListPoly) (s : SignSet) : Formula :=
  let p := MvPoly.Kernel.normalize p
  match ListPoly.constVal? p with
  | some v => if s.test v then .tt else .ff
  | none =>
    let (q, negated) := primitive p
    (if negated then s.flip else s).atom q

/-- The children of a maximal chain of one connective, read with polarity:
under `pos = false` the formula is negated, so `and` becomes `or`. `conj`
selects the connective being flattened. -/
def chain (conj : Bool) : Bool → Formula → List (Bool × Formula) → List (Bool × Formula)
  | pos, .and p q, acc =>
    if pos == conj then chain conj pos p (chain conj pos q acc) else (pos, .and p q) :: acc
  | pos, .or p q, acc =>
    if pos != conj then chain conj pos p (chain conj pos q acc) else (pos, .or p q) :: acc
  | pos, .not p, acc => chain conj (!pos) p acc
  | pos, φ, acc => (pos, φ) :: acc

/-- The children of an already simplified formula's top chain. -/
def parts (conj : Bool) : Formula → List Formula → List Formula
  | .and p q, acc => if conj then parts conj p (parts conj q acc) else .and p q :: acc
  | .or p q, acc => if !conj then parts conj p (parts conj q acc) else .or p q :: acc
  | φ, acc => φ :: acc

/-- The literal table of a chain: a binary tree of entries, each a polynomial
with its combined sign condition and the position of its first occurrence.
Built from `.leaf` by `Lits.add`, it is a search tree ordered by
`ListPoly.cmp`. -/
inductive Lits where
  | leaf
  | node (l : Lits) (i : Nat) (p : ListPoly) (s : SignSet) (r : Lits)

/-- Add the condition `s` on `p`, first seen at position `i`, combining with an
existing entry for `p`. A lookup compares `p` with the entries along one path,
so its cost is the height of the tree; the tree is not rebalanced, and in the
worst case (polynomials added in sorted order) that height is the number of
entries, as for the association list it replaces. -/
def Lits.add (conj : Bool) (i : Nat) (p : ListPoly) (s : SignSet) : Lits → Lits
  | .leaf => .node .leaf i p s .leaf
  | .node l j q t r =>
    match ListPoly.cmp p q with
    | .lt => .node (l.add conj i p s) j q t r
    | .gt => .node l j q t (r.add conj i p s)
    | .eq => .node l j q (if conj then t.inter s else t.union s) r

/-- The entries, prepended to `acc`. -/
def Lits.toList : Lits → List (Nat × ListPoly × SignSet) → List (Nat × ListPoly × SignSet)
  | .leaf, acc => acc
  | .node l i p s r, acc => l.toList ((i, p, s) :: r.toList acc)

/-- Insert an entry before the first of no smaller position. -/
def insertAt (e : Nat × ListPoly × SignSet) :
    List (Nat × ListPoly × SignSet) → List (Nat × ListPoly × SignSet)
  | [] => [e]
  | f :: fs => if e.1 ≤ f.1 then e :: f :: fs else f :: insertAt e fs

/-- The entries in order of first occurrence. -/
noncomputable def byPosition : List (Nat × ListPoly × SignSet) → List (Nat × ListPoly × SignSet)
  | [] => []
  | e :: es => insertAt e (byPosition es)

theorem insertAt_eq_insertLE (e : Nat × ListPoly × SignSet) :
    ∀ fs, insertAt e fs = insertLE (fun a b => decide (a.1 ≤ b.1)) e fs
  | [] => rfl
  | f :: fs => by
    simp only [insertAt, insertLE, decide_eq_true_eq]
    split
    · rfl
    · rw [insertAt_eq_insertLE e fs]

theorem byPosition_eq_foldr :
    ∀ es : List (Nat × ListPoly × SignSet),
      byPosition es = es.foldr (insertLE fun a b => decide (a.1 ≤ b.1)) []
  | [] => rfl
  | e :: es => by rw [byPosition, insertAt_eq_insertLE, byPosition_eq_foldr es, List.foldr_cons]

/-- `byPosition` by the `O(m log m)` stable merge sort (`byPosition_eq_byPositionImpl`). -/
def byPositionImpl (es : List (Nat × ListPoly × SignSet)) : List (Nat × ListPoly × SignSet) :=
  es.mergeSort fun a b => decide (a.1 ≤ b.1)

@[csimp] theorem byPosition_eq_byPositionImpl : @byPosition = @byPositionImpl := by
  funext es
  rw [byPosition_eq_foldr, byPositionImpl, foldr_insertLE]
  · intro a b c h₁ h₂; simp only [decide_eq_true_eq] at *; omega
  · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

/-- Sort simplified children into the literal table and the other children,
dropping repeated ones. `i` is the position of the next child. -/
def collect (conj : Bool) : Nat → List Formula → Lits → List Formula → Lits × List Formula
  | _, [], lits, others => (lits, others)
  | i, .atom p c :: cs, lits, others =>
    collect conj (i + 1) cs (lits.add conj i p (SignSet.ofCmp c)) others
  | i, φ :: cs, lits, others =>
    collect conj (i + 1) cs lits (if others.any (· == φ) then others else φ :: others)

/-- Conjunction or disjunction of a list, with constant folding. -/
def join (conj : Bool) : List Formula → Formula
  | [] => if conj then .tt else .ff
  | [φ] => φ
  | φ :: φs => if conj then mkAnd φ (join conj φs) else mkOr φ (join conj φs)

/-- Combine the simplified children of one chain. -/
def combine (conj : Bool) (cs : List Formula) : Formula :=
  let (lits, others) := collect conj 0 cs .leaf []
  join conj ((byPosition (lits.toList [])).map (fun e => e.2.2.atom e.2.1) ++ others.reverse)

/-- Simplify `φ` (`pos = true`) or its negation (`pos = false`). -/
def go : Nat → Bool → Formula → Formula
  | 0, pos, φ => if pos then φ else mkNot φ
  | _ + 1, pos, .atom p c => literal p (if pos then SignSet.ofCmp c else (SignSet.ofCmp c).compl)
  | _ + 1, pos, .tt => if pos then .tt else .ff
  | _ + 1, pos, .ff => if pos then .ff else .tt
  | fuel + 1, pos, .not p => go fuel (!pos) p
  | fuel + 1, pos, .and p q =>
    let cs := chain pos pos (.and p q) []
    combine pos (cs.foldr (fun c acc => parts pos (go fuel c.1 c.2) acc) [])
  | fuel + 1, pos, .or p q =>
    let cs := chain (!pos) pos (.or p q) []
    combine (!pos) (cs.foldr (fun c acc => parts (!pos) (go fuel c.1 c.2) acc) [])

end Simplify

/-- An equivalent formula in negation normal form with primitive atoms and
merged sign conditions (see the module docstring). -/
def Formula.simplify (φ : Formula) : Formula := Simplify.go (Formula.nodeCount φ) true φ

end Hex.VirtualSubst
