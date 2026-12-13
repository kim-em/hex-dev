/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Basic

@[expose] public section

/-!
Guarded test points and the substitution tables.

A finite test point is a formal root `(u + v*√d)/w`, valid under its guard,
which implies `w ≠ 0` and `d ≥ 0`. The same root is also used as `r + ε`, an
interval immediately to the right of `r`. The point `−∞` is unguarded. Every
substitution is expressed by integer-polynomial sign conditions; no radical,
reciprocal, or infinitesimal enters the output language.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula ListPoly

/-- The formal root `(u + v*√d)/w` of the atom polynomial `src`. Under the
guard of its test point, `src` does not vanish identically in the eliminated
variable and `known` evaluates to zero; `known` is the leading coefficient of
`src` for a linear root, and `[]` for quadratic roots. -/
structure Root where
  u : ListPoly
  v : ListPoly
  w : ListPoly
  d : ListPoly
  known : ListPoly := []
  src : ListPoly := []
  deriving DecidableEq, Repr

/-- The three kinds of test point. -/
inductive Point where
  | negInf
  | root (r : Root)
  | eps (r : Root)
  deriving DecidableEq, Repr

/-- A test point together with its guard, a formula in the remaining
coordinates. -/
structure TestPoint where
  guard : Formula
  point : Point
  deriving DecidableEq, Repr

/-- Formulas for the value being zero, positive, and negative. -/
structure Sign where
  zero : Formula
  pos : Formula
  neg : Formula
  deriving DecidableEq, Repr

/-- The six comparisons, expressed through the three signs. -/
def Sign.cmp (s : Sign) : Cmp → Formula
  | .eq => s.zero
  | .ne => mkOr s.pos s.neg
  | .lt => s.neg
  | .le => mkOr s.neg s.zero
  | .gt => s.pos
  | .ge => mkOr s.pos s.zero

/-- The sign of a polynomial itself. -/
def Sign.ofPoly (p : ListPoly) : Sign :=
  ⟨mkAtom p .eq, mkAtom p .gt, mkAtom p .lt⟩

/-- Positivity of `U + V*√d`, or of `-(U + V*√d)` when `flip` holds. Here
`H = U² - V²*d`. -/
def posRadical (flip : Bool) (U V d H : ListPoly) : Formula :=
  let o : Cmp → Cmp := fun c => if flip then negCmp c else c
  mkOr (mkAnd (mkAtom d .eq) (mkAtom U (o .gt)))
    (mkAnd (mkAtom d .gt)
      (mkOr (mkAnd (mkAtom V .eq) (mkAtom U (o .gt)))
        (mkOr (mkAnd (mkAtom V (o .gt)) (mkOr (mkAtom U (o .ge)) (mkAtom H .lt)))
          (mkAnd (mkAtom V (o .lt)) (mkAnd (mkAtom U (o .gt)) (mkAtom H .gt))))))

/-- The sign of `U + V*√d` for `d ≥ 0`. When `V` or `d` is the zero
polynomial the value is `U`. -/
def radicalSign (U V d : ListPoly) : Sign :=
  if V.isEmpty || d.isEmpty then Sign.ofPoly U
  else
    let H := sub (mul U U) (mul (mul V V) d)
    ⟨mkAnd (mkAtom H .eq) (mkAtom (mul U V) .le),
      posRadical false U V d H, posRadical true U V d H⟩

/-- The numerator `U + V*√d` of `w² * q((u + v*√d)/w)`. -/
def Root.value (r : Root) (q : Quadratic) : ListPoly × ListPoly :=
  let U := add (add (mul q.a (add (mul r.u r.u) (mul (mul r.v r.v) r.d)))
    (mul q.b (mul r.u r.w))) (mul q.c (mul r.w r.w))
  let V := add (smul 2 (mul q.a (mul r.u r.v))) (mul q.b (mul r.v r.w))
  (U, V)

/-- The sign of `q` at a finite root. A constant keeps its own sign, rather
than that of its scaling by `w²`. -/
def Root.sign (r : Root) (q : Quadratic) : Sign :=
  if q.a.isEmpty && q.b.isEmpty then Sign.ofPoly q.c else
  let (U, V) := r.value q
  radicalSign U V r.d

/-- Coefficients of `q`, with the guard's known-zero leading coefficient dropped. -/
def Root.reduce (r : Root) (q : Quadratic) : Quadratic :=
  if q.a = r.known then { q with a := [] } else q

/-- The sign of `q` immediately to the right of a root: the sign of the first
nonzero value among `q(r)`, `q'(r)`, and `q''(r) = 2*α`. -/
def Root.epsSign (r : Root) (q : Quadratic) : Sign :=
  let s0 := r.sign q
  let s1 := r.sign ⟨[], smul 2 q.a, q.b⟩
  let s2 := Sign.ofPoly q.a
  ⟨mkAnd s0.zero (mkAnd s1.zero s2.zero),
    mkOr s0.pos (mkOr (mkAnd s0.zero s1.pos) (mkAnd s0.zero (mkAnd s1.zero s2.pos))),
    mkOr s0.neg (mkOr (mkAnd s0.zero s1.neg) (mkAnd s0.zero (mkAnd s1.zero s2.neg)))⟩

/-- The sign of `q` at negative infinity, by its highest nonzero term. -/
def negInfSign (q : Quadratic) : Sign :=
  ⟨mkAnd (mkAtom q.a .eq) (mkAnd (mkAtom q.b .eq) (mkAtom q.c .eq)),
    mkOr (mkAtom q.a .gt) (mkOr (mkAnd (mkAtom q.a .eq) (mkAtom q.b .lt))
      (mkAnd (mkAtom q.a .eq) (mkAnd (mkAtom q.b .eq) (mkAtom q.c .gt)))),
    mkOr (mkAtom q.a .lt) (mkOr (mkAnd (mkAtom q.a .eq) (mkAtom q.b .gt))
      (mkAnd (mkAtom q.a .eq) (mkAnd (mkAtom q.b .eq) (mkAtom q.c .lt))))⟩

/-- The sign of the atom polynomial `p` at a test point. A root's own
polynomial does not vanish on the interval to its right, since its guard
excludes the identically zero case. -/
def Point.sign (n : Nat) : Point → ListPoly → Sign
  | .negInf, p => negInfSign (quadratic n p)
  | .root r, p => r.sign (r.reduce (quadratic n p))
  | .eps r, p =>
    let s := r.epsSign (r.reduce (quadratic n p))
    if p = r.src then { s with zero := .ff } else s

/-- Substitute a test point for coordinate `n` throughout a formula. -/
def substitute (n : Nat) (t : Point) : Formula → Formula
  | .atom p c => (t.sign n p).cmp c
  | .tt => .tt
  | .ff => .ff
  | .not p => mkNot (substitute n t p)
  | .and p q => mkAnd (substitute n t p) (substitute n t q)
  | .or p q => mkOr (substitute n t p) (substitute n t q)

/-- Both a finite root and the interval immediately to its right. -/
def TestPoint.pair (g : Formula) (r : Root) : List TestPoint :=
  [⟨g, .root r⟩, ⟨g, .eps r⟩]

/-- Guarded boundary points of one atom polynomial `a*x² + b*x + c`. -/
def boundaries (n : Nat) (p : ListPoly) : List TestPoint :=
  let q := quadratic n p
  let quad : List TestPoint :=
    if q.a.isEmpty then [] else
      let D := sub (mul q.b q.b) (smul 4 (mul q.a q.c))
      let g := mkAnd (mkAtom q.a .ne) (mkAtom D .ge)
      if D.isEmpty then TestPoint.pair g ⟨neg q.b, [], smul 2 q.a, [], [], p⟩
      else TestPoint.pair g ⟨neg q.b, const n 1, smul 2 q.a, D, [], p⟩ ++
        TestPoint.pair g ⟨neg q.b, const n (-1), smul 2 q.a, D, [], p⟩
  let lin : List TestPoint :=
    if q.b.isEmpty then [] else
      TestPoint.pair (mkAnd (mkAtom q.a .eq) (mkAtom q.b .ne)) ⟨neg q.c, [], q.b, [], q.a, p⟩
  quad ++ lin

/-- The complete guarded elimination set: `−∞` and every boundary of every
distinct atom polynomial. Points whose guard folds to `false` are dropped. -/
def testPoints (n : Nat) (φ : Formula) : List TestPoint :=
  ⟨.tt, .negInf⟩ ::
    ((dedup (Formula.polys φ)).flatMap (boundaries n)).filter (fun t => !isFalse t.guard)

/-- The disjunction over the given points of `guard ∧ φ[t/x]`. -/
def eliminateAt (n : Nat) (pts : List TestPoint) (φ : Formula) : Formula :=
  mkOrList (pts.map fun t => mkAnd t.guard (substitute n t.point φ))

/-- The disjunction over the elimination set of `guard ∧ φ[t/x]`. -/
def eliminate (n : Nat) (φ : Formula) : Formula := eliminateAt n (testPoints n φ) φ

end Hex.VirtualSubst
