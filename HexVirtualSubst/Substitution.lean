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

/-- The formal expression `(u + v*√d)/w`. For a root produced by `boundaries n p`, the guard
makes it a root of the nonzero polynomial represented by `ListPoly.quadratic n p`. -/
structure Root where
  /-- The rational part `u` of the numerator. -/
  u : ListPoly
  /-- The coefficient `v` of `√d` in the numerator. -/
  v : ListPoly
  /-- The denominator `w`. -/
  w : ListPoly
  /-- The radicand `d`. -/
  d : ListPoly
  /-- For a root produced by `boundaries n`, the coefficient `ListPoly.coeff n 2 src` in the linear
branch, and the zero polynomial in the quadratic branch. It vanishes under the generated guard. -/
  known : ListPoly := []
  /-- The original atom polynomial from which `boundaries` extracts the root's coefficient
triple. -/
  src : ListPoly := []
  deriving DecidableEq, Repr

/-- The three kinds of test point. -/
inductive Point where
  /-- Negative infinity: every sufficiently negative value of the coordinate. -/
  | negInf
  /-- The root `r` itself. -/
  | root (r : Root)
  /-- The point immediately to the right of `r`: every value of the coordinate in a small open
  interval above `r`. -/
  | eps (r : Root)
  deriving DecidableEq, Repr

/-- A test point together with its guard, a formula in the remaining
coordinates. -/
structure TestPoint where
  /-- The guard, a formula in the remaining coordinates under which the point is valid. -/
  guard : Formula
  /-- The substitution case valid under `guard`: negative infinity, a finite root, or the
  interval immediately to its right. -/
  point : Point
  deriving DecidableEq, Repr

/-- Formulas for the value being zero, positive, and negative. -/
structure Sign where
  /-- The formula for the value being zero. -/
  zero : Formula
  /-- The formula for the value being positive. -/
  pos : Formula
  /-- The formula for the value being negative. -/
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

/-- Substitute a test point for coordinate `n` throughout a formula. Compiled
code runs `Kernel.substituteImpl` (`Kernel.substitute_eq_substituteImpl`). -/
noncomputable def substitute (n : Nat) (t : Point) : Formula → Formula
  | .atom p c => (t.sign n p).cmp c
  | .tt => .tt
  | .ff => .ff
  | .not p => mkNot (substitute n t p)
  | .and p q => mkAnd (substitute n t p) (substitute n t q)
  | .or p q => mkOr (substitute n t p) (substitute n t q)
  | .iff p q => mkIff (substitute n t p) (substitute n t q)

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

/-- The disjunction over the given points of `guard ∧ φ[t/x]`. Compiled code
runs `Kernel.eliminateAtImpl` (`Kernel.eliminateAt_eq_eliminateAtImpl`). -/
noncomputable def eliminateAt (n : Nat) (pts : List TestPoint) (φ : Formula) : Formula :=
  mkOrList (pts.map fun t => mkAnd t.guard (substitute n t.point φ))

/-- The disjunction over the elimination set of `guard ∧ φ[t/x]`. Compiled code
runs `Kernel.eliminateImpl` (`Kernel.eliminate_eq_eliminateImpl`). -/
noncomputable def eliminate (n : Nat) (φ : Formula) : Formula := eliminateAt n (testPoints n φ) φ

/-! # Shared signs

The slots, caches and per-root data that the compiled substitution
(`Kernel.substituteImpl`, `Kernel.eliminateAtImpl`) and elimination
(`Kernel.disjunctsImpl`) share; see the overview in `HexVirtualSubst.Elim`. -/

namespace Kernel

/-- A formula whose atoms carry a slot: equal polynomials share one. -/
inductive Slotted where
  | atom (p : ListPoly) (i : Nat) (c : Cmp)
  | tt
  | ff
  | not (φ : Slotted)
  | and (φ ψ : Slotted)
  | or (φ ψ : Slotted)
  | iff (φ ψ : Slotted)

/-- The formula without its slots. -/
def Slotted.erase : Slotted → Formula
  | .atom p _ c => .atom p c
  | .tt => .tt
  | .ff => .ff
  | .not φ => .not φ.erase
  | .and φ ψ => .and φ.erase ψ.erase
  | .or φ ψ => .or φ.erase ψ.erase
  | .iff φ ψ => .iff φ.erase ψ.erase

/-- Tag the atoms of `φ`, `m` holding the slots given so far. -/
def slotted : Formula → Std.HashMap ListPoly Nat → Slotted × Std.HashMap ListPoly Nat
  | .atom p c, m =>
    match m[p]? with
    | some i => (.atom p i c, m)
    | none => (.atom p m.size c, m.insert p m.size)
  | .tt, m => (.tt, m)
  | .ff, m => (.ff, m)
  | .not φ, m => let (φ, m) := slotted φ m; (.not φ, m)
  | .and φ ψ, m => let (φ, m) := slotted φ m; let (ψ, m) := slotted ψ m; (.and φ ψ, m)
  | .or φ ψ, m => let (φ, m) := slotted φ m; let (ψ, m) := slotted ψ m; (.or φ ψ, m)
  | .iff φ ψ, m => let (φ, m) := slotted φ m; let (ψ, m) := slotted ψ m; (.iff φ ψ, m)

/-- Erasing the slots of `slotted φ m` gives back `φ`. -/
theorem erase_slotted : ∀ (φ : Formula) (m : Std.HashMap ListPoly Nat),
    (slotted φ m).1.erase = φ
  | .atom p c, m => by simp only [slotted]; split <;> rfl
  | .tt, _ | .ff, _ => rfl
  | .not φ, m => by simp only [slotted, Slotted.erase, erase_slotted φ m]
  | .and φ ψ, m | .or φ ψ, m | .iff φ ψ, m => by
    simp only [slotted, Slotted.erase, erase_slotted φ m, erase_slotted ψ _]

/-- `slotted` over the pending work `todo` onto the results `rs`, threading the slot map, at
constant native stack (`slottedGo_visit`). -/
def slottedGo : List Formula.Build → List Slotted → Std.HashMap ListPoly Nat →
    Slotted × Std.HashMap ListPoly Nat
  | [], [], m => (.tt, m)
  | [], r :: _, m => (r, m)
  | .visit (.atom p c) :: todo, rs, m =>
    match m[p]? with
    | some i => slottedGo todo (.atom p i c :: rs) m
    | none => slottedGo todo (.atom p m.size c :: rs) (m.insert p m.size)
  | .visit .tt :: todo, rs, m => slottedGo todo (.tt :: rs) m
  | .visit .ff :: todo, rs, m => slottedGo todo (.ff :: rs) m
  | .visit (.not φ) :: todo, rs, m => slottedGo (.visit φ :: .not :: todo) rs m
  | .visit (.and φ ψ) :: todo, rs, m => slottedGo (.visit φ :: .visit ψ :: .and :: todo) rs m
  | .visit (.or φ ψ) :: todo, rs, m => slottedGo (.visit φ :: .visit ψ :: .or :: todo) rs m
  | .visit (.iff φ ψ) :: todo, rs, m => slottedGo (.visit φ :: .visit ψ :: .iff :: todo) rs m
  | .not :: todo, [], m => slottedGo todo [] m
  | .not :: todo, r :: rs, m => slottedGo todo (.not r :: rs) m
  | .and :: todo, [], m | .and :: todo, [_], m | .or :: todo, [], m | .or :: todo, [_], m
  | .iff :: todo, [], m | .iff :: todo, [_], m =>
    slottedGo todo [] m
  | .and :: todo, r :: s :: rs, m => slottedGo todo (.and s r :: rs) m
  | .or :: todo, r :: s :: rs, m => slottedGo todo (.or s r :: rs) m
  | .iff :: todo, r :: s :: rs, m => slottedGo todo (.iff s r :: rs) m
termination_by todo => (todo.map Formula.Build.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals try simp [Formula.Build.cost]
  all_goals first | omega | exact Formula.sizeOf_pos _

/-- Visiting `φ` first in `slottedGo` is the same as pushing `(slotted φ m).1` onto the results
and continuing with the slot map `(slotted φ m).2`. -/
theorem slottedGo_visit : ∀ (φ : Formula) (todo : List Formula.Build) (rs : List Slotted)
    (m : Std.HashMap ListPoly Nat),
    slottedGo (.visit φ :: todo) rs m = slottedGo todo ((slotted φ m).1 :: rs) (slotted φ m).2
  | .atom p c, todo, rs, m => by rw [slottedGo]; simp only [slotted]; split <;> rfl
  | .tt, _, _, _ | .ff, _, _, _ => by rw [slottedGo]; rfl
  | .not φ, todo, rs, m => by rw [slottedGo, slottedGo_visit φ, slottedGo]; rfl
  | .and φ ψ, todo, rs, m | .or φ ψ, todo, rs, m | .iff φ ψ, todo, rs, m => by
    rw [slottedGo, slottedGo_visit φ, slottedGo_visit ψ, slottedGo]; rfl

/-- `slotted`, recursing natively to depth `k` and handing the subformulas below it to
`slottedGo` (`slottedCut_eq`). -/
def slottedCut : Nat → @& Formula → Std.HashMap ListPoly Nat → Slotted × Std.HashMap ListPoly Nat
  | 0, φ, m => slottedGo [.visit φ] [] m
  | _ + 1, .atom p c, m =>
    match m[p]? with
    | some i => (.atom p i c, m)
    | none => (.atom p m.size c, m.insert p m.size)
  | _ + 1, .tt, m => (.tt, m)
  | _ + 1, .ff, m => (.ff, m)
  | k + 1, .not φ, m => let (φ, m) := slottedCut k φ m; (.not φ, m)
  | k + 1, .and φ ψ, m =>
    let (φ, m) := slottedCut k φ m; let (ψ, m) := slottedCut k ψ m; (.and φ ψ, m)
  | k + 1, .or φ ψ, m =>
    let (φ, m) := slottedCut k φ m; let (ψ, m) := slottedCut k ψ m; (.or φ ψ, m)
  | k + 1, .iff φ ψ, m =>
    let (φ, m) := slottedCut k φ m; let (ψ, m) := slottedCut k ψ m; (.iff φ ψ, m)

/-- At every cutoff depth `k`, `slottedCut k φ m` and `slotted φ m` both retain comparisons and
connectives, reuse the slot found for each atom polynomial in the slot map as it evolves from left
to right, and assign a missing polynomial the map's current size, inserting it into the map. -/
theorem slottedCut_eq : ∀ (k : Nat) (φ : Formula) (m : Std.HashMap ListPoly Nat),
    slottedCut k φ m = slotted φ m
  | 0, φ, m => by rw [slottedCut, slottedGo_visit, slottedGo]
  | _ + 1, .atom _ _, _ | _ + 1, .tt, _ | _ + 1, .ff, _ => by simp only [slottedCut, slotted]
  | k + 1, .not φ, m => by simp only [slottedCut, slotted, slottedCut_eq k φ]
  | k + 1, .and φ ψ, m | k + 1, .or φ ψ, m | k + 1, .iff φ ψ, m => by
    simp only [slottedCut, slotted, slottedCut_eq k φ, slottedCut_eq k ψ]

/-- `slotted` at bounded native stack (`slotted_eq_slottedImpl`). -/
@[inline] def slottedImpl (φ : Formula) (m : Std.HashMap ListPoly Nat) :
    Slotted × Std.HashMap ListPoly Nat :=
  slottedCut 64 φ m

/-- Both retain comparisons and connectives, reuse the slot found for each atom polynomial in the
slot map as it evolves from left to right, and assign a missing polynomial the map's current size,
inserting it into the map. -/
@[csimp] theorem slotted_eq_slottedImpl : @slotted = @slottedImpl := by
  funext φ m; exact (slottedCut_eq 64 φ m).symm

/-- The coefficient cache of the compiled substitution, indexed by slot. -/
abbrev Coeffs := Array (Option (ListPoly × ListPoly.Quadratic))

/-- The sign cache of the compiled substitution at one point, indexed by slot. -/
abbrev Signs := Array (Option (ListPoly × Sign))

/-- Pending work of a rebuild of a slotted formula: a subformula to visit, or a connective to
apply to the results on top of the result list. -/
inductive Slotted.Task where
  | visit (φ : Slotted)
  | not
  | and
  | or
  | iff

/-- A bound on the steps a rebuild takes for one pending item. -/
noncomputable def Slotted.Task.cost : Slotted.Task → Nat
  | .visit φ => 2 * sizeOf φ
  | _ => 1

/-- The products of a root's coordinates that `Root.value` multiplies by the
coefficients: `u² + v²·d`, `u·w`, `w²`, `u·v` and `v·w`. -/
structure _root_.Hex.VirtualSubst.Root.Prods where
  /-- The sum of `u²` and `v² · d`. -/
  sq : ListPoly
  /-- The product `u·w`. -/
  uw : ListPoly
  /-- The product `w²`. -/
  ww : ListPoly
  /-- The product `u·v`. -/
  uv : ListPoly
  /-- The product `v·w`. -/
  vw : ListPoly
  deriving Inhabited

open ListPoly in
/-- The products of `r` (`Root.Prods`). -/
def _root_.Hex.VirtualSubst.Root.prods (r : Root) : Root.Prods :=
  ⟨add (mul r.u r.u) (mul (mul r.v r.v) r.d), mul r.u r.w, mul r.w r.w, mul r.u r.v, mul r.v r.w⟩

open ListPoly in
/-- `Root.value` from the products `P = r.prods`. -/
def _root_.Hex.VirtualSubst.Root.valueBy (P : Root.Prods) (q : ListPoly.Quadratic) :
    ListPoly × ListPoly :=
  (add (add (mul q.a P.sq) (mul q.b P.uw)) (mul q.c P.ww),
    add (smul 2 (mul q.a P.uv)) (mul q.b P.vw))

/-- `Root.sign` from the products `P.get = r.prods`, forced only for a
nonconstant `q`. -/
def _root_.Hex.VirtualSubst.Root.signBy (r : Root) (P : Thunk Root.Prods)
    (q : ListPoly.Quadratic) : Sign :=
  if q.a.isEmpty && q.b.isEmpty then Sign.ofPoly q.c else
  let (U, V) := Root.valueBy P.get q
  radicalSign U V r.d

/-- When `P` holds the products of `r`, `r.signBy P q` returns the same symbolic sign conditions
as `r.sign q`. Under the root's guard these describe the sign of `q` at `r`. -/
theorem _root_.Hex.VirtualSubst.Root.signBy_eq (r : Root) (P : Thunk Root.Prods)
    (q : ListPoly.Quadratic) (h : P.get = r.prods) : r.signBy P q = r.sign q := by
  unfold Root.signBy; rw [h]; rfl

open ListPoly in
/-- `Root.epsSign` from the products `P.get = r.prods` and the sign `s0 = r.sign q`. -/
def _root_.Hex.VirtualSubst.Root.epsBy (r : Root) (P : Thunk Root.Prods) (s0 : Sign)
    (q : ListPoly.Quadratic) : Sign :=
  let s1 := r.signBy P ⟨[], smul 2 q.a, q.b⟩
  let s2 := Sign.ofPoly q.a
  ⟨mkAnd s0.zero (mkAnd s1.zero s2.zero),
    mkOr s0.pos (mkOr (mkAnd s0.zero s1.pos) (mkAnd s0.zero (mkAnd s1.zero s2.pos))),
    mkOr s0.neg (mkOr (mkAnd s0.zero s1.neg) (mkAnd s0.zero (mkAnd s1.zero s2.neg)))⟩

/-- When `P` holds the products of `r`, `r.epsBy P (r.sign q) q` returns the same symbolic sign
conditions as `r.epsSign q`. Under the root's guard these describe the sign of `q` immediately to
the right of `r`. -/
theorem _root_.Hex.VirtualSubst.Root.epsBy_eq (r : Root) (P : Thunk Root.Prods)
    (q : ListPoly.Quadratic) (h : P.get = r.prods) : r.epsBy P (r.sign q) q = r.epsSign q := by
  simp only [Root.epsBy, Root.signBy_eq r P _ h]; rfl

/-- What a test point shares with its substitution: the products of its root,
computed on first use, and the signs at the root itself, which the interval to
its right reads for `q(r)`. -/
abbrev Shared := Thunk Root.Prods × Array (Option (ListPoly × Sign))

/-- The shared data is right for the point `t`. -/
def SharedGood (n : Nat) (t : Point) (c : Shared) : Prop :=
  match t with
  | .negInf => True
  | .root r => c.1.get = r.prods
  | .eps r => c.1.get = r.prods ∧
    ∀ (i : Nat) p s, c.2[i]? = some (some (p, s)) → s = r.sign (r.reduce (ListPoly.quadratic n p))

/-- `r.sign q` for the polynomial `p` at slot `i`, read from the signs `c.2` at
the root itself when they hold `p`. -/
def rootSign (r : Root) (c : Shared) (p : ListPoly) (i : Nat) (q : ListPoly.Quadratic) : Sign :=
  match c.2[i]? with
  | some (some (p', s)) => if p' == p then s else r.signBy c.1 q
  | _ => r.signBy c.1 q

/-- If `c` has the products of `r` and its occupied slots contain the correct signs at `r` for
arity `n`, then `rootSign r c p i q` returns `r.sign q` for
`q = r.reduce (ListPoly.quadratic n p)`. -/
theorem rootSign_eq (n : Nat) (r : Root) (c : Shared) (p : ListPoly) (i : Nat)
    (h : SharedGood n (.eps r) c) :
    rootSign r c p i (r.reduce (ListPoly.quadratic n p)) =
      r.sign (r.reduce (ListPoly.quadratic n p)) := by
  obtain ⟨h1, h2⟩ := h
  unfold rootSign
  rw [Root.signBy_eq r c.1 _ h1]
  split
  · rename_i p₀ s₀ hc
    split
    · rename_i he
      have : p₀ = p := by simpa using he
      subst this
      exact h2 i p₀ s₀ hc
    · rfl
  · rfl

/-- `Point.sign n t p` from the coefficients `q = ListPoly.quadratic n p`, the
shared data `c` and the slot `i` of `p` (`signWith_eq`). -/
def signWith (t : Point) (c : Shared) (p : ListPoly) (i : Nat) (q : ListPoly.Quadratic) : Sign :=
  match t with
  | .negInf => negInfSign q
  | .root r => r.signBy c.1 (r.reduce q)
  | .eps r =>
    let q := r.reduce q
    let s := r.epsBy c.1 (rootSign r c p i q) q
    if p = r.src then { s with zero := .ff } else s

/-- For shared data right for `t`, `signWith` at the coefficients `ListPoly.quadratic n p` is
`t.sign n p`. -/
theorem signWith_eq (n : Nat) (t : Point) (c : Shared) (p : ListPoly) (i : Nat)
    (h : SharedGood n t c) : signWith t c p i (ListPoly.quadratic n p) = t.sign n p := by
  cases t with
  | negInf => rfl
  | root r => simp only [SharedGood] at h; simp only [signWith, Root.signBy_eq r c.1 _ h]; rfl
  | eps r =>
    simp only [signWith, rootSign_eq n r c p i h, Root.epsBy_eq r c.1 _ h.1]
    rfl

/-- Fresh shared data for the root `r`. -/
def Shared.fresh (r : Root) : Shared := (Thunk.mk fun _ => r.prods, #[])

/-- The shared data for the point `t`, taken over from the previous point when
that was the root which `t` lies just to the right of, else fresh. -/
def Shared.start (last : Option (Root × Shared)) : Point → Shared
  | .negInf => (.pure default, #[])
  | .root r => Shared.fresh r
  | .eps r =>
    match last with
    | some (r', c) => if withPtrEq r r' (fun _ => r == r') (by intro h; simp [h]) then c
      else Shared.fresh r
    | none => Shared.fresh r

/-- What the point `t`, with shared data `c` and final signs `ss`, passes to the next. -/
def Shared.next (t : Point) (c : Shared) (ss : Array (Option (ListPoly × Sign))) :
    Option (Root × Shared) :=
  match t with
  | .root r => some (r, (c.1, ss))
  | _ => none

/-- The data passed on is that of a finite root. -/
def LastGood (n : Nat) (last : Option (Root × Shared)) : Prop :=
  ∀ r c, last = some (r, c) → SharedGood n (.eps r) c

/-- If any saved root data are valid immediately to that root's right, `Shared.start last t`
produces shared data valid for `t`. -/
theorem Shared.start_good (n : Nat) (last : Option (Root × Shared)) (t : Point)
    (h : LastGood n last) : SharedGood n t (Shared.start last t) := by
  have hf : ∀ r, (Shared.fresh r).1.get = r.prods := fun _ => rfl
  cases t with
  | negInf => trivial
  | root r => exact hf r
  | eps r =>
    have hfe : SharedGood n (.eps r) (Shared.fresh r) := ⟨hf r, by simp [Shared.fresh]⟩
    rcases last with _ | ⟨r', c⟩
    · exact hfe
    · simp only [Shared.start]
      split
      · rename_i he
        have : r = r' := by simpa [withPtrEq] using he
        subst this
        exact h r c rfl
      · exact hfe

/-- Coefficient and sign caches whose entries are right for their polynomials. -/
def CacheGood (n : Nat) (t : Point) (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
    (ss : Array (Option (ListPoly × Sign))) : Prop :=
  (∀ (i : Nat) p q, qs[i]? = some (some (p, q)) → q = ListPoly.quadratic n p) ∧
  ∀ (i : Nat) p s, ss[i]? = some (some (p, s)) → s = t.sign n p

/-- If the shared data and caches are valid for `t`, any root data returned by `Shared.next` is
valid for the interval immediately to that root's right. -/
theorem Shared.next_good (n : Nat) (t : Point) (c : Shared) (qs ss) (hc : SharedGood n t c)
    (h : CacheGood n t qs ss) : LastGood n (Shared.next t c ss) := by
  intro r c' he
  cases t with
  | root r₀ =>
    simp only [Shared.next, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hc, fun i p s hs => h.2 i p s hs⟩
  | negInf | eps _ => cases he

/-- The coefficients of `p` in coordinate `n`, from slot `i` of `qs` when it
holds `p`, else computed and stored there. -/
def coeffsAt (n : Nat) (p : ListPoly) (i : Nat) (qs : Array (Option (ListPoly × ListPoly.Quadratic))) :
    ListPoly.Quadratic × Array (Option (ListPoly × ListPoly.Quadratic)) :=
  match qs[i]? with
  | some (some (p', q)) =>
    if p' == p then (q, qs) else let q := ListPoly.quadratic n p; (q, qs.setIfInBounds i (some (p, q)))
  | _ => let q := ListPoly.quadratic n p; (q, qs.setIfInBounds i (some (p, q)))

/-- A sign-cache miss: compute the sign of `p` at `t` and store it at slot `i`. -/
def signMiss (n : Nat) (t : Point) (c : Shared) (p : ListPoly) (i : Nat)
    (qs : Array (Option (ListPoly × ListPoly.Quadratic))) (ss : Array (Option (ListPoly × Sign))) :
    Sign × Array (Option (ListPoly × ListPoly.Quadratic)) × Array (Option (ListPoly × Sign)) :=
  let r := coeffsAt n p i qs
  let s := signWith t c p i r.1
  (s, r.2, ss.setIfInBounds i (some (p, s)))

/-- The sign of `p` at `t`, from slot `i` of `ss` when it holds `p`, else
computed and stored there. -/
def signAt (n : Nat) (t : Point) (c : Shared) (p : ListPoly) (i : Nat)
    (qs : Array (Option (ListPoly × ListPoly.Quadratic))) (ss : Array (Option (ListPoly × Sign))) :
    Sign × Array (Option (ListPoly × ListPoly.Quadratic)) × Array (Option (ListPoly × Sign)) :=
  match ss[i]? with
  | some (some (p', s)) => if p' == p then (s, qs, ss) else signMiss n t c p i qs ss
  | _ => signMiss n t c p i qs ss

private theorem getElem?_setIfInBounds_some {α : Type} {a : Array α} {i j : Nat} {x y : α}
    (h : (a.setIfInBounds i x)[j]? = some y) : y = x ∨ a[j]? = some y := by
  rw [Array.getElem?_setIfInBounds] at h
  split at h
  · split at h
    · exact .inl (Option.some.inj h).symm
    · cases h
  · exact .inr h

/-- If every occupied slot holds the quadratic coefficient triple of its polynomial, `coeffsAt`
returns that triple for `p` in coordinate `n`, with coefficient polynomials in the first `n`
coordinates, and preserves the cache property. -/
theorem coeffsAt_spec (n : Nat) (p : ListPoly) (i : Nat)
    (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
    (hq : ∀ (i : Nat) p q, qs[i]? = some (some (p, q)) → q = ListPoly.quadratic n p) :
    (coeffsAt n p i qs).1 = ListPoly.quadratic n p ∧
      ∀ (j : Nat) p' q, (coeffsAt n p i qs).2[j]? = some (some (p', q)) → q = ListPoly.quadratic n p' := by
  have hset : ∀ (j : Nat) p' q, (qs.setIfInBounds i (some (p, ListPoly.quadratic n p)))[j]? = some (some (p', q)) →
      q = ListPoly.quadratic n p' := by
    intro j p' q h
    rcases getElem?_setIfInBounds_some h with h | h
    · cases h; rfl
    · exact hq j p' q h
  unfold coeffsAt
  split
  · rename_i p₀ q₀ h
    split
    · rename_i he
      have : p₀ = p := by simpa using he
      subst this
      exact ⟨hq i p₀ q₀ h, hq⟩
    · exact ⟨rfl, hset⟩
  · exact ⟨rfl, hset⟩

/-- If the shared data and caches are right for `t`, then `signAt` returns `t.sign n p` and
caches that are right for `t`. -/
theorem signAt_spec (n : Nat) (t : Point) (c : Shared) (p : ListPoly) (i : Nat)
    (qs : Array (Option (ListPoly × ListPoly.Quadratic))) (ss : Array (Option (ListPoly × Sign)))
    (hc : SharedGood n t c) (h : CacheGood n t qs ss) :
    (signAt n t c p i qs ss).1 = t.sign n p ∧
      CacheGood n t (signAt n t c p i qs ss).2.1 (signAt n t c p i qs ss).2.2 := by
  obtain ⟨hq, hs⟩ := h
  have hmiss : (signMiss n t c p i qs ss).1 = t.sign n p ∧
      CacheGood n t (signMiss n t c p i qs ss).2.1 (signMiss n t c p i qs ss).2.2 := by
    obtain ⟨c1, c2⟩ := coeffsAt_spec n p i qs hq
    refine ⟨by simp only [signMiss, c1, signWith_eq n t c p i hc], c2, ?_⟩
    intro j p' s h'
    rcases getElem?_setIfInBounds_some h' with h' | h'
    · cases h'; simp only [c1, signWith_eq n t c p i hc]
    · exact hs j p' s h'
  unfold signAt
  split
  · rename_i p₀ s₀ h
    split
    · rename_i he
      have : p₀ = p := by simpa using he
      subst this
      exact ⟨hs i p₀ s₀ h, hq, hs⟩
    · exact hmiss
  · exact hmiss

/-- The number of atoms of `φ` plus `k`, read only until it reaches two. -/
def atomsUpTo2 : Formula → Nat → Nat
  | .atom .., k => k + 1
  | .tt, k | .ff, k => k
  | .not φ, k => atomsUpTo2 φ k
  | .and φ ψ, k | .or φ ψ, k | .iff φ ψ, k =>
    let k := atomsUpTo2 φ k; if 2 ≤ k then k else atomsUpTo2 ψ k

/-- `atomsUpTo2` over the formulas `todo` in order, stopping once the count reaches two after a
leaf, at constant native stack (`atomsUpTo2Go_cons`). -/
def atomsUpTo2Go : List Formula → Nat → Nat
  | [], a => a
  | .atom _ _ :: todo, a => let a := a + 1; if 2 ≤ a then a else atomsUpTo2Go todo a
  | .tt :: todo, a | .ff :: todo, a => if 2 ≤ a then a else atomsUpTo2Go todo a
  | .not p :: todo, a => atomsUpTo2Go (p :: todo) a
  | .and p q :: todo, a | .or p q :: todo, a | .iff p q :: todo, a =>
    atomsUpTo2Go (p :: q :: todo) a
termination_by todo => (todo.map sizeOf).sum
decreasing_by
  all_goals simp_wf
  all_goals try simp
  all_goals first | omega | exact Formula.sizeOf_pos _

/-- On `φ :: todo`, `atomsUpTo2Go` starts at `a` and counts visited atoms by `atomsUpTo2 φ a`. It
returns that count if it is at least two and otherwise continues with `todo` from that count. -/
theorem atomsUpTo2Go_cons : ∀ (φ : Formula) (todo : List Formula) (a : Nat),
    atomsUpTo2Go (φ :: todo) a =
      if 2 ≤ atomsUpTo2 φ a then atomsUpTo2 φ a else atomsUpTo2Go todo (atomsUpTo2 φ a)
  | .atom _ _, _, _ | .tt, _, _ | .ff, _, _ => by rw [atomsUpTo2Go]; rfl
  | .not p, todo, a => by rw [atomsUpTo2Go, atomsUpTo2Go_cons p]; rfl
  | .and p q, todo, a | .or p q, todo, a | .iff p q, todo, a => by
    rw [atomsUpTo2Go, atomsUpTo2Go_cons p, atomsUpTo2Go_cons q]
    simp only [atomsUpTo2]
    split <;> simp [*]

/-- `atomsUpTo2`, recursing natively with at most `k` calls pending, tail calls not counted,
and handing the subformulas beyond that to `atomsUpTo2Go` (`atomsUpTo2Cut_eq`). -/
def atomsUpTo2Cut : Nat → @& Formula → Nat → Nat
  | 0, φ, a => atomsUpTo2Go [φ] a
  | _ + 1, .atom _ _, a => a + 1
  | _ + 1, .tt, a | _ + 1, .ff, a => a
  | k + 1, .not p, a => atomsUpTo2Cut (k + 1) p a
  | k + 1, .and p q, a | k + 1, .or p q, a | k + 1, .iff p q, a =>
    let a := atomsUpTo2Cut k p a; if 2 ≤ a then a else atomsUpTo2Cut (k + 1) q a

/-- For every cutoff `k`, `atomsUpTo2Cut k φ a` and `atomsUpTo2 φ a` both add one to `a` for each
visited atom and stop visiting further branches once the accumulated count is at least two after
a leaf. -/
theorem atomsUpTo2Cut_eq : ∀ (k : Nat) (φ : Formula) (a : Nat),
    atomsUpTo2Cut k φ a = atomsUpTo2 φ a
  | 0, φ, a => by rw [atomsUpTo2Cut, atomsUpTo2Go_cons, atomsUpTo2Go]; split <;> rfl
  | _ + 1, .atom _ _, _ | _ + 1, .tt, _ | _ + 1, .ff, _ => by
    simp only [atomsUpTo2Cut, atomsUpTo2]
  | k + 1, .not p, a => by rw [atomsUpTo2Cut, atomsUpTo2Cut_eq (k + 1) p, atomsUpTo2]
  | k + 1, .and p q, a | k + 1, .or p q, a | k + 1, .iff p q, a => by
    simp only [atomsUpTo2Cut, atomsUpTo2, atomsUpTo2Cut_eq k p, atomsUpTo2Cut_eq (k + 1) q]

/-- `atomsUpTo2` at bounded native stack (`atomsUpTo2_eq_atomsUpTo2Impl`). -/
@[inline] def atomsUpTo2Impl (φ : Formula) (a : Nat) : Nat := atomsUpTo2Cut 64 φ a

/-- Both add one for each visited atom and stop visiting further branches once the accumulated
count is at least two after a leaf. -/
@[csimp] theorem atomsUpTo2_eq_atomsUpTo2Impl : @atomsUpTo2 = @atomsUpTo2Impl := by
  funext φ a; exact (atomsUpTo2Cut_eq 64 φ a).symm

/-! # Compiled public substitution

`substitute`, `eliminateAt` and `eliminate` run on the same slots and caches as
`Kernel.disjunctsImpl`, without budgets: within a point equal polynomials share
one sign, coefficients are extracted once per polynomial, and a root's products
and signs pass to the interval right of it when that is the next point. A single
`substitute` of a formula with at most one atom runs the substitution as
written. -/

/-- `substitute` on a slotted formula, without a budget, reading and refilling
the caches. -/
def substituteAll (n : Nat) (t : Point) (sh : Shared) :
    Slotted → Array (Option (ListPoly × ListPoly.Quadratic)) → Array (Option (ListPoly × Sign)) →
      Formula × Array (Option (ListPoly × ListPoly.Quadratic)) × Array (Option (ListPoly × Sign))
  | .atom p i c, qs, ss => let (s, qs, ss) := signAt n t sh p i qs ss; (s.cmp c, qs, ss)
  | .tt, qs, ss => (.tt, qs, ss)
  | .ff, qs, ss => (.ff, qs, ss)
  | .not φ, qs, ss => let (f, qs, ss) := substituteAll n t sh φ qs ss; (mkNot f, qs, ss)
  | .and φ ψ, qs, ss =>
    let (f, qs, ss) := substituteAll n t sh φ qs ss
    let (g, qs, ss) := substituteAll n t sh ψ qs ss
    (mkAnd f g, qs, ss)
  | .or φ ψ, qs, ss =>
    let (f, qs, ss) := substituteAll n t sh φ qs ss
    let (g, qs, ss) := substituteAll n t sh ψ qs ss
    (mkOr f g, qs, ss)
  | .iff φ ψ, qs, ss =>
    let (f, qs, ss) := substituteAll n t sh φ qs ss
    let (g, qs, ss) := substituteAll n t sh ψ qs ss
    (mkIff f g, qs, ss)

/-- If the shared data and caches are right for `t`, then `substituteAll` on a slotted formula
`φ` returns `substitute n t φ.erase` and caches that are right for `t`. -/
theorem substituteAll_spec (n : Nat) (t : Point) (sh : Shared) (hc : SharedGood n t sh) :
    ∀ (φ : Slotted) (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
      (ss : Array (Option (ListPoly × Sign))), CacheGood n t qs ss →
      (substituteAll n t sh φ qs ss).1 = substitute n t φ.erase ∧
        CacheGood n t (substituteAll n t sh φ qs ss).2.1 (substituteAll n t sh φ qs ss).2.2
  | .atom p i c, qs, ss, h => by
    obtain ⟨e, g⟩ := signAt_spec n t sh p i qs ss hc h
    exact ⟨by simp only [substituteAll, Slotted.erase, substitute, e], g⟩
  | .tt, _, _, h => ⟨by simp [substituteAll, Slotted.erase, substitute], h⟩
  | .ff, _, _, h => ⟨by simp [substituteAll, Slotted.erase, substitute], h⟩
  | .not φ, qs, ss, h => by
    obtain ⟨e, g⟩ := substituteAll_spec n t sh hc φ qs ss h
    rcases hr : substituteAll n t sh φ qs ss with ⟨f, qs', ss'⟩
    rw [hr] at e g
    simp only [substituteAll, Slotted.erase, substitute, hr]
    exact ⟨by rw [← e], g⟩
  | .and φ ψ, qs, ss, h | .or φ ψ, qs, ss, h | .iff φ ψ, qs, ss, h => by
    obtain ⟨e, g⟩ := substituteAll_spec n t sh hc φ qs ss h
    rcases hr : substituteAll n t sh φ qs ss with ⟨f, qs', ss'⟩
    rw [hr] at e g
    obtain ⟨e', g'⟩ := substituteAll_spec n t sh hc ψ qs' ss' g
    rcases hr' : substituteAll n t sh ψ qs' ss' with ⟨f', qs'', ss''⟩
    rw [hr'] at e' g'
    simp only [substituteAll, Slotted.erase, substitute, hr, hr']
    exact ⟨by rw [← e, ← e'], g'⟩

/-- `substituteAll` over the pending work `todo` onto the results `rs`, threading the caches,
at constant native stack (`substituteAllGo_visit`). -/
def substituteAllGo (n : Nat) (t : Point) (sh : Shared) :
    List Slotted.Task → List Formula → Coeffs → Signs → Formula × Coeffs × Signs
  | [], [], qs, ss => (.tt, qs, ss)
  | [], r :: _, qs, ss => (r, qs, ss)
  | .visit (.atom p i c) :: todo, rs, qs, ss =>
    let (s, qs, ss) := signAt n t sh p i qs ss; substituteAllGo n t sh todo (s.cmp c :: rs) qs ss
  | .visit .tt :: todo, rs, qs, ss => substituteAllGo n t sh todo (.tt :: rs) qs ss
  | .visit .ff :: todo, rs, qs, ss => substituteAllGo n t sh todo (.ff :: rs) qs ss
  | .visit (.not φ) :: todo, rs, qs, ss =>
    substituteAllGo n t sh (.visit φ :: .not :: todo) rs qs ss
  | .visit (.and φ ψ) :: todo, rs, qs, ss =>
    substituteAllGo n t sh (.visit φ :: .visit ψ :: .and :: todo) rs qs ss
  | .visit (.or φ ψ) :: todo, rs, qs, ss =>
    substituteAllGo n t sh (.visit φ :: .visit ψ :: .or :: todo) rs qs ss
  | .visit (.iff φ ψ) :: todo, rs, qs, ss =>
    substituteAllGo n t sh (.visit φ :: .visit ψ :: .iff :: todo) rs qs ss
  | .not :: todo, [], qs, ss => substituteAllGo n t sh todo [] qs ss
  | .not :: todo, r :: rs, qs, ss => substituteAllGo n t sh todo (mkNot r :: rs) qs ss
  | .and :: todo, [], qs, ss | .and :: todo, [_], qs, ss | .or :: todo, [], qs, ss
  | .or :: todo, [_], qs, ss | .iff :: todo, [], qs, ss
  | .iff :: todo, [_], qs, ss => substituteAllGo n t sh todo [] qs ss
  | .and :: todo, r :: s :: rs, qs, ss => substituteAllGo n t sh todo (mkAnd s r :: rs) qs ss
  | .or :: todo, r :: s :: rs, qs, ss => substituteAllGo n t sh todo (mkOr s r :: rs) qs ss
  | .iff :: todo, r :: s :: rs, qs, ss =>
    substituteAllGo n t sh todo (mkIff s r :: rs) qs ss
termination_by todo => (todo.map Slotted.Task.cost).sum
decreasing_by
  all_goals simp_wf
  all_goals try simp [Slotted.Task.cost]
  all_goals first | omega | exact Formula.sizeOf_pos _

/-- Visiting `φ` first in `substituteAllGo` is the same as pushing the formula `substituteAll`
returns for `φ` onto the results and continuing with the caches it returns. -/
theorem substituteAllGo_visit (n : Nat) (t : Point) (sh : Shared) :
    ∀ (φ : Slotted) (todo : List Slotted.Task) (rs : List Formula) (qs : Coeffs) (ss : Signs),
      substituteAllGo n t sh (.visit φ :: todo) rs qs ss =
        let r := substituteAll n t sh φ qs ss
        substituteAllGo n t sh todo (r.1 :: rs) r.2.1 r.2.2
  | .atom _ _ _, _, _, _, _ | .tt, _, _, _, _ | .ff, _, _, _, _ => by rw [substituteAllGo]; rfl
  | .not φ, todo, rs, qs, ss => by
    rw [substituteAllGo, substituteAllGo_visit n t sh φ, substituteAllGo]; rfl
  | .and φ ψ, todo, rs, qs, ss | .or φ ψ, todo, rs, qs, ss | .iff φ ψ, todo, rs, qs, ss => by
    rw [substituteAllGo, substituteAllGo_visit n t sh φ, substituteAllGo_visit n t sh ψ,
      substituteAllGo]; rfl

/-- `substituteAll`, recursing natively to depth `k` and handing the subformulas below it to
`substituteAllGo` (`substituteAllCut_eq`). -/
def substituteAllCut (n : Nat) (t : Point) (sh : Shared) :
    Nat → @& Slotted → Coeffs → Signs → Formula × Coeffs × Signs
  | 0, φ, qs, ss => substituteAllGo n t sh [.visit φ] [] qs ss
  | _ + 1, .atom p i c, qs, ss => let (s, qs, ss) := signAt n t sh p i qs ss; (s.cmp c, qs, ss)
  | _ + 1, .tt, qs, ss => (.tt, qs, ss)
  | _ + 1, .ff, qs, ss => (.ff, qs, ss)
  | k + 1, .not φ, qs, ss =>
    let (f, qs, ss) := substituteAllCut n t sh k φ qs ss; (mkNot f, qs, ss)
  | k + 1, .and φ ψ, qs, ss =>
    let (f, qs, ss) := substituteAllCut n t sh k φ qs ss
    let (g, qs, ss) := substituteAllCut n t sh k ψ qs ss
    (mkAnd f g, qs, ss)
  | k + 1, .or φ ψ, qs, ss =>
    let (f, qs, ss) := substituteAllCut n t sh k φ qs ss
    let (g, qs, ss) := substituteAllCut n t sh k ψ qs ss
    (mkOr f g, qs, ss)
  | k + 1, .iff φ ψ, qs, ss =>
    let (f, qs, ss) := substituteAllCut n t sh k φ qs ss
    let (g, qs, ss) := substituteAllCut n t sh k ψ qs ss
    (mkIff f g, qs, ss)

/-- At every cutoff depth `k`, `substituteAllCut` and `substituteAll` both traverse the slotted
formula using the same cached or computed sign at each atom and return identical formulas and
coefficient and sign caches. -/
theorem substituteAllCut_eq (n : Nat) (t : Point) (sh : Shared) :
    ∀ (k : Nat) (φ : Slotted) (qs : Coeffs) (ss : Signs),
      substituteAllCut n t sh k φ qs ss = substituteAll n t sh φ qs ss
  | 0, φ, qs, ss => by rw [substituteAllCut, substituteAllGo_visit, substituteAllGo]
  | _ + 1, .atom _ _ _, _, _ | _ + 1, .tt, _, _ | _ + 1, .ff, _, _ => by
    simp only [substituteAllCut, substituteAll]
  | k + 1, .not φ, qs, ss => by
    simp only [substituteAllCut, substituteAll, substituteAllCut_eq n t sh k φ]
  | k + 1, .and φ ψ, qs, ss | k + 1, .or φ ψ, qs, ss | k + 1, .iff φ ψ, qs, ss => by
    simp only [substituteAllCut, substituteAll, substituteAllCut_eq n t sh k φ,
      substituteAllCut_eq n t sh k ψ]

/-- `substituteAll` at bounded native stack (`substituteAll_eq_substituteAllImpl`). -/
@[inline] def substituteAllImpl (n : Nat) (t : Point) (sh : Shared) (φ : Slotted) (qs : Coeffs)
    (ss : Signs) : Formula × Coeffs × Signs :=
  substituteAllCut n t sh 64 φ qs ss

/-- Both traverse the slotted formula using the same cached or computed sign at each atom and
return identical formulas and coefficient and sign caches. -/
@[csimp] theorem substituteAll_eq_substituteAllImpl : @substituteAll = @substituteAllImpl := by
  funext n t sh φ qs ss; exact (substituteAllCut_eq n t sh 64 φ qs ss).symm

/-- `substitute` without shared signs (`substitutePlain_eq`). -/
def substitutePlain (n : Nat) (t : Point) : Formula → Formula
  | .atom p c => (t.sign n p).cmp c
  | .tt => .tt
  | .ff => .ff
  | .not p => mkNot (substitutePlain n t p)
  | .and p q => mkAnd (substitutePlain n t p) (substitutePlain n t q)
  | .or p q => mkOr (substitutePlain n t p) (substitutePlain n t q)
  | .iff p q => mkIff (substitutePlain n t p) (substitutePlain n t q)

/-- On every formula, `substitutePlain n t` and `substitute n t` replace an atom `.atom p c` by
comparison `c` of the symbolic sign computed by `Point.sign n t p`, which uses the quadratic
coefficient triple, and rebuild the connectives with constant folding by `mkNot`, `mkAnd`, `mkOr`
and `mkIff`. -/
theorem substitutePlain_eq (n : Nat) (t : Point) : ∀ φ, substitutePlain n t φ = substitute n t φ
  | .atom .. | .tt | .ff => rfl
  | .not p => by simp only [substitutePlain, substitute, substitutePlain_eq n t p]
  | .and p q | .or p q | .iff p q => by
    simp only [substitutePlain, substitute, substitutePlain_eq n t p, substitutePlain_eq n t q]

/-- `substitutePlain n t φ` is `Formula.rebuild` of `φ` that replaces an atom `.atom p c` by
comparison `c` of the symbolic sign computed by `Point.sign n t p`, which uses the quadratic
coefficient triple, and rebuilds the connectives with constant folding by `mkNot`, `mkAnd`, `mkOr`
and `mkIff`. -/
theorem substitutePlain_eq_rebuild (n : Nat) (t : Point) (φ : Formula) :
    substitutePlain n t φ =
      Formula.rebuild (fun p c => (t.sign n p).cmp c) .tt .ff mkNot mkAnd mkOr
      mkIff φ := by
  induction φ <;> simp only [substitutePlain, Formula.rebuild, *]

/-- `substitutePlain`, recursing natively to depth `k` and rebuilding the subformulas below it with
`Formula.rebuildGo` (`substitutePlainCut_eq`). -/
def substitutePlainCut (n : Nat) (t : Point) : Nat → @& Formula → Formula
  | 0, φ =>
    Formula.rebuildGo (fun p c => (t.sign n p).cmp c) .tt .ff mkNot mkAnd mkOr
      mkIff .tt [.visit φ] []
  | _ + 1, .atom p c => (t.sign n p).cmp c
  | _ + 1, .tt => .tt
  | _ + 1, .ff => .ff
  | k + 1, .not p => mkNot (substitutePlainCut n t k p)
  | k + 1, .and p q => mkAnd (substitutePlainCut n t k p) (substitutePlainCut n t k q)
  | k + 1, .or p q => mkOr (substitutePlainCut n t k p) (substitutePlainCut n t k q)
  | k + 1, .iff p q => mkIff (substitutePlainCut n t k p) (substitutePlainCut n t k q)

/-- At every cutoff depth `k`, `substitutePlainCut n t k` and `substitutePlain n t` both replace an
atom `.atom p c` by comparison `c` of the symbolic sign computed by `Point.sign n t p`, which uses
the quadratic coefficient triple, and rebuild the connectives with constant folding. -/
theorem substitutePlainCut_eq (n : Nat) (t : Point) : ∀ (k : Nat) (φ : Formula),
    substitutePlainCut n t k φ = substitutePlain n t φ
  | 0, φ => by rw [substitutePlainCut, Formula.rebuildGo_single, substitutePlain_eq_rebuild]
  | _ + 1, .atom _ _ | _ + 1, .tt | _ + 1, .ff => by simp only [substitutePlainCut, substitutePlain]
  | k + 1, .not p => by
    simp only [substitutePlainCut, substitutePlain, substitutePlainCut_eq n t k p]
  | k + 1, .and p q | k + 1, .or p q | k + 1, .iff p q => by
    simp only [substitutePlainCut, substitutePlain, substitutePlainCut_eq n t k p,
      substitutePlainCut_eq n t k q]

/-- `substitutePlain` at bounded native stack (`substitutePlain_eq_substitutePlainImpl`). -/
@[inline] def substitutePlainImpl (n : Nat) (t : Point) (φ : Formula) : Formula :=
  substitutePlainCut n t 64 φ

/-- `substitutePlain` and `substitutePlainImpl` both replace an atom `.atom p c` by comparison `c`
of the symbolic sign computed by `Point.sign n t p`, which uses the quadratic coefficient triple,
and rebuild the connectives with constant folding. `substitutePlainImpl` uses a native recursion
cutoff of 64 for the formula traversal and passes subformulas at the cutoff to
`Formula.rebuildGo`. -/
@[csimp] theorem substitutePlain_eq_substitutePlainImpl :
    @substitutePlain = @substitutePlainImpl := by
  funext n t φ; exact (substitutePlainCut_eq n t 64 φ).symm

/-- `substitute`, sharing signs between equal atom polynomials
(`substitute_eq_substituteImpl`). -/
def substituteImpl (n : Nat) (t : Point) (φ : Formula) : Formula :=
  if atomsUpTo2 φ 0 < 2 then substitutePlain n t φ else
  let r := slotted φ {}
  (substituteAll n t (Shared.start none t) r.1 (Array.replicate r.2.size none)
    (Array.replicate r.2.size none)).1

private theorem replicate_good (n : Nat) (t : Point) (u : Nat) :
    CacheGood n t (Array.replicate u none) (Array.replicate u none) :=
  ⟨fun _ _ _ h => by simp [Array.getElem?_replicate] at h,
    fun _ _ _ h => by simp [Array.getElem?_replicate] at h⟩

/-- `substitute` and `substituteImpl` both replace an atom `.atom p c` by comparison `c` of the
symbolic sign computed by `Point.sign n t p`, which uses the quadratic coefficient triple, and
rebuild the connectives with constant folding. On a formula with at least two atoms,
`substituteImpl` computes one sign per distinct atom polynomial. -/
@[csimp] theorem substitute_eq_substituteImpl : @substitute = @substituteImpl := by
  funext n t φ
  unfold substituteImpl
  split
  · exact (substitutePlain_eq n t φ).symm
  · dsimp only
    rw [(substituteAll_spec n t _ (Shared.start_good n none t (fun _ _ h => by cases h)) _ _ _
      (replicate_good n t _)).1, erase_slotted]

/-- The disjuncts of `eliminateAt` over a slotted matrix with `u` slots, the
coefficient cache `qs` and the data `last` passed on by the previous point. -/
def elimFrom (n : Nat) (φ : Slotted) (u : Nat) :
    Array (Option (ListPoly × ListPoly.Quadratic)) → Option (Root × Shared) → List TestPoint →
      List Formula
  | _, _, [] => []
  | qs, last, t :: ts =>
    let sh := Shared.start last t.point
    let (f, qs, ss) := substituteAll n t.point sh φ qs (Array.replicate u none)
    mkAnd t.guard f :: elimFrom n φ u qs (Shared.next t.point sh ss) ts

/-- With correct quadratic coefficient triples in all occupied slots and any saved root data
valid immediately to its root's right, `elimFrom` returns, in test-point order, each guard
conjoined with the substitution into `φ.erase` at that point. -/
theorem elimFrom_eq (n : Nat) (φ : Slotted) (u : Nat) :
    ∀ (pts : List TestPoint) (qs : Array (Option (ListPoly × ListPoly.Quadratic)))
      (last : Option (Root × Shared)),
      (∀ (i : Nat) p q, qs[i]? = some (some (p, q)) → q = ListPoly.quadratic n p) →
      LastGood n last →
      elimFrom n φ u qs last pts = pts.map fun t => mkAnd t.guard (substitute n t.point φ.erase)
  | [], _, _, _, _ => rfl
  | t :: ts, qs, last, hq, hl => by
    have h0 : CacheGood n t.point qs (Array.replicate u none) :=
      ⟨hq, fun _ _ _ h => by simp [Array.getElem?_replicate] at h⟩
    have hs := Shared.start_good n last t.point hl
    obtain ⟨e, g⟩ := substituteAll_spec n t.point _ hs φ qs _ h0
    rcases hr : substituteAll n t.point (Shared.start last t.point) φ qs (Array.replicate u none) with
      ⟨f, qs', ss'⟩
    rw [hr] at e g
    simp only [elimFrom, hr, List.map_cons, ← e,
      elimFrom_eq n φ u ts qs' _ g.1 (Shared.next_good n t.point _ qs' ss' hs g)]

/-- `eliminateAt`, sharing coefficients and signs as `Kernel.disjunctsImpl` does
(`eliminateAt_eq_eliminateAtImpl`). -/
def eliminateAtImpl (n : Nat) (pts : List TestPoint) (φ : Formula) : Formula :=
  mkOrList <| match pts with
    | [] => []
    | _ =>
      let r := slotted φ {}
      elimFrom n r.1 r.2.size (Array.replicate r.2.size none) none pts

/-- `eliminateAt` and `eliminateAtImpl` give the same disjunction of guarded substitutions over
the supplied test points. -/
@[csimp] theorem eliminateAt_eq_eliminateAtImpl : @eliminateAt = @eliminateAtImpl := by
  funext n pts φ
  unfold eliminateAt eliminateAtImpl
  congr 1
  split
  · rfl
  · dsimp only
    rw [elimFrom_eq, erase_slotted]
    · intro i p q h
      simp [Array.getElem?_replicate] at h
    · intro _ _ h; cases h

/-- `eliminate`, compiled through `eliminateAtImpl` (`eliminate_eq_eliminateImpl`). -/
def eliminateImpl (n : Nat) (φ : Formula) : Formula := eliminateAtImpl n (testPoints n φ) φ

/-- `eliminate` and `eliminateImpl` give the same disjunction of guarded substitutions over the
generated elimination set `testPoints n φ`. -/
@[csimp] theorem eliminate_eq_eliminateImpl : @eliminate = @eliminateImpl := by
  funext n φ
  unfold eliminate eliminateImpl
  rw [eliminateAt_eq_eliminateAtImpl]

end Kernel

end Hex.VirtualSubst
