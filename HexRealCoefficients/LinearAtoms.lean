/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.PolynomialBuild
public section

/-! Atoms of the form `a * x + b` with rational `a ≠ 0` and `b` have one exact
rational root. They are decided by their root's position among sorted rational
points; the remaining atoms keep the polynomial-cell certificate of
`PolynomialBuild`, whose root intervals avoid every rational point. A real
point then lies in one cell of each decomposition, and the pairs of cells that
meet cover the line. -/

namespace Hex.RCF.RealCoefficients.LinearAtoms
open Hex Hex.OrderedFn.Oracle PolynomialBounds
open Hex.RealFormula (QF Quantifier)

/-- An atom whose compiled query is `constant + slope * X`, with its root at
`points[index]`. -/
structure Linear (n : Nat) where
  /-- The polynomial compared with zero in the source atom. -/
  atom : RealFormula.Poly (n + 1)
  /-- The constant coefficient of the compiled query. -/
  constant : Rat
  /-- The coefficient of `X` in the compiled query, required to be nonzero. -/
  slope : Rat
  /-- The position of the atom's root in `points`. -/
  index : Nat

/-- Linear atoms, their sorted rational roots, and the cell certificate of the
remaining atoms. -/
structure Certificate (n : Nat) where
  /-- The linear entries, keyed by source atom polynomial. -/
  linear : Array (Linear n)
  /-- Strictly increasing rational breakpoints containing every recorded linear root. -/
  points : Array Rat
  /-- The polynomial-cell certificate for the remaining atoms. -/
  base : PolynomialBuild.Certificate n

/-- The first linear entry for an atom. Filtering and sign lookup share it. -/
@[expose] def find (linear : Array (Linear n)) (atom : RealFormula.Poly (n + 1)) :
    Option (Linear n) :=
  linear.toList.find? (fun l => l.atom == atom)

/-- A conjunction whose atoms are exactly the given polynomials. -/
@[expose] def ofPolys : List (RealFormula.Poly m) → QF m
  | [] => .tt
  | p :: ps => .and (.atom ⟨p, .eq⟩) (ofPolys ps)

/-- The atoms without a linear entry, as a formula for the cell certificate. -/
@[expose] def symbolic (linear : Array (Linear n)) (formula : QF (n + 1)) : QF (n + 1) :=
  ofPolys (formula.polys.filter fun p => (find linear p).isNone)

/-- The compiled query is exactly `constant + slope * X` with root `points[index]`. -/
@[expose] def Linear.check (points : Array Rat) (l : Linear n) : Bool :=
  let q := PolynomialBuild.query l.atom
  q.size == 2 && q.coeff 0 == MvPoly.C l.constant && q.coeff 1 == MvPoly.C l.slope &&
    l.slope != 0 &&
    match points[l.index]? with
    | some p => l.constant + l.slope * p == 0
    | none => false

/-- One merge walk over the root intervals and the sorted points: each interval
lies weakly above the points passed so far and weakly below the next one.
`last` is the last point passed. Each step passes one interval or one point. -/
@[expose] def sides : Nat → Option Rat → List DyadicInterval → List Rat → Bool
  | 0, _, _, _ => false
  | _ + 1, _, [], _ => true
  | fuel + 1, last, I :: is, [] =>
      last.all (fun p => decide (p ≤ I.lower.toRat)) && sides fuel last is []
  | fuel + 1, last, I :: is, q :: qs =>
      if decide (q ≤ I.lower.toRat) then sides fuel (some q) (I :: is) qs
      else
        last.all (fun p => decide (p ≤ I.lower.toRat)) && decide (I.upper.toRat ≤ q) &&
          sides fuel last is (q :: qs)

/-- Every root interval lies weakly on one side of every rational point. Its
root is strictly inside, so equality with an endpoint is allowed. With sorted
points this is one merge walk; it accepts intervals in ascending order. -/
@[expose] def separated (intervals : Array DyadicInterval) (points : Array Rat) : Bool :=
  sides (intervals.size + points.size + 1) none intervals.toList points.toList

/-- Adjacent points strictly increase, so the list is strictly sorted. -/
@[expose] def ascending : List Rat → Bool
  | p :: q :: qs => decide (p < q) && ascending (q :: qs)
  | _ => true

/-- Check the cell certificate of the remaining atoms, each linear entry, that the points
are strictly increasing, and that no point lies strictly inside a root interval. -/
@[expose] def check (bounds : Fin n → Bounds) (formula : QF (n + 1)) (cert : Certificate n) : Bool :=
  PolynomialBuild.check bounds (symbolic cert.linear formula) cert.base &&
    cert.linear.toList.all (Linear.check cert.points) &&
    ascending cert.points.toList &&
    separated cert.base.isolation.isolations.intervals cert.points

/-- The sign of `slope * (x - points[index])` on a rational cell. -/
@[expose] def Linear.sign (l : Linear n) : Cell r → Sign
  | .root j =>
      if j.val = l.index then .zero
      else if Decidable.decide (l.index < j.val) == Decidable.decide (0 < l.slope) then .pos else .neg
  | .open c => if Decidable.decide (l.index < c.val) == Decidable.decide (0 < l.slope) then .pos else .neg

/-- Cell signs: exact linear signs, otherwise the polynomial-cell signs. -/
@[expose] def signOf (cert : Certificate n)
    (pair : Cell cert.base.isolation.isolations.intervals.size × Cell cert.points.size)
    (atom : RealFormula.Poly (n + 1)) : Option Sign :=
  match find cert.linear atom with
  | some l => some (l.sign pair.2)
  | none => Decision.cellSign
      (QueryReplay.cached (PolynomialSigns.lookup cert.base.entries cert.base.index))
      PolynomialBuild.point PolynomialBuild.query cert.base.isolation
      (cert.base.rows.value cert.base.isolation.total) pair.1 atom

/-- Whether the next interval's root comes before the next point. Under
`separated` the comparison of its upper endpoint decides this. -/
@[expose] def rootNext : List DyadicInterval → List Rat → Bool
  | [], _ => false
  | _ :: _, [] => true
  | I :: _, q :: _ => decide (I.upper.toRat ≤ q)

/-- The pairs of cells of the common refinement of both decompositions, left
to right, from the open cells `a` and `c`. `is` and `qs` are the root intervals
and points from positions `a` and `c` on. -/
@[expose] def merge (k r : Nat) : Nat → Fin (k + 1) → Fin (r + 1) → List DyadicInterval →
    List Rat → List (Cell k × Cell r)
  | 0, _, _, _, _ => []
  | fuel + 1, a, c, is, qs =>
      (.open a, .open c) ::
        if rootNext is qs then
          if h : a.val < k then
            (.root ⟨a.val, h⟩, .open c) :: merge k r fuel ⟨a.val + 1, by omega⟩ c is.tail qs
          else []
        else if h : c.val < r then
          (.open a, .root ⟨c.val, h⟩) :: merge k r fuel a ⟨c.val + 1, by omega⟩ is qs.tail
        else []

/-- The `2(k + r) + 1` pairs of cells of the common refinement. When the roots
and the points ascend and `separated` holds, these are exactly the pairs of
cells that meet. -/
@[expose] def cells (intervals : Array DyadicInterval) (points : Array Rat) :
    List (Cell intervals.size × Cell points.size) :=
  merge intervals.size points.size (intervals.size + points.size + 1) ⟨0, by omega⟩ ⟨0, by omega⟩
    intervals.toList points.toList

/-- Strictly evaluate every meeting pair of cells. -/
@[expose] def run (formula : QF (n + 1)) (quantifier : Quantifier) (cert : Certificate n) :
    Option Bool :=
  let row := fun pair => formula.evalSigns (signOf cert pair)
  match quantifier with
  | .forallReal => OptionFold.all row (cells cert.base.isolation.isolations.intervals cert.points)
  | .existsReal => OptionFold.any row (cells cert.base.isolation.isolations.intervals cert.points)

/-! Proposal construction. -/

/-- The rational value of a constant coefficient. -/
def constant? (p : Poly n) : Option Rat :=
  let c := MvPoly.coeff Mono.zero p
  if MvPoly.C c == p then some c else none

/-- The constant and slope of an atom whose compiled query has degree one. -/
def affine? (atom : RealFormula.Poly (n + 1)) : Option (Rat × Rat) := do
  let q := PolynomialBuild.query atom
  if q.size != 2 then none
  let constant ← constant? (q.coeff 0)
  let slope ← constant? (q.coeff 1)
  if slope == 0 then none
  some (constant, slope)

/-- Insert `q` before the first larger rational of a sorted list, leaving the list
unchanged when `q` is already present. -/
private def insertSorted (q : Rat) : List Rat → List Rat
  | [] => [q]
  | p :: ps => if q < p then q :: p :: ps else if q == p then p :: ps else p :: insertSorted q ps

/-- Linear atoms of a formula and their sorted rational roots. Each atom's root
was inserted into `points`, so its index lookup succeeds; an atom without an
index is left out of the linear entries and stays symbolic. -/
def classify (formula : QF (n + 1)) : Array (Linear n) × Array Rat := Id.run do
  let mut found : List (RealFormula.Poly (n + 1) × Rat × Rat) := []
  let mut roots : List Rat := []
  for atom in formula.polys do
    if found.any (·.1 == atom) then continue
    if let some (constant, slope) := affine? atom then
      found := found ++ [(atom, constant, slope)]
      roots := insertSorted (-constant / slope) roots
  let points := roots.toArray
  let linear : Array (Linear n) := found.toArray.filterMap fun (atom, constant, slope) =>
    match points.findIdx? (· == -constant / slope) with
    | some index => some { atom, constant, slope, index }
    | none => none
  return (linear, points)

/-- The Tarski query value of the constant query `1` on `(lower, upper)`, from the
remainder chains of `total`. It is the number of distinct roots of `head` there
when the chains are valid for `head` and `point` and `sign` are exact. `none`
when `lower ≥ upper` or `sign` gives zero at either endpoint. -/
private def count? (sign : E → Int) (point : Dyadic → E) [Zero E] [DecidableEq E] [One E]
    [Add E] [Sub E] [Mul E] [NatCast E]
    (head : DensePoly E) (total : TarskiCertificate E E Unit) (lower upper : Dyadic) : Option Int :=
  if !(decide (lower < upper)) || sign (head.eval (point lower)) == 0 ||
      sign (head.eval (point upper)) == 0 then
    none
  else
    some <| (TarskiCertificate.fromChains sign (EndpointSigns.ofSign sign) ()
      head 1 (.finite (point lower)) (.finite (point upper))
      total.squarefree total.remainders).value

/-- Bisect one root interval until no rational point is strictly inside. A
midpoint with an unresolved or zero sign moves toward the lower endpoint. -/
private def refine (sign : Poly n → Int) (head : DensePoly (Poly n))
    (total : TarskiCertificate (Poly n) (Poly n) Unit) (points : Array Rat) :
    Nat → DyadicInterval → Option DyadicInterval
  | 0, _ => none
  | fuel + 1, I =>
      if points.all (fun q => decide (I.upper.toRat ≤ q) || decide (q ≤ I.lower.toRat)) then
        some I
      else
        let rec pivot : Nat → Dyadic → Option Dyadic
          | 0, _ => none
          | tries + 1, upper =>
              let mid := (I.lower + upper) >>> (1 : Int)
              if sign (head.eval (PolynomialBuild.point mid)) != 0 then some mid
              else pivot tries mid
        match pivot 8 I.upper with
        | none => none
        | some mid =>
            if hl : I.lower < mid then
              if hu : mid < I.upper then
                match count? sign PolynomialBuild.point head total I.lower mid with
                | some 1 => refine sign head total points fuel ⟨I.lower, mid, hl⟩
                | some 0 =>
                    if count? sign PolynomialBuild.point head total mid I.upper == some 1 then
                      refine sign head total points fuel ⟨mid, I.upper, hu⟩
                    else none
                | _ => none
              else none
            else none

/-- Root intervals that avoid every rational point. A carrier that vanishes
formally at a rational point has a root there that no interval can avoid. -/
def separate (points : Array Rat) (sign : Poly n → Int) (head : DensePoly (Poly n))
    (total : TarskiCertificate (Poly n) (Poly n) Unit) (proposed : IsolationCert) :
    Option IsolationCert := do
  if points.any (fun q => head.eval (MvPoly.C q) == 0) then none
  let intervals ← proposed.intervals.mapM (refine sign head total points 128)
  some ⟨intervals⟩

/-- A split certificate when the formula has both linear and other atoms and
every check passes; otherwise the caller uses the whole-product route. -/
def build (bounds : Fin n → Bounds) (formula : QF (n + 1)) (depth : Nat) :
    Option (Certificate n) := do
  let (linear, points) := classify formula
  if linear.isEmpty then none
  let rest := symbolic linear formula
  if rest.polys.isEmpty then none
  let base ← (PolynomialBuild.buildResult bounds rest depth (separate points)).toOption
  let cert : Certificate n := ⟨linear, points, base⟩
  if check bounds formula cert then some cert else none

/-- `build`, running `guard prev cur` before each pseudo-division of every signed
remainder chain it builds and `tick` before every coefficient product within one
(`PolynomialBuild.buildResultM`). -/
def buildM {m : Type → Type} [Monad m] [MonadCharge m]
    (guard : DensePoly (Poly n) → DensePoly (Poly n) → m Unit)
    (bounds : Fin n → Bounds) (formula : QF (n + 1)) (depth : Nat)
    (tick : m Unit := pure ()) :
    m (Option (Certificate n)) := do
  let (linear, points) := classify formula
  if linear.isEmpty then return none
  let rest := symbolic linear formula
  if rest.polys.isEmpty then return none
  let some base := (← PolynomialBuild.buildResultM guard bounds rest depth (separate points)
    (tick := tick)).toOption
    | return none
  let cert : Certificate n := ⟨linear, points, base⟩
  return if check bounds formula cert then some cert else none

/-- `buildM` run in `Id` with a trivial guard equals `build`. -/
theorem buildM_pure (bounds : Fin n → Bounds) (formula : QF (n + 1)) (depth : Nat) :
    Id.run (buildM (fun _ _ => pure ()) bounds formula depth) = build bounds formula depth := by
  have idBind : ∀ {α β : Type} (x : Id α) (f : α → Id β), x >>= f = f x := fun _ _ => rfl
  have built := PolynomialBuild.buildResultM_pure (n := n)
  simp only [Id.run] at built
  simp only [buildM, build, Id.run, idBind, built]
  by_cases h₁ : (classify formula).1.isEmpty
  · simp only [h₁, ite_true]; rfl
  · by_cases h₂ : (symbolic (classify formula).1 formula).polys.isEmpty
    · simp only [h₁, h₂, ite_true, ite_false, Bool.false_eq_true]; rfl
    · simp only [h₁, h₂, ite_false, Bool.false_eq_true]
      cases (PolynomialBuild.buildResult bounds (symbolic (classify formula).1 formula) depth
        (separate (classify formula).2)).toOption <;> rfl

end Hex.RCF.RealCoefficients.LinearAtoms
