/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealFormula.Syntax
public import HexMvFactor.Factor

@[expose] public section

/-!
Recursive views of integer polynomials used by projection and lifting.

Coordinates are assigned in increasing index order. The *level* of a
polynomial is one more than its largest occurring coordinate, so a level
`k + 1` polynomial is univariate in its main variable `x_k` over
coefficients in `x_0, …, x_{k-1}`.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

namespace Poly

variable {n : Nat}

/-- One more than the largest coordinate with a positive exponent in `m`. -/
def monoLevel (m : Mono n) : Nat :=
  (List.range n).foldl (fun acc i => if m.toArray.getD i 0 != 0 then i + 1 else acc) 0

/-- One more than the largest occurring coordinate; zero for constants. -/
def level (p : Poly n) : Nat :=
  p.termsList.foldl (fun acc t => max acc (monoLevel t.1)) 0

/-- Exponent of coordinate `k` in a monomial, zero out of range. -/
def expAt (k : Nat) (m : Mono n) : Nat := m.toArray.getD k 0

/-- Replace the exponent of coordinate `k`. -/
def setExp (k e : Nat) (m : Mono n) : Mono n := m.setIfInBounds k e

/-- Degree in coordinate `k`. -/
def degIn (k : Nat) (p : Poly n) : Nat :=
  p.termsList.foldl (fun acc t => max acc (expAt k t.1)) 0

/-- Dense coefficients in coordinate `k`, lowest degree first. The array has
`degIn k p + 1` entries, and is `#[0]` for the zero polynomial. -/
def coeffsIn (k : Nat) (p : Poly n) : Array (Poly n) :=
  let d := degIn k p
  let buckets : Array (List (Mono n × Int)) :=
    p.termsList.foldl (fun acc (m, c) =>
      let e := expAt k m
      acc.modify e ((setExp k 0 m, c) :: ·)) (Array.replicate (d + 1) [])
  buckets.map MvPoly.ofTerms

/-- Terms of degree below `d` in coordinate `k`. -/
def truncIn (k d : Nat) (p : Poly n) : Poly n :=
  MvPoly.ofTerms (p.termsList.filter fun t => expAt k t.1 < d)

/-- Derivative with respect to coordinate `k`. -/
def derivIn (k : Nat) (p : Poly n) : Poly n :=
  MvPoly.ofTerms <| p.termsList.filterMap fun (m, c) =>
    let e := expAt k m
    if e = 0 then none else some (setExp k (e - 1) m, c * e)

/-- Successive reducta in coordinate `k`: `p`, then `p` without its leading
coefficient, and so on, keeping only nonzero polynomials. -/
def reductaIn (k : Nat) (p : Poly n) : List (Poly n) :=
  go (degIn k p + 1) p
where
  go : Nat → Poly n → List (Poly n)
    | 0, _ => []
    | fuel + 1, q =>
      if q = 0 then [] else
      let d := degIn k q
      if d = 0 then [q] else q :: go fuel (truncIn k d q)

/-- Whether the polynomial is a constant. -/
def isConst (p : Poly n) : Bool := p.termsList.all fun t => t.1.toArray.all (· == 0)

/-- Integer content, positive for nonzero polynomials. -/
def intContent (p : Poly n) : Nat :=
  p.termsList.foldl (fun g t => Nat.gcd g t.2.natAbs) 0

/-- The primitive part with positive leading coefficient in the lexicographic
order. Zero stays zero. -/
def normalize (p : Poly n) : Poly n :=
  match p.termsList.getLast? with
  | none => 0
  | some (_, lc) =>
    let g : Int := intContent p
    let s : Int := if lc < 0 then -g else g
    MvPoly.ofTerms (p.termsList.map fun (m, c) => (m, c / s))

/-- `p` as a polynomial in the coordinates `vars` only, in their order. -/
def restrict (vars : List (Fin n)) (p : Poly n) : Poly vars.length :=
  MvPoly.ofTerms (p.termsList.map fun (m, c) =>
    (Vector.ofFn fun (j : Fin vars.length) => m[vars[j]], c))

/-- The inverse of `restrict` for distinct coordinates `vars`: coordinate `j`
becomes coordinate `vars[j]`. -/
def extend (vars : List (Fin n)) (q : Poly vars.length) : Poly n :=
  MvPoly.ofTerms (q.termsList.map fun (m, c) =>
    (Vector.ofFn fun (i : Fin n) =>
      match vars.idxOf? i with
      | some j => m.toArray.getD j 0
      | none => 0, c))

/-- Factors of a nonconstant `p` from the checked bounded factorizer, falling
back to its checked coarse answer. -/
def rawFactors {k : Nat} (p : Poly k) : List (Poly k) :=
  match MvFactor.factor? p with
  | .ok d => d.raw.factors.map (·.factor)
  | .error part => part.found.raw.factors.map (·.factor)

/-- Nonconstant factors of `p`, normalized and without multiplicity. Uses the
checked bounded factorizer and falls back to its checked coarse answer. The
factorizer runs in the ring of the coordinates `p` uses, since its cost grows
with the number of variables of the ring, absent ones included. Only the
products of the factors are checked, so they need not be irreducible. -/
def factors (p : Poly n) : List (Poly n) :=
  if p = 0 || isConst p then [] else
  let vars := MvPoly.vars p
  let raw := if vars.length = n then rawFactors p
    else (rawFactors (restrict vars p)).map (extend vars)
  (raw.map normalize).filter fun f => !isConst f

end Poly

/-- `List.flatMapM` in `Id` is `List.flatMap`. -/
theorem idRun_flatMapM {α β : Type} (f : α → Id (List β)) (l : List α) :
    Id.run (l.flatMapM f) = l.flatMap (fun a => Id.run (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMapM_cons, List.flatMap_cons, ← ih]
    rfl

/-- Insert `p` unless it is already present. -/
def insertNew [BEq α] (xs : List α) (p : α) : List α :=
  if xs.contains p then xs else xs ++ [p]

/-- Union preserving the first occurrence order. -/
def union [BEq α] (xs ys : List α) : List α := ys.foldl insertNew xs

/-- Nonconstant normalized factors of all inputs, without duplicates. -/
def factorSet (ps : List (Poly n)) : List (Poly n) :=
  ps.foldl (fun acc p => union acc (Poly.factors p)) []

/-- `factorSet` in a monad, running `tick` before each factorization. -/
def factorSetM {m : Type → Type} [Monad m] (tick : m Unit) (ps : List (Poly n)) :
    m (List (Poly n)) :=
  ps.foldlM (fun acc p => do tick; pure (union acc (Poly.factors p))) []

theorem factorSetM_id (ps : List (Poly n)) :
    Id.run (factorSetM (pure ()) ps) = factorSet ps := by
  simp only [factorSetM, factorSet, List.idRun_foldlM, pure_bind]
  rfl

end Hex.Coverings
