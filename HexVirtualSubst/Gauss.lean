/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst.Basic

@[expose] public section

/-!
Gauss elimination by an equation linear in the eliminated variable.

When `b*x + c = 0`, with `b` a nonzero integer, is a top-level conjunct of `φ`,
then `∃ x, φ` is `φ[x := -c/b]`. The substitution is exact at every degree: an
atom `p ⋈ 0` becomes `b^e * p(-c/b) ⋈ 0`, a polynomial since `e` is at least the
degree of `p` in `x`, and of the same sign since `e` is even.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula ListPoly

namespace Gauss

/-- The polynomials `p` with `p = 0` a top-level conjunct of `φ`, or of `¬ φ`
when `neg` holds. -/
noncomputable def equations : Bool → Formula → List ListPoly
  | false, .atom p .eq => [p]
  | true, .atom p .ne => [p]
  | b, .not φ => equations (!b) φ
  | false, .and p q => equations false p ++ equations false q
  | true, .or p q => equations true p ++ equations true q
  | _, _ => []

/-- `equations b φ` prepended to `acc`, visiting each node once. -/
def equationsOnto : Bool → Formula → List ListPoly → List ListPoly
  | false, .atom p .eq, acc => p :: acc
  | true, .atom p .ne, acc => p :: acc
  | b, .not φ, acc => equationsOnto (!b) φ acc
  | false, .and p q, acc => equationsOnto false p (equationsOnto false q acc)
  | true, .or p q, acc => equationsOnto true p (equationsOnto true q acc)
  | _, _, acc => acc

theorem equationsOnto_eq (φ : Formula) :
    ∀ (b : Bool) (acc : List ListPoly), equationsOnto b φ acc = equations b φ ++ acc := by
  induction φ with
  | atom p c => intro b acc; cases b <;> cases c <;> rfl
  | tt => intro b acc; cases b <;> rfl
  | ff => intro b acc; cases b <;> rfl
  | not φ ih => intro b acc; simp only [equationsOnto, equations, ih]
  | and p q ihp ihq =>
    intro b acc
    cases b
    · simp only [equationsOnto, equations, ihp, ihq, List.append_assoc]
    · rfl
  | or p q ihp ihq =>
    intro b acc
    cases b
    · rfl
    · simp only [equationsOnto, equations, ihp, ihq, List.append_assoc]

/-- `equations` in time linear in the formula (`equations_eq_equationsImpl`); the
append-based form is quadratic on a left-deep chain. -/
def equationsImpl (b : Bool) (φ : Formula) : List ListPoly := equationsOnto b φ []

@[csimp] theorem equations_eq_equationsImpl : @equations = @equationsImpl := by
  funext b φ
  simp [equationsImpl, equationsOnto_eq]

/-- `m ^ k`, through `Nat.pow`, which the kernel evaluates in binary, except
for `m ≤ 1`: the kernel declines `Nat.pow` at a large exponent even when the
base is a unit, and the work estimate admits large exponents only there. -/
def natPow (m k : Nat) : Nat := if m ≤ 1 then (if k = 0 then 1 else m) else m ^ k

/-- `b ^ k`. -/
def ipow (b : Int) (k : Nat) : Int :=
  if b < 0 ∧ k % 2 = 1 then -((natPow b.natAbs k : Nat) : Int) else ((natPow b.natAbs k : Nat) : Int)

/-- `c ^ k` by repeated squaring, in `n` coordinates. The recursion depth is
bounded by `fuel`, which suffices when `k < 2 ^ fuel`. -/
def npow (n : Nat) (c : ListPoly) : Nat → Nat → ListPoly
  | 0, _ => const n 1
  | fuel + 1, k =>
    if k = 0 then const n 1 else
      let h := npow n c fuel (k / 2)
      if k % 2 = 0 then mul h h else mul (mul h h) c

/-- The monomial `a * y^e`. -/
def mono (e : List Nat) (a : Int) : ListPoly := if a = 0 then [] else [(e, a)]

/-- The even exponent `e` of the scaling `b^e` for `p`. -/
def scale (n : Nat) (p : ListPoly) : Nat := lastDegree n p + lastDegree n p % 2

/-- The image of the term `t = a * y^f * x^k` under `x := -c/b`, scaled by
`b^e`, given `nc = -c`: `a * b^(e-k) * y^f * nc^k`. -/
def row (n : Nat) (b : Int) (nc : ListPoly) (e : Nat) (t : MvPoly.Kernel.Term Int) : ListPoly :=
  let k := lastExp n t.1
  mul (mono (t.1.take n) (t.2 * ipow b (e - k))) (npow n nc k k)

/-- `b^e * p(-c/b)`, for `x` the coordinate `n` of `p`, a polynomial when `e`
is at least the degree of `p` in `x`. The rows are merged in balanced rounds. -/
def substWith (n : Nat) (b : Int) (c : ListPoly) (e : Nat) (p : ListPoly) : ListPoly :=
  let nc := neg c
  MvPoly.Kernel.mergeRows p.length (p.map (row n b nc e))

/-- `b^e * p(-c/b)` for `e = scale n p`. When `p` is free of `x`, `e = 0` and
the substitution only drops the last exponent of each term, which is done
directly rather than by `substWith`'s products. On a well-formed `p`, whose
exponent vectors have length `n + 1`, the result is canonical (`canon_subst`). -/
def subst (n : Nat) (b : Int) (c p : ListPoly) : ListPoly :=
  if lastDegree n p = 0 then MvPoly.Kernel.normalize (p.map fun t => (t.1.take n, t.2))
  else substWith n b c (scale n p) p

/-- Substitute `x := -c/b` exactly throughout a formula. -/
def substFormula (n : Nat) (b : Int) (c : ListPoly) : Formula → Formula
  | .atom p cmp => mkAtom (subst n b c p) cmp
  | .tt => .tt
  | .ff => .ff
  | .not p => mkNot (substFormula n b c p)
  | .and p q => mkAnd (substFormula n b c p) (substFormula n b c q)
  | .or p q => mkOr (substFormula n b c p) (substFormula n b c q)

/-- `substFormula`, except that an atom free of `x` keeps its exponent vectors,
whose entry for `x` is zero, rather than dropping that entry: evaluation stops
at the last coordinate, so entries past it do not matter. `batch` substitutes
this way and `truncate` drops the eliminated coordinates once, at the end. -/
def substKeep (n : Nat) (b : Int) (c : ListPoly) : Formula → Formula
  | .atom p cmp => mkAtom (if lastDegree n p = 0 then p else substWith n b c (scale n p) p) cmp
  | .tt => .tt
  | .ff => .ff
  | .not p => mkNot (substKeep n b c p)
  | .and p q => mkAnd (substKeep n b c p) (substKeep n b c q)
  | .or p q => mkOr (substKeep n b c p) (substKeep n b c q)

/-- Drop the exponent entries past the first `n` coordinates. -/
def truncate (n : Nat) : Formula → Formula
  | .atom p cmp => .atom (p.map fun t => (t.1.take n, t.2)) cmp
  | .tt => .tt
  | .ff => .ff
  | .not p => .not (truncate n p)
  | .and p q => .and (truncate n p) (truncate n q)
  | .or p q => .or (truncate n p) (truncate n q)

/-! # Work estimate

The estimate is a guard, not a proof obligation; it only has to be cheap in
the kernel, so it uses `Nat` division and comparison and forms no large power. -/

/-- `min (a * b) (cap + 1)`. -/
def capMul (cap a b : Nat) : Nat :=
  if a = 0 then 0 else if cap / a < b then cap + 1 else min (a * b) (cap + 1)

/-- `min (a ^ k) (cap + 1)`, by multiplying until the cap is passed. -/
def capPow (cap a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => if a ≤ 1 then a else go k (min a (cap + 1))
where
  /-- `acc` is `a ^ j` for the `j` multiplications done so far. -/
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => if cap < acc then cap + 1 else go k (capMul cap acc a)

/-- The number of 64-bit words of `v`, at least one. -/
def words (v : Nat) : Nat := go v v 1
where
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, v, acc => if v < 18446744073709551616 then acc else go fuel (v / 18446744073709551616) (acc + 1)

/-- The bit length of `v`. -/
def bitLen (v : Nat) : Nat := go v v 0
where
  go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, v, acc => if v = 0 then acc else go fuel (v / 2) (acc + 1)

/-- The words a coefficient gains per multiplication by a factor bounded by
`v`: none when `v ≤ 1`. -/
def growth (v : Nat) : Nat := if v ≤ 1 then 0 else words v

/-- The work of one row, for `c` of `tc` terms and largest coefficient `cmax`
and a pivot coefficient gaining `bw` words per power: the product terms
`tc^k`, times the multiplications of repeated squaring, times the coefficient
words of `b^(e-k)` and of `(tc * cmax)^k`. -/
def rowWork (cap tc cmax bw e k : Nat) : Nat :=
  let coeffWords := bw * (e - k) + growth (tc * cmax) * k + 1
  capMul cap (capMul cap (capPow cap (max tc 1) k) (2 * bitLen k + 1)) coeffWords

/-- The work of `subst n b c p`, capped at `cap + 1`. -/
def work (n cap tc cmax bw : Nat) (p : ListPoly) : Nat :=
  let e := scale n p
  p.foldr (fun t w => min (cap + 1) (w + rowWork cap tc cmax bw e (lastExp n t.1))) 0

/-- The work of `substFormula n b c`, over every atom occurrence, capped at
`cap + 1`. -/
def formulaWork (n cap : Nat) (b : Int) (c : ListPoly) (φ : Formula) : Nat :=
  let cmax := c.foldr (fun t m => max t.2.natAbs m) 0
  (Formula.polys φ).foldr
    (fun p w => min (cap + 1) (w + work n cap c.length cmax (growth b.natAbs) p)) 0

/-! # Pivots -/

/-- The pivot data `(b, c)` of `p = b*x + c`, for `x` the coordinate `n`, when
`b` is a nonzero integer. -/
def linear? (n : Nat) (p : ListPoly) : Option (Int × ListPoly) :=
  if lastDegree n p = 1 then
    match constVal? (coeff n 1 p) with
    | some b => if b = 0 then none else some (b, coeff n 0 p)
    | none => none
  else none

/-- Substitute the first pivot among `ps` whose work fits the remaining `cap`
and whose result satisfies `fits`. Each attempt spends its work. -/
def tryPivots (n : Nat) (fits : Formula → Bool) (φ : Formula) : Nat → List ListPoly → Option Formula
  | _, [] => none
  | cap, p :: ps =>
    match linear? n p with
    | some (b, c) =>
      let w := formulaWork n cap b c φ
      if w ≤ cap then
        let ψ := substFormula n b c φ
        if fits ψ then some ψ else tryPivots n fits φ (cap - w) ps
      else tryPivots n fits φ cap ps
    | none => tryPivots n fits φ cap ps

/-- Gauss elimination of the coordinate `n` from `φ`, by the first top-level
equation that is a pivot within the work `cap` and whose result `fits`. -/
def eliminate? (n cap : Nat) (fits : Formula → Bool) (φ : Formula) : Option Formula :=
  tryPivots n fits φ cap (equations false φ)

/-- Eliminate `∃` of the coordinates `m - 1, m - 2, …, m - sel.length` of `φ`,
innermost first. Step `i` substitutes the root of the pivot at index `sel[i]`
among the equations of the formula left by the steps before it, which need not
be simplified in between. Each step substitutes by `substKeep`, so the
eliminated coordinates remain in the exponent vectors of atoms free of them,
for the caller to `truncate`. There is no work guard: the caller computes the
result outside the kernel first. -/
def batch : Nat → List Nat → Formula → Option Formula
  | _, [], φ => some φ
  | m + 1, i :: is, φ =>
    match linear? m ((equations false φ).getD i []) with
    | some (b, c) => batch m is (substKeep m b c φ)
    | none => none
  | 0, _ :: _, _ => none

end Gauss

end Hex.VirtualSubst
