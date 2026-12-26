/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.RootCount

@[expose] public section

/-!
Root counts at rational coordinates, checked over `ℤ`.

When the first `j` coordinates of a sample are constant polynomials `aᵢ` (with denominators
`dᵢ`), they are the rationals `aᵢ / dᵢ` whatever `θ` is, and the fibre of a member of level `j`
over them has rational coefficients. `Fact.checkQ` then checks the fact's chain with integer
polynomials, lists of coefficients constant first (`ZList`): every chain polynomial must be a
`BPoly` with constant coefficients, the step identities are checked over `ℤ` without the carries
(they are multiples of `m`, which a constant identity does not need), and the signs at the
bracket ends, at `±∞` and at the sample coordinate are computed from the integer polynomials
instead of being read from sign witnesses. A rational sample (export gives it `m = t` and
constant coordinates) has every fact of this kind; at an algebraic sample, a fact whose
coordinates up to its own are rational has it too.

`Fact.checkAt` runs `Fact.checkQ` and falls back to `Fact.check` when it declines, so it accepts
every fact `Fact.check` accepts.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

/-- Integer polynomials as coefficient lists, constant first. -/
abbrev ZList := List Int

namespace ZList

/-- Drop the trailing zeros, by `DensePoly.trimTrailingZerosList`, whose passes the kernel
evaluates in constant recursion depth. -/
def trim (l : ZList) : ZList := DensePoly.trimTrailingZerosList l

/-- Coefficientwise sum, without trimming. -/
def addR : ZList → ZList → ZList
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addR xs ys

/-- The product by a constant. -/
def scale (c : Int) (p : ZList) : ZList := trim (p.map (c * ·))

/-- The difference. -/
def sub (p q : ZList) : ZList := trim (addR p (q.map (- ·)))

/-- The product, one shifted row per coefficient of `p`. -/
def mul (p q : ZList) : ZList :=
  trim (p.foldr (fun a acc => addR (q.map (a * ·)) (0 :: acc)) [])

/-- `c ↦ k · c` along a coefficient list whose first entry has index `k`. -/
def derivGo : Nat → ZList → ZList
  | _, [] => []
  | k, c :: cs => (k : Int) * c :: derivGo (k + 1) cs

/-- The derivative. -/
def deriv (p : ZList) : ZList := trim (derivGo 1 (p.drop 1))

/-- Homogenized Horner: the first component is `Σ_k p_k a^k d^(|p| - 1 - k)`, the value at
`a / d` times `d ^ (|p| - 1)`, and the second is `d ^ |p|`. -/
def horner (p : ZList) (a d : Int) : Int × Int :=
  p.foldr (fun c r => (c * r.2 + a * r.1, r.2 * d)) (0, 1)

/-- `horner` from the leading coefficient down, as a loop over the reversed list with each
accumulator forced (`force`) before the step that reads it, as `BPoly.hornerLoop`: the kernel's
recursion depth does not grow with the length of the list. -/
noncomputable def hornerLoop (a d : Int) (cs : ZList) : Int :=
  List.rec (motive := fun _ => Int → Int → Int) (fun v _ => v)
    (fun c _ rest v w => force w fun w => force (c * w + a * v) fun v' => rest v' (w * d))
    cs.reverse 0 1

/-- The value at `a / d` times `d ^ (|p| - 1)`. The kernel runs `hornerLoop`; compiled code
runs `evalAtImpl` (`evalAt_eq_impl`). -/
noncomputable def evalAt (p : ZList) (a d : Int) : Int := hornerLoop a d p

/-- `evalAt` for compiled code, by `horner`. -/
def evalAtImpl (p : ZList) (a d : Int) : Int := (horner p a d).1

/-- The forced loop of `hornerLoop` from the accumulators `v` and `w` is the first component of
the Horner fold over `cs` from `(v, w)`. -/
theorem hornerLoop_foldl (a d : Int) (cs : ZList) (v w : Int) :
    List.rec (motive := fun _ => Int → Int → Int) (fun v _ => v)
      (fun c _ rest v w => force w fun w => force (c * w + a * v) fun v' => rest v' (w * d))
      cs v w =
    (cs.foldl (fun (r : Int × Int) c => (c * r.2 + a * r.1, r.2 * d)) (v, w)).1 := by
  induction cs generalizing v w with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, ← ih]
    show force _ _ = _
    rw [force_eq]; dsimp only; rw [force_eq]

/-- `evalAt` is homogenized Horner. -/
theorem evalAt_eq (p : ZList) (a d : Int) : evalAt p a d = (horner p a d).1 := by
  rw [evalAt, hornerLoop, hornerLoop_foldl, horner, List.foldl_reverse]

/-- Compiled code runs `evalAtImpl` in place of `evalAt`. -/
@[csimp]
theorem evalAt_eq_impl : @evalAt = @evalAtImpl := by
  funext p a d; exact evalAt_eq p a d

/-- The last coefficient. -/
def lead (p : ZList) : Int := p.getLastD 0

/-- The constant of a polynomial of size at most one. It matches the coefficient list, so the
kernel reads at most two coefficients. -/
def ofZ? (z : ZPoly) : Option Int :=
  match z.coeffs.toList with
  | [] => some 0
  | [a] => some a
  | _ => none

/-- The integer coefficients of a polynomial in `x` whose coefficients are constant
polynomials in `t`. -/
def ofB? (p : BPoly) : Option ZList := p.coeffs.toList.mapM ofZ?

/-- `∏ᵢ aᵢ^{eᵢ} dᵢ^{Eᵢ - eᵢ}` at the coordinates `aᵢ / dᵢ`, for exponents with `eᵢ ≤ Eᵢ`
(`LiteralSample.degrees` gives such bounds). The exponents left once the coordinates or the
bounds run out must be zero; otherwise the value is zero. -/
def termValue : List (Int × Nat) → List Nat → List Nat → Int
  | c :: cs, E :: Es, e =>
    c.1 ^ (e.headD 0) * ((c.2 : Int) ^ (E - e.headD 0)) * termValue cs Es e.tail
  | _, _, e => if e.all (· == 0) then 1 else 0

/-- Specialize a member of level `j` at the rational coordinates `xs` in its first `j - 1`
coordinates, keeping the last as `x`, with the denominators cleared as in
`LiteralSample.specialize`. As there, the terms are sorted by their power of `x`
(`DegreeSort.sort`) and the terms of each power summed (`DegreeSort.groups`). -/
def specialize (xs : List (Int × Nat)) (j : Nat) (f : KPoly) : ZList :=
  let Es := (LiteralSample.degrees f).take (j - 1)
  let cs := xs.take (j - 1)
  trim ((DegreeSort.groups (DegreeSort.sort (f.map fun t =>
    (t.1.getD (j - 1) 0, t.2 * termValue cs Es (t.1.take (j - 1)))))).map List.sum)

end ZList

namespace Chain

/-- The chain polynomials over `ℤ` with their leading signs, or `none` if a polynomial is not
constant in `t`, a step identity fails or a leading coefficient vanishes. `F` is the specialized
member. -/
def polysQ (F : ZList) (c : Chain) : Option (List (ZList × Int)) :=
  match ZList.ofB? c.head with
  | none => none
  | some head =>
    if !(decide (0 < c.scale) && ZList.scale c.scale F == head) then none
    else if head.isEmpty then (if c.steps.isEmpty then some [] else none)
    else
      let l := (ZList.lead head).sign
      if l == 0 then none
      else
        let d := ZList.deriv head
        if d.isEmpty then (if c.steps.isEmpty then some [(head, l)] else none)
        else if (ZList.lead d).sign != l then none
        else polysQ.go c.steps (head, l) (d, l) [(head, l)]
where
  /-- `go steps prev cur acc` checks the remaining steps against `prev` and `cur`, as
  `Chain.polys.go` does, with `acc` the chain so far in reverse. -/
  go : List Step → ZList × Int → ZList × Int → List (ZList × Int) → Option (List (ZList × Int))
    | [], _, _, _ => none
    | st :: rest, prev, cur, acc =>
      match ZList.ofB? st.quotient, ZList.ofB? st.next with
      | some q, some next =>
        if !(decide (0 < st.scale) && decide (0 < st.nextScale) &&
            ZList.scale st.scale prev.1 ==
              ZList.sub (ZList.mul q cur.1) (ZList.scale st.nextScale next)) then none
        else if next.isEmpty then
          (if rest.isEmpty then some ((cur :: acc).reverse) else none)
        else
          let l := (ZList.lead next).sign
          if l == 0 then none else go rest cur (next, l) (cur :: acc)
      | _, _ => none

end Chain

/-- Signs at `-∞` of integer polynomials with given leading signs. -/
def signsNegInfQ (ps : List (ZList × Int)) : List Int :=
  ps.map fun (p, l) => if (p.length - 1) % 2 == 0 then l else -l

/-- Signs at `a / d`, `d > 0`, of integer polynomials. -/
def signsAtQ (ps : List (ZList × Int)) (a d : Int) : List Int :=
  ps.map fun (p, _) => (ZList.evalAt p a d).sign

/-- The rational coordinates `(aᵢ, dᵢ)` of the first `j` coordinates, when each `aᵢ` is
constant. -/
def rationalPrefix? (coords : List (ZPoly × Nat)) (j : Nat) : Option (List (Int × Nat)) :=
  (coords.take j).mapM fun c => (ZList.ofZ? c.1).map (·, c.2)

/-- Check a fact for member `f` of level `j ≥ 1` over `ℤ`. It declines (`none`) unless the first
`j` coordinates are constant polynomials, so rational, and every chain polynomial has constant
coefficients; for a nonzero specialization, the sample's coordinate `j` must also lie inside
the fact's bracket. When both accept at a sample that `LiteralSample.check` accepts, its counts
are those of `Fact.check`: both are the true counts (`Fact.checkQ_sound`). The fact's sign witnesses are not read. The denominators are
read as positive: `Point.counts` checks that before it checks a fact. -/
def Fact.checkQ (coords : List (ZPoly × Nat)) (j : Nat) (f : KPoly) (fact : Fact) :
    Option Count := do
  if !(j ≥ 1 && f.all (fun t => t.1.length == j)) then none
  let xs ← rationalPrefix? coords j
  let (a, d) ← xs[j - 1]?
  let d : Int := d
  let ps ← fact.chain.polysQ (ZList.specialize xs j f)
  if ps.isEmpty then return { zero := true, total := 0, below := 0, isRoot := false }
  let lo := fact.lo.toRat
  let hi := fact.hi.toRat
  -- `lo < a / d < hi`
  if !(decide (0 < d) && decide (0 < a * lo.den - lo.num * d) &&
      decide (0 < hi.num * d - a * hi.den)) then none
  let los := signsAtQ ps lo.num lo.den
  let his := signsAtQ ps hi.num hi.den
  if los.headD 0 == 0 || his.headD 0 == 0 then none
  let vNeg := signVar (signsNegInfQ ps)
  let vPos := signVar (ps.map (·.2))
  let vLo := signVar los
  let vHi := signVar his
  if vNeg < vLo || vLo < vHi || vHi < vPos then none
  let inBracket := vLo - vHi
  let isRoot ← if inBracket == 0 then some false
    else if inBracket == 1 && ZList.evalAt (ps.headD ([], 0)).1 a d == 0 then some true
    else none
  return { zero := false, total := vNeg - vPos, below := vNeg - vLo, isRoot }

/-- Check a fact over `ℤ` when its coordinates are rational (`Fact.checkQ`), and otherwise, or
when that check declines, at the literal sample (`Fact.check`). -/
def Fact.checkAt (s : LiteralSample) (j : Nat) (f : KPoly) (fact : Fact) : Option Count :=
  match fact.checkQ s.coords j f with
  | some c => some c
  | none => fact.check s j f

end Hex.Coverings
