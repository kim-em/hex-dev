/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Sample
public import HexCoverings.DegreeSort

@[expose] public section

/-!
Checked counts of distinct real roots of a polynomial specialized at a
literal sample.

At a literal sample `θ` (defining polynomial `m`), a member `f` of level `j`
specializes in its first `j - 1` coordinates to `F ∈ ℤ[t][x]`, the cleared
substitution in those coordinates, with `F(θ, x)` a positive multiple of
`f(y, x)`. A `Chain` is a signed remainder sequence of `F(θ, ·)` and its
derivative, stored with integer representatives:

* `c₀ · F = S₀ + m · H₀` with `c₀ > 0`, and `S₀ = []` exactly when `f`
  vanishes identically over the sample;
* `S₁ = S₀'`, and each step `cᵢ · Sᵢ₋₁ = Qᵢ · Sᵢ - eᵢ · Sᵢ₊₁ + m · Hᵢ` with
  integers `cᵢ, eᵢ > 0`, `Sᵢ₊₁` strictly shorter than `Sᵢ`, and the last
  step ending in `Sᵢ₊₁ = []`;
* every stored `Sᵢ` has a leading coefficient nonzero at `θ`, witnessed by
  a `SignWitness`.

Then `Sᵢ(θ, ·)` is a signed remainder sequence of `S₀(θ, ·)` up to positive
factors, and the number of distinct real roots in `(a, b]` is
`V(a) - V(b)`, the difference of sign variations, for `a < b` that are not
roots. Signs at a point `x = a(θ)/d` are signs at `θ` of the cleared
evaluations `Σ_k Sᵢ,ₖ · a^k · d^{deg - k}`; signs at `±∞` are read from the
leading coefficients.

A `Fact` places the sample coordinate `b = x_{j-1}` in a dyadic bracket
`lo < b < hi` with `f(y, lo), f(y, hi) ≠ 0` and at most one root in
`(lo, hi]`, which must then be `b` itself. Its result is the number of
distinct real roots of `f(y, ·)`, the number strictly below `b`, and whether
`b` is a root.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

/-- Polynomials in `x` with coefficients in `ℤ[t]`. -/
abbrev BPoly := DensePoly ZPoly

namespace BPoly

/-- Multiply every coefficient by a polynomial in `t`. The map runs over the coefficient list,
which the kernel walks once; `Array.map` would index the array element by element. -/
def scaleT (c : ZPoly) (p : BPoly) : BPoly :=
  DensePoly.ofCoeffs (p.toArray.toList.map (c * ·)).toArray

/-- Equality of coefficient lists, by one walk over both lists. The kernel reduces this form;
indexing `coeff k` for every `k` would walk the list from its head each time, which is quadratic
in the size. Compiled code runs `beqImpl` (`beq_eq_impl`). -/
noncomputable def beq (p q : BPoly) : Bool :=
  p.size == q.size && (p.toList.zip q.toList).all fun c => DensePoly.beqCoeffs c.1 c.2

/-- `beq` for compiled code, by indexed coefficients. -/
def beqImpl (p q : BPoly) : Bool :=
  p.size == q.size && (List.range p.size).all fun k => DensePoly.beqCoeffs (p.coeff k) (q.coeff k)

/-- `c ↦ k · c` along a coefficient list whose first entry has index `k`. -/
def derivGo : Nat → List ZPoly → List ZPoly
  | _, [] => []
  | k, c :: cs => LiteralSample.constZ (k : Int) * c :: derivGo (k + 1) cs

/-- The derivative in `x`, by one walk over the coefficient list (the kernel form, linear in the
size, as for `beq`). Compiled code runs `derivImpl` (`deriv_eq_impl`). -/
noncomputable def deriv (p : BPoly) : BPoly :=
  DensePoly.ofCoeffs (derivGo 1 (p.toList.drop 1)).toArray

/-- `deriv` for compiled code, by indexed coefficients. -/
def derivImpl (p : BPoly) : BPoly :=
  DensePoly.ofCoeffs ((List.range (p.size - 1)).map fun k =>
    LiteralSample.constZ ((k + 1 : Nat) : Int) * p.coeff (k + 1)).toArray

/-- Entry `i` of `derivGo k l` is entry `i` of `l` multiplied by the constant `k + i`. -/
theorem derivGo_getElem? (k : Nat) (l : List ZPoly) (i : Nat) :
    (derivGo k l)[i]? = l[i]?.map fun c => LiteralSample.constZ ((k + i : Nat) : Int) * c := by
  induction l generalizing k i with
  | nil => rfl
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [derivGo, List.getElem?_cons_succ, ih]
      rw [Nat.add_assoc, Nat.add_comm 1 i]

/-- Coefficient `k` of `p` is entry `k` of its coefficient list, or `0` past its end. -/
theorem coeff_eq_getD_toList (p : BPoly) (k : Nat) : p.coeff k = (p.toList[k]?).getD 0 := by
  rw [← DensePoly.toArray_getD, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList]
  rfl

/-- The kernel form `deriv` agrees with the compiled form `derivImpl`. -/
theorem deriv_eq_impl (p : BPoly) : deriv p = derivImpl p := by
  apply DensePoly.ext_coeff
  intro k
  rw [deriv, derivImpl, DensePoly.coeff_ofCoeffs, DensePoly.coeff_ofCoeffs,
    Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_toArray, derivGo_getElem?, List.getElem?_drop, List.getElem?_map]
  by_cases hk : k < p.size - 1
  · rw [List.getElem?_range hk]
    have hk' : k + 1 < p.toList.length := by rw [DensePoly.length_toList]; omega
    rw [Nat.add_comm 1 k, List.getElem?_eq_getElem hk']
    simp only [Option.map_some, Option.getD_some, coeff_eq_getD_toList,
      List.getElem?_eq_getElem hk']
  · rw [List.getElem?_eq_none (l := DensePoly.toList p) (by rw [DensePoly.length_toList]; omega),
      List.getElem?_eq_none (l := List.range _) (by rw [List.length_range]; omega)]
    rfl

/-- Compiled code runs `derivImpl` in place of `deriv`. -/
@[csimp]
theorem deriv_csimp : @deriv = @derivImpl := by
  funext p; exact deriv_eq_impl p

/-- Lists whose zipped pairs all compare equal by `beqCoeffs`, and of equal length, are equal. -/
theorem zip_all_beqCoeffs {l₁ l₂ : List ZPoly} (hl : l₁.length = l₂.length) :
    ((l₁.zip l₂).all fun c => DensePoly.beqCoeffs c.1 c.2) = true ↔ l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hl
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, DensePoly.beqCoeffs_iff_eq,
        ih hl, List.cons.injEq]

/-- `beq p q` holds exactly when `p = q`. -/
theorem beq_iff_eq {p q : BPoly} : beq p q = true ↔ p = q := by
  rw [beq, Bool.and_eq_true, _root_.beq_iff_eq]
  constructor
  · rintro ⟨hs, h⟩
    have hl : p.toList = q.toList :=
      (zip_all_beqCoeffs (by rw [DensePoly.length_toList, DensePoly.length_toList, hs])).1 h
    apply DensePoly.ext_coeff
    intro k
    rw [← DensePoly.toArray_getD, ← DensePoly.toArray_getD, Array.getD_eq_getD_getElem?,
      Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← Array.getElem?_toList]
    exact congrArg (fun l : List ZPoly => l[k]?.getD 0) hl
  · rintro rfl
    exact ⟨rfl, (zip_all_beqCoeffs rfl).2 rfl⟩

/-- `beqImpl p q` holds exactly when `p = q`. -/
theorem beqImpl_iff_eq {p q : BPoly} : beqImpl p q = true ↔ p = q := by
  simp only [beqImpl, Bool.and_eq_true, _root_.beq_iff_eq, List.all_eq_true, List.mem_range,
    DensePoly.beqCoeffs_iff_eq]
  constructor
  · rintro ⟨hs, hc⟩
    apply DensePoly.ext_coeff
    intro k
    by_cases hk : k < p.size
    · exact hc k hk
    · rw [DensePoly.coeff_eq_zero_of_size_le p (by omega),
        DensePoly.coeff_eq_zero_of_size_le q (by omega)]
  · rintro rfl
    exact ⟨rfl, fun _ _ => rfl⟩

/-- The kernel form `beq` agrees with the compiled form `beqImpl`. -/
theorem beq_eq_impl (p q : BPoly) : beq p q = beqImpl p q := by
  apply Bool.eq_iff_iff.2
  rw [beq_iff_eq, beqImpl_iff_eq]

/-- Compiled code runs `beqImpl` in place of `beq`. -/
@[csimp]
theorem beq_csimp : @beq = @beqImpl := by
  funext p q; exact beq_eq_impl p q

/-- Homogenized Horner: `horner a d cs = (v, d^|cs|)` with `v = Σ_k c_k · a^k · d^{|cs| - 1 - k}`
for the coefficients `cs`, constant first. -/
def horner (a d : ZPoly) : List ZPoly → ZPoly × ZPoly
  | [] => (0, LiteralSample.constZ 1)
  | c :: cs => let r := horner a d cs; (c * r.2 + a * r.1, r.2 * d)

/-- `horner` from the leading coefficient down, as a loop over the reversed coefficient list
with each accumulator forced before the step that reads it, so none builds a chain of pending
products (the last `w * d` is never read, nor forced). `evalAt` runs this in the kernel:
`horner` recurses once per coefficient before combining, so the kernel's recursion depth would
be the polynomial's size. -/
noncomputable def hornerLoop (a d : ZPoly) (cs : List ZPoly) : ZPoly :=
  List.rec (motive := fun _ => ZPoly → ZPoly → ZPoly) (fun v _ => v)
    (fun c _ rest v w => forcePoly w fun w => forcePoly (c * w + a * v) fun v' => rest v' (w * d))
    cs.reverse 0 (LiteralSample.constZ 1)

/-- `evalAt` for compiled code, by `horner`. -/
def evalAtImpl (p : BPoly) (a : ZPoly) (d : ZPoly) : ZPoly :=
  (horner a d p.toArray.toList).1

/-- `Σ_k p_k · a^k · d^{deg - k}`: the value at `x = a/d` times `d^deg`, by homogenized
Horner (`evalAt_eq`). The kernel runs `hornerLoop`, whose recursion depth does not grow with
the number of coefficients of `p` (it still grows with the sizes of `a`, `d` and the
coefficients); compiled code runs `evalAtImpl` (`evalAt_eq_impl`). -/
noncomputable def evalAt (p : BPoly) (a : ZPoly) (d : ZPoly) : ZPoly :=
  hornerLoop a d p.toArray.toList

/-- The forced loop of `hornerLoop`, started from the accumulators `v` and `w`, is the first
component of the homogenized Horner fold over `cs` from `(v, w)`. -/
theorem hornerLoop_foldl (a d : ZPoly) (cs : List ZPoly) (v w : ZPoly) :
    List.rec (motive := fun _ => ZPoly → ZPoly → ZPoly) (fun v _ => v)
      (fun c _ rest v w => forcePoly w fun w => forcePoly (c * w + a * v) fun v' => rest v' (w * d))
      cs v w =
    (cs.foldl (fun (r : ZPoly × ZPoly) c => (c * r.2 + a * r.1, r.2 * d)) (v, w)).1 := by
  induction cs generalizing v w with
  | nil => rfl
  | cons c cs ih =>
    rw [List.foldl_cons, ← ih]
    show forcePoly _ _ = _
    rw [forcePoly_eq]; dsimp only; rw [forcePoly_eq]

/-- `horner` is a left fold over the reversed coefficient list, from the last coefficient
slot down, starting at `(0, 1)`. -/
theorem horner_foldl (a d : ZPoly) (cs : List ZPoly) :
    horner a d cs =
      cs.reverse.foldl (fun (r : ZPoly × ZPoly) c => (c * r.2 + a * r.1, r.2 * d))
        (0, LiteralSample.constZ 1) := by
  rw [List.foldl_reverse]
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [horner, List.foldr_cons, ih]

/-- `evalAt` is homogenized Horner. -/
theorem evalAt_eq (p : BPoly) (a d : ZPoly) : evalAt p a d = (horner a d p.toArray.toList).1 := by
  rw [evalAt, hornerLoop, hornerLoop_foldl, horner_foldl]

/-- Compiled code runs `evalAtImpl` in place of `evalAt`. -/
@[csimp]
theorem evalAt_eq_impl : @evalAt = @evalAtImpl := by
  funext p a d; exact evalAt_eq p a d

/-- Leading coefficient. -/
def lead (p : BPoly) : ZPoly := p.coeff (p.size - 1)

end BPoly

namespace LiteralSample

/-- The witness establishes the sign of `F(θ)` for `F ∈ ℤ[t]`. -/
def checkValue (s : LiteralSample) (F : ZPoly) (w : SignWitness) : Bool :=
  decide (0 < w.scale) &&
  DensePoly.beqCoeffs (DensePoly.scale w.scale F) (s.m * w.quotient + w.remainder) &&
  s.remainderOK w.remainder w.sign w.cert

/-- The coefficient list of a list of terms sorted by degree, summing the terms of equal
degree. -/
def collect : List (Nat × ZPoly) → List ZPoly
  | [] => []
  | (e, v) :: l => List.replicate e 0 ++ go e v l
where
  /-- `go i acc l`: the coefficients from degree `i` on, with `acc` the sum so far at `i`. -/
  go (i : Nat) (acc : ZPoly) : List (Nat × ZPoly) → List ZPoly
    | [] => [acc]
    | (e, v) :: l =>
      if e == i then go i (acc + v) l else acc :: (List.replicate (e - i - 1) 0 ++ go e v l)

/-- Specialize a member of level `j` (exponent lists of length `j`) in its
first `j - 1` coordinates, keeping the last as `x`. Each term's value is added to the
coefficient of its power of `x`: the terms are sorted by that power (`DegreeSort.sort`) and
summed in one pass (`collect`). For `T` terms in `R` runs (`DegreeSort.runs`) of degree at most
`D` in `x`, sorting and summing take `O(T (1 + log R) + D)` list steps besides reading the
exponents, the term values and the coefficient additions. -/
def specialize (coords : List (ZPoly × Nat)) (j : Nat) (f : KPoly) : BPoly :=
  let tables := powerTables (coords.take (j - 1)) ((degrees f).take (j - 1))
  DensePoly.ofCoeffs (collect (DegreeSort.sort (f.map fun t =>
    (t.1.getD (j - 1) 0, constZ t.2 * termValue tables (t.1.take (j - 1)))))).toArray

/-- `specialize` for compiled code, reading array tables by `termValueArr`
(`specialize_eq_impl`). -/
def specializeImpl (coords : List (ZPoly × Nat)) (j : Nat) (f : KPoly) : BPoly :=
  let tables := (powerTables (coords.take (j - 1)) ((degrees f).take (j - 1))).map List.toArray
  DensePoly.ofCoeffs (collect (DegreeSort.sort (f.map fun t =>
    (t.1.getD (j - 1) 0, constZ t.2 * termValueArr tables (t.1.take (j - 1)))))).toArray

/-- Compiled code runs `specializeImpl` in place of `specialize`: reading the power tables as
arrays gives the same term values. -/
@[csimp]
theorem specialize_eq_impl : @LiteralSample.specialize = @specializeImpl := by
  funext coords j f; simp only [LiteralSample.specialize, specializeImpl, termValueArr_eq]

end LiteralSample

/-- One remainder step `scale · prev = quotient · cur - nextScale · next + m · carry`. -/
structure Step where
  /-- The integer `cᵢ`, required positive, multiplying the previous polynomial `prev`. -/
  scale : Int
  /-- The quotient `Qᵢ`, multiplying the current polynomial `cur`. -/
  quotient : BPoly
  /-- The next remainder `Sᵢ₊₁`, strictly shorter than `cur`; empty on the last step. -/
  next : BPoly
  /-- The integer `eᵢ` multiplying `next`, required positive when `next` is nonempty. -/
  nextScale : Int
  /-- The polynomial `Hᵢ` multiplying the defining polynomial `m` in the remainder-step
  identity, so that it holds exactly in `ℤ[t][x]`. -/
  carry : BPoly
  /-- Sign of the leading coefficient of `next`, unused when `next = []`. -/
  nextLead : SignWitness

/-- A signed remainder sequence of a specialized member. -/
structure Chain where
  /-- The integer `c₀`, required positive, with `c₀ · F = head + m · carry`. -/
  scale : Int
  /-- The first chain polynomial `S₀`, congruent to `c₀ · F` modulo `m`; empty when `F(θ, ·)` is
  zero. -/
  head : BPoly
  /-- The polynomial `H₀` multiplying `m` in `c₀ · F = head + m · H₀`. -/
  carry : BPoly
  /-- Sign of the leading coefficient of `head`, unused when `head = []`. -/
  headLead : SignWitness
  /-- The remainder steps, the first with `prev = head` and `cur` its derivative in `x`; the last
  step has empty `next`, and there are none when `head` or its derivative is zero. -/
  steps : List Step

/-- Evidence for the root counts of one member at one sample coordinate. -/
structure Fact where
  /-- The signed remainder sequence of the specialized member. -/
  chain : Chain
  /-- The lower end of the bracket, strictly below the sample coordinate `b` for a nonzero
  specialization; not read when the specialization is zero. -/
  lo : Dyadic
  /-- The upper end of the bracket, strictly above the sample coordinate `b` for a nonzero
  specialization; not read when the specialization is zero. -/
  hi : Dyadic
  /-- Sign of `b - lo` with denominators cleared, which must be `1`; not read when the
  specialization is zero. -/
  loSide : SignWitness
  /-- Sign of `hi - b` with denominators cleared, which must be `1`; not read when the
  specialization is zero. -/
  hiSide : SignWitness
  /-- Signs of every chain polynomial at `lo`, in chain order, the first nonzero; not read when
  the specialization is zero. -/
  loSigns : List SignWitness
  /-- Signs of every chain polynomial at `hi`, in chain order, the first nonzero; not read when
  the specialization is zero. -/
  hiSigns : List SignWitness
  /-- Sign of `head` at `b`, used when `b` is a root. -/
  atPoint : SignWitness

/-- Root counts of a member over a sample prefix. -/
structure Count where
  /-- The specialized member is the zero polynomial. -/
  zero : Bool
  /-- Distinct real roots. -/
  total : Nat
  /-- Distinct real roots strictly below the sample coordinate. -/
  below : Nat
  /-- The sample coordinate is a root. -/
  isRoot : Bool
  deriving BEq, Repr

namespace Chain

/-- The chain polynomials with their leading-coefficient signs, or `none` if a
step identity, a degree or a sign fails. -/
def polys (s : LiteralSample) (F : BPoly) (c : Chain) : Option (List (BPoly × Int)) :=
  if !(decide (0 < c.scale) &&
      BPoly.beq (DensePoly.scale (LiteralSample.constZ c.scale) F)
        (c.head + BPoly.scaleT s.m c.carry)) then none
  else if c.head.size == 0 then (if c.steps.isEmpty then some [] else none)
  else if !(s.checkValue c.head.lead c.headLead && c.headLead.sign != 0) then none
  else
    let d := c.head.deriv
    if d.size == 0 then (if c.steps.isEmpty then some [(c.head, c.headLead.sign)] else none)
    else go c.steps (c.head, c.headLead.sign) (d, c.headLead.sign) [(c.head, c.headLead.sign)]
where
  /-- `go steps prev cur acc` checks the remaining steps against `prev` and `cur` (each with its
  leading sign), with `acc` the chain so far in reverse. It returns the chain ending at `cur` once
  a step has empty `next` and no steps remain, and `none` if a check fails or the steps run out
  first. -/
  go : List Step → BPoly × Int → BPoly × Int → List (BPoly × Int) → Option (List (BPoly × Int))
    | [], _, _, _ => none
    | st :: rest, prev, cur, acc =>
      if !(decide (0 < st.scale) &&
          BPoly.beq (DensePoly.scale (LiteralSample.constZ st.scale) prev.1)
            (st.quotient * cur.1 - DensePoly.scale (LiteralSample.constZ st.nextScale) st.next +
              BPoly.scaleT s.m st.carry)) then none
      else if st.next.size == 0 then
        (if rest.isEmpty then some ((cur :: acc).reverse) else none)
      else if !(decide (0 < st.nextScale) && decide (st.next.size < cur.1.size) &&
          s.checkValue st.next.lead st.nextLead && st.nextLead.sign != 0) then none
      else go rest cur (st.next, st.nextLead.sign) (cur :: acc)

end Chain

/-- Signs at `-∞` of polynomials with given leading signs. -/
def signsNegInf (ps : List (BPoly × Int)) : List Int :=
  ps.map fun (p, l) => if (p.size - 1) % 2 == 0 then l else -l

/-- Signs at a point `a/d` from witnesses. -/
def signsAt (s : LiteralSample) (ps : List (BPoly × Int)) (a d : ZPoly)
    (ws : List SignWitness) : Option (List Int) :=
  if ps.length != ws.length then none else
  (ps.zip ws).mapM fun ((p, _), w) =>
    if s.checkValue (BPoly.evalAt p a d) w then some w.sign else none

/-- A dyadic as an integer polynomial numerator and denominator. -/
def dyadicFrac (q : Dyadic) : ZPoly × ZPoly :=
  let r := q.toRat
  (LiteralSample.constZ r.num, LiteralSample.constZ r.den)

/-- Check a fact for member `f` of level `j ≥ 1` at a sample whose coordinate
`j - 1` is `b`. -/
def Fact.check (s : LiteralSample) (j : Nat) (f : KPoly) (fact : Fact) : Option Count := do
  if !(j ≥ 1 && f.all (fun t => t.1.length == j)) then none
  let (a, d) ← s.coords[j - 1]?
  let d := LiteralSample.constZ d
  let F := LiteralSample.specialize s.coords j f
  let ps ← fact.chain.polys s F
  if ps.isEmpty then return { zero := true, total := 0, below := 0, isRoot := false }
  let (la, ld) := dyadicFrac fact.lo
  let (ha, hd) := dyadicFrac fact.hi
  -- `b - lo > 0` and `hi - b > 0`, cleared by positive denominators
  if !(s.checkValue (a * ld - la * d) fact.loSide && fact.loSide.sign == 1 &&
      s.checkValue (ha * d - a * hd) fact.hiSide && fact.hiSide.sign == 1) then none
  let lo ← signsAt s ps la ld fact.loSigns
  let hi ← signsAt s ps ha hd fact.hiSigns
  if lo.headD 0 == 0 || hi.headD 0 == 0 then none
  let vNeg := signVar (signsNegInf ps)
  let vPos := signVar (ps.map (·.2))
  let vLo := signVar lo
  let vHi := signVar hi
  if vNeg < vLo || vLo < vHi || vHi < vPos then none
  let inBracket := vLo - vHi
  let isRoot ← if inBracket == 0 then some false
    else if inBracket == 1 &&
        s.checkValue (BPoly.evalAt (ps.headD (0, 0)).1 a d) fact.atPoint &&
        fact.atPoint.sign == 0 then some true
    else none
  return { zero := false, total := vNeg - vPos, below := vNeg - vLo, isRoot }

end Hex.Coverings
