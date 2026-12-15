/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Runtime
public import HexGroebner.NativeRaw
public import HexPolyFp.NttMul

public section

/-! # The certified early exit: the witness checker

Let `G ⊆ I` be the current basis, and suppose its staircase (the monomials
divisible by no leading monomial of `G`) is contained in a list `B` of `N`
monomials. A *witness* is a polynomial `χ ∈ 𝔽_p[t]` of degree `N`, a point
`q ∈ 𝔽_p[t]ⁿ` and a polynomial `ℓ` with

* `f(q) ≡ 0 mod χ` for every input generator `f`, and
* `ℓ(q) ≡ t mod χ`.

Then `xᵢ ↦ qᵢ` is a surjective algebra map `R/I → 𝔽_p[t]/(χ)`, so
`dim R/I ≥ N`, while the staircase gives `dim R/I ≤ N`. Hence `G` is already a
Gröbner basis of `I`, and the remaining critical pairs need not be reduced
(`HexGroebnerTheory.Refines.Exit`). The argument holds for every `χ`,
squarefree or not, and however the witness was found.

`check` is the executable test. It verifies the staircase cover from explicit
reasons, evaluates the generators and `ℓ` along an evaluation plan, and tests
the two congruences. Reductions modulo `χ` subtract `Q · χ` for a quotient `Q`
computed by Barrett reduction from an untrusted inverse; any quotient preserves
the residue class, so only the zero tests matter for soundness. However the
witness was found, it is trusted only through this test. -/

namespace Hex.Groebner
namespace Exit

/-- A witness, as plain data. `staircase` lists exponent vectors, starting
with `0`. `reasons[k * n + i]` explains `xᵢ · staircase[k]`: `2 j` when it is
`staircase[j]`, `2 j + 1` when the leading monomial of basis entry `j`
divides it. `modulus` is `χ` and `inverse` its Barrett data, `point` the
coefficient arrays of the `qᵢ`, and `form` is `ℓ`. Entry `k + 1` of the
evaluation plan is entry `plan[k].1` times `x_{plan[k].2}`, and `hints[g][k]`
is the plan entry of term `k` of generator `g` (of `ℓ` for `g` the generator
count). Coefficients are canonical residues. -/
structure Witness where
  staircase : Array (Array Nat)
  reasons : Array Nat
  modulus : Array UInt64
  inverse : Array UInt64
  point : Array (Array UInt64)
  form : RawPolynomial
  plan : Array (Nat × Nat)
  hints : Array (Array Nat)
  deriving Inhabited

/-- The modulus of a prime field is a `ZMod64` modulus. -/
theorem bounds (field : PrimeField) : ZMod64.Bounds field.modulus.toNat where
  pPos := by have := field.prime.two_le; omega
  pLtR := field.bound

variable {p : Nat} [ZMod64.Bounds p]

/-- A coefficient array as a polynomial. -/
@[expose] def poly (a : Array UInt64) : FpPoly p :=
  DensePoly.ofCoeffs (a.map fun c => ZMod64.ofNat p c.toNat)

/-- The Barrett quotient of `a` by the monic `modulus` of degree `N`, from
`inverse = rev(modulus)⁻¹ mod t^N`, for `deg a < 2N`; zero otherwise. Its
correctness is not needed: `reduce` is congruent to `a` for every quotient. -/
@[expose] def quotient (modulus inverse a : FpPoly p) : FpPoly p :=
  let n := modulus.size - 1
  if a.size ≤ n || n == 0 then 0 else
  let d := a.size - 1
  let m := d - n
  if m ≥ n then 0 else
  let top := DensePoly.ofCoeffs ((Array.range (m + 1)).map fun k => a.coeff (d - k))
  let low := DensePoly.ofCoeffs (inverse.toArray.extract 0 (m + 1))
  let product := FpPoly.mulFast top low
  DensePoly.ofCoeffs ((Array.range (m + 1)).map fun k => product.coeff (m - k))

/-- `a − Q · modulus` for the Barrett quotient `Q`: congruent to `a` modulo
`modulus`, and its remainder when the inverse is right. -/
@[expose] def reduce (modulus inverse a : FpPoly p) : FpPoly p :=
  a - FpPoly.mulFast (quotient modulus inverse a) modulus

/-- Plan entries: exponent vectors and their values. -/
@[expose] def values (n : Nat) (modulus inverse : FpPoly p) (point : Array (FpPoly p))
    (plan : Array (Nat × Nat)) : Array (Array Nat) × Array (FpPoly p) :=
  plan.foldl (init := (#[Array.replicate n 0], #[1])) fun (exps, vals) (j, i) =>
    if j < exps.size && i < n then
      (exps.push (exps[j]!.modify i (· + 1)),
        vals.push (reduce modulus inverse (FpPoly.mulFast (vals.getD j 0) (point.getD i 0))))
    else (exps, vals)

/-- The value of a raw polynomial from the plan entries `exps`, `vals` and the
term hints, if every hint names the term's exponent vector. -/
@[expose] def evaluate (exps : Array (Array Nat)) (vals : Array (FpPoly p)) (f : RawPolynomial)
    (hints : Array Nat) : Option (FpPoly p) :=
  if f.size != hints.size then none else
  (List.range f.size).foldlM (init := (0 : FpPoly p)) fun acc k =>
    let j := hints[k]!
    if j < exps.size && exps[j]! == f[k]!.exponents then
      some (acc + FpPoly.mulFast (DensePoly.C (ZMod64.ofNat p f[k]!.coefficient.toNat)) (vals.getD j 0))
    else none

/-- Whether `reasons` cover the staircase by `staircase`: it starts with `0`,
and every product `xᵢ · staircase[k]` is listed or divisible by the leading
monomial `lead j` of a basis entry `j < leads`. -/
@[expose] def covers (n : Nat) (leads : Nat) (lead : Nat → Nat → Nat)
    (staircase : Array (Array Nat)) (reasons : Array Nat) : Bool :=
  0 < staircase.size && staircase[0]! == Array.replicate n 0 &&
  reasons.size == staircase.size * n &&
  (List.range staircase.size).all fun k =>
    staircase[k]!.size == n &&
    (List.range n).all fun i =>
      let v := staircase[k]!.modify i (· + 1)
      let r := reasons[k * n + i]!
      if r % 2 == 0 then r / 2 < staircase.size && staircase[r / 2]! == v
      else r / 2 < leads && (List.range n).all fun c => lead (r / 2) c ≤ v[c]!

/-- The congruences of a witness over `𝔽_p`, for `n` variables. -/
@[expose] def congruent (n : Nat) (generators : Array RawPolynomial) (w : Witness) : Bool :=
  let modulus : FpPoly p := poly w.modulus
  let inverse : FpPoly p := poly w.inverse
  let point : Array (FpPoly p) := w.point.map poly
  let (exps, vals) := values n modulus inverse point w.plan
  modulus.size == w.staircase.size + 1 && point.size == n &&
  w.hints.size == generators.size + 1 &&
  (List.range generators.size).all (fun g =>
    match evaluate exps vals generators[g]! w.hints[g]! with
    | some v => (reduce modulus inverse v).isZero
    | none => false) &&
  match evaluate exps vals w.form w.hints[generators.size]! with
  | some v => (reduce modulus inverse (v - FpPoly.X)).isZero
  | none => false

end Exit

/-- **The certified exit test.** Whether `w` certifies that the basis with
leading identifiers `leads` over `table` is a Gröbner basis of the ideal of
`generators` (`HexGroebnerTheory.Refines.Exit.groebner_of_check`). -/
@[expose] def Exit.check (context : Context) (table : MonomialTable) (leads : Array Nat)
    (generators : Array RawPolynomial) (w : Exit.Witness) : Bool :=
  haveI := Exit.bounds context.field
  Exit.covers context.variables leads.size (fun j c => (table.exponent leads[j]! c).toNat)
      w.staircase w.reasons &&
    Exit.congruent (p := context.field.modulus.toNat) context.variables generators w

end Hex.Groebner
