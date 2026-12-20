/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import VersoManual

import HexGroebnerTheory
import HexGroebnerTheory.PolynomialExample
import HexGroebnerTheory.EliminationExample
import HexGroebnerTheory.ExtensionExample
import HexGFqField.Example

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true

#doc (Manual) "HexGroebner: finite-field Gröbner bases" =>
%%%
tag := "hex-groebner"
%%%

# Introduction
%%%
tag := "hex-groebner-intro"
%%%

`HexGroebner` computes reduced Gröbner bases of polynomial ideals over prime
fields with Faugère's F4 algorithm, and over finite extension fields through
field adapters ({ref "hex-groebner-extension"}[below]), and checks them with
independent certificates. The executable library is Mathlib-free and builds on
{ref "hex-mv-poly"}[HexMvPoly] and {ref "hex-mod-arith"}[HexModArith].
`HexGroebnerTheory` interprets the certificate data as Mathlib polynomials,
ideals and monomial orders, and proves that accepted certificates establish
reduced Gröbner bases, ideal membership and nonmembership.

The library separates three kinds of result. An F4 *candidate* is the output
of {name}`Hex.Groebner.computeWith`. It is unchecked: it carries no evidence
that its polynomials generate the input ideal or satisfy Buchberger's
criterion. A *certificate* is explicit literal data (derivations of each basis
polynomial from the generators and back, and a justification of every final
S-pair) that a pure Boolean function checks. A *checked basis* is a
{name}`Hex.Groebner.CheckedBasis`, which can only be constructed together with
a proof that its certificate was accepted.

# Fields and monomial orders
%%%
tag := "hex-groebner-contracts"
%%%

A computation is fixed by a {name}`Hex.Groebner.Context`: a prime field, a
variable count and a monomial order.

{docstring Hex.Groebner.Context}

{docstring Hex.Groebner.PrimeField}

The modulus is any prime `2 ≤ p < 2^31`, including `p = 2`. The field carries
actual primality evidence, either from {name}`Hex.Nat.isPrimeTrial_isPrime`
applied to a `decide` proof, or from an existing `ZMod64` modulus through
{name}`Hex.Groebner.PrimeField.ofZMod64`. There is no unchecked primality flag,
and a composite modulus cannot be supplied. Polynomials over `𝔽₂` are ordinary
polynomials, and no field equations such as `x² - x` are added to the
generators. A caller who wants them supplies them as generators.

{docstring Hex.Groebner.TermOrder}

Each named order is a lawful monomial order: total, compatible with
multiplication, with the constant monomial `1` least, and well-founded. The
theory library transports each order to a Mathlib `MonomialOrder (Fin n)` with
{name}`HexGroebnerTheory.toMonomialOrder`, and the transported order agrees
with the executable comparison on every pair of exponent vectors. A basis
computed in one order is generally not a basis in another.

Input polynomials are validated against the context. Raw input to
{name}`Hex.Groebner.computeWith` is checked for arity and coefficient range.
Repeated monomials are combined, zero terms removed and supports sorted.
Certificate polynomials are lists of `(exponents, coefficient)` pairs. Each
exponent list has one entry per variable, each coefficient lies in `[1, p)`,
and the exponent lists are strictly decreasing in lexicographic order,
independently of the mathematical order of the context. The checked
operations report a malformed generator or dividend as invalid input, and
{name}`Hex.Groebner.certifyWith` rejects a malformed candidate polynomial.
Zero generators and
duplicates need no special care. The empty or all-zero input has the empty
basis, and the unit ideal has basis `[1]`, also with zero variables.

A reduced basis contains no zero polynomial, every leading coefficient is one,
no term of one basis polynomial is divisible by the leading monomial of another,
and the polynomials are sorted by decreasing leading monomial. With these
conventions the output is canonical for the input field, order and ideal.

# Unchecked and checked results
%%%
tag := "hex-groebner-results"
%%%

{docstring Hex.Groebner.computeWith}

The candidate route is the `route` field of {name}`Hex.Groebner.Limits`. Its
default, `.auto`, runs signature-based F4 with handover to plain F4 on degree
reverse lexicographic order over odd primes, and plain F4 on other contexts.
Part (1) of the refinement theorem
{name}`HexGroebnerTheory.Refines.computeWith_refines`, output correctness,
holds on every route, including the default. Part (2), settling under large
allowances, holds only on the plain F4 route, selected by `route := .f4`.

{docstring Hex.Groebner.Candidate}

A candidate is not a certificate, and no coercion turns it into a checked
result. To check one, pass its polynomials, written as certificate
polynomials, to {name}`Hex.Groebner.certifyWith` together with the original
generators. Certification does not depend on how the candidate was
produced.

{docstring Hex.Groebner.basisWith}

{docstring Hex.Groebner.certifyWith}

{docstring Hex.Groebner.checkBasis}

{docstring Hex.Groebner.CheckedBasis}

Membership questions are answered against a checked basis. A positive answer
carries cofactors and a standalone certificate against the original
generators. A negative answer carries the complete basis certificate and an
irreducible nonzero remainder.

{docstring Hex.Groebner.memberWith}

{docstring Hex.Groebner.normalFormWith}

{docstring Hex.Groebner.divideWith}

{docstring Hex.Groebner.checkMember}

{docstring Hex.Groebner.checkNonmember}

# Budgets and exhaustion
%%%
tag := "hex-groebner-budgets"
%%%

The production, certification, division, membership and bounded replay
entry points take explicit allowances.
{name}`Hex.Groebner.Limits` bounds F4 work, packed bytes, monomials, pairs,
rounds, matrix rows and entries, basis size and variables.
{name}`Hex.Groebner.Certificate.Budget` bounds certificate construction,
division and replay. {name}`Hex.Groebner.basisWith` and
{name}`Hex.Groebner.certifyWith` take a {name}`Hex.Groebner.BasisLimits`
holding both, while {name}`Hex.Groebner.memberWith` and
{name}`Hex.Groebner.normalFormWith` take a certificate budget. The default
values are generous for small systems and are not predictions of elapsed
time. The Boolean checkers such as {name}`Hex.Groebner.checkBasis` take no
allowance. Bounded replay of a supplied certificate is
{name}`Hex.Groebner.Certificate.BasisVerification.verifyWith`.

{docstring Hex.Groebner.Limits}

{docstring Hex.Groebner.Certificate.Budget}

Work and allocation allowances are cumulative, while the variable count and
exponent width are caps. Nested operations charge the remaining parent
allowance, and resumption continues the counters rather than resetting them.
Retrying an interrupted stage charges its work again.
Invalid input, exhausted allowances, representation exhaustion (an exponent
or monomial count beyond the packed format) and rejected certificates are
distinct results. An exhausted computation returns a sealed state that fixes
its field, order, generators and random state. Resuming it with larger
allowances cannot change those inputs. No exhaustion result is evidence of
nonmembership, and an exhausted or unfinished computation is never reported as
a completed basis.

# Native operations, portability and reproducibility
%%%
tag := "hex-groebner-native"
%%%

The F4 producer uses native C implementations for packed buffers, monomial
hashing and divisibility, row translation, sparse and dense elimination,
delayed modular reduction and pair installation. Each native operation has a
Lean definition with the same logical result, and the native implementations
are tested against them by the conformance suite. Vector instructions are
selected at run time: AVX2 and AVX-512 paths are used only when the processor
and operating system support them, and a scalar implementation is used
otherwise. The sixteen-lane AVX-512 sparse scan is also compiled only when the
`hexGroebnerAVX512` Lake option is set (`-KhexGroebnerAVX512=true`).
Setting `Limits.nativeRows` or `Limits.nativeMonomials` to `false` selects
the portable Lean implementations of the operations each flag guards. Some primitive monomial
comparisons use their native implementations regardless.

Native code runs in candidate production, in certificate construction (whose
traced F4 run uses the native row operations) and in compiled certificate
checking, where a native sparse accumulator decides each quotient identity on
the inputs it supports. The acceptance decision
{name}`Hex.Groebner.checkBasis` is a pure Boolean function of literal data,
using ordinary exponent lists and residue arithmetic. It does not rerun F4
and does not consult a success flag reported by the producer. Kernel
reduction evaluates the Lean definitions, so a literal certificate can be
proved accepted by `decide +kernel`. The theorems obtained this way in the
examples below depend only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.

Deterministic F4 is a pure function of the validated generators, field,
order, scheduling choice and limits. It consumes no random state, and
{name}`Hex.Groebner.computeWith` returns the supplied random state unchanged.
Native, portable, uninterrupted and resumed runs are expected to return the
same candidate, and the conformance suite compares them. For certified
results agreement is a theorem: two accepted bases of the same generators in
the same order denote the same set of polynomials
({name}`HexGroebnerTheory.checkBasis_unique`), because the reduced basis is
unique. A run can
still end in exhaustion under one set of limits and succeed under larger
ones. The probabilistic
routes ({name}`Hex.Groebner.Sampled.computeWith` and the checked
{name}`Hex.Groebner.LasVegas.basisWith`) take an
explicit seed and return the advanced random state. Their probabilistic
candidates are accepted only through certification, so the correctness of a
checked result never depends on the seed or on a probability estimate.

# A prime-field example
%%%
tag := "hex-groebner-prime-example"
%%%

Over `𝔽₇` with variables `x > y` in graded reverse lexicographic order,
consider the ideal `(x² - y, xy - 1)`. The coefficient `6` stands for `-1`.
Candidate production returns three polynomials, the last being `y² - x`.

```lean
open Hex.Groebner

namespace HexGroebnerChapterExample

def field : PrimeField :=
  ⟨7, Hex.Nat.isPrimeTrial_isPrime (by decide), by decide⟩

def context : Context := ⟨field, 2, .grevlex⟩

def candidate? :
    Option (Array (List (List Nat × UInt64))) :=
  match computeWith context {} #[
      #[⟨#[2, 0], 1⟩, ⟨#[0, 1], 6⟩],
      #[⟨#[1, 1], 1⟩, ⟨#[0, 0], 6⟩]] with
  | .candidate c _ => some (c.polynomials.map fun f =>
      f.toList.map fun t =>
        (t.exponents.toList, t.coefficient))
  | _ => none

#guard candidate? == some #[
  [([2, 0], 1), ([0, 1], 6)],
  [([1, 1], 1), ([0, 0], 6)],
  [([0, 2], 1), ([1, 0], 6)]]

end HexGroebnerChapterExample
```

The checked route computes the same basis and constructs and checks its
certificate. Membership is then decided by division by the checked basis:
`y² - x` lies in the ideal, while `x` does not.

```lean
open Hex.Groebner

namespace HexGroebnerChapterExample

def generators : Array Certificate.Polynomial := #[
  [([2, 0], 1), ([0, 1], 6)], [([1, 1], 1), ([0, 0], 6)]]

def checked? : Option CheckedBasis :=
  match basisWith context {} generators with
  | .success basis _ => some basis.value
  | _ => none

#guard (checked?.map (·.polynomials)) == some #[
  [([2, 0], 1), ([0, 1], 6)],
  [([1, 1], 1), ([0, 0], 6)],
  [([1, 0], 6), ([0, 2], 1)]]

def classify (target : Certificate.Polynomial) : String :=
  match checked? with
  | none => "no basis"
  | some basis =>
    match memberWith basis {} target with
    | .member .. => "member"
    | .nonmember .. => "nonmember"
    | _ => "undecided"

#guard classify [([1, 0], 6), ([0, 2], 1)] == "member"
#guard classify [([1, 0], 1)] == "nonmember"

end HexGroebnerChapterExample
```

# An elimination example
%%%
tag := "hex-groebner-elimination-example"
%%%

A block order whose first block holds the variables to be eliminated computes
elimination ideals. By the elimination theorem, the basis polynomials free of
those variables form a Gröbner basis of the intersection of the ideal with
the subring in the remaining variables. `HexGroebnerTheory` proves the basis
and the membership below, but not the elimination theorem itself.

The parametrization `t ↦ (t², t³)` of the cusp over `𝔽₇` has graph ideal
`(x - t², y - t³)` in `𝔽₇[t, x, y]`. The order
`.block [(.grevlex, 1)] .grevlex` compares the exponent of `t` first, then
graded reverse lexicographic order on `x, y`. The reduced basis is
`t² - x, tx - y, ty - x², x³ - y²`, and its only element free of `t` is the
implicit equation `x³ - y²`.

```lean
open Hex.Groebner

namespace HexGroebnerChapterExample

def elimination : Context :=
  ⟨field, 3, .block [(.grevlex, 1)] .grevlex⟩

def cusp : Array Certificate.Polynomial := #[
  [([2, 0, 0], 6), ([0, 1, 0], 1)],
  [([3, 0, 0], 6), ([0, 0, 1], 1)]]

def eliminated? : Option (Array Certificate.Polynomial) :=
  match basisWith elimination {} cusp with
  | .success basis _ =>
    some (basis.value.polynomials.filter fun f =>
      f.all fun (e, _) => e[0]! == 0)
  | _ => none

#guard eliminated? ==
  some #[[([0, 3, 0], 1), ([0, 0, 2], 6)]]

end HexGroebnerChapterExample
```

The same basis, replayed from its literal certificate in the kernel, is
{name}`HexGroebnerTheory.EliminationExample.basis`, and
{name}`HexGroebnerTheory.EliminationExample.cusp_mem` states the membership of
`x³ - y²` with Mathlib polynomials.

# Why every final S-pair is checked
%%%
tag := "hex-groebner-missing-pair"
%%%

The generators `x² - y` and `xy - 1` above are already monic, sorted and
reduced with respect to each other. Their S-polynomial
`y·(x² - y) - x·(xy - 1) = x - y²` is a combination of the generators, as every
S-polynomial is. That fact resolves nothing. The checker accepts an S-pair
only through Buchberger's product or chain criterion, or through an exact
representation `Σ qₖ gₖ` of the S-polynomial in which every product `qₖ gₖ`
has leading monomial strictly below the LCM of the pair. A reduction to zero
by the proposed basis gives such a representation. Here the S-polynomial
does not reduce to zero: its remainder is `y² - x` up to sign.

If the two generators were accepted as a basis, division would give a wrong
answer. Dividing `y² - x` by them leaves the nonzero, irreducible remainder
`y² - x`, which would claim that `y² - x` is not in the ideal. It is in the
ideal, as the prime-field example shows.

```lean
open Hex.Groebner

namespace HexGroebnerChapterExample

def target : Certificate.Polynomial :=
  [([1, 0], 6), ([0, 2], 1)]

def naive? : Option Certificate.Polynomial :=
  match divideWith context {} generators target with
  | .success division _ => some division.value.remainder
  | _ => none

#guard naive? == some target

/-- Containment derivations for the two
generators, with no S-pair witness. -/
def incomplete : Certificate.Basis := {
  forward := ⟨[.generator 0, .generator 1], #[0, 1]⟩
  backward := ⟨[.generator 0, .generator 1], #[0, 1]⟩
  pairs := [] }

example : checkBasis context generators generators
    incomplete = false := by
  decide +kernel

example : checkNonmember context generators target
    ⟨generators, incomplete, ⟨#[[], []], target⟩⟩ =
      false := by
  decide +kernel

end HexGroebnerChapterExample
```

The checker rejects the incomplete certificate because the pair of the two
generators has no justification. Its leading monomials `x²` and `xy` are not
coprime, no third basis element exists for the chain criterion, and the
S-polynomial has no representation by the two generators with every product
below the LCM `x²y`. By Buchberger's criterion such a representation would
make the two generators a Gröbner basis. The theorem
{name}`HexGroebnerTheory.PolynomialExample.not_groebner` shows that they are
not one.

# Finite extension fields
%%%
tag := "hex-groebner-extension"
%%%

A field other than a prime field is given by an {name}`Hex.Groebner.Adapter`.
An adapter fixes an exact presentation: the characteristic, the degree, the
defining polynomial and the natural code of every element. Certificates store
these codes, and every checker is the prime-field checker run over the
adapter's code arithmetic. {name}`Hex.Groebner.Adapter.gfq` presents a
quotient field `𝔽_p[a]/(f)` of `HexGFqField` by the base-`p` digits of reduced
representatives, so the code of `a` is `p`.
{name}`Hex.Groebner.Adapter.binary?` admits a packed field
`𝔽₂[a]/(aⁿ + irr)` of `HexGF2` after the checked Rabin irreducibility test,
and codes are bit patterns. Two presentations of the same size are different
fields as far as certificates are concerned: the defining polynomial is part of
{name}`Hex.Groebner.Adapter.identity`.

These fields use a certified Buchberger engine with the product and chain
criteria rather than F4. Its certificates have the same sparse S-pair
witnesses as the prime-field route, and every success of
{name}`Hex.Groebner.Adapter.basisWith` has passed independent replay.

Over `𝔽₆₂₅ = 𝔽₅[a]/(a⁴ + 2)` with `x > y` in graded reverse lexicographic order,
take the ideal `(x² + a·y, a²·xy + 1)`. Its reduced basis adds `y² + 3a·x`, and
the second generator becomes monic: `1/a² = 2a²`, since `a⁴ = -2`.

```lean
open Hex.Groebner

namespace HexGroebnerChapterExtension

/-- `𝔽₅[a]/(a⁴ + 2)`, with its committed irreducibility certificate. -/
def F625 : Adapter :=
  Adapter.gfq Hex.GFqField.Example.modulus
    Hex.GFqField.Example.modulus_pos_degree
    Hex.GFqField.Example.prime_five
    Hex.GFqField.Example.modulus_irreducible

#guard F625.identity = (5, 4, [2, 0, 0, 0, 1], .extension)

-- The codes of `a` and `a²` are `5` and `25`.
def generators : Array Certificate.Polynomial := #[
  [([2, 0], 1), ([0, 1], 5)], [([1, 1], 25), ([0, 0], 1)]]

def checked? : Option (F625.Basis 2 .grevlex generators) :=
  match F625.basisWith 2 .grevlex {} generators with
  | .success basis _ => some basis
  | _ => none

-- `x² + a·y`, `x·y + 2a²` and `y² + 3a·x`.
#guard (checked?.map (·.polynomials)) == some #[
  [([2, 0], 1), ([0, 1], 5)],
  [([1, 1], 1), ([0, 0], 50)],
  [([1, 0], 15), ([0, 2], 1)]]

def classify (target : Certificate.Polynomial) : String :=
  match checked? with
  | none => "no basis"
  | some basis =>
    match F625.memberWith 2 .grevlex {} basis target with
    | .ok (.member ..) => "member"
    | .ok (.nonmember ..) => "nonmember"
    | .error _ => "undecided"

#guard classify [([1, 0], 15), ([0, 2], 1)] == "member"
#guard classify [([1, 0], 1)] == "nonmember"

end HexGroebnerChapterExtension
```

The same computation over the packed field `𝔽₂₅₆ = 𝔽₂[a]/(a⁸ + a⁴ + a³ + a + 1)`
uses carry-less arithmetic on bytes:

```lean
open Hex.Groebner

namespace HexGroebnerChapterExtension

def F256 : Option Adapter := Adapter.binary? 8 0x1B

#guard (F256.map (·.identity)) ==
  some (2, 8, [1, 1, 0, 1, 1, 0, 0, 0, 1], .binary)

-- `x² + a·y` and `a²·xy + 1`; the codes of `a` and `a²` are `2` and `4`.
def binaryBasis? : Option (Array Certificate.Polynomial) :=
  F256.bind fun F =>
    match F.basisWith 2 .grevlex {} #[
        [([2, 0], 1), ([0, 1], 2)], [([1, 1], 4), ([0, 0], 1)]] with
    | .success basis _ => some basis.polynomials
    | _ => none

#guard binaryBasis? == some #[
  [([2, 0], 1), ([0, 1], 2)],
  [([1, 1], 1), ([0, 0], 203)],
  [([1, 0], 232), ([0, 2], 1)]]

end HexGroebnerChapterExtension
```

{docstring HexGroebnerTheory.Adapter.basisWith_sound}

`HexGroebnerTheory.ExtensionExample` replays a literal certificate over
`𝔽₄ = 𝔽₂[a]/(a² + a + 1)` by `decide +kernel` and states the results for the
Mathlib field `GF2n 2 3`: the ideal `(x² + a·y, x·y + (a + 1))` has the reduced
basis `x² + a·y, x·y + (a + 1), y² + a·x`, the polynomial `y² + a·x` lies in it,
and `x` does not.

{docstring HexGroebnerTheory.ExtensionExample.reduced}

{docstring HexGroebnerTheory.ExtensionExample.x_not_mem}

# The Mathlib correspondence
%%%
tag := "hex-groebner-theory"
%%%

{docstring HexGroebnerTheory.IsReducedBasis}

{docstring HexGroebnerTheory.checkBasis_sound}

{docstring HexGroebnerTheory.basisWith_sound}

{docstring HexGroebnerTheory.checkMember_sound}

{docstring HexGroebnerTheory.checkNonmember_sound}

The theory examples state their results with Mathlib polynomials and ideals
over `ZMod 7`. Inside each proof, the polynomials are matched with literal
certificate data, the certificate is replayed by `decide +kernel`, and the
soundness theorem gives the Mathlib statement.

```lean
open MvPolynomial

example : (X 0 : MvPolynomial (Fin 2) (ZMod 7)) ∉
    Ideal.span {X 0 ^ 2 - X 1, X 0 * X 1 - 1} :=
  HexGroebnerTheory.PolynomialExample.x_not_mem

example : (X 1 ^ 2 - X 0 : MvPolynomial (Fin 2) (ZMod 7)) ∈
    Ideal.span {X 0 ^ 2 - X 1, X 0 * X 1 - 1} :=
  HexGroebnerTheory.PolynomialExample.y_sq_sub_x_mem

example :
    (X 1 ^ 3 - X 2 ^ 2 : MvPolynomial (Fin 3) (ZMod 7)) ∈
    Ideal.span {X 1 - X 0 ^ 2, X 2 - X 0 ^ 3} :=
  HexGroebnerTheory.EliminationExample.cusp_mem
```

{docstring HexGroebnerTheory.PolynomialExample.not_groebner}

The proof of {name}`HexGroebnerTheory.PolynomialExample.not_groebner` applies
the definition {name}`HexGroebnerTheory.IsGroebnerBasis` to the member
`y² - x` given by
{name}`HexGroebnerTheory.PolynomialExample.y_sq_sub_x_mem`. The leading
monomials are read off the literal certificate polynomials with
{name}`HexGroebnerTheory.Certificate.leading_degree`.
