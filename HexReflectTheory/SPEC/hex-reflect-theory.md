# hex-reflect-theory (Mathlib translations for hex-reflect)

`hex-reflect-theory` is the theory companion to
[hex-reflect](../../HexReflect/SPEC/hex-reflect.md). It translates supported Mathlib carriers into
the provider and coefficient-interpretation records defined by
`Hex.Reflect`, and states the `MvPolynomial` form of the conversion theorem.
It contains no symbolic algorithm.

The implementation lives in `HexReflectTheory`.

## Dependencies

The companion depends on `hex-reflect`, `hex-mv-poly-theory`,
`hex-mod-arith-theory`, and Mathlib.
It obtains `hex-mv-poly` and `hex-basic` transitively. No matrix,
row-reduction, determinant, characteristic-polynomial, gcd, or factorization
library is an implementation dependency. The modular arithmetic dependency
also brings its precompiled native library and GMP linkage into consumers of
this companion.

## Module layout

The Lake library is `HexReflectTheory`, its namespace is
`HexReflectTheory`, and `HexReflectTheory.lean` is its umbrella. The
modules are `Carrier.lean` for carrier laws, `Residue.lean` for the residue
provider, `Correspondence.lean` for polynomial theorems, `Kernel.lean` and
`KernelResidue.lean` for the interpretation of hex-reflect's kernel replay,
and `Display.lean` for the display and closed-numeral normalization of side
conditions shared by the rank and determinantal-ideal frontends. It has no
benchmark executable. Its proof-probe root, `bench/HexReflectTheory/ProofProbe`
(`libraries.yml: proof_probes`, built by `HexReflectTheoryProofProbe`), runs the
proof-producing `closedNormNum` on representative closed numeral conditions and
checks each proof in the kernel. Its conformance module
`conformance/HexReflectTheory/Conformance.lean` covers the display operations;
the residue provider is exercised through reflection in hex-reflect's
conformance.

## Carrier translations

A carrier translation records the exact Mathlib carrier and exact algebraic
instances, its executable coefficient representation when one is needed, the
interpretation map, and proofs that the operations used by reflection commute
with interpretation. Registrations are keyed by those expressions, not by a
type name.

The initial file set contains only translations needed by the first Mathlib
frontends. Adding a carrier does not add syntax to `Lean.Meta.Sym.Arith` and
does not alter atom allocation. Unsupported operations in a supported carrier
remain atoms.

Importing this companion does not open the `HexMvPolyTheory` scope globally.
A frontend re-synthesizes and canonicalizes its requested structures in its
actual scope. Open- and closed-scope Grind instances are distinct exact
instance identities; a registration may support both explicitly, but provider
lookup and caches never identify them solely from the carrier type.

## Positive-characteristic coefficients

`residueCoeffProvider p` supplies `Hex.ZMod64 p` coefficients when the
classified carrier reports positive characteristic `p`, `p` is prime,
`p < 2^31`, and the target has compatible Mathlib `CommRing F`, `IsDomain F`, and
`CharP F p` evidence. The registration has priority 5, above the universal integer
provider. Unknown characteristic and characteristic zero retain integer
coefficients. Mathlib's `Algebra.CharP.Basic`, imported transitively here,
provides a global bridge from `CharP` to Grind characteristic evidence for
cancellative semirings. Recognition is therefore automatic when instance
search finds that evidence. `isCharP_of_charP` remains a theorem for callers
that need to supply an exact instance explicitly. A concrete `ZMod p` field
requires Mathlib's usual `Fact (Nat.Prime p)` instance; the provider does not
install target domain or field instances. Polynomial rings
`MvPolynomial σ (ZMod p)` and `Polynomial (ZMod p)` are accepted with
the usual prime-modulus instance: Mathlib supplies their domain and
characteristic evidence, and recognition survives canonicalization.
Fields remain supported as domains. After the prime and word checks, carriers
without a Mathlib `CommRing` instance remain outside this provider and retain
the integer fallback, including Hex's executable fields with only Grind
instances in scope.

A recognized positive characteristic that is composite (or one) declines
with a prime-characteristic diagnostic. Moduli `p ≥ 2^31` decline with the
word-bound diagnostic before primality testing. For recognized Mathlib rings,
missing domain or characteristic evidence and incompatible interpretation
operations decline with their reason. In particular, prime-characteristic rings with
zero divisors, or carriers whose domain evidence cannot be synthesized,
decline with `residue coefficients require Mathlib IsDomain evidence`. These
declines stop fallback to the integer provider. For concrete `ZMod p`
carriers, provide Mathlib's usual `Fact (Nat.Prime p)` instance to supply the
domain evidence.

The executable carrier uses `Hex.ZMod64.Bounds p` and
`Hex.ZMod64.PrimeModulus p`; the latter supports downstream `LawfulGcdOps`
without adding a gcd-library dependency here. The provider's `auxInstances`
contains quoted bounds, primality, and the scoped Mathlib ring instance for
consumers to introduce locally. Every auxiliary instance is type-checked by
provider validation. Consumers still synthesize or check their required
capability at the actual coefficient type: generic auxiliary evidence does
not itself certify a particular downstream capability. Its interpretation is
`residueHom p F`, the composite of `HexModArithTheory.ZMod64.equiv` with
`ZMod.castHom`. `residueHom_injective` proves injectivity into every ring
of the same characteristic, in particular arbitrary field extensions of
`ZMod p` and polynomial rings over them. `residueHom_apply` evaluates it as
the integer cast of the canonical representative, `((a.toNat : Int) : F)`.
`residueHom_mvPolynomial` and
`residueHom_polynomial` prove the factorisations through the constant maps:

```lean
residueHom p (MvPolynomial σ D) = MvPolynomial.C.comp (residueHom p D)
residueHom p (Polynomial D) = Polynomial.C.comp (residueHom p D)
```

These hold for any `[CommRing D] [CharP D p]` and supported modulus bounds;
no domain assumption is needed for the homomorphisms or their injectivity.
They let generic-rank consumers identify the coefficient interpretation with
constant polynomials over the base domain. The general `residueHom_comp`
lemma states compatibility with any ring homomorphism between rings of the
same characteristic. `residueCoeffLaws` follows from `coeffLaws_ofRingHom`.
`CoeffLaws.changeRing` transfers those laws to the classified exact Grind
ring after checking definitional equality of its integer cast, zero, and
addition with the Mathlib operations. Other structure fields need not be
definitionally identical. The quoted coefficient operations are the named
executable `ZMod64` instances, independent of the caller's instance scope.
`residuePrime` deduces primality evidence from the domain's nonzero
characteristic after this compatibility check succeeds. The runtime
recognizer uses the existing bounded trial-division test, but the kernel
does not replay that search to validate the auxiliary prime certificate. In particular, canonicalization can unfold
`ZMod p` to `Fin p`; the provider also tries the Mathlib `ZMod p` ring
when its type is definitionally equal to the classified carrier, even if the
canonical carrier has a Mathlib ring instance but lacks domain or characteristic
evidence. It never
accepts evidence from the type name alone.

The Mathlib `CommRing (Hex.ZMod64 p)` instance lives in
`HexModArithTheory.Ring`, in scope `HexModArithTheory.ZMod64`, which the
provider opens. It transports laws along the existing equivalence while
retaining executable zero, one, addition, subtraction, negation,
multiplication, powers, casts, and scalar multiplication. Division and
decidable equality are unchanged. The instance is scoped because the Mathlib
Grind reduct has different numeral instance expressions from the executable
ring. The
[determinant transport audit](../../HexDetTheory/SPEC/hex-det-theory.md#outstanding-arm-and-carrier-obligations)
requires compatibility with executable operations; a scoped instance keeps
the existing explicit structure-selection discipline of those transports. Consumers open this scope when using the
Mathlib coefficient homomorphism.

## `MvPolynomial` correspondence

For a coefficient type `C`, `HexMvPolyTheory.equiv` already has type

```lean
Hex.MvPoly n C cmp ≃+* MvPolynomial (Fin n) C
```

under `[CommSemiring C] [DecidableEq C]`, `Std.TransCmp cmp`, and
`Std.LawfulEqCmp cmp`; `HexMvPolyTheory.algEquiv` supplies the corresponding
algebra equivalence. This companion reuses those declarations. It does not
define a second conversion between the polynomial types.

For a sealed reflection environment, the companion proves that applying
`HexMvPolyTheory.equiv` to the converted `Hex.MvPoly` gives the
`MvPolynomial` whose coefficients and `Fin n` variables are the translated
reflected coefficients and atoms. If the source carrier is `R`, its provider
supplies a coefficient homomorphism `C →+* R`. Evaluation uses
`MvPolynomial.eval₂` (or `eval₂Hom`) with that homomorphism and the atom
valuation. The corresponding executable statement uses
`HexMvPolyTheory.eval₂MathlibHom` and
`HexMvPolyTheory.eval₂MathlibHom_apply`. `MvPolynomial.aeval` is used only in
the special case where an `Algebra C R` supplies the coefficient map.

The proof is a composition of:

1. the Mathlib-free conversion soundness theorem from `hex-reflect`;
2. `HexMvPolyTheory.equiv_apply` or `algEquiv_apply`;
3. `HexMvPolyTheory.eval₂_toMvPolynomial`, or the existing algebra-evaluation
   correspondence when an `Algebra C R` is part of the provider.

It does not reify the source expression again and does not use Mathlib's
`ring` tactic to certify each converted input.

A sealed reflection environment denotes in the provider's exact classified
Grind ring `r`. The provider's `CoeffLaws` transfer needs `r` to agree with
Mathlib's structure only on integer cast, zero and addition. `eval₂_equiv_classified` and its characteristic-aware form
`eval₂_equiv_classifiedC` state the correspondence for that ring: given the
provider's `CoeffLaws` at `r` and agreement of `r` with Mathlib's zero, one,
addition and multiplication, `MvPolynomial.eval₂ f` of the transported
conversion equals the denotation under `r`. `eval₂_congr` supplies the bridge:
`Hex.MvPoly.eval₂` reads only those four operations, with powers by repeated
squaring. The Mathlib-instance theorems are the special case `r` = Mathlib's
Grind structure.

## Kernel replay

hex-reflect's `Hex.Reflect.Kernel.ringList k e` and
`Hex.Reflect.Kernel.ringListMod p k e` replay a reflected expression as
canonical term lists, by structural recursion only. `Kernel.eval_ringList`
proves that the list's `denote` evaluates, under
`eval₂MathlibHom (Int.castRingHom F) (ctxValuation ctx k)`, to `e.denote ctx`
whenever `varBound e ≤ k`. `Kernel.eval_ringListMod` proves that the residue
denotation `denoteMod p (ringListMod p k e)` evaluates to `e.denote ctx` through
`residueHom p F`, for `[Hex.ZMod64.Bounds p]`, a commutative ring `F` with
`[CharP F p]`, `1 < p` and `varBound e ≤ k`. `Kernel.eval_checked` and
`Kernel.eval_checkedMod` transfer these, under the same hypotheses including
`varBound e ≤ k`, to any list `a` with
`Hex.MvPoly.Kernel.beq (ringList k e) a = true` (respectively `ringListMod p k e`),
so a certificate's only computational premise is structural list equality.

## Side-condition display

`displayPolynomial` rewrites the evaluation of a quoted polynomial into
source syntax over the original atoms with a fixed base rewrite set, extended
by caller-supplied definitions to unfold, showing residue coefficients by
their signed representatives (`residue_signed`). It uses no local hypothesis
and changes no denominator. `closedNormNum` attempts a condition that mentions
no source value variable and no metavariable; type parameters and instance
parameters, the registered local instances, do not make a condition symbolic.
A value of class type that is not a local instance is a source value. It tries `one_ne_zero` for `1 ≠ 0` and
otherwise `norm_num`, equalities included, and returns no proof when the
condition is not closed or `norm_num` does not prove it.

## Non-goals

This library does not implement determinant, rank, characteristic polynomial,
normalization, gcd, factorization, or provider search. It does not own matrix
literal parsing or tactic syntax. Those operations live in their respective
consumer libraries and depend on this companion only when their source and
result statements use Mathlib types.

It also does not move `HexMvPolyTheory.equiv`, duplicate its proofs, or make
the Mathlib-free `hex-reflect` library depend on Mathlib.

## Verification requirements

`conformance/HexReflect/ResidueConformance.lean` checks the matrix
`!![x ^ 3 - x]` over `ZMod 3`: the quoted residue polynomial is `X₀³ − X₀`,
and its interpretation equals the matrix entry by a kernel-checked proof.
The residue provider also works with the coefficient-ring scope closed.
It also checks an abstract characteristic-three field, downstream instance
synthesis from the provider's auxiliary evidence at modulus five, and the
decline and integer-fallback paths. Polynomial-ring tests reify
`!![X ^ 3 - X, 3 * X + 1]` over `MvPolynomial (Fin 1) (ZMod 3)` and
`!![X, X, 0; X, 0, X; 0, X, X]` over `Polynomial (ZMod 2)`. They check
all quoted entries, their interpretation equations, the injectivity of the
provider's actual interpretation and its constant-polynomial factorisation,
and downstream instance synthesis. The
characteristic-two test also reifies `−(X³ + X³)` and kernel-checks that the
quoted residue polynomial is zero. Prime-characteristic rings lacking domain evidence,
including a product ring with zero divisors, decline with a diagnostic.
Additional tests cover the `Fin`/`ZMod` retry with a Mathlib ring already in
scope and integer fallback for a Grind-only `ZMod64` carrier.
Existing Mathlib-free reflection conformance remains unchanged.

`conformance/HexReflectTheory/Conformance.lean` checks `displayPolynomial`
on integer and residue term lists through a caller denotation passed as a
definition to unfold: the display is source syntax over the atoms, the
equation is kernel-checked, residue coefficients appear as signed
representatives on both sides of `p < 2c` and at `p = 2c`, including natural
residues read through `toResidues` as the frontends quote them, a local hypothesis
leaves the display unchanged, and omitting the caller's definition leaves its
denotation folded. It checks that `closedNormNum` proves closed numeral
conditions, equalities included, with type and instance parameters, uses
`one_ne_zero` exactly for `1 ≠ 0` when `NeZero (1 : F)` is available, and returns no proof for a metavariable
(left unassigned), a source value variable (even in a condition definitionally
equal to `1 ≠ 0`, and also when its type is a class but it is not a local
instance), a false condition, or `2 ≠ 0` in an abstract field without
`CharZero`. The module is listed in the `HexConformance` globs, so CI's
conformance step elaborates it.

- Every carrier registration includes the exact instance expressions in its
  lookup identity.
- Open- and closed-`HexMvPolyTheory`-scope instances cannot share a cache
  entry; both are accepted only when separately supported.
- The `MvPolynomial` theorem follows from the existing equivalence and the
  Mathlib-free soundness theorem.
- No source parser, computational algebra algorithm, or `native_decide` use is
  added.
- The import graph contains only `hex-reflect`, `hex-mv-poly-theory`,
  `hex-mod-arith-theory`, their transitive dependencies, and Mathlib.
