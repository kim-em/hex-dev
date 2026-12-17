# hex-mv-hensel-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-mv-hensel-theory` states the multivariate Hensel lift from
[`hex-mv-hensel`](https://github.com/leanprover/hex-mv-hensel) in terms of
Mathlib's `MvPolynomial (Fin (n + 1)) ℤ`. It depends on
`hex-mv-hensel`, `hex-mv-poly-theory`, `hex-poly-theory`, and
`hex-poly-z-theory`. All executable computation stays in the Mathlib-free
package.

# Quickstart

```toml
[[require]]
name = "hex-mv-hensel-theory"
git = "https://github.com/leanprover/hex-mv-hensel-theory.git"
rev = "main"
```

```lean
import HexMvHenselTheory

open Hex

example {n : Nat} {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
    [IsMonomialOrder cmp] {cmp' : Mono n → Mono n → Ordering}
    [IsMonomialOrder cmp'] {inp : MvHensel.Input n cmp cmp'}
    {cert : MvHensel.Cert n cmp} (h : MvHensel.lift inp = .ok cert) :
    HexMvHenselTheory.IsLift inp (cert.factors.map HexMvPolyTheory.equiv) :=
  HexMvHenselTheory.lift_isLift h
```

# Functionality

- The evaluation ideal `evalIdeal` and the box ideal `boxIdeal`, with
  `quotientEvalIdealEquiv : MvPolynomial (Fin (n + 1)) ℤ ⧸ evalIdeal i a ≃+* ℤ[X]`
  and `evalIdeal_pow_le_boxIdeal`.
- `congrAt_iff` and `boxCongr_iff`: the executable congruences in shifted
  coordinates are membership in an ideal plus the modulus.
- `IsLift`, the Mathlib lift predicate, with `isLiftOf_iff`, `lift_unique'`,
  `lift_isLift`, `lift_eq`, `irreducible_of_image`, and
  `irreducible_of_image_irreducible'`.
- At least one correspondence lemma per public operation: `shift_eq`,
  `imageAt_eq`, `lcIn_eq`, `coeff_truncate`, `view_setLc`, `view_seed`,
  `view_seed_zero`, `solveUni_spec'`, `diophantine_spec'`, and
  `lift_isLift`. The solver contract also has `solveUni_degree'`,
  `solveUni_symCanonical'`, and `solveUni_unique'`, and the Mathlib-free
  `MvHensel.solveUni_length` gives one component per image when
  `witness.length = images.length`; the solver truncates to the shorter list.
- `boundsFactors_coeffBound`: `coeffBound` is a valid coefficient bound for
  every lift of a valid input, through the Kronecker substitution and the
  Mignotte bound. `boundsFactors_coeffBound_of_ne_zero` needs only a nonzero
  target.

# Verification

This package contains correspondence proofs and the one analytic estimate the
completeness theorem needs. Its statements transport the Mathlib-free results
through `HexMvPolyTheory.equiv` and `HexPolyZTheory.equiv`. The headline
theorem says that on a valid input every certificate `lift` returns is the
unique lift with bounded shifted coefficients, and that `lift` finds every
lift once the modulus exceeds twice `coeffBound`.

```lean
theorem lift_spec {inp : MvHensel.Input n cmp cmp'} (hv : MvHensel.valid inp = true) :
    (∀ cert, MvHensel.lift inp = .ok cert →
      IsLift inp (cert.factors.map e) ∧
      (∀ Fs, IsLift inp Fs → cert.factors.map e = Fs) ∧
      ∀ g ∈ cert.factors, ∀ u,
        (MvPoly.coeff u (MvHensel.shift inp.setup.main inp.setup.point g)).natAbs ≤
          MvHensel.coeffBound inp) ∧
    (2 * MvHensel.coeffBound inp < inp.setup.modulus →
      ∀ Fs, IsLift inp Fs → ∃ cert, MvHensel.lift inp = .ok cert ∧ cert.factors.map e = Fs)

theorem boundsFactors_coeffBound {inp : MvHensel.Input n cmp cmp'}
    (h : MvHensel.valid inp = true) :
    MvHensel.BoundsFactors inp (MvHensel.coeffBound inp)
```

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo, not in this published mirror. Contributions are welcome as pull
requests to the `SPEC/` directory: describe the behaviour you want and leave
the implementation to the maintainer.
