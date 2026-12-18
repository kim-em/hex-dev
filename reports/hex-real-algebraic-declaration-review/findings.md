# Real algebraic Phase 6 findings

Source commit `d93071d21`. [Phase 6 criteria](../../PLAN/Phase6.md)

## Required

### 1. Checked construction and root selection

**Resolved.** The scalar constructor has a simp projection law. The polynomial checked constructor has a success iff identifying the returned normalized polynomial by its ambient projection. The root selector has an option-map equation that attaches the input multiplicity. Both selector proofs rewrite with that equation and the scalar checked-constructor laws. [Scalar constructor](../../HexRealAlgebraic/Basic.lean#L35) · [Polynomial constructor](../../HexRealAlgebraic/Roots.lean#L60) · [Selector equation](../../HexRealAlgebraic/Roots.lean#L125) · [Soundness and completeness](../../HexRealAlgebraicTheory/Roots.lean#L36)

### 2. Floor endpoint formulas

**Resolved.** `floorLowerOf` and `floorUpperOf` share the formulas for the real endpoint floors between execution and proof. The nonrational branch computes one precision-two ball for both candidates, with exact comparison only if the candidates differ. The rational branch uses rational floor. `floor_bounds` rewrites with the core `floor_of_toRat?_none` equation. [Endpoints](../../HexRealAlgebraic/Order.lean#L111) · [Floor and branch law](../../HexRealAlgebraic/Order.lean#L127) · [Floor proof](../../HexRealAlgebraicTheory/Rounding.lean#L66)

### 3. Root-set constructor documentation

**Resolved.** `.finite` packages an arbitrary array of entries with positive multiplicities. `finite?` returns those entries or `none` for `.all`. Strict increase and distinctness apply to the finite output of `roots`, as shown by `roots_sorted`. [Root-set constructors and projection](../../HexRealAlgebraic/Roots.lean#L90) · [Output order theorem](../../HexRealAlgebraicTheory/Roots.lean#L135)

### 4. Proof boundary documentation

**Resolved.** The docstrings describe the executable data in `instLinearOrder`, positivity of the linear denominator, both Horner transport invariants, and the distinctness hypothesis that makes the first multiplicity match the intended entry. [Order instance](../../HexRealAlgebraicTheory/Order.lean#L55) · [Denominator](../../HexRealAlgebraic/Order.lean#L73) · [Horner transport](../../HexRealAlgebraicTheory/Polynomial.lean#L27) · [Array-input Horner transport](../../HexRealAlgebraicTheory/Polynomial.lean#L58) · [Multiplicity lookup](../../HexRealAlgebraicTheory/Roots.lean#L141)

### 5. Shared SPEC and dependency pins

**Resolved.** The SPEC uses executable `sqrt` and `sqrt_sq` for nonnegative-square closure and the polynomial root driver for odd-degree root existence, as in the proofs. It identifies `lean-toolchain` and `lake-manifest.json` as the sources for the pins. [Square closure and odd degree](../../SPEC/Libraries/hex-real-algebraic.md#L365) · [Proofs](../../HexRealAlgebraicTheory/RealClosed.lean#L18) · [Lean pin reference](../../SPEC/Libraries/hex-real-algebraic.md#L160) · [Mathlib pin reference](../../SPEC/Libraries/hex-real-algebraic.md#L356) · [Toolchain](../../lean-toolchain#L1) · [Mathlib revision](../../lake-manifest.json#L8)

### 6. Lint and correctness evidence

See [HexRankTheory/LintTests.lean](../../HexRankTheory/LintTests.lean#L26) in [HexRankTests](../../lakefile.lean#L1384) and [HexRealAlgebraicTheory/LintTests.lean](../../HexRealAlgebraicTheory/LintTests.lean#L24) in [HexRealAlgebraicTheoryTests](../../lakefile.lean#L827).

### 7. Performance evidence

See the [Real Algebraic Phase 6 comparison](../bench-results/hex-real-algebraic-phase6-comparison/#post-fix-comparison), whose post-fix comparison (baseline `db8fb8ade`, candidate `c6ba99ee7`) and its [head check](../bench-results/hex-real-algebraic-phase6-comparison/#head-check) against `d93071d21` are the ones recorded for Phase 6, and the [Rank Phase 6 comparison](../bench-results/hex-rank-phase6-comparison/).

## Optional

- **Simplify notation-to-implementation projection proofs.** The six
  `*_toAlgebraic` arithmetic proofs name the notation-instance expansion
  in `dsimp only`. Use a single `change` to the native operation's
  `Internal.pack` expression and apply `pack_val` with the closure law.
  [HexRealAlgebraicTheory/Basic.lean:142](../../HexRealAlgebraicTheory/Basic.lean#L142)

- **Narrow the interpretation module's imports.** The ambient
  algebraic-root correctness results are used by the real-root proofs.
  Check moving the direct `HexNumberFieldTheory.AlgebraicRoots` import
  from `Polynomial` to `Roots`, including any intentional re-export
  consumers. Similarly, the scalar field-sign wrapper appears to need
  the carrier from `Basic` and the real-sign algorithm, with no use of
  the real order layer. Verify the narrower import before changing it.
  [HexRealAlgebraicTheory/Polynomial.lean:11](../../HexRealAlgebraicTheory/Polynomial.lean#L11)
  [HexRealAlgebraicTheory/Roots.lean:79](../../HexRealAlgebraicTheory/Roots.lean#L79)
  [HexRealAlgebraic/FieldSign.lean:7](../../HexRealAlgebraic/FieldSign.lean#L7)

- **Reuse reality of coordinates in fixed-field sign correspondence.**
  Keep the current explicit-witness theorem and add a corollary supplying
  the witness from `QAdjoin.value_real` and
  `PolyQuot.toAlgebraicNumber_toComplex`. The ambient sign correspondence
  already derives reality in this way.
  [HexRealAlgebraicTheory/FieldSign.lean:22](../../HexRealAlgebraicTheory/FieldSign.lean#L22)
  [HexNumberFieldTheory/RealSign.lean:128](../../HexNumberFieldTheory/RealSign.lean#L128)

- **Expose the bundled maps on application.** Add simp application lemmas
  for `toRealHom`, `toRealOrderEmbedding`, `ofRealHom` and
  `ofRealOrder` so generic map proofs can reach the corresponding
  interpretation or inclusion without unfolding the bundled structures.
  [HexRealAlgebraicTheory/Order.lean:83](../../HexRealAlgebraicTheory/Order.lean#L83)
  [HexRealAlgebraicTheory/Complex.lean:188](../../HexRealAlgebraicTheory/Complex.lean#L188)

- **Expose the nonzero constant case directly.** The headline's
  universal-case iff and completeness imply that a nonzero constant yields
  `.finite #[]`. An explicit result would let callers use that SPEC
  convention without ruling out an entry by contradiction.
  [SPEC/Libraries/hex-real-algebraic.md:264](../../SPEC/Libraries/hex-real-algebraic.md#L264)
  [HexRealAlgebraicTheory/Roots.lean:188](../../HexRealAlgebraicTheory/Roots.lean#L188)

## Existing choices to retain

The protected `ext_iff` gives structural equality by projection alongside
the registered `ext`. The natural and integer scalar correspondence theorems
remain explicit because Mathlib first simplifies those scalar actions to
multiplication. Simplification of projection, power and coordinate laws
already has targeted rules. The law-package dictionaries supply `grind`
with the field and order laws, and the examples exercise those dictionaries.
[HexRealAlgebraic/Basic.lean:65](../../HexRealAlgebraic/Basic.lean#L65)
[HexRealAlgebraicTheory/Basic.lean:291](../../HexRealAlgebraicTheory/Basic.lean#L291)
[HexRealAlgebraic/Laws.lean:231](../../HexRealAlgebraic/Laws.lean#L231)

The headline covers the implemented root result, including the zero and
multiplicity cases. The comparison, constructors, representation and scalar
contracts have their own statements. The source contains a compiler
substitution proof for the real-root implementation and formation proofs for
the ordered field and real-closedness. The forward comparison strategies are
outside the implemented SPEC surface.
[HexRealAlgebraicTheory/Roots.lean:188](../../HexRealAlgebraicTheory/Roots.lean#L188)
[HexRealAlgebraicTheory/SPEC/hex-real-algebraic-theory.md:33](../../HexRealAlgebraicTheory/SPEC/hex-real-algebraic-theory.md#L33)
