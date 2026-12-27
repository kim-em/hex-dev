# hex-coverings-theory

Soundness of the certificates of [hex-coverings](../../HexCoverings/SPEC/hex-coverings.md),
and the `nra` tactic that replays them. The mathematical argument (the Tau
Ceti lifting theorems, the Hex-local glue, cells, coverings and the
covering characterization) is in that SPEC. This file fixes the theorem
surface. `HexCoveringsTheory` owns no search, export or runtime checker.

## Dependencies

`HexCoverings`, `HexRealFormulaTheory`, `HexMvPolyTheory`,
`HexRealRootsTheory` and `HexResultantTheory`, plus Mathlib and Tau Ceti.
Emitted theorems may depend only on `propext`, `Classical.choice` and
`Quot.sound`. No `native_decide`, `Lean.ofReduceBool`, new axiom or trusted
extern is allowed.

## Checker soundness

Each theorem is named after the checker it proves sound. Its only
hypothesis is that the checker accepts the supplied formula and certificate;
the operator-generic `Covering.checkRefutationWith_sound` also takes
`Lifting op Inv` for its operator.
The formula is a kernel body `φ : Kernel.Body` of arity `n`. Namespace
`HexCoveringsTheory`.

```lean
theorem checkModel_sound {n : Nat} {φ : Kernel.Body} {cert : ModelCert}
    (h : checkModel n φ cert = true) : ∃ ρ : Fin n → ℝ, φ.toProp ρ

theorem checkRefutation_sound {n : ℕ} {φ : Kernel.Body} {cert : Cert.RefutationCert}
    (h : Cert.checkRefutation n φ cert = true) : ¬ ∃ ρ : Fin n → ℝ, φ.toProp ρ

theorem Covering.checkRefutation_sound {n : ℕ} {φ : Kernel.Body}
    {cert : Covering.RefutationCert}
    (h : Covering.checkRefutation n φ cert = true) : ¬ ∃ ρ : Fin n → ℝ, φ.toProp ρ

theorem Covering.checkRefutationWith_sound {n : ℕ} {φ : Kernel.Body} {op : Operator}
    {Inv : Cert.Path → ℕ → Prop} (hL : Lifting op Inv) {cert : RefutationCert}
    (h : checkRefutationWith op n φ cert = true) : ¬ ∃ ρ : Fin n → ℝ, φ.toProp ρ

theorem Covering.checkRefutationMc_sound {n : ℕ} {φ : Kernel.Body} {cert : RefutationCert}
    (h : checkRefutationWith .mcCallum n φ cert = true) : ¬ ∃ ρ : Fin n → ℝ, φ.toProp ρ
```

`checkModel_sound` (`Model.lean`) evaluates every atom at an exact literal
sample and needs no projection. `checkRefutation_sound` (`Cover.lean`) covers
the full Collins projection format `Cert`. `Covering.checkRefutation_sound`
(`CoveringSound.lean`) covers the covering-characterization format under
Collins' operator. It is the instance `lifting_collins` of the
operator-generic `Covering.checkRefutationWith_sound`, in which `Inv` is a path
invariant and `Lifting op Inv` proves that it lifts through the coverings
checked with `op`. `Covering.checkRefutationMc_sound` (`CoveringMcCallum.lean`) is the
instance for McCallum's operator, with the invariant `McGood`
(`lifting_mcCallum`).

The `_qf` and `_not` corollaries restate these for a shared formula
`φ : QF n` through `QF.kernel_correct`. A model of `φ` proves `∃ ρ, φ.toProp ρ`
(`checkModel_sound_qf`). A refutation of `¬ φ` proves `φ.toProp ρ` for every
`ρ` (`checkRefutation_sound_not`, `Covering.checkRefutation_sound_not`, and
`Covering.checkRefutationWith_sound_not` for either operator).

The `nra` tactic applies `Covering.checkRefutationWith_sound_not` to a
refutation under the operator its export reports, and `checkModel_sound_qf`
to a model:

```lean
theorem Covering.checkRefutationWith_sound_not {op : Operator} {n : ℕ} {φ : QF n}
    {cert : RefutationCert}
    (h : checkRefutationWith op n (QF.not φ).kernelBody cert = true) (ρ : Fin n → ℝ) :
    φ.toProp ρ

theorem checkModel_sound_qf {n : Nat} {φ : QF n} {cert : ModelCert}
    (h : checkModel n φ.kernelBody cert = true) : ∃ ρ : Fin n → ℝ, φ.toProp ρ
```

`Hex.Coverings.Chain.check_sound` (`Chain.lean`) states that an accepted
subresultant-chain certificate returns a kernel polynomial that denotes the
resultant `Poly.psc v w v.natDegree w.natDegree 0`. `ResCerts.lean` shows that the chain certificates
of McCallum's and Lazard's projections do not change what is checked.

Three total helpers of the soundness proof have fallback values, each
`unreachable-by-pipeline-invariant` (design principle 8):

- `bound` (`CoveringCell.lean`), the indexed root of a member over a base
  point, is `0` when there is no such root. The section sign-invariance
  proof reads it with the indexed-root fact of `chain_bound`
  (`CoveringSound.lean`), which holds at every base point for each chain
  point of an accepted certificate, and McCallum's `bound_eq_root` applies
  `bound_eq` at a root that delineation supplies.
- `chainBound` (`CoveringSound.lean`) is the zero function past the end of
  the chain. `resolve_section` and `resolve_sector` supply the index bounds
  under which the cell bounds read it, and there `chainBound_eq` reduces it
  to `bound`.
- `bx` (`Children.lean`) reads a missing coordinate as `0`. `PtOK` supplies
  `k ≤ y.length`, under which `ofFn_bx` reduces the read to the prefix,
  `List.ofFn (bx k y) = y.take k`.

Root counts at a point are checked by `Fact.checkAt`: over `ℤ` (`Fact.checkQ`) when that
check accepts, which needs the fact's stored coordinate numerators to be constant
polynomials, and otherwise,
including when the coordinates are constant but the `ℤ` check declines, by `Fact.check`.
Both are sound,
with the same conclusion (`RootCount.lean`, `RationalCount.lean`):

```lean
theorem Fact.check_sound {s : LiteralSample} {I : DyadicInterval}
    (hI : s.interval? = some I) {θ : ℝ} (hθ : rootsOf s I = {θ}) (hcs : ∀ c ∈ s.coords, 0 < c.2)
    {j : ℕ} {f : KPoly} {fact : Fact} {c : Count} (h : fact.check s j f = some c)
    (q : ℝ[X]) (hq : ∀ t, q.eval t =
      Kernel.evalPoly ((samplePoint s.coords θ).take (j - 1) ++ [t]) f) :
    ∃ b, (samplePoint s.coords θ)[j - 1]? = some b ∧ (c.zero = true ↔ q = 0) ∧
      (q ≠ 0 → c.total = q.roots.toFinset.card ∧
        c.below = (q.roots.toFinset.filter (· < b)).card ∧ (c.isRoot = true ↔ q.IsRoot b))

theorem Fact.checkQ_sound {coords : List (ZPoly × ℕ)} (hcs : ∀ c ∈ coords, 0 < c.2) (θ : ℝ)
    {j : ℕ} {f : KPoly} {fact : Fact} {c : Count} (h : fact.checkQ coords j f = some c)
    (q : ℝ[X]) (hq : ∀ t, q.eval t =
      Kernel.evalPoly ((samplePoint coords θ).take (j - 1) ++ [t]) f) :
    ∃ b, (samplePoint coords θ)[j - 1]? = some b ∧ (c.zero = true ↔ q = 0) ∧
      (q ≠ 0 → c.total = q.roots.toFinset.card ∧
        c.below = (q.roots.toFinset.filter (· < b)).card ∧ (c.isRoot = true ↔ q.IsRoot b))
```

`Fact.checkQ_sound` holds at every `θ`, since the coordinates it reads do not depend on `θ`.
Both proofs read the counts off the sign variations of a signed remainder sequence by one
lemma, `count_of_variations`. `Fact.checkAt_sound`, with the hypotheses of
`Fact.check_sound`, gives `Point.counts_sound` (`Refute.lean`).

The per-level results that the CAD soundness proof reuses are public and
in the `HexCoveringsTheory` namespace. They are `PathGood`, `projection_signInvariant`,
`PathGood.snoc`, `child_valid`, `child_good`, `child_nonempty` and
`exists_assigned` (`Cover.lean`), and McCallum's lifting (`McSpec`,
`McGood`, `McCallum.lean`).

## Tactic

`nra` (`Tactic.lean`) proves a quantifier-free goal under a block of
universal or a block of existential real binders. It quotes a certificate
that the compiled checker has accepted and closes the goal by kernel
evaluation of the checker composed with the theorems above and the reifier's
equivalence. Options and the entry point `Hex.Coverings.Tactic.nra goal
budget` are specified in hex-coverings § Formula language and tactic
routing. Its examples are in the conformance module
`conformance/HexCoveringsTheory/Conformance.lean`.

The kernel checks the certificate (`kernelCheck`) in a task of its own, so its
work is not charged against the heartbeats of the calling attempt, such as an
`rcf` attempt. The kernel stops the check by its own count against the
`maxHeartbeats` option, which is not the heartbeat counter of the attempt or
of the thread that runs the check. The check can cost far more than the
search. On three measured goals of five, six and ten variables, a quartic bound
under box hypotheses and two inequalities involving reciprocals after
purification, the search and export took 1.4 to 4.4 s and the kernel check 68
to 186 s, at a peak resident set size of 16 to 29 GiB. The Laplace estimate
(hex-coverings § Kernel replay: candidate encodings to benchmark) did not
predict this cost: their certificates had estimates of 0 to 2625 units, with at
most two determinants of size 3 or more. These figures are for root counts checked at the
literal sample (`Fact.check`); at rational coordinates `Point.counts` checks them over `ℤ`
(`Fact.checkQ`), which they do not reflect.

## Deferred

The following theorems are designed in hex-coverings and absent from Lean.
They are tracked by #11383. The certificate type `CellCert`, its checker
`checkCell` and the clause semantics `clauseSem` that `checkCell_sound` is
stated over are absent too; the function `export_sound` is stated over,
`Hex.Coverings.exportSample`, exists.

- `checkCell_sound : checkCell atoms c = true → ∀ ρ, clauseSem atoms c.clause ρ`,
  for the single-cell explanation `CellCert`, together with the soundness of
  an LRAT refutation over cell clauses. Refutations go through covering
  trees until then.
- `export_sound`: `exportSample s degree fuel = .ok t →
  t.check = true ∧ ∃ (I : DyadicInterval) (θ : ℝ), t.interval? = some I ∧
  rootsOf t I = {θ} ∧ samplePoint t.coords θ = s.toList.map RealAlgebraicNumber.toReal`.
  `RealAlgebraicNumber.toReal` is in `HexRealAlgebraicTheory`, which is not
  among the dependencies above; stating the theorem adds it. The final
  theorems check literal data and do not use it.
