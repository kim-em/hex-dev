# hex-coverings-theory

Soundness of the certificates of [hex-coverings](../../HexCoverings/SPEC/hex-coverings.md),
and the `nra` tactic that replays them. The mathematical argument (the Tau
Ceti delineability theorem, the Hex-local glue, cells, coverings and the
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
hypothesis is that the checker accepts the supplied formula and certificate.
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
```

`checkModel_sound` (`Model.lean`) evaluates every atom at an exact literal
sample and needs no projection. `checkRefutation_sound` (`Cover.lean`) covers
the full Collins projection format `Cert`. `Covering.checkRefutation_sound`
(`CoveringSound.lean`) covers the covering-characterization format.

The `_qf` and `_not` corollaries restate these for a shared formula
`φ : QF n` through `QF.kernel_correct`. A model of `φ` proves `∃ ρ, φ.toProp ρ`
(`checkModel_sound_qf`). A refutation of `¬ φ` proves `φ.toProp ρ` for every
`ρ` (`checkRefutation_sound_not`, `Covering.checkRefutation_sound_not`).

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
routing. `TacticTests.lean` holds its examples.

## Deferred

The following are designed in hex-coverings and absent from Lean, together
with their executable counterparts. They are tracked by #11383.

- `checkCell_sound : checkCell atoms c = true → ∀ ρ, clauseSem atoms c.clause ρ`,
  for the single-cell explanation `CellCert`, together with the soundness of
  an LRAT refutation over cell clauses. Refutations go through covering
  trees until then.
- `export_sound`: accepted export denotes the search tuple. The final
  theorems check literal data and do not use it.
