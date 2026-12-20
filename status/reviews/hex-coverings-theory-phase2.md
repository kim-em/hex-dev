# Phase-2 review: HexCoveringsTheory

- Source sha: 9486e4a75 (kim-em/hex-dev origin/main)
- Reviewer: independent reviewer agent (Opus; not the scaffolding author)
- Scope: `HexCoveringsTheory/*.lean` (12,640 lines incl. umbrella), SPEC
  `HexCoveringsTheory/SPEC/hex-coverings-theory.md`, mathematical argument in
  `HexCoverings/SPEC/hex-coverings.md`. Read-only review, nothing built locally;
  `#guard_msgs` outputs in the sources are taken as the evidence of what they print.

**Verdict: no blockers.** The headline theorems are faithful, no forbidden constructs reach
any proof term, every SPEC-listed name exists, and there are no data-level placeholders. All
flags below are minor. They are mostly about where things live (namespaces, SPEC coverage
of what is actually on the theorem surface) and some small cleanup.

---

## 1. Headline theorem statements

| Theorem | Location | Statement | Faithful? |
|---|---|---|---|
| `checkModel_sound` | Model.lean:350 | `checkModel n φ cert = true → ∃ ρ : Fin n → ℝ, φ.toProp ρ` | yes, verbatim SPEC |
| `checkModel_sound_qf` | Model.lean:370 | `checkModel n φ.kernelBody cert = true → ∃ ρ, φ.toProp ρ` (`φ : QF n`) | yes |
| `checkRefutation_sound` (Cert) | Cover.lean:587 | `Cert.checkRefutation n φ cert = true → ¬ ∃ ρ, φ.toProp ρ` | yes |
| `checkRefutation_sound_not` (Cert) | Cover.lean:615 | refutation of `(QF.not φ).kernelBody` → `∀ ρ, φ.toProp ρ` | yes |
| `Covering.checkRefutationWith_sound` | CoveringSound.lean:1157 | `Lifting op Inv → checkRefutationWith op n φ cert = true → ¬ ∃ ρ, …` | yes. The extra `Lifting` premise is intended: it is the generic form, and both operators discharge it |
| `Covering.checkRefutation_sound` | CoveringSound.lean:1185 | `checkRefutation n φ cert = true → ¬ ∃ ρ, …` (via `lifting_collins`) | yes, verbatim SPEC |
| `Covering.checkRefutation_sound_not` | CoveringSound.lean:1191 | `_not` corollary | yes |
| `Covering.checkRefutationMc_sound` | CoveringMcCallum.lean:508 | `checkRefutationWith .mcCallum n φ cert = true → ¬ ∃ ρ, …` (via `lifting_mcCallum`) | yes |
| `Covering.checkRefutationWith_sound_not` | CoveringMcCallum.lean:515 | for every `op`, a refutation of `¬φ` → `∀ ρ, φ.toProp ρ`. It splits on `op` and needs no `Lifting` premise | yes |
| `Hex.Coverings.Chain.check_sound` | Chain.lean:1254 | `check k (coeffLists v) (coeffLists w) c = some r → denote r = Poly.psc v w v.natDegree w.natDegree 0` | yes |

On semantics, `Kernel.Body.toProp` (HexRealFormulaTheory/Evaluation.lean:80) is the real
semantics and not a weakened predicate:

- An atom `atom p c` is `c.toProp (evalPoly (List.ofFn ρ) p)`.
- `Cmp.toProp` is the six real comparisons with `0` (Semantics.lean:22).
- `evalPoly` is `Σ c · evalMono ρ m`, with real powers.
- `not`, `and` and `or` map to `¬`, `∧` and `∨`; `tt` and `ff` map to `True` and `False`.

`QF.kernel_correct` (Evaluation.lean:163) ties this to `QF.toProp` for the `_qf`/`_not`
forms. Each `_sound` theorem has exactly one hypothesis, checker acceptance (plus `Lifting`
in the generic form, by design).

The theorems are not vacuous. `TacticTests.lean` closes real goals through
`checkModel_sound_qf` and `checkRefutationWith_sound_not` (`circle_bound` and `two_circles`
at TacticTests.lean:170-180, plus about 20 examples). The `Cert` format is exercised by
`conformance/HexCoverings/Conformance.lean`.

**Forbidden constructs.** I grepped all of `HexCoveringsTheory/*.lean` for `axiom`,
`native_decide`, `ofReduceBool`, `@[extern]`, `sorry`, `admit` and `decide := true`. None
appear in any declaration. `decide` is used only on small `Prop`s, for example
Cover.lean:62 (`SignType` injectivity) and CoveringProjection.lean:165.

There is one `@[implemented_by]` plus an `unsafe def`, at Tactic.lean:229-233
(`evalQF`/`evalQFUnsafe`). It is benign. It only runs `evalExpr` on the reified
`QF n` to feed the untrusted compiled search. The proof term is built from the reified `qf`
*expression* (Tactic.lean:286, 325), not from the evaluated value, so a wrong evaluation can
only make the kernel check fail.

`kernelCheck` (Tactic.lean:236-239) closes `check = true` with `Eq.refl true` inside
`mkAuxTheorem`. This is the same term as `Lean.reflBoolTrue` and it is kernel-checked when
the auxiliary declaration is added. The hex-coverings SPEC lists `reflBoolTrue` only as a
"candidate technique" (hex-coverings.md:500), so nothing here deviates from it.

**Axiom audit.** These `#guard_msgs` checks of `#print axioms` all print `[propext,
Classical.choice, Quot.sound]`:

- `checkConflict_sound` and `mem_projection` (Conflict.lean:681-690)
- `checkRefutationMc_sound` and `checkRefutationWith_sound_not`
  (CoveringMcCallum.lean:527-536). The second covers both operators.
- the end-to-end tactic outputs `circle_bound` and `two_circles` (TacticTests.lean:174-180)

- **[minor] Three headline theorems have no axiom guard.** `checkModel_sound` and
  `checkModel_sound_qf` (Model.lean:350/370), the `Cert`-format `checkRefutation_sound` and
  `_not` (Cover.lean:587/615), and `Chain.check_sound` (Chain.lean:1254) have no
  `#print axioms` guard. `checkModel_sound_qf` is covered transitively by `two_circles`. The
  `Cert` theorem and `Chain.check_sound` are not covered by any guard. (`checkCover_sound` is
  reused by HexCADTheory/Cert.lean.) Add guards next to the theorems, as
  CoveringMcCallum.lean already does.

## 2. SPEC-declaration coverage

Every name the two SPECs list exists:

- **Per-level results the CAD proof reuses:**
  - `PathGood` (Cover.lean:40), `projection_signInvariant` (Cover.lean:82), `PathGood.snoc`
    (Cover.lean:176), `child_valid` (Cover.lean:297), `child_good` (Cover.lean:322),
    `child_nonempty` (Cover.lean:340) and `exists_assigned` (Cover.lean:477).
  - Covering-format counterparts: `Covering.child_good` (CoveringSound.lean:842) and
    `Covering.exists_assigned` (CoveringSound.lean:875).
  - `McSpec` (McCallum.lean:75) and `McGood` (McCallum.lean:611).
- **Glue:**
  - `Cell.signInvariant_eval₂` (Ambient.lean:93), `Cell.isConnected_toSet` (:106),
    `Cell.cover_toSet` (:114), `Cell.signInvariant_eval` (:130) and
    `Cell.signInvariant_eval_rename` (:178).
  - `Cell.Valid` (Cell.lean:67), `IsIndexedRoot` (RootIndex.lean:33; matches the SPEC
    definition exactly), and `Delineation.rootIndices` / `rootEmb` (RootIndex.lean:66/71).
  - `PairOK` (CoveringCell.lean:30), `chain_bound` (CoveringSound.lean:230) and `chain_lt`
    (:273).
  - `checkSector` is executable: HexCoverings/Covering.lean:128.
  - `lifting_mcCallum` (CoveringMcCallum.lean:494), `Covering.projOK_certs`
    (CoveringSound.lean:989), `mcProjection_certs` (ResCerts.lean:93), and `split_eq` /
    `splitIn_eq` / `deriv_eq` (Split.lean:343/370/417).

There are no missing names. Drift and coverage gaps:

- **[minor] `McSpec` and `McGood` live in the wrong namespace.** They are
  `HexCADTheory.McSpec` and `HexCADTheory.McGood`, not `HexCoveringsTheory.*`. Six files of
  this library open `namespace HexCADTheory`, which is the namespace of a *downstream*
  library: Analytic.lean, Lazard.lean:90, McCallum.lean:47, Order.lean:33, ResCerts.lean:24
  and Split.lean:33. The owning SPEC says "Namespace `HexCoveringsTheory`"
  (hex-coverings-theory.md:21-22) and that these results "keep their names". An upstream
  library that defines a downstream library's namespace will be confusing once the split
  repos are published (hex-coverings-theory would ship `HexCADTheory.*`). Move them into
  `HexCoveringsTheory`, or state the namespace in the SPEC.
- **[minor] The owning SPEC omits theorems the tactic uses.** The theorem-surface block
  (hex-coverings-theory.md:24-34) leaves out `Covering.checkRefutationWith_sound`,
  `Covering.checkRefutationMc_sound` and `Covering.checkRefutationWith_sound_not`. The `nra`
  proof term actually uses the last one (Tactic.lean:291). They appear only in hex-coverings
  § Covering characterization. Since this SPEC "fixes the theorem surface", it should list
  them.
- **[minor] The owning SPEC does not mention three files that ship content for HexCADTheory.**
  Lazard.lean (405 lines: `LzSpec`, `ValConst`, `LzSpec.nonempty_lazardDelineation`, and
  extensions of `TauCeti.LazardDelineation`) and Analytic.lean
  (`isAnalyticSubmanifold_pathSet_nil`, `exists_stackCell_pathSet_append`) are imported only
  by HexCADTheory. Nothing in this library's own proofs uses Lazard.lean. hex-cad.md:174-175
  and :392 place them here; hex-coverings-theory.md is silent. Either document them in the
  owning SPEC or move Lazard.lean into HexCADTheory.
- **[minor] The SPEC overstates what ResCerts.lean proves about Lazard.** The SPEC says
  ResCerts.lean "shows that the chain certificates of McCallum's and Lazard's projections do
  not change what is checked" (hex-coverings-theory.md:48-50). ResCerts.lean proves this
  only for McCallum's (`mcProjection_certs`, :93), plus the building blocks
  `nonzeroRes_none` and `anyNonzero_none` (:46/:72). The Lazard statement is
  `HexCADTheory.projOK_certs` (HexCADTheory/Cert.lean:61). Fix the SPEC sentence.
- **[minor] The SPEC-listed glue is not used by any soundness proof.** The
  "level-facing forms" `Cell.signInvariant_eval₂`, `Cell.signInvariant_eval`,
  `Cell.signInvariant_cons`, `Cell.signInvariant_eval_rename`, `Cell.isConnected_toSet` and
  `Cell.cover_toSet` (Ambient.lean:93-193), plus all of Coordinates.lean (146 lines, imported
  only by Ambient.lean), are used by no headline theorem and by nothing downstream.
  Cover.lean imports Ambient.lean only for `snocCylinder` and `continuous_snocCylinder`
  (Cover.lean:162-220). The real proofs go through the separate `Path`/`Level`/`Children`
  machinery (`pathSet`, `subBase`, `RootStack`). This is a parallel API next to the one the
  proofs actually use. The project rule "let proofs track the operations the executable
  performs rather than a parallel reformulation" points toward either routing the proofs
  through these lemmas or recording them in the SPEC as standalone, upstreamable Tau Ceti
  glue.

## 3. Data-level placeholders

- `grep -i` for `scaffold`, `for now`, `eventual`, `placeholder`, `Phase 1`, `bridge for`,
  `TODO`, `FIXME`, `XXX`, `HACK`, `temporar` and `stub` over `HexCoveringsTheory/*.lean` and
  the SPEC finds no hits.
- Every `def`, `abbrev` and `structure` in the library is a semantic definition. They are
  `Prop`-valued invariants (`PathGood`, `McGood`, `FamsOK`, `PairOK`, `Lifting`, …) or
  noncomputable real-side readings (`kpoly`, `rmember`, `fibre`, `samplePoint`, `chainBound`,
  …). None is a trivial return. The library owns no executable checker, which matches
  "`HexCoveringsTheory` owns no search, export or runtime checker". The only executable code
  is the tactic meta code.
- There are no `@[extern]` declarations and no `ffi/` directory.

## 4. Aliases, duplicates and names

- **[minor] Two definitions are identical.** `HexCoveringsTheory.sgn` (Model.lean:34) and
  `Hex.Coverings.Enclose.isgn` (Enclose.lean:124) are both `(SignType.sign x : Int)`. Keep
  one.
- **[minor] One simp lemma is dead.** `BPoly.zero_eq'` (RootCount.lean:59,
  `(Zero.zero : ℤ[X]) = 0 := rfl`) is `@[simp]` and used nowhere. Delete it.
- **[minor] Code is duplicated across Cover.lean and CoveringSound.lean.**
  - The proof of `PathGood [] 0` is inlined at Cover.lean:608-611 and repeated as
    `pathGood_nil` at CoveringSound.lean:970.
  - The whole `n = 0` branch of `checkRefutation_sound` (Cover.lean:592-605) is repeated
    verbatim in `checkRefutationWith_sound` (CoveringSound.lean:1162-1175).
  - Fix: move `pathGood_nil`, and a lemma for the `n = 0` Kleene case, into Cover.lean and
    use them from both theorems.
- **[minor] There are alias-shaped one-liners, all acceptable.**
  - Same file: `exps_add := exps_merge _ hp hq` (Conflict.lean:88) and
    `den_add := den_merge _ _ _` (Chain.lean:99). They unfold `add` to `merge` with fixed
    fuel, so they are not pure aliases.
  - `ofFn_bx := ofFn_getD h` (Children.lean:32) restates Path.lean:157 for `bx`.
  - `lawfulDet_detSquare` (Cover.lean:75) specializes
    `DensePoly.Subresultant.lawfulDet_det`.
  - The `RootStack.count`/`root`/`rootIndices`/`strictMono_root`/`root_*_iff` forwarders
    (Level.lean:260-274) provide dot notation.
  - None is a bare `theorem foo := bar` for an adjacent `bar` with the same statement. The
    two `checkRefutation*_sound := checkRefutationWith_sound lifting_* h` instantiations are
    SPEC-mandated.
- **[minor] One name says nothing about its statement.** `ne_zero_of_ne_zero` appears twice:
  `TauCeti.Delineation.ne_zero_of_ne_zero` (RootIndex.lean:145) and
  `RootStack.ne_zero_of_ne_zero` (Level.lean:277). Both state "nonzero at one point ⇒ nonzero
  everywhere on the base". Suggested name: `ne_zero_of_ne_zero_at`, or better `ne_zero_iff`
  / `ne_zero_everywhere` per Mathlib style.
- **[minor] Several public declarations have one-letter or opaque names.**
  - `Hex.Coverings.Chain.P` (Chain.lean:299: coefficient list → polynomial).
  - `Hex.Coverings.Chain.Kron.S` (Kron.lean:293: `(l.map ν).sum`), plus `pw`, `at'` and `B0`.
  - Make these `private`, or give them noun names (for example `ofCoeffList`).
- **[minor] `Below` and `Above` read backwards.** In Cell.lean:51-58, `Below P lo x t` means
  that *t lies above* `lo`, and `Above P hi x t` means that *t lies below* `hi`. The names
  describe where the boundary sits, which is the opposite of the natural reading.
  `AboveLo` / `BelowHi` (the executable already uses `aboveLo`) would avoid this.
- Long names: none have 5+ *qualifiers* in the project's sense. The longest
  (`exists_mem_collinsProjectionWith_of_pscs`, `pathSet_append_eq_image_onBase`,
  `isAnalyticSubmanifold_consToSnoc_image`) are Mathlib-style statement names. No coined
  jargon found; the terminology (section, sector, delineation, Collins/McCallum/Lazard
  projection, principal subresultant coefficient, reductum) is standard.
- No local `Nat`/`List` lemma duplicating `Init` was found. `HexCADTheory.exists_of_mapM`
  (ResCerts.lean:26) and `Covering.map_fst_of_mapM` (CoveringSound.lean:43) are generic
  `List.mapM`/`Option` facts with no core counterpart on toolchain v4.37.0-rc2.

## 5. DAG and imports

The direct imports are:

- HexCoverings.*
- HexRealFormulaTheory.{Evaluation, Semantics}
- HexMvPolyTheory.{Aeval, Kernel, Recursive}
- HexRealRootsTheory.{ChainCorrespond, TarskiFoundation, TarskiReal}
- HexResultantTheory.{CollinsMv, Primitive}
- Mathlib and TauCeti
- three deps that are not declared directly, all at Chain.lean:10-13: `HexMvGcd.Instances`,
  `HexPolyTheory.PolynomialEquivalence` and `HexResultant.PseudoDivMod`

The libraries.yml closure of `[HexCoverings, HexRealFormulaTheory, HexMvPolyTheory,
HexRealRootsTheory, HexResultantTheory]` contains all three undeclared deps.
`PYTHONPATH=scripts python3 scripts/check_dag.py` exits 0. There is no DAG violation.

- **[minor] The hex-coverings SPEC's dependency prose is stale.** hex-coverings.md:30-33
  says HexCoveringsTheory depends on "the … algebraic-number correspondence libraries,
  `HexReflectTheory`". `HexRealAlgebraicTheory` is in neither libraries.yml nor the
  transitive closure, and nothing imports it. `HexReflectTheory` is only transitive and is
  not imported directly. hex-coverings-theory.md:11-12 and libraries.yml agree with each
  other. Update the hex-coverings sentence to match.
- **[minor] The library writes into namespaces it does not own:**
  - downstream `HexCADTheory` (see §2);
  - upstream Tau Ceti: `TauCeti.Delineation` (RootIndex.lean:58, Stack.lean:30,
    Level.lean:251) and `TauCeti.LazardDelineation` (Lazard.lean:36);
  - executable `Hex.Coverings.Chain` / `.Kron` / `.Enclose` (Chain, Kron, Resultant and
    Enclose files) and `Hex.Coverings.Cert.Cell.toCell` (Path.lean:38).

  The Tau Ceti extensions match the SPEC's "R, C and V … may be upstreamed to Tau Ceti". The
  rest is a split-repo hygiene question.
- **[minor] The umbrella re-exports the test file.** `HexCoveringsTheory.lean:26` publicly
  imports `HexCoveringsTheory.TacticTests`. Its `public theorem circle_bound` and
  `two_circles` are in the *root* namespace (TacticTests.lean:170-172), so every importer of
  the umbrella gets them, including the four `conformance/HexCoverings/*` drivers and the
  `hex` aggregate. Put them in a namespace or make them non-public. The examples can stay
  CI-built through a lakefile glob instead of the umbrella.

## 6. Downstream needs (HexCADTheory, HexRealTactic)

The imports are:

- **HexCADTheory:**
  - `HexCoveringsTheory.Cover`, for `PathGood`, `checkCover_sound`, `child_good`,
    `child_nonempty` and `exists_assigned` (Link.lean:9, Cert.lean).
  - `.Resultant` and `.ResCerts`, for `nonzeroRes_none` and `anyNonzero_none` (Cert.lean:10-11).
  - `.McCallum` (McCallum.lean, LazardEval.lean), `.Lazard` and `.Analytic` (Lazard.lean),
    and `.Cell` (LazardStack.lean).
  - `.Tactic`, for `Quote` (Tactic.lean:9, 59-164).
- **HexRealTactic** imports `.Tactic`, which provides `Hex.Coverings.Tactic.nra` and
  `localReals` (HexRealTactic/Tactic.lean:217, 301).

Nothing downstream is missing. Awkward points:

- **[minor] Pulling in `Quote` drags in all of the soundness proofs.** The CAD tactic needs
  only `Quote`, but HexCADTheory/Tactic.lean:9 gets it by importing
  `HexCoveringsTheory.Tactic`, which publicly imports `CoveringMcCallum` → `McCallum` and the
  whole covering soundness development. That sits uneasily with hex-cad-theory.md's "Tactic.lean
  does not import the McCallum proof". Split `Quote` (Tactic.lean:40-225) into its own meta
  module that depends only on HexCoverings.
- **[minor] `Quote.boundary` is dead here.** Tactic.lean:167-169 is used only by HexCADTheory
  (its docstring says so). It belongs with the split-out `Quote` module.
- **[minor] HexRealTactic ignores the budget entry point.** It calls
  `Hex.Coverings.Tactic.nra (← getMainGoal)` with the default budget
  (HexRealTactic/Tactic.lean:301). hex-coverings.md:72-74 says "Front ends pass a `Budget`
  to the entry point". This is a downstream issue, not a defect here.

## 7. Tactic (`nra`) against hex-coverings § Formula language and tactic routing

| SPEC requirement | Where the code meets it |
|---|---|
| Entry point `Hex.Coverings.Tactic.nra goal budget` | Tactic.lean:357, `def nra (goal : MVarId) (budget : Budget := {})` |
| Goal left unassigned on failure | `commitIfNoEx` at Tactic.lean:358; retry is tested at TacticTests.lean:126-130 |
| Calls the compiled `solveEIO` | Tactic.lean:283 and :322. HexCoverings has `precompileModules := true` (lakefile.lean:874-876) |
| Universal block | `proveForall` (Tactic.lean:265): intros, then refutes `QF.not φ`, checks `Covering.checkRefutationWith op` in the kernel, concludes via `checkRefutationWith_sound_not`. The operator comes from `refutationAuto` |
| Existential block | `proveExists`/`proveModel` (Tactic.lean:317-351), via `checkModel_sound_qf` |
| An existential goal may not mention context reals | Tactic.lean:363-365; tested |
| Universal goals use the context hypotheses that reify quantifier-free | `Reify.contextHyps` (Tactic.lean:275) |
| An existential goal uses no hypotheses | `Reify.dropAll` (Tactic.lean:336) |
| Dropped-hypothesis reporting | `Reify.undecided?` names each dropped hypothesis with its reason, for both verdicts. A false verdict is reported only when nothing was dropped (Tactic.lean:296-299, 335-339; tests at TacticTests.lean:73-92) |
| A counterexample or a missing model is never used as a proof | Both are reported as errors |
| `Budget` fields `samplesPerLevel`, `degree`, `exportDegree` and `exportFuel`, each reported with its value | HexCoverings/Search.lean:114-129; each limit has a test (TacticTests.lean:94-123). `characterization := .full` is the default, as the SPEC says |
| No size budget; long searches stop at `maxHeartbeats` | The search ticks `Reify.tickEIO "nra"`; tested at TacticTests.lean:57-67 and 182-199 |
| Closes by kernel evaluation of the checker | `mkAuxTheorem (check = true) (Eq.refl true)` (Tactic.lean:236-239). This is the same term as `Lean.reflBoolTrue` |

Tactic notes (minor or informational):

- **[minor] Binder hypotheses that fail to reify abort the tactic.** In `proveForall`
  (Tactic.lean:277-281), hypotheses introduced from the goal's own binders that do not
  reify make `reify!` throw. They are not reported as dropped. Context hypotheses, by
  contrast, are reported. This is sound, but asymmetric with the SPEC's description. The
  error message does come from the reifier, so the user still learns why.
- **[info] `Budget.countWork` is an extra field.** It is a statistics toggle, not a limit,
  and is not in the SPEC's list. It belongs to HexCoverings, outside this review's scope.

---

## Blockers

None.

## Minor flags (summary)

1. No axiom guards on `checkModel_sound`, `checkRefutation_sound` (Cert) and
   `Chain.check_sound` (Model.lean:350, Cover.lean:587, Chain.lean:1254).
2. `HexCADTheory` namespace inside this library, in six files (McCallum.lean:47,
   Order.lean:33, Split.lean:33, ResCerts.lean:24, Lazard.lean:90, Analytic.lean).
   `McSpec` and `McGood` are therefore `HexCADTheory.*`.
3. The owning SPEC's theorem surface omits `checkRefutationWith_sound`,
   `checkRefutationMc_sound` and `checkRefutationWith_sound_not` (the last is used by `nra`),
   and Lazard.lean/Analytic.lean. Its ResCerts/Lazard sentence overstates ResCerts.lean.
4. The Ambient.lean glue and Coordinates.lean are unused by any soundness proof (a parallel
   API).
5. Duplicates: `sgn`/`isgn` (Model.lean:34, Enclose.lean:124), `pathGood_nil` and the
   `n = 0` branch (Cover.lean:592-611 vs CoveringSound.lean:970, 1162-1175). Dead
   `zero_eq'` (RootCount.lean:59).
6. Names: `ne_zero_of_ne_zero` (RootIndex.lean:145, Level.lean:277), public one-letter
   `Chain.P` and `Kron.S` (Chain.lean:299, Kron.lean:293), `Below`/`Above` inverted reading
   (Cell.lean:51-58).
7. hex-coverings.md:30-33 dependency prose is stale (HexReflectTheory,
   HexRealAlgebraicTheory).
8. The umbrella exports TacticTests' root-namespace `circle_bound` and `two_circles`
   (HexCoveringsTheory.lean:26, TacticTests.lean:170-172).
9. Downstream: `Quote` drags the McCallum proof into the CAD tactic (HexCADTheory/Tactic.lean:9);
   `Quote.boundary` is CAD-only (Tactic.lean:167); HexRealTactic does not pass a `Budget`
   (HexRealTactic/Tactic.lean:301).
