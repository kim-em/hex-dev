# Phase-2 scaffolding review: HexRealClosureTheory

- Source basis: `24eb775931` (main)
- SPEC: `HexRealClosureTheory/SPEC/hex-real-closure-theory.md` (238 files, about 66k lines; SPEC 2134 lines)
- Reviewer: Claude sub-agent, independent of the authors, read-only (no builds)
- Method: five Sol (`gpt-6.2-sol`, read-only) rounds, one per SPEC group, plus one confirmation
  pass over the consolidated list. Every finding below was checked against the source by the reviewer.
  The groups were: foundations and selected roots (SPEC 1–245); packing, splitting, transport and
  enlargement (246–612); complete roots and union (613–726); finite-sign realization and replay
  (727–1891); checking contracts and HexRealCoefficients needs (1892–2134).

Checked before this review and not repeated here: no `sorry`, `axiom` or `native_decide`; no
placeholder bodies; every SPEC-cited name resolves; reachability and the DAG match the SPEC. The
five open requirements deferred under #10378 are out of scope.

SPEC line numbers below refer to `HexRealClosureTheory/SPEC/hex-real-closure-theory.md`.

## Summary

No finding is unsound. The headline `Tower.Context.roots_correct`
(`HexRealClosureTheory/TowerRoots.lean:211`) is faithful to SPEC 39–48: the producer succeeds, `all` occurs
exactly for semantic zero, and finite output is strictly increasing with exact roots and
multiplicities. There are five unfaithful statements, four missing lemmas, one group of stale SPEC
text, and one family-wide verdict on a proof idiom.

## Findings

### Unfaithful

1. **`Claim.Holds .selected` does not require the descriptor alone to determine the root (#12301).**
   `adapters/HexRealClosureTheory/SampleExport.lean:477` asks for uniqueness only after appending the
   extra queries and expected signs. The `.packing` case asks for `DescriptorRealized d read`, but
   `.selected` does not. A reader under which the descriptor matches two roots can still satisfy
   `Holds`, because the extra query selects the root. So `Sample.holds` does not say that the signs
   are at the descriptor's selected root (SPEC 1095–1098, 1915). This is an unreleased adapter.
2. **Graph decoding can run the BKR sign producer (#12302).** In `readDescriptor`/`readFrame`
   (`HexRealClosure/RootFrame.lean:71`), stored algebraic coefficients are decoded through
   `Element.codec` → `Element.restore?` (`HexRealClosure/Algebraic.lean:454`) → `Context.signPoly`, which
   can reach `Context.signQuery` (`Algebraic.lean:357`). SPEC 2005 says "Graph validation runs no
   producer". SPEC 1950 limits its own claim to the supplied evidence and is correct.
3. **`TarskiCertificate.specialize_near` omits denominator survival (#12303).**
   `HexRealClosureTheory/SpecializeTarski.lean:293` returns `η` and the specialized `check = true`, but
   not the survival of denominators on the same neighbourhood, which its proof obtains from
   `finite_fractions_map`. SPEC 825–836 counts survival among the guards preserved. Minor.
4. **`Context.readBytes_stale` covers only canonical bytes (#12304).**
   `HexRealClosure/TowerBytes.lean:103` is stated for `raw.writeBytes` under the lexical bound. The
   reader itself rejects any stale input that parses, but no theorem says so (SPEC 2024). Minor.
5. **`Collection.roots_twice` is narrower than the SPEC says (#12305).**
   `HexRealClosureTheory/LiveRequest.lean:755` covers requests whose first two entries are selected-root
   requests, with the results in frames 0–3. SPEC 545–547 describes it as relating the final roots of a
   gathered composite request in general. `Collection.preserve_twice` covers every frame. Low.

### Missing lemmas

6. **No kernel-checked instance for corrected Example 3 (#12307).** The example is checked by `#eval`
   (`conformance/HexRealClosure/ExplorationTests.lean:84–100`) and by fixture emission
   (`conformance/HexRealClosure/BasicConformance.lean:148`). SPEC 2094–2099 requires kernel-checked
   theorem instances. The other bullets of that SPEC list were not audited here; the issue asks for that.
7. **No bound on persistent splits per level (#12308).** `Split.build?_spec`
   (`HexRealClosureTheory/Split.lean:187`) gives a one-step degree decrease. Nothing states the SPEC
   582–584 bound of at most `d−1` nontrivial persistent splits per level, or its sum over a fixed
   tower. Low.
8. **No trivial-tower round trip (#12309).** `HexRealClosureTheory/TrivialTower.lean` has forward
   agreement (`Map.Model.*`). SPEC 1852 asks for conversion round trips. The round trip follows from
   `NumberField.present?_success`, `Presentation.checked` and `generator_value`
   (`HexRealClosureTheory/NumberFieldTower.lean:106`, `:136`), but no standalone theorem states it. Low.
9. **No family-wide neighbourhood forms at ±∞ (#12310).** `HexRealClosureTheory/LocalSigns.lean` has
   `exists_right_nhds` and `exists_left_nhds`. The family-wide tail lemma `eventually_list` (`:238`)
   is private, so the ±1/ε signs have only the one-point `exists_atTop`/`exists_atBot`. SPEC 779–782
   says the `_nhds` forms give one common neighbourhood. Low.

### Stale SPEC (#12311)

10. SPEC 251–254 says the rational zero test uses `HexRealRootsTheory.sturmCount_eq_card_roots` with
    primitive-part and gcd-divisor squarefreeness. The executable `isZero`
    (`HexRealClosure/Element.lean:33`) evaluates at the canonical `RealAlgebraicNumber` root, and
    `isZero_iff` (`HexRealClosureTheory/Element.lean:34`) proves exactly that. The Sturm lemma is unused
    in the library.
11. SPEC 652 lists the termination mechanisms as structural recursion, fuel and accessibility. It omits
    well-founded recursion on a measure, which `RootMerge.mergeRuns`
    (`HexRealClosure/RootMerge.lean:95`) uses.
12. SPEC 295–297 states the congruence `(−Q)·q ≡ c (mod p)` for the linear pseudo-division branch. The
    library exports the evaluated inverse, `candidate_spec`
    (`HexRealClosureTheory/Algebraic.lean:948`), which is the law the SPEC uses; the congruence is a proof
    step.

## Files edited in #12098

`AlgebraicValue`, `Algebraic`, `AlgebraicRoots`, `AlgebraicYun`, `RootFactors`, `RootPolicy`,
`RootTotal`, `Scaled`, `TowerYun`, `ValueAdjoin`, `Yun` and `YunInvariant`: commit `c397189d13` only
removes the unused division hypothesis `hd` and threads that through. That strengthens the
statements; nothing else changed. None of the five review groups found anything in these files.

## Does the library expose what HexRealCoefficients needs?

Yes; no upstream gap was found. The released consumer applies the public transport lemmas under
guards it checks itself, and `Yun.Invariant.init` on the positive-degree branch
(`HexRealCoefficients/QueryReplay.lean:68`, `HexRealCoefficients/RadicalProgress.lean:103`). The unreleased
one-infinitesimal witness applies `Specialize.exists_near` under hypotheses it already supplies
(`adapters/HexRealCoefficients/Realization.lean:68`, `HexRealClosureTheory/SpecializeSample.lean:62`).

## The private `…_proof` plus public wrapper idiom (#12312)

The shape `private theorem foo_proof … := body` with `theorem foo … := foo_proof …` occurs 96 times:
70 in HexRealClosure, 23 in HexRealClosureTheory and 3 elsewhere.

Verdict: partly justified. This comes from reading the Lean v4.37.0 source, not from a build.

- Public theorem bodies already elaborate outside the exporting context (`Lean/Elab/MutualDef.lean`
  around line 1389, `withoutExporting`). A body may therefore use private declarations and unfold
  non-exposed definitions without a wrapper.
- A literal `:= rfl` body is the exception. It is marked `@[defeq]` (`MutualDef.lean` around line
  1540) and validated in the exported context, and that is an error if the `rfl` needs a
  non-exposed body. Writing `:= (rfl)` avoids the mark, but `inferDefEqAttr`
  (`Lean/DefEqAttrib.lean:162`) can still set `@[defeq]` from its private check. The wrapper is the
  safer form.
- By body: 58 are literal `rfl` proofs of an `Eq`, and their wrappers should stay. The other 38 are
  redundant: 31 tactic or term proofs, and 7 `HEq.rfl`/`⟨rfl, HEq.rfl⟩` proofs, which are not `Eq`
  and get no defeq attribute. These can be inlined, after a build of one file confirms the reading.

## Sol items rejected after checking

- **`Context.queryPoly_sign` "omits denominator clearing"**
  (`HexRealClosureTheory/Algebraic.lean:121`). The SPEC 240 paragraph is about clean arithmetic;
  `queryPoly_sign` is the positive pseudo-remainder sign law that the SPEC also requires.
- **`Union.square` gives `IsSquare` rather than a positive square root**
  (`HexRealClosureTheory/Union.lean:147`). That is the real-closed form, and a positive witness is the
  absolute value of any witness.
- **`Model.algebraic_root` does not use the minimal polynomial**
  (`HexRealClosureTheory/TowerCoverage.lean:95`). Any annihilating polynomial works, since the root
  producer takes the square-free decomposition, so the statement is at least as strong as the SPEC's
  route.
- **`common_extension` does not cover whole tower fields** (`HexRealClosureTheory/Union.lean:105`). This
  is a proof step from SPEC 703, and the union results it serves (`Union.square`, `Union.odd_root`,
  relative real-closedness) are proved.
