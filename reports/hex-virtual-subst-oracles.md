# HexVirtualSubst oracle campaign

The `local` acceptance campaign for the HexVirtualSubst conformance fixtures
(`conformance-fixtures/HexVirtualSubst/elim.jsonl`, 99 records). Three
independent oracles processed every record, with the inconclusive and declined
outcomes listed under Results:

- pinned Z3;
- Redlog in CSL REDUCE;
- the AFP `Virtual_Substitution` export to SML.

Under [SPEC/testing.md](../SPEC/testing.md) Redlog and the Isabelle export are
`if_available` in `ci`, because the CI image does not install them, and
`required` here. Raw output is in
[bench-results/hex-virtual-subst-oracles/](bench-results/hex-virtual-subst-oracles/).

## Commands

From the repository root, after `lake build hexvirtualsubst_emit_fixtures`:

```
bash scripts/oracle/setup_virtual_subst_redlog.sh
bash scripts/oracle/setup_virtual_subst_isabelle.sh
.lake/build/bin/hexvirtualsubst_emit_fixtures > fresh.jsonl   # equals the committed fixture
python3 scripts/oracle/virtual_subst_z3.py --profile local < fresh.jsonl
python3 scripts/oracle/virtual_subst_redlog.py --profile local < fresh.jsonl
python3 scripts/oracle/virtual_subst_isabelle.py --profile local < fresh.jsonl
```

Each step ran under `nice -n 19`, and the setup scripts used at most 8 build
jobs. The CI behaviour was checked with the tools hidden:

```
HEX_LIBRARY_FILTER=HexVirtualSubst HEX_REQUIRE_ORACLES=1 HEX_TOOLS_OPT=/nonexistent \
  bash scripts/ci/run_oracles.sh
```

Z3 ran, both other tuples printed `SKIP: HexVirtualSubst :: <oracle>`, the run
listed them as skipped, and it exited 0.

## Tool versions

| tool | pin |
|---|---|
| Z3 | `z3-solver` 4.15.4.0 |
| REDUCE | CSL, reduce-algebra snapshot 2026-03-08 (`Reduce-source_2026-03-07.tar.bz2`, SHA-256 `88e2f039…07c4`), Redlog `ofsf` with default switches |
| Isabelle | Isabelle2025-2 (SHA-256 `a20a507b…b33c`) |
| AFP | 2026-05-29 (SHA-256 `51f0eea9…c5c7`), `Virtual_Substitution.VSGeneral` exported to SML |
| SML | Poly/ML 5.9.2, as bundled with Isabelle2025-2 |
| Python | 3.12.16 |

## Results

| oracle | failures | outcomes | wall time |
|---|---|---|---|
| Z3 | 0 | equivalent 49, inequivalent 6, unknown 13, declined 1, sat 3, unsat 17, closed decisions 10 | 65 s |
| Redlog | 0 | equivalent 58, inequivalent 6, agree 10, sat 3, unsat 17, exhausted 4, unsupported 1 | 303 s |
| Isabelle export | 0 | agree 11, agree-sampled 61, inequivalent 5, undetected 1, sat 3, unsat 17, unsupported 1 | 6 s |

Outcome labels:

- `equivalent`: the oracle proved that the output is equivalent to the
  quantified input.
- `agree`: a closed decision matched Lean's verdict.
- `agree-sampled`: an open output matched the export's elimination at every
  rational sample point; this is a cross-check, not an equivalence proof.
- `inequivalent`: a forged certificate was confirmed inequivalent, and Lean
  rejected it.
- `undetected`: a forged certificate agreed with the export at every sample.
  Redlog and Z3 confirm that it is inequivalent.
- `sat` and `unsat`: the truth of a refutation record's claim.
- `unknown`: Z3 neither proved nor refuted the equivalence, so it verified
  nothing for that record. `z3.out` lists the 13 records; Redlog proved nine
  of them equivalent, and the other four are its `exhausted` records.
- `exhausted`: a Redlog query hit its 60 s limit, so Redlog verified nothing
  for that record. This happened for `random-10`, `random-23`, `random-29` and
  `random-31`. Z3 also returned `unknown` on all four, so their only
  cross-check is the export's `agree-sampled`: sampled evidence, not an
  equivalence proof.
- `unsupported`: the declined `cubic-declined` record, whose input lies
  outside the supported fragment.

For every accepted refutation, Z3 and Redlog also checked each weakening step
in `steps`:

- an elimination of `D` to `W` gives `∀ params, (∃ x, D) → W`;
- a leaf whose rule reads the conjuncts `W` of `D` gives `∀ vars, D → W` and
  `∀ vars, ¬W`.

In `refute-clash-extra` and `refute-branch-extra`, the leaves leave out a
conjunct of their context, so `W` is a proper sub-conjunction of `D`, and the
step check exercises a leaf that reads fewer conjuncts than its context. The
retained conjuncts are already contradictory, so `W` and `D` are logically
equivalent there.

## Install cost

These are the reasons the CI job does not install the two tools.

| component | disk | build |
|---|---|---|
| REDUCE (CSL image) | 91 MB | 773 s from source at 8 jobs on a shared host, including the pinned autotools, libffi, zlib and ncurses builds on a host without them |
| Isabelle2025-2 | 2.3 GB | binary release |
| AFP 2026-05-29 | 407 MB | sources |
| Isabelle session heaps | 411 MB | `Virtual_Substitution` and its parents; rerunning the setup with the heaps present took 106 s |

The components total about 3.2 GB. The Redlog run takes about five minutes:
the four 60 s timeouts account for about four of them, and each other query
starts its own REDUCE process.
