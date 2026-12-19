# Sturm proof, API and manual acceptance

HexSturm and HexSturmTheory satisfy Phases 5–7. This is local library
acceptance, not publication eligibility or acceptance of the whole
real-closure family. The owner Phase-4 attestation is merged in
[#10860](https://github.com/kim-em/hex-dev/pull/10860); its
[readiness matrix](real-closure-prerequisites.md) and
[performance report](hex-sturm-performance.md) retain evidence and limits.

## Individual API assessment

The [declaration review](sturm-declaration-review/README.md) assesses all
48 handwritten computational declarations in four production modules and
96 companion declarations. Each computational module matched its
`reviewed_sha256` byte for byte at the reviewed revision. The review covers prepared-domain
reconstruction/projections, whole-`Option` producer agreement, reduced
queries, literal certificate bindings, cached/plain checker equality and
certificate transport. Characterizing lemmas expose these contracts without
forcing clients to unfold private representations. The public umbrella
imports all four modules.

The [individual computational assessments](sturm-declaration-review/computational.md),
[zero-reference dispositions](sturm-declaration-review/zero-references.md) and
[helper paths](sturm-declaration-review/helper-paths.json) distinguish
intentional public API from dead declarations. Each retained public
characterization has an individual contract and disposition; production
reference counts alone do not decide usefulness. The private computational
helper `modImpl_eq_mod` reaches the public reduced-query characterization.
At the reviewed revision, PreparedDomain's constructor was private; the
[core API since the acceptance base](#core-api-since-the-acceptance-base)
assesses the public constructor and the other changed core declarations.
No declaration is accepted solely because it compiled or passed a linter.

The compiler inventory is historical, preserved at
`audit/issue-10575-sturm-companion-phase7-complete` before the Theory rename.
It is not a freshly generated reference graph for current main. The
individual API decisions and helper paths describe the core source at the
recorded `acceptance_base` revision; later API changes are not covered by
them. Current public imports, lints, kernel tests and manual examples are
checked separately. The historical manifest and compiler capture remain unchanged.
The [reconciliation at `82d5a6e035`](bench-results/sturm-phase6-comparison/cap-complete-v3/current-source.json)
also checks all seven companion modules (96 declarations): normalizing only
the recorded Mathlib-to-Theory names makes the historical reviewed bytes
identical to the files at its `acceptance_base` revision. This checks the rename without presenting
the historical reference graph as a new capture.

## Core API since the acceptance base

At `bb4bd4d07e0314f7648ff3d78dfdfd29b1a153ee` the declarations below in
`HexSturm/Basic.lean` and `HexSturm/DomainOperations.lean` differ from the
individual assessments, which bind the `acceptance_base` revision. Every other
surviving handwritten core declaration keeps its source text; `HexSturm/Reduced.lean` and
`HexSturm/Transport.lean` are unchanged. The companion rows cover the
declarations added with the root-sum frontend and those reproved through
`rootCount_eq_query` or with the public constructor. Names are relative to
`Hex.Sturm` for the core and to `HexSturmTheory` for the companion.

| Declaration | Assessment |
| --- | --- |
| `normalize` | For an entry of size one, when the storage satisfies `(1 : E) * 1 = 1` and `(1 : E) ≠ 0`, the normalized polynomial is the literal `C 1` or `C (-1)` chosen by the sign of the leading coefficient; otherwise it is the scaling by the inverse of the factor `c`. In both branches `c` is the leading coefficient, negated when the supplied sign function reports it negative; under the companion's hypotheses `f c` is the absolute value of the interpreted leading coefficient. The guard is a literal test on storage and assumes no law. The companion's `normalize_eq` keeps its conclusion and mathematical hypotheses and takes the `One` instance that `normalize` requires. For a nonzero input, under a zero-reflecting interpretation `f` that preserves multiplication, negation and inversion and whose sign function reports negativity exactly, it proves that `f c` is positive and that `C (f c)` times the interpreted normalized polynomial is the interpreted input; in the literal-unit branch, multiplicativity and zero reflection make `f 1` a nonzero idempotent, hence `1`. The producer only proposes chain entries; replay checks every remainder identity. |
| `PreparedDomain` | The public constructor `PreparedDomain.mk` takes the sign, head, endpoints and chain with three proofs: `endpoints_valid` (nonzero head and endpoint guards under the stored sign), `last_constant` (the stored chain ends in a nonzero constant) and `produced` (the stored chain equals `SignedRemainderChain.build sign (normalize sign) head 1`). These are exactly the two guards and the chain binding of `prepare`, so every value is the one preparation returns on its own inputs (`prepare_mk`). Serialized chain data cannot supply `produced` without a proof about the producer. The proof fields are propositions, so values with equal data are equal. Field projections of `mk` reduce by `rfl` and structure eta reassembles an existing value, so the core needs no separate restoration, projection or eta lemmas; conformance callers use the constructor and its projections directly. |
| `prepare_mk` | Given the constructor's proofs, preparation on the bound sign, head and endpoints returns exactly the constructed value. Each hypothesis is needed: `endpoints` and `last` decide the two branches of `prepare`, and `produced` identifies the stored chain with the one preparation builds. The value is assembled without executing preparation. |
| `PreparedDomain.chain` | Returns the stored squarefree chain when the query polynomial is literally `1`, and otherwise builds the producer chain for it. A representation of one that is not literally `1` builds its own chain. In both cases `chain_eq` equates the result with a fresh build for the same literal query polynomial. |
| `PreparedDomain.chain_eq` | For every query polynomial the chain equals the producer chain, with no hypotheses. The `1` case uses the `produced` field. |
| `queryPrepared` | Reads the query chain through `PreparedDomain.chain`, so query one reuses the stored chain. The value is unchanged by `chain_eq`. |
| `certifyPrepared` | Reads the query chain through `PreparedDomain.chain`, with the caller's literal context. The certificate is unchanged by `chain_eq`. |
| `countPrepared_eq` | Statement unchanged: the prepared count equals prepared query one. The proof unfolds `PreparedDomain.chain` at `1` instead of rewriting with `produced`. |
| `certifyCountPrepared_eq` | Statement unchanged: the count certificate equals the prepared query-one certificate for the same context. The proof unfolds `PreparedDomain.chain` at `1` instead of rewriting with `produced`. |
| `rootCount` | Prepares the domain and converts `countPrepared` through `Int.toNat`. When the endpoint guard fails no chain is built; otherwise `prepare` builds the query-one chain once and a successful count uses it in both certificate positions. Domain failure is the failure of `prepare`. Under the companion's lawful interpretation the integer answer is a root-set cardinality (`query_count`), so the conversion loses nothing; for an arbitrary sign dictionary a negative integer converts to zero. |
| `query_prepared` | Statement unchanged: querying a prepared domain's own inputs succeeds with the prepared value. The proof rewrites the prepared chain with `chain_eq`. |
| `certify_prepared` | Statement unchanged: certifying a prepared domain's own inputs returns the prepared certificate. The proof rewrites the prepared chain with `chain_eq`. |
| `prepare_isSome` | Statement unchanged; the docstring states only the shared success domain of preparation and querying. |
| `rootCount_eq_query` | Whole-`Option` equality with `(query sign p 1 a b).map Int.toNat`, with no hypotheses on the sign or operations. Failure follows from `prepare_isSome`; success from `prepare_eq_some`, `query_prepared` and `countPrepared_eq`. It is a theorem rewrite, since `rootCount` does not unfold to the query. |
| `queryRootSum` | The field instance of the shared root-sum query. Its only domain guard is `checkEndpoints`: a nonzero head, endpoint order (two finite endpoints compared through the supplied sign function, infinite endpoints by their constructors) and nonvanishing at each finite endpoint tested through the sign function, with no squarefree requirement. Under the companion's interpretation laws these tests decide `QueryDomain` exactly (`checkEndpoints_iff_query`). For a real-closed target and an interpretation that also preserves `1`, natural casts, negation and inversion and agrees exactly with the three-valued sign, `queryRootSum_iff` gives the complete contract over `QueryDomain`. |
| `certifyRootSum` | Produces a root-sum certificate with the caller's literal context and the same domain failure as `queryRootSum`. Its squarefree field is `SignedRemainderChain.empty`, which `checkRootSum` does not read and `check` rejects, since `checkList` requires a nonempty chain. |
| `checkRootSum` | Checks the literal bindings, the endpoint guards and the query evidence, and never reads the squarefree field. Producer provenance is not a precondition. Under the companion's interpretation and sign laws and for a real-closed target, `checkRootSum_sound` derives `QueryDomain` and the signed root sum from acceptance, with no producer-provenance or squarefree hypothesis. |
| `certifyRootSum_value` | Whole-`Option` agreement between the certificate value and `queryRootSum`, for any literal context. |
| `check_eq_checkRootSum` | An exact Boolean decomposition with no hypotheses: complete replay is root-sum replay together with `checkSquarefree` on the certificate's squarefree chain. |
| `PreparedDomain.changeOps` | Builds the target value with the public constructor, copying the data fields literally and rewriting the endpoint and producer proofs along the operation equalities. It passes the `One` instance that `normalize` takes. Validation is not rerun. |
| `PreparedDomain.changeOps_data` | Holds by `rfl`: the projections of the constructed value are the source's data fields. |
| `PreparedDomain.changeOps_self` | Holds by `rfl` through structure eta; identity transport returns the same value. |
| `prepared_domain` (companion) | Statement unchanged; the docstring covers every prepared value, including one built with the public constructor. The domain conclusion needs `domain.sign = sign` and the companion's interpretation and sign laws; the stored guards alone do not supply it. |
| `QueryDomain` (companion) | The root-sum domain under an interpretation `f` into an ordered field: a nonzero interpreted head, strictly ordered endpoints and no head root at a finite endpoint. Repeated roots are allowed. It is `Domain` without the squarefree conjunct. |
| `domain_iff_query` (companion) | `Domain` is exactly `QueryDomain` together with squarefreeness of the interpreted head, with no hypotheses on `f` beyond zero reflection. |
| `Domain.query` (companion) | Projects a squarefree domain to its root-sum domain; the forward direction of `domain_iff_query`. |
| `checkEndpoints_iff_query` (companion) | Under zero reflection, additivity, subtraction and multiplication preservation and exact negativity and zero signs, the executable endpoint guards decide `QueryDomain` exactly. It is `checkEndpoints_iff` stated with the root-sum domain. |
| `queryRootSum_isSome` (companion) | Under the same laws, `queryRootSum` succeeds exactly on `QueryDomain`, for every query polynomial. |
| `checkRootSum_domain` (companion) | Under the same laws, accepted root-sum replay establishes `QueryDomain`; producer provenance is not a hypothesis. |
| `certifyRootSum_checks` (companion) | Every produced root-sum certificate passes `checkRootSum` with its own value, under the producer laws of `certifyPrepared_checks` (zero reflection, ring-operation, `1`, negation and inversion preservation, positivity and negativity signs) and signs bounded by one in absolute value. |
| `checkRootSum_sound` (companion) | For a real-closed target, an interpretation that reflects zero and preserves addition, subtraction, multiplication and natural casts, and exact three-valued sign agreement, an accepted root-sum certificate establishes `QueryDomain` and that the value is the signed sum over the distinct interval roots. Neither squarefreeness nor producer provenance is a hypothesis; `check_sound` takes its value from this theorem. |
| `queryRootSum_sound` (companion) | Under the laws of `checkRootSum_sound` together with preservation of `1`, negation and inversion, a successful root-sum query is the signed sum over the distinct interval roots. It goes through `certifyRootSum_checks` and `checkRootSum_sound`, not a separate semantic proof. |
| `queryRootSum_iff` (companion) | The complete root-sum contract: under the laws of `queryRootSum_sound`, a value is returned exactly on `QueryDomain` and equals the signed root sum. Both directions are proved; neither side is vacuous. |
| `queryRootSum_count` (companion) | A successful root-sum query of one is the cardinality of the distinct interval roots, including heads with repeated roots, under the laws of `queryRootSum_sound`. |
| `Tests.rational_queryDomain` (companion) | Instantiates `queryRootSum_isSome` for canonical rationals with the identity interpretation and `orderSign`; an ordinary-kernel test with an axiom guard. |
| `rootCount_eq` (companion) | Statement and hypotheses are unchanged: a successful count equals the cardinality of the distinct interval roots. The proof rewrites `result` with `rootCount_eq_query` and then uses `query_count`. |
| `rootCount_isSome` (companion) | Statement and hypotheses are unchanged: counting succeeds exactly on `Domain`. The proof rewrites with `rootCount_eq_query` before `Option.isSome_map` and `query_isSome`. |
| `rootCount_query` (companion) | Statement and hypotheses are unchanged: a successful query-one answer converts exactly to the count. The existence witness is `value.toNat`; its equation is closed through `rootCount_eq_query` and its round trip by `query_nonneg`. |
| `rootCount_map` (companion) | Statement and hypotheses are unchanged: casting the count back to `Int` gives the whole query-one result. Both `query` cases are closed through `rootCount_eq_query` and, for success, `query_nonneg`. |
| `rootCount_sturm` (companion) | Statement and hypotheses are unchanged: a successful count on a dyadic interval equals the integer Sturm count of the denominator-cleared head. The proof rewrites `result` with `rootCount_eq_query` before `query_rat_count`. |

`prepare_ofChecked` and, in the `PreparedDomain` namespace, `ofChecked`,
`ofChecked_data`, `ofChecked_sign`, `ofChecked_head`, `ofChecked_lower`,
`ofChecked_upper`, `ofChecked_squarefree` and `ofChecked_eq` are not declared
at this revision; the public constructor, its projections and
structure eta take their place, and `prepare_mk` takes the place of
`prepare_ofChecked`. No Lean source, SPEC, README, manual
chapter, test or conformance module refers to these Sturm declarations.
Outside this paragraph they occur only in the retained review artifacts under `sturm-declaration-review/`, which
bind the acceptance base. The `PreparedDomain` docstring, the
[SPEC](../HexSturm/SPEC/hex-sturm.md), the [README](../HexSturm/README.md)
and the [Verso chapter](../HexManual/Chapters/HexSturm.lean) describe the
public constructor and its proof fields. The `rootCount` docstring and the
SPEC state that `rootCount` builds the query-one chain once. The README, the Verso
chapter and the SPEC operations table describe the root-sum frontend, and
conformance guards exercise it.

The native regression comparison below binds its producer revision. The
current `rootCount` body is measured in [#12062](https://github.com/kim-em/hex-dev/pull/12062) by
`Hex.SturmFrontendBench.runCount`, with both arms built on base `07d3a662db`
and run as four trial-major AB/BA blocks on one CPU. All 16 pairs are faster
with the current body; the reported times fall from 53.6 to 38.7 ms at n=128,
255.8 to 184.9 ms at n=256, 1032.3 to 905.9 ms at n=512 and 4341.4 to
3360.5 ms at n=1024. The prepared-chain reuse is measured in
[#11694](https://github.com/kim-em/hex-dev/pull/11694) by
`SturmFrontendBench.runPrepared` and `runPreparedCertificate` (time ratios
0.40–0.62 and 0.46–0.64 for n = 128 to 1024, AB/BA on one CPU against
`bd8f336a52`). The comparison in
[#11750](https://github.com/kim-em/hex-dev/pull/11750), against `87570076c`,
times the real-closure benches whose chains reach the literal-unit
normalization (`runMetiSecond`, `runNested`), with sign-determination
controls; that comparison includes no Sturm frontend bench. The root-sum
frontend has no native benchmark;
[#12025](https://github.com/kim-em/hex-dev/pull/12025) times only the
companion kernel replay test `HexSturmTheory.Tests.Replay.Accepted`. The perf freshness step in `ci.yml` does not track
HexSturm.

## Native regression comparison

The [complete comparison](bench-results/sturm-phase6-comparison/cap-complete-v3/README.md)
passes all 58 declared timing families and all 246 parameter comparisons under
the pinned 10-percent rule. All four balanced AB/BA blocks completed: 464
parent exports, 1,968 measurement points and 58 successful native guards.
The largest median increase is 5.156 percent. There is no integrity failure,
inconclusive rerun, or omitted family/parameter. This checks computational
regression against the most recent committed benchmark baseline; it is not
a new complexity attestation or theorem timing pass.

The producer is `8e5b3e40a69117c84bb6f0c19aaad93a26049ab8`, against baseline
`75fbfa04550ae0f76df074176f44bf0f2533334a`. The
[reconciliation at `82d5a6e035`](bench-results/sturm-phase6-comparison/cap-complete-v3/current-source.json),
its `acceptance_base`, covers the benchmark's complete 62-file resolved import cone. Its only two
changes from recorded candidate files are documentation edits in
`bench/HexSturm/Bench.lean` and `HexRealRoots/Chain.lean`. At the reconciled
revision the computational code and registrations were unchanged. The original capture records the exact CLI pin,
but not individual hashes for three CLI source files. The current CLI checkout
is clean at that pin; the reconciliation distinguishes this check from an
attestation of unrecorded original file bytes. Executable
digests and exact harness pins remain in the archived context. Comment changes
do not warrant new measurements.

Sturm computes natively in Lean without calling the test oracles at runtime;
its native import cone excludes Mathlib and Tau Ceti. It exposes no
irreducibility or field-construction claim. HexSturmTheory is proof-only:
its SPEC uses representative kernel examples and axiom audits, not a compiled
benchmark baseline. Those inapplicable criteria do not create timing work.

## Build, conformance and trust checks

The full monorepo build passes all 14,725 jobs on
`leanprover/lean4:v4.35.0-rc3`, at source commit
`3a9c721289b10bfc826887dc5aab3e2bc32bdfe1`. Focused acceptance passes
11,647 jobs and uses ordinary public imports:

```sh
lake build HexSturm HexSturmTheory HexSturmTheoryTests HexQuerySemantics \
  +HexSturm.Conformance hexsturm_emit_fixtures HexManual.Chapters.HexSturm
python3 scripts/check_dag.py
python3 scripts/ci/check_benches_mathlib_free.py
python3 scripts/ci/check_named_admissions.py
python3 scripts/check_phase7.py
```

The tests include environment lints (including public/theorem docstrings) on
both production roots and ordinary-kernel
replay checks. Semantic replay in `HexQuerySemantics` retains explicit axiom
guards allowing only `propext`, `Classical.choice` and `Quot.sound`. The named
admission check scans the relevant production cones. A separate comment/string-aware
scan covers both Sturm umbrellas, both library directories, companion adapters
and computational conformance. No completed claim uses a sorry, new axiom or
`native_decide`.

Conformance checks ordinary/prepared queries and counts, cached/plain replay,
endpoint retargeting and positive certificate transport. Controls include
zero/constant/repeated heads, invalid domains, noncanonical storage, changed
literal bindings and corrupted evidence. The
[direct independent oracle](sturm-direct-conformance/README.md) passes all
192 serialized frontend cases with python-flint 0.9.0 / FLINT 3.6.0 and nine
refusal-control tests. Fresh native emission is byte-identical to the retained
fixtures. Integer/field differential controls supplement exact qqbar sign
answers; examples and oracles do not replace arbitrary-certificate soundness
or producer-totality proofs.

Reproduce the fresh emission and independent oracle checks using the existing
corpus and pinned Python dependency:

```sh
.lake/build/bin/hexsturm_emit_fixtures > /tmp/sturm.jsonl
cmp /tmp/sturm.jsonl conformance-fixtures/HexSturm/sturm.jsonl
uv run --with python-flint==0.9.0 python scripts/oracle/sturm_flint.py --check
uv run --with python-flint==0.9.0 python scripts/oracle/test_sturm_flint.py
```

The separate source scan and reviewed-core identity check are reproducible
without rewriting any historical binding. Fetch the named audit tag before
running the snippet. A Lake target block starts at its unindented declaration
line and includes contiguous indented following lines, excluding preceding
attributes and following blank lines; the exact extraction regex is below:

```sh
python3 - <<'PY'
import hashlib, json, re, subprocess
from pathlib import Path
from scripts.ci.check_named_admissions import ADMISSION, code_only
paths = [Path('HexSturm.lean'), Path('HexSturmTheory.lean')]
for directory in ('HexSturm', 'HexSturmTheory',
                  'adapters/HexSturmTheory', 'conformance/HexSturm'):
    paths.extend(sorted(Path(directory).rglob('*.lean')))
for path in paths:
    assert not ADMISSION.search(code_only(path.read_text())), path
manifest = json.loads(Path('reports/sturm-declaration-review/manifest.json').read_text())
binding = json.loads(Path('reports/bench-results/sturm-phase6-comparison/cap-complete-v3/current-source.json').read_text())
base = binding['acceptance_base']
modules = [m for m in manifest['modules'] if m['path'].startswith('HexSturm/')]
for module in modules:
    reviewed = subprocess.check_output(
        ['git', 'show', base + ':' + module['path']])
    actual = hashlib.sha256(reviewed).hexdigest()
    assert actual == module['reviewed_sha256'], module['path']
tag = 'audit/issue-10575-sturm-companion-phase7-complete'
for module in manifest['modules']:
    if not module['path'].startswith('HexSturmMathlib/'):
        continue
    old = subprocess.check_output(['git', 'show', tag + ':' + module['path']])
    assert hashlib.sha256(old).hexdigest() == module['reviewed_sha256']
    renamed = re.sub(rb'\b(Hex[A-Za-z0-9]*)Mathlib\b', rb'\1Theory', old)
    renamed = renamed.replace(b'hex-sturm-mathlib', b'hex-sturm-theory')
    current = module['path'].replace('HexSturmMathlib', 'HexSturmTheory')
    assert renamed == subprocess.check_output(['git', 'show', base + ':' + current]), current
for name, expected in binding['build_configuration']['unchanged_native_target_block_sha256'].items():
    pattern = r'(?m)^(?:lean_lib|lean_exe) ' + re.escape(name) + r' where[^\n]*(?:\n[ \t]+[^\n]*)*'
    block = re.search(pattern, Path('lakefile.lean').read_text()).group()
    assert hashlib.sha256(block.encode()).hexdigest() == expected, name
print(len(paths), 'scanned files;', sum(len(m['handwritten_declarations'])
      for m in modules), 'reviewed core declarations at the acceptance base')
PY
```

## User documentation and boundary

The [Verso chapter](../HexManual/Chapters/HexSturm.lean) explains the success
domain, counts versus sign sums, preparation, reduced queries, endpoint
retargeting, literal replay, transport and mathematical correspondence.
Its live examples build. The complete manual rendered successfully at the
same `3a9c721289b10bfc826887dc5aab3e2bc32bdfe1` source. All seven Sturm
sections, navigation, mathematical text, declaration cards and example code
were visually inspected at 1,440 and 390 pixels, with no document overflow.
There are no tables in this chapter. No tutorial is anchored to Sturm. The
[README](../HexSturm/README.md) states the computational/proof boundary and
unreleased status; its two quickstart guards are already exercised in
`conformance/HexSturm/Conformance.lean`.

The [publication plan](real-closure-publication.md) retains dependency pins,
candidate consumer checks and external distribution requirements. This
acceptance changes only HexSturm's remaining local phase counter. It does not
promote transitive dependencies, add released manifest entries or accept
unfinished tower/tactic owner contracts.
