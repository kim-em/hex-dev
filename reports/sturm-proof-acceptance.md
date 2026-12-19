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
[current prepared-domain and root-count API](#prepared-domain-and-root-count-api)
assesses the public constructor and the declarations that use it.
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

## Prepared-domain and root-count API

At `8116528efb74269f6aee8ab3ba19f070fe33c1d1` the declarations below differ
from the individual assessments, which bind the `acceptance_base` revision.
Names are relative to `Hex.Sturm` for the core and to `HexSturmTheory` for
the companion.

| Declaration | Assessment |
| --- | --- |
| `PreparedDomain` | The public constructor `PreparedDomain.mk` takes the sign, head, endpoints and chain with three proofs: `endpoints_valid` (nonzero head and endpoint guards under the stored sign), `last_constant` (the stored chain ends in a nonzero constant) and `produced` (the stored chain equals `SignedRemainderChain.build sign (normalize sign) head 1`). These are exactly the two guards and the chain binding of `prepare`, so every value is the one preparation returns on its own inputs (`prepare_mk`). Serialized chain data cannot supply `produced` without a proof about the producer. The proof fields are propositions, so values with equal data are equal. Field projections of `mk` reduce by `rfl` and structure eta reassembles an existing value, so the core needs no separate restoration, projection or eta lemmas; conformance callers use the constructor and its projections directly. |
| `prepare_mk` | Given the constructor's proofs, preparation on the bound sign, head and endpoints returns exactly the constructed value. Each hypothesis is needed: `endpoints` and `last` decide the two branches of `prepare`, and `produced` identifies the stored chain with the one preparation builds. The value is assembled without executing preparation. |
| `rootCount` | Prepares the domain and converts `countPrepared` through `Int.toNat`. When the endpoint guard fails no chain is built; otherwise `prepare` builds the query-one chain once and a successful count uses it in both certificate positions. Domain failure is the failure of `prepare`. Under the companion's lawful interpretation the integer answer is a root-set cardinality (`query_count`), so the conversion loses nothing; for an arbitrary sign dictionary a negative integer converts to zero. |
| `rootCount_eq_query` | Whole-`Option` equality with `(query sign p 1 a b).map Int.toNat`, with no hypotheses on the sign or operations. Failure follows from `prepare_isSome`; success from `prepare_eq_some`, `query_prepared` and `countPrepared_eq`. It is a theorem rewrite, since `rootCount` does not unfold to the query. |
| `prepare_isSome` | Statement unchanged; the docstring states only the shared success domain of preparation and querying. |
| `PreparedDomain.changeOps` | Builds the target value with the public constructor, copying the data fields literally and rewriting the endpoint and producer proofs along the operation equalities. Validation is not rerun. |
| `PreparedDomain.changeOps_data` | Holds by `rfl`: the projections of the constructed value are the source's data fields. |
| `PreparedDomain.changeOps_self` | Holds by `rfl` through structure eta; identity transport returns the same value. |
| `prepared_domain` (companion) | Statement unchanged; the docstring covers every prepared value, including one built with the public constructor. The domain conclusion needs `domain.sign = sign` and the companion's interpretation and sign laws; the stored guards alone do not supply it. |
| `rootCount_eq` (companion) | Statement and hypotheses are unchanged. The proof rewrites `result` with `rootCount_eq_query` and then uses `query_count`. |
| `rootCount_isSome` (companion) | Statement and hypotheses are unchanged. The proof rewrites with `rootCount_eq_query` before `Option.isSome_map` and `query_isSome`. |
| `rootCount_query` (companion) | Statement and hypotheses are unchanged. The existence witness is `value.toNat`; its equation is closed through `rootCount_eq_query` and its round trip by `query_nonneg`. |
| `rootCount_map` (companion) | Statement and hypotheses are unchanged. Both `query` cases are closed through `rootCount_eq_query` and, for success, `query_nonneg`. |
| `rootCount_sturm` (companion) | Statement and hypotheses are unchanged. The proof rewrites `result` with `rootCount_eq_query` before `query_rat_count`. |

The names `PreparedDomain.ofChecked`, its projection and eta lemmas, and
`prepare_ofChecked` do not occur in any Lean source, SPEC, README, manual
chapter, test or conformance module. Outside this paragraph they occur only
in the retained review artifacts under `sturm-declaration-review/`, which
bind the acceptance base. The `PreparedDomain` docstring, the
[SPEC](../HexSturm/SPEC/hex-sturm.md), the [README](../HexSturm/README.md)
and the [Verso chapter](../HexManual/Chapters/HexSturm.lean) describe the
public constructor and its proof fields. The `rootCount` docstring and the
SPEC state that `rootCount` builds the query-one chain once. The native regression
comparison below binds its producer revision. The current `rootCount` body is
measured in [#12062](https://github.com/kim-em/hex-dev/pull/12062) by
`Hex.SturmFrontendBench.runCount`, with both arms built on base `07d3a662db`
and run as four trial-major AB/BA blocks on one CPU. All 16 pairs are faster
with the current body; the reported times fall from 53.6 to 38.7 ms at n=128,
255.8 to 184.9 ms at n=256, 1032.3 to 905.9 ms at n=512 and 4341.4 to
3360.5 ms at n=1024. The perf freshness step in `ci.yml` does not track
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
