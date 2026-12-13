# Automatic native ECPP fallback

The allocation in `allocation-v1.json` was fixed before this feasibility run.
It uses seed 0 for every subject, 1024 candidates, 4096 charged factor-work
units and 1000000 scalar additions, with the other stated finite caps over
`public512Budget`. `driver-v1.patch` applies the allocation to the existing
Mathlib-free `hexecpp_native` driver; build with `lake build hexecpp_native`,
then pass `SUBJECT 0 automatic`. The frozen corpus is
`../native512/corpus-v1.json`; its digest and the source revision are retained.

`native512-feasibility-v1.json` retains every completed sample in corpus order
on one automatically leased CPU of the shared host. Successful records contain
all compact rows and terminal certificate data, checks, counters, timings and
random state. The large expanded constructor rendering is addressed by SHA-256;
its original raw sample remains retained in `/tmp/hex-auto512-probe.json` on the
measurement host. No completed sample was discarded or rerun.

The allocation succeeds on four of eight tuning subjects and two of eight
holdout subjects. The held-out gains are ordinary-0 and ordinary-3, both beyond
full Pocklington construction with its registered ECM retry in the existing
native512 corpus comparison. Fixed seed 0 is different from that earlier
experiment's per-case seeds; coverage is not inferred from that experiment.
Holdout native search ranges from 67 ms to 2.51 s on this host. The two successful
holdout searches take 1.54 s and 1.65 s and use genuine elliptic rows. These are
computational feasibility observations, not accepted whole-tactic performance
claims, a completeness guarantee, or evidence for default Lean resource limits.

Implementation acceptance still requires the complete Pocklington/ECM/ECPP
portfolio, exact suggestions, finite-option kernel proofs, fresh replay without
production, and retained adjacent comparisons including unsuccessful cases.
The explicit native512 proof-cost evidence remains relevant: its fresh-module
kernel proof median is 23.436 s against a 5.346 s import/numeral baseline on the
recorded host. Reducing search allocation does not remove kernel replay cost.

# Implementation evidence

All runs below were made on one shared development host, recorded as
`dev-desktop`, with each worker pinned to one automatically leased CPU. The
recorded CPU and load average are context, not a filter. Every completed
sample is retained; nothing was rerun.

The whole-tactic runs use `scripts/bench/ecpp_auto_portfolio.py`. For each
of the 145 corpus subjects of at most 512 bits, two fresh modules elaborate
`theorem t : Nat.Prime N := by primality?` under default Lean options:

- `P` imports HexIntFactor, `HexECPPTheory.Compact` and
  `HexPrimalityTheory.NormNum`;
- `A` imports the same modules and `HexECPPTheory.Auto`.

The two arms run adjacently and alternate `PA`/`AP` order from case to case.
Each suggestion is then replayed verbatim in a fresh module that imports only
`HexECPPTheory.Compact`, after an import-only baseline module. Times below
are from the `MEASURE` wrapper around the tactic, or from replay wall time
minus the baseline. `summarize.py RUN.json` prints the tables.

| file | `earlyBits` | subjects |
|---|---|---|
| `portfolio-early256-v1.json` | 256 (first draft) | 145 |
| `portfolio-early0-v1.json` | 0 (ECPP first everywhere) | 69 of at most 256 bits |
| `portfolio-early160-v1.json` | 160 (adopted) | 145 |
| `portfolio-early256-aborted-v1.json` | 256 | 16; aborted |

The aborted run is retained as well. Editing `lakefile.lean` in its checkout
during the run made concurrent Lake builds fail on the configuration lock,
so its errors do not measure `primality?`. The other runs used separate
checkout copies; their recorded `source` is the branch commit, plus
uncommitted edits where marked `dirty`, which changed only `earlyBits`.

## Threshold

In the first draft, ECPP ran first only above 256 bits. With that draft,
11 subjects of 164–233 bits fail differently with and without Auto: without
it, construction reports exhaustion; with it, the phase check before the late
producer reports a heartbeat timeout. A complete default construction
exhaustion spends about 2.1 million heartbeats (the `heartbeats` field, in
thousandths), about ten times the default `maxHeartbeats 200000`. Construction
is compiled code with no polling inside the call, so the overrun is observed
only at the next check. The late fallback is therefore unreachable under
default options after a full construction run. It is still reached after a
reduced `maxAttempts` (pinned in `AutoConformance`) or under a raised finite
`maxHeartbeats`.

The `earlyBits := 0` run measures ECPP first on every subject of at most
256 bits, adjacent to construction:

| bits | n | construction proves | ECPP first proves | via ECPP |
|---|---|---|---|---|
| 60–67 | 12 | 12 | 12 | 5 |
| 74–100 | 12 | 12 | 12 | 8 |
| 107–133 | 12 | 12 | 12 | 5 |
| 164–167 | 10 | 7 | 9 | 6 |
| 197–200 | 10 | 5 | 9 | 9 |
| 231–233 | 10 | 5 | 8 | 7 |
| 255–256 | 3 | 2 | 3 | 3 |

Construction proves every corpus subject of at most 133 bits, with a median
tactic time of at most 0.1 s per band. ECPP first there gains nothing and
replaces 18 of 36 Pocklington suggestions. From the 164-bit band upward,
ECPP first proves 10 subjects that construction does not, and loses none.
The adopted threshold, 160 bits, lies between the last band where
construction proves everything and the first band where it does not.

## Results at the adopted threshold

`portfolio-early160-v1.json`:

| bits | n | without Auto | with Auto | via ECPP | tactic s, median | ECPP replay s over baseline, median |
|---|---|---|---|---|---|---|
| 60–67 | 12 | 12 | 12 | 0 | 0.0 | – |
| 74–100 | 12 | 12 | 12 | 0 | 0.1 | – |
| 107–133 | 12 | 12 | 12 | 0 | 0.1 | – |
| 164–167 | 10 | 7 | 9 | 6 | 0.4 | 0.4 |
| 197–200 | 10 | 5 | 9 | 9 | 0.8 | 0.6 |
| 231–233 | 10 | 5 | 8 | 7 | 1.2 | 0.9 |
| 255–256 | 3 | 2 | 3 | 3 | 1.8 | 1.7 |
| 263–266 | 10 | 3 | 9 | 9 | 2.2 | 1.6 |
| 296–299 | 10 | 4 | 10 | 10 | 2.6 | 2.5 |
| 329–333 | 11 | 2 | 9 | 9 | 4.7 | 3.4 |
| 380–384 | 12 | 4 | 9 | 8 | 5.1 | 4.2 |
| 410 | 1 | 1 | 1 | 0 | 0.0 | – |
| 429–432 | 10 | 1 | 8 | 7 | 7.7 | 6.6 |
| 448 | 1 | 1 | 1 | 0 | 3.8 | – |
| 480–482 | 10 | 0 | 6 | 6 | 11.6 | 9.9 |
| 495 | 1 | 0 | 0 | 0 | 264.4 | – |
| 509–511 | 10 | 2 | 4 | 3 | 189.7 | 9.5 |
| all | 145 | 73 | 122 | 77 | | |

The tactic column is for the arm with Auto, over all subjects in the band.

- **Coverage.** With Auto, `primality?` proves 122 of 145 subjects under
  default options, against 73 without it. That is 49 gains and no losses.
- **Suggestions.** Every one of the 36 construction successes of at most 160
  bits keeps its exact suggestion. 28 construction successes above 160 bits
  receive an ECPP suggestion instead.
- **Replay.** All 195 suggestions replay in a fresh module importing only
  Compact. ECPP replays cost 0.0–12.5 s over the baseline (median 2.6 s), and
  Pocklington replays −0.4–0.4 s.
- **Cost of a success.** Successful ECPP tactic runs take 0.2–13.0 s
  (median 2.7 s) and 1.9–84.6 million raw heartbeats, within the default
  limit.
- **Cost of a failure.** Failures take 67–272 s with Auto and 26–272 s
  without it; the time is dominated by construction.
- **Heartbeats.** One construction success (random-100-2, 333 bits) exceeds
  the default heartbeats in both arms; ECPP exhausts its allocation first.
- **Earlier draft.** At `earlyBits := 256` the same corpus gave 112 against 73.

## Native search

`lean_lib HexECPP` is precompiled so that Auto's search runs as native code
inside the elaborator. `scripts/bench/ecpp_auto_native.py` times
`Hex.ECPP.Auto.search` in a fresh module:

- arm `N` uses this checkout;
- arm `I` uses a copy whose HexECPP library is not precompiled, so the search
  is interpreted.

It ran four adjacent pairs alternating `IN`/`NI` on one CPU. All samples are in
`native-search-v1.json`:

| subject | outcome | interpreted s | native s |
|---|---|---|---|
| random-145-1 (482 bits) | success | 6.37–7.18 | 2.72–2.84 |
| hard-145-3 (480 bits) | candidate exhaustion | 7.85–8.81 | 3.84–4.30 |

Interpreted search exceeds the 5-second operational cap; native search stays
within it. An earlier invocation only touched the probe file, so Lake replayed
cached output and measured nothing. It produced no samples. The script now
changes the file's content before each build.

The compiled corpus outcomes in `search-v1.jsonl` come from
`hexecpp_native SUBJECT 0 auto`. They give 114 successes, a maximum
successful search of 3.0 s and a maximum unsuccessful search of 4.3 s.
`scripts/ci/check_ecpp_auto.py` rechecks the cases marked `ci` in CI.
