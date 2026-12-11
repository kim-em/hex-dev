# F4 pair installation: one in-place scan record

Gebauer–Möller installation is the largest Lean-side cost on the medium
systems after the unboxed loops of [hexgroebner-orchestration.md](hexgroebner-orchestration.md):
about 600 ns per considered pair on Cyclic-7, a fifth to a quarter of Cyclic-7
and Noon-7 samples. This change keeps the scan's retained indices, equal-LCM
slots, chosen pairs and product flags in one record whose arrays the generated
C extends in place, hoists the new element's leading monomial, degree and sugar
out of the loop, and
constructs a `CriticalPair` only when it becomes a slot's chosen pair. LCMs are
still interned natively; pair selection, criteria, work charges and exhaustion
prefixes are unchanged.

On every measured process the complete reduced basis and all counters,
including `work` and `allocatedBytes`, equal the baseline. A further 120 runs
with random `--work` limits, half also with `--pairs 700`, on Katsura-8 and
Noon-5 produce byte-identical exhaustion results. The F4 and matrix emitter
outputs equal the committed fixtures; all HexGroebner conformance modules
build; `hexgroebner_sampling_checks`, `check_groebner_driver.py` and
`check_groebner_sampling.py` pass. The certificate producer installs pairs
through the same function.

## Matched measurement

A is `15378da15` (the unboxed-loop change, PR #11068); B is `52202f81f`. The
build, inputs, protocol and runner are as in the
[orchestration report](hexgroebner-orchestration.md). Each input runs six
adjacent pairs alternating AB/BA on leased CPU 124 of the shared AMD EPYC 9R14
host. All 168 completed samples are retained; none was repeated or
discarded. The 1-minute load average before each process ranged 22.7–26.5.

| Input | Pairs | Median A candidate ms | Candidate B/A | Pair range | Process B/A | Peak RSS A/B KiB | Median 1-min load |
|---|---:|---:|---:|---|---:|---:|---:|
| cyclic7-31 | 6 | 269.9 | 0.9919 | 0.9631–1.0115 | 0.9920 | 23112/23136 | 22.7 |
| cyclic7-15 | 6 | 264.8 | 0.9881 | 0.9700–1.0025 | 0.9883 | 21576/21624 | 22.8 |
| cyclic7-2 | 6 | 169.0 | 0.9786 | 0.9769–0.9806 | 0.9796 | 15400/15448 | 22.9 |
| kat8-31 | 6 | 25.4 | 0.9998 | 0.9902–1.0153 | 0.9999 | 10800/10848 | 22.9 |
| kat8-15 | 6 | 25.3 | 0.9930 | 0.9794–1.0105 | 0.9953 | 10824/10872 | 22.9 |
| eco11-31 | 6 | 1187.6 | 0.9903 | 0.9768–1.0079 | 0.9902 | 50680/49196 | 23.9 |
| eco11-15 | 6 | 1136.5 | 1.0059 | 0.9390–1.0734 | 1.0060 | 49188/50764 | 24.2 |
| eco11-2 | 6 | 121.9 | 0.9930 | 0.9737–1.0232 | 0.9909 | 15432/15456 | 25.3 |
| noon6-31 | 6 | 57.3 | 0.9807 | 0.9650–0.9995 | 0.9872 | 13872/13944 | 25.3 |
| noon6-15 | 6 | 57.3 | 0.9717 | 0.9093–0.9877 | 0.9697 | 12328/12408 | 25.3 |
| noon7-31 | 6 | 326.3 | 0.9585 | 0.8996–0.9838 | 0.9596 | 32320/32352 | 26.4 |
| noon7-15 | 6 | 320.2 | 0.9821 | 0.9108–1.0444 | 0.9797 | 33840/30808 | 26.4 |
| reimer6-31 | 6 | 82.7 | 0.9981 | 0.9815–1.0269 | 0.9981 | 15432/15456 | 26.1 |
| reimer6-15 | 6 | 80.6 | 0.9894 | 0.9638–0.9979 | 0.9843 | 15408/15456 | 26.1 |

| Family | Candidate B/A |
|---|---:|
| cyclic | 0.9862 |
| kat | 0.9964 |
| eco | 0.9964 |
| noon | 0.9732 |
| reimer | 0.9938 |
| equal-family mean | 0.9891 |

The gain is concentrated where installation is heaviest (Noon, Cyclic). Eco-11
over p = 32003 has one 1.0734 pair; Eco is dominated by elimination. These are
development-suite observations on one shared host, not acceptance evidence.

Capsule [raw/orchestration-install-52202f81f.tar.gz](raw/orchestration-install-52202f81f.tar.gz)
(SHA-256 `6e37737e73a24d1dc45bb48e36409192bf6c68193561c870ae77467634f6d60d`) retains every sample and the campaign metadata. Recompute the
table with `python3 scripts/bench/groebner_ab.py summary <extracted>/campaign`.
This change is part of [#10987](https://github.com/kim-em/hex-dev/issues/10987).
