# HexGroebner certification stages

Raw samples are in `hexgroebner-certificate.jsonl`, measured at revision
`683494b34`. Later witness-generation and replay charges (exponent widths,
boxed tables, LCM temporaries) raise the reported work units, e.g. cyclic4
pair-witness work from 24.5k to 32.3k and `certifyWith` work from 706k to
721k. Each record holds one run of
`scripts/bench/groebner_certify.py`, pinned with `taskset -c 79` on the shared
host, with the load average recorded before and after the run. Wall-clock
values are specific to this host, which had a load of 20–60 on 192 cores. Work
is reported as `Usage.work` units. The small systems are cyclic4, cyclic5,
katsura3 and katsura4 over p = 32003 in grevlex, measured three times each.
Corpus inputs are the `-15` (p = 32003) members of the fixed F4 corpus,
measured once each with a 300 s cap.

Checked work, wall time (ms), and kernel time for the literal `decide +kernel`
proof (s, measured as the full file minus the same file without the theorem):

| input | basis / terms | traced F4 work | pair-witness work | replay work | `certifyWith` work | `certifyWith` ms | kernel s |
|---|---|---|---|---|---|---|---|
| cyclic4 | 7 / 30 | 23.9k | 24.5k | 623k | 706k | 1.0 | 0.68–0.82 |
| katsura3 | 7 / 49 | 33.4k | 96.7k | 1.88M | 2.06M | 1.5 | 2.1–2.4 |
| katsura4 | 13 / 168 | 146k | 1.39M | 18.8M | 20.5M | 7.9 | 23.6–24.5 |
| cyclic5 | 20 / 232 | 389k | 1.43M | 21.9M | 24.0M | 13.2 | 87–98 |
| minrank q4 | 15 / 477 | 213k | 2.17M | 33.8M | 36.7M | 13 | – |
| dense-quadratic6 | 39 / 1989 | 2.76M | 146M | 2.07G | 2.22G | 402 | – |
| kat8 | 74 / 6823 | 16.1M | 1.96G | 32.8G | 34.8G | 4445 | – |
| cyclic7 | 209 / 27185 | 159M | 5.10G | 117G | 123G | 18085 | – |

Wall time (ms) by stage, each row from a single record (dense-quadratic8: its
second record, which raised the standalone replay byte cap to `2^50`):

| input | candidate | traced F4 | reverse containment | pair witnesses | guided F4 | native replay |
|---|---|---|---|---|---|---|
| kat8 | 27 | 104 | 24 | 2248 | 101 | 1947 |
| cyclic7 | 283 | 692 | 149 | 6030 | 661 | 11347 |
| dense-quadratic8 | 94 | 335 | 95 | 18511 | 327 | 15404 |

Certificate shape:
- kat8: 376 reduce rows, 1606 chain entries and 719 coprime pairs out of 2701 pairs; 88k quotient terms.
- cyclic7: 946 reduce rows, 18720 chain entries and 2070 coprime pairs out of 21736 pairs; 126k quotient terms, compared with 9.13M dense cofactor slots.

Inputs not measured:
- Timed out at 300 s: KLYZ12, KLYZ22, cyclic9, cyclic10, eco14, eco15, kat14 and kat15.
- KLYZ13, dense-quadratic10 and eco11: traced F4 stops with `certificateExhausted .allocatedTerms`, because they hit the default forward-derivation cap `termLimit := 1000000` in `Producer.resumeWith`.
- dense-quadratic8: `certifyWith` is exhausted under the driver's limits.
