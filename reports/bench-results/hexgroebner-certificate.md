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

## Replay redesign: adjacent arms against #11082

Raw samples are in `hexgroebner-certificate-replay.jsonl` (field `label`:
`base` is the #11082 driver, `new` this branch). Each input ran the arms in
`AB` then `BA` order on one leased CPU (82 for the first three inputs, 163 for
the rest), with a 300 s cap on the whole driver run; every completed or timed
out sample is retained. Host load was 26–136 on 192 cores.

Where the replay cost went (cyclic7, before): of 11.3 s, 3.9 s was preflight
that evaluated the forward derivation and every S-polynomial once only to
charge for them; 2.3 s was the Boolean check evaluating the same derivation
again; 5.3 s was S-pair rows, of which 3.1 s formed the 84858 products
`q·gₖ` (12.2M terms) as canonical lists and 1.4 s summed them by repeated
list addition. The work units were dominated by a per-entry summation charge
that grows quadratically with the row length.

| input | arm | traced F4 work / ms | pair-witness work / ms | replay work / ms | `certifyWith` work / ms |
|---|---|---|---|---|---|
| katsura4 | base | 146k / 2 | 1.39M / 2 | 18.8M / 3 | 20.5M / 8 |
| katsura4 | new | 146k / 2 | 1.39M / 2 | 3.33M / 2 | 5.06M / 6 |
| kat8 | base | 16.1M / 102–106 | 1.96G / 2218–2236 | 32.8G / 1885–1900 | 34.8G / 4321–4350 |
| kat8 | new | 16.1M / 102–103 | 1.96G / 2248–2272 | 1.03G / 401 | 3.03G / 2809–2816 |
| cyclic7 | base | 159M / 682–683 | 5.10G / 6106–6109 | 117G / 11162–11341 | 123G / 17809–17875 |
| cyclic7 | new | 159M / 681–684 | 5.10G / 6083–6128 | 7.25G / 3586–3588 | 12.7G / 10607–10614 |

After the change, cyclic7 replay is 2.4 s for the single forward-derivation
replay (68614 additions merging 31M terms and 69145 scalings of 9.7M terms) and
0.7 s for S-pair rows. A native merge for derivation additions was measured at
1466 ms against 1707 ms for `addMod` on the same cyclic7 additions and was not
kept. The S-pair witness generation, not replay, now dominates `certifyWith`.

Previously failing inputs (stage times in seconds, from the driver's stage
reports before it was stopped):

| input | base | new |
|---|---|---|
| KLYZ13 | traced F4 `certificateExhausted .allocatedTerms` (2 samples) | timeout: candidate 88.7 / 102.0, traced F4 140.2 / 155.6 |
| dense-quadratic10 | traced F4 `certificateExhausted .allocatedTerms` (2 samples) | timeout: candidate 3.5 / 3.1, traced F4 9.6 / 9.0, reverse containment 2.6 / 2.4, pair witnesses unfinished |
| eco11 | traced F4 `certificateExhausted .allocatedTerms` (2 samples) | timeout: candidate 1.2 / 1.2, traced F4 5.0 / 5.1, reverse containment 0.9 / 0.9, pair witnesses unfinished |

With the term cap derived from `packedBytes`, traced F4 now completes on all
three. Within the cap, KLYZ13 spends the time in candidate production and
traced F4. dense-quadratic10 and eco11 spend more than 280 s generating S-pair
witnesses.

These arms were measured with #11082 at `683494b34`. In that driver the
standalone traced stage used the default term cap, which is why the base arm
stops on the three inputs above. After rebasing onto the later #11082 head
`4933adffe`, one `rebased` sample each (CPU 128) gave replay work 7.15G / 3633 ms
for cyclic7 and 1.02G / 407 ms for kat8, the same as the `new` arm. Pair-witness
time in those samples was 8.9 s for cyclic7 and 3.5 s for kat8.
