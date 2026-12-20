# MetiTarski second-stage attribution

Thread-stack samples of the lean-bench child running
`Hex.RealClosure.Bench.measureMetiSecond` from the capture's
`hexrealclosure_bench` snapshot, one degree per run (`--param-schedule auto`
with equal floor and ceiling, 60-second inner target). `sample-child.sh` takes
an `eu-stack` sample of every `_child` process about every 0.2 seconds;
`aggregate.py` keeps the first thread with Hex frames in each sample and counts
each function once per sample (inclusive). Samples include setup and
autotuning probes as well as timed batches, so these are shares of child
activity, not of the timed region alone. The raw stacks are retained as
`stacks-n3.txt.gz` and `stacks-n9.txt.gz`.

```sh
gzip -dc stacks-n9.txt.gz > /var/tmp/stacks-n9.txt
python3 -I aggregate.py /var/tmp/stacks-n9.txt 400
```

Inclusive samples among those with Hex frames:

| Frame | n = 3 (70) | n = 9 (72) |
| --- | --- | --- |
| `Tower.Context.roots?` | 70 | 72 |
| `Algebraic.Context.signPoly` | 67 | 72 |
| `Sturm.queryPrepared` | 66 | 70 |
| `SignedRemainderChain.build` | 50 | 58 |
| `Isolation.complete?` | 41 | 55 |
| `SignDet.Replay.check` (singleton completion: `SignDet.buildPrepared`, `RawDescriptor.check`, `Descriptor.ofReplay?`) | 27 | 33 |
| `Algebraic.Element.mul` | 22 | 17 |
| `Yun.decomposeRaw` | 14 | 8 |

At both degrees nearly every sample lies in a sign of a `ℚ(α)` element, which
runs a prepared Sturm query over the degree-15 head and builds its signed
remainder chain. The shares are similar at the two degrees, consistent with
the flat medians of the capture. The samples include setup, warm-up and
autotuning probes. They locate sampled child activity, not the timed region
alone, and they do not explain the 3% median difference. They do not separate
rational from full sign determinations, and they do not measure operand bit
sizes.
