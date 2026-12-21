# Stage `r₂` in the `RationalFn Rat` arm: sampled attribution

One run of the frozen After `hexrealclosure_tower functional clean 5` was
sampled with `eu-stack` and killed at 300 s, using
[sample-process.sh](sample-process.sh), which sleeps 2 s between sampling
attempts; the retained timestamps show 106 two-second and 28 three-second
gaps. The run was separate from the
capture, pinned to a CPU drawn with `shuf -i 96-191` (101), and run under
`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`.
[stacks-after-clean.meta](stacks-after-clean.meta) records the CPU, load,
command and exit status 137. The run logged `STAGE` markers for `r₀` and
`r₁` ([stacks-after-clean.stderr](stacks-after-clean.stderr)). Every sample
with Hex frames is inside Yun's decomposition of the `r₂` head, below. Of the 135 samples, 129 have Hex frames.

[aggregate-after-clean.txt](aggregate-after-clean.txt) is the output of
`../../real-closure-metitarski-dispatch/attribution/aggregate.py` on the
decompressed stacks. Its `-- leaf` section counts the samples whose
innermost frame is the named one; its `-- inclusive` section counts the
samples whose stack contains the frame anywhere. The table uses inclusive
counts:

| Inclusive frame | Samples of 129 |
| --- | --- |
| `Yun.decomposeRaw` → `Scaled.monicGcd` → `Scaled.modInv` (Yun's gcd over the `r₁` field, for the `r₂` head) | 129 |
| `Algebraic.Element.ofPoly` → `Algebraic.Context.signPoly` | 128 |
| `Algebraic.Context.signQuery` (BKR sign determination) | 124 |
| `SignDet.buildTree` | 69 |
| `ZPoly.ratGcd` (the rational-polynomial gcd entry used by `RationalFn Rat`) | 64 |
| `Sturm.certifyPrepared` | 62 |
| `SignedRemainderChain.build` | 61 |
| `SignDet.Replay.check` | 55 |

[levels-after-clean.txt](levels-after-clean.txt), from
[levels.py](levels.py), counts the nested `signPoly` frames in each sampled
stack and how many of them lie above the `signQuery` frame:
- 85 samples have two nested `signPoly` frames and a `signQuery` under both,
  so the query is the inner one's;
- 39 samples have one `signPoly` frame with the query under it;
- 5 samples have no `signQuery` frame: 3 with two `signPoly` frames, 1 with
  one and 1 with none.

Those 85 stacks are arithmetic in the `r₁` field whose `ofPoly` zero
test needs the sign of an `r₀`-field coefficient. That inner `r₀` query
takes the BKR fallback.

`ZPoly.ratGcd`, the rational-polynomial gcd entry used by `RationalFn Rat`,
appears in 64 samples, 61 of them inside a `signQuery`. Its integer
dispatcher has several routes; Brown's modular loop (`ZPoly.brownLoop`) is
active in 56 samples, 54 of them inside a `signQuery`. Inclusive
samples do not separate gcd time from the rest of the BKR work, and the run
recorded no query counts or sizes, so the samples do not apportion the `r₂`
cost further.
