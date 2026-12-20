# Kernel replay of powers in normalization (#11942)

Measurements behind `powRun`, `powPoly` and the regression probes in
`bench/HexReflect/ProofProbe/Power.lean`. Shared dev host, Lean 4.37.0, no CPU
pinning, other builds running. Every completed run is retained. Each kernel
probe (all but `one-term.txt`) times `addDecl` of one theorem around the kernel
check only, with `Elab.async false`
and `maxHeartbeats 0`, under
`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`; times are in
microseconds unless marked `ms`, `depth` is `(kernel) deep recursion detected`.

| file | what | driver, run with `lake lean <driver>` from the repository root |
|---|---|---|
| `impl-small.txt`, `impl-big.txt` | the implementation: A is core `Expr.toPoly r = p`, the kernel step of a proof before this change, B is `normalize none r = p`, both against the same normal form `p`; six blocks in alternating `AB`/`BA` order (`SET=small`, `SET=big`) | `ABr.lean.txt` |
| `impl-deep.txt` | the same past core's recursion limit, two blocks (`SET=deep B=2`) | `ABr.lean.txt` |
| `depth.txt` | the full proof (`reflectRingBatch`) on this branch, and core's normalization step, at lowered `maxRecDepth` (`CASES`, `DEPTHS`) | `Depth.lean.txt` |
| `squaring.txt` | prototype: squaring every power (B) against core's `Poly.pow` (A), six `AB`/`BA` blocks | `Squaring.lean.txt` with `T=0` |
| `hybrid-window.txt` | prototype: core's power below 256 and squaring above it, against core's power, two blocks | `Hybrid.lean.txt` with `T=256` |
| `forms-1-*.txt`, `forms-2-*.txt` | prototypes of the two linear forms against core's power, six blocks: `mode=1` forces the accumulator at every product, `mode=2` in runs of 64 (`M`, `T=64`, `C=small`/`big`) | `Forms.lean.txt` |
| `forms-deep.txt`, `forms-deep-large.txt` | both forms past core's limit, one block (`C=deep`, `NS=…`) | `Forms.lean.txt` |
| `one-term.txt` | not a kernel probe: native `normalizeM` on `(x+0)^(10^7)`, three calls, timed with `IO.monoNanosNow`, for the SPEC's §Budgets and declines; the record keeps the time and the first line of each printed result | `OneTerm.lean.txt` |

The prototypes were run at `6b56117878` (main before this change), where arm A,
`convertTerms?`, still normalizes with core's `Expr.toPoly`; run from a later
tree, arm A measures the new `normalize`. `mode=2` of `Forms.lean.txt` is the
form adopted, and one-term bases are squared as in `Squaring.lean.txt`. The
implementation drivers `ABr.lean.txt` and `Depth.lean.txt` name core's
`Expr.toPoly`/`Expr.toPolyC` explicitly for arm A.
