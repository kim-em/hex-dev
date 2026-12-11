# Local signs versus infinitesimal sector samples: protocol

## Question and inputs

Compare two ways of obtaining the exact sign vector of the original family
`[X² - 2, X² - (2 + 2^(-k))]` on the open sector just above `sqrt(2)`, for
`k = 0, 4, 8, 12`, in the inputs of the
[matched sector sample comparison](../real-closure-samples/protocol.md).
Both arms must return `[1, -1]`. This finite comparison makes no asymptotic claim.

- Infinitesimal: unchanged from the earlier capture. Enlarge the lower
  boundary's algebraic context and add the new parameter to the transported
  lower root. Then evaluate the original coefficients through the composed
  inclusion.
- localSigns: `Sample.Region.localSigns` on the same bounded region. For each
  polynomial, `Root.rightSign` at the lower selected root finds the lowest
  nonzero Taylor coefficient: it evaluates successive derivatives at the
  root in that root's context, with no enlargement. The companion
  `Family.localSigns_eq` identifies these signs with the sector's signs for
  complete families.

Boundary preparation, startup, warmup, serialization and oracle checks happen
outside timing, as in the earlier protocol. Each timed call also forces the
sign of the arm's retained value.

## Capture schedule

Use `hexrealclosure_samples_bench` and run
`scripts/bench/collect_real_closure_samples.py <destination> --oracle-python <python> --alternatives localSigns`.
The `<destination>` must lie outside the checkout. The `<python>` interpreter
needs pinned Z3 and python-flint. The collector records this protocol for the
localSigns comparison.
Register six trial-major rounds. Each round visits gaps `0,4,8,12`, and each
gap runs the localSigns/infinitesimal pair as adjacent arms. The arm order
alternates AB/BA between rounds. Each invocation uses `--repeats 1
--min-total-seconds 0.5`.

Pin the run to one CPU through `scripts/bench/cpu_lease.py`. The CPU need not
be idle; host load is recorded as context. Retain every completed or failed
observation; do not discard, wait or retry automatically. At most one
unchanged rerun is allowed after an inconclusive result.

Before timing, freeze the source and check fresh functional output against
the committed sixteen-arm fixture and the pinned Z3/FLINT oracle. The oracle
checks the localSigns vector by evaluating at `sqrt(2) + ε` in an independent
one-infinitesimal RCF context.

## Analysis and limits

Report all six paired observations per gap, with medians, ranges and the
within-round paired ratios (`scripts/bench/analyze_real_closure_samples.py`).
The family has a rational base, a selected quadratic lower boundary and two
quadratic polynomials. One of them vanishes at the boundary, so localSigns
evaluates one derivative for it. Other sector kinds, multiplicities, tower
depths and ordinary-real reconstruction are outside this capture.
