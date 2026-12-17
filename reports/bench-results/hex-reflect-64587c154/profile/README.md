# Profile of `runConvertChar3`

`profile.sh`, run from the repository root on one leased CPU after
`lake build hexreflect_bench`, profiles `runConvertChar3` at `n = 8` and
`n = 12` with `perf record -e cycles:u` and writes the lean-bench output
(`run-8.txt`, `run-12.txt`), the self-time report by symbol (`symbols-8.txt`,
`symbols-12.txt`) and the context (`context.txt`). It explains the
inconclusive verdict in `reports/hex-reflect-performance.md`; it is not a phase
deliverable. The measured sources are those of `64587c154`; the commit in
`context.txt` differs from it in no measured source.
