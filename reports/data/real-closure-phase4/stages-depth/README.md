# Depth-case replay and producer stages

Six-round trial-major `hexrealclosure_tables` capture of the `tower`,
`reconstruct`, `frame`, `complete` and `child` stages of `depth1`–`depth3`,
with stage order reversed on odd rounds, collected by

```bash
python3 scripts/bench/real_closure_tables.py timings DEST --plan stages \
  --cases depth1,depth2,depth3 --arms tower,reconstruct,frame,complete,child --rounds 6
```

Measured at `ffd0cd6888`. `manifest.json` records the CPU, load, binary SHA-256 and
every command; each run keeps its lean-bench export and output. The analysis
is `../stages-depth-analysis.json`, and the results are in the
[Phase-4 report](../../../real-closure-phase4.md#certificate-sizes-and-sharing).
