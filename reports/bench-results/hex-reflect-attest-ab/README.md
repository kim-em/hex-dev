# HexReflect attestation: paired cost check

Adjacent `AB BA AB BA` blocks on one leased CPU of the shared build host
(`ab_key.sh.txt`), each arm running `hexreflect_bench run
Hex.ReflectBench.runSession Hex.ReflectBench.runConvert` with lean-bench's
default schedule. Arm A is `main` at `58383ddd1`, whose `HexReflect`,
`HexMvPoly` and bench sources are those of `fd00cad1d`; arm B is the
attestation branch at the commit named by the directory. B adds the seal name,
the session name on reified values, the auxiliary instances in the conversion
key and square-and-multiply `satPow`.

Per-rung B/A ratio of the medians over the four blocks:

| Registration | Rung | `f4cd1a127` | `cda62cd0c` |
| --- | ---: | ---: | ---: |
| `runConvert` | 8 | 0.995 | 0.999 |
| `runConvert` | 10 | 1.000 | 0.992 |
| `runConvert` | 12 | 0.991 | 0.994 |
| `runSession` | 256 | 0.967 | 0.994 |
| `runSession` | 1024 | 0.967 | 1.010 |
| `runSession` | 2048 | 1.013 | 1.011 |
| `runSession` | 4096 | 0.995 | 1.005 |

Every ratio is within the blocks' spread: the changes cost nothing measurable.
