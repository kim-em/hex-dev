# HexRealFormula duplicated-work fixes: paired AB/BA

A is main at `64eac1d1f`. B is `9ccb4b555`, whose compiled code is the same as the PR head (later commits change docstrings only). Each block ran both arms of `hexrealformula_bench run` on the 16 registrations whose compiled path the change touches, one after the other on one leased CPU, in the order AB, BA, AB, BA (`abba.sh.txt`). Every result hash agrees between the arms. `summary.py.txt` (run with `python3 summary.py.txt DIR`) produces the table below from the eight exports.

The ratio is B's median per-call time over A's, at the largest parameter in each block, and as the median over every parameter and block.

| Registration | Params | B/A at largest param, per block | Median B/A over all params and blocks | Hashes agree |
|---|---|---|---|---|
| `dag` | 64–2048 | 0.969 0.972 0.960 0.970 | 0.975 | yes |
| `decode` | 64–2048 | 0.834 0.836 0.830 0.826 | 0.834 | yes |
| `decodeTerms` | 256–8192 | 0.793 0.786 0.787 0.786 | 0.759 | yes |
| `drop` | 64–2048 | 0.985 0.993 0.976 0.985 | 0.969 | yes |
| `encode` | 64–2048 | 0.704 0.699 0.703 0.702 | 0.695 | yes |
| `move` | 64–2048 | 0.879 0.875 0.868 0.865 | 0.875 | yes |
| `prefixDecode` | 64–2048 | 0.694 0.699 0.710 0.698 | 0.740 | yes |
| `prefixEncode` | 64–2048 | 1.036 1.042 1.036 1.026 | 0.908 | yes |
| `prefixRename` | 64–2048 | 0.763 0.757 0.773 0.760 | 0.783 | yes |
| `rename` | 64–2048 | 0.886 0.891 0.891 0.886 | 0.894 | yes |
| `renameArity` | 64–2048 | 1.028 0.964 1.013 0.988 | 0.993 | yes |
| `renameTerms` | 32–1024 | 0.914 0.914 0.915 0.915 | 0.904 | yes |
| `support` | 64–2048 | 0.263 0.253 0.260 0.258 | 0.235 | yes |
| `supportArity` | 64–2048 | 0.643 0.668 0.644 0.648 | 0.659 | yes |
| `swap` | 64–2048 | 0.765 0.769 0.773 0.779 | 0.773 | yes |
| `validate` | 64–2048 | 0.960 0.966 0.893 0.951 | 0.935 | yes |

`renameArity` renames one term at arity `n`, where tabulating the map would cost as much as the scatter it serves; a formula with at most one term renames through `MvPoly.rename` directly, and the ratio is 0.96–1.03. `prefixEncode` is 2.6–4.2% slower at the largest parameter (2048 binders) and faster below it, with median ratio 0.91 over all parameters.
