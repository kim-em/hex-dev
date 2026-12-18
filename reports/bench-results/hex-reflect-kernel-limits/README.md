# Kernel and native limits on natural-number powers

The probes behind `Hex.Reflect.kernelNumeralBits` and `Hex.Reflect.natPow`
(`HexReflect/Convert.lean`). They import nothing but core; rerun them after a
toolchain change with `lean KernelLimits.lean.txt` and
`lean --run NativePow.lean.txt` (copied to `.lean` names), under
`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`.

| file | what |
|---|---|
| `KernelLimits.lean.txt`, `kernel-limits.txt` | `decide +kernel` on `Nat.pow` at exponents around `2 ^ 24` and at `2 ^ 32`, and on numerals of `2 ^ 29 + 1` and `2 ^ 30 + 1` bits built by `Nat.mul` |
| `NativePow.lean.txt`, `native-pow.txt` | compiled `Nat.pow` at the exponent `2 ^ 32` |

With Lean 4.37.0 at the default `LEAN_NAT_MAX_SIZE`:

- the kernel evaluates `Nat.pow` at the exponent `2 ^ 24`, including
  `3 ^ (2 ^ 24)`, and refuses it at `2 ^ 24 + 100` ("the result would exceed the
  maximum numeral size");
- the kernel refuses `Nat.pow` at the exponent `2 ^ 32`, even at base `1` ("its
  second argument does not fit in a 32-bit unsigned integer");
- `Nat.mul` has no exponent limit; the kernel accepts a numeral of `2 ^ 29 + 1`
  bits and refuses one of `2 ^ 30 + 1` bits ("the kernel refused a `Nat` numeral
  because its size exceeds the maximum");
- compiled `Nat.pow` of a base above `1` at the exponent `2 ^ 32` stops the
  process with "INTERNAL PANIC: Nat.pow exponent is too big".
