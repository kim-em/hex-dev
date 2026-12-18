# Kernel and native limits on natural-number powers

The probes behind `Hex.Reflect.kernelNumeralBits`, `Hex.Reflect.natPow` and
`Hex.Reflect.squaringBits` (`HexReflect/Convert.lean`). The first two import
nothing but core; rerun them after a toolchain change with
`lean KernelLimits.lean.txt` and `lean --run NativePow.lean.txt` (copied to
`.lean` names), and the third with `lake lean` inside the project, under
`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`.

| file | what |
|---|---|
| `KernelLimits.lean.txt`, `kernel-limits.txt` | `decide +kernel` on `Nat.pow` at exponents around `2 ^ 24` and at `2 ^ 32`, and on numerals of `2 ^ 29 + 1` and `2 ^ 30 + 1` bits built by `Nat.mul` |
| `NativePow.lean.txt`, `native-pow.txt` | compiled `Nat.pow` at the exponent `2 ^ 32` |
| `SquaringDepth.lean.txt`, `squaring-depth.txt` | the kernel replay of squaring a one-term base, `((1 ^ 1) ^ k) * x` with `checkProofs`, around the deep-recursion limit at `maxRecDepth` 128, 512 and 2048 (behind `Hex.Reflect.squaringBits`; it imports `HexReflect.ProofProbe.Support`, so run it with `lake lean` inside the project) |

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
- the kernel replays the squaring of a one-term base (`powSq`) one level of
  recursion per bit of the exponent and one more per set bit: at `maxRecDepth`
  `d` the last exponent replayed has about `3.2 * d` bits with one bit set and
  about `1.1 * d` to `1.2 * d` bits with every bit set, for `d` 128, 512 and 2048.
