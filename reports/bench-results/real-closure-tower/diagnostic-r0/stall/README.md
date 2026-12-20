# Clean-arm `r₂` stall in the modified-`r₀` diagnostic

**Measured.** The [modified-`r₀` diagnostic](../README.md), clean arm only
(no level reduces stored values), one run per command on one leased CPU.
This is not the Phase-4 tower and is outside decision D-D.

**Instrumentation.** [instrumentation-stall.patch](instrumentation-stall.patch)
is the final scratch diff against `a3631743541c4e289ffb20101001c12322d4b755`,
including the new profiler module `HexRealClosure/Prof.lean`.
It adds three things to the timers of the diagnostic:
- a stack of open timers, printed every 30 s by a separate thread (`STACK` lines);
- operand sizes in the names of `r₀` product timers;
- a replacement `r₀` product enabled by `CLEARMUL`, with standalone `micro`
  modes (`new`, `old`, `prod`, `gcd0`) on captured operands.

The runs:
- [stack.stderr](stack.stderr) ([run7.sh](run7.sh)) used the timers and the stack only,
  with no operand sizes.
- [run13.sh](run13.sh) ([run13.log](run13.log)) ran the rest with the whole patch and
  `DESCGCD=0`, as three chains on three leased CPUs: [sizes.stderr](sizes.stderr) (operand
  sizes), [lever-c.stderr](lever-c.stderr) (the replacement product), and
  [capture.stderr](capture.stderr) (operand capture before the product) followed on the same
  CPU by the `new` and `old` micro modes ([micro-full.stderr](micro-full.stderr)) and the
  `prod` and `gcd0` modes ([micro-parts.stdout](micro-parts.stdout)). Each `.stderr` file
  starts with the `DESCGCD=0` line the harness prints.

`DESCGCD=0` turns off the size describer's optional run-time coprimality check, a `ℚ[ε]` gcd
of each logged coefficient that would otherwise run inside the timer naming the operands.

In a size entry `nA/dB/bC`:
- `A` and `B` are the `ε`-degrees of the numerator and denominator of one `ℚ(ε)` coefficient.
- `C` is the largest bit length of any of their rational coefficients, where
  the bit length of a rational is the larger of the bit lengths of its
  numerator and denominator (also in [gcdcheck.py](gcdcheck.py)).
- Coprimality of each numerator and denominator is checked offline, in [gcdcheck.py](gcdcheck.py).

**Where the clean arm stalls.** [stack.stderr](stack.stderr) is a separate
900 s rerun of the diagnostic's clean arm. About 465 s after the `r₂`
`assemble` timer opens, the stack becomes
`assemble > yun > signPoly > intervalSign > polyMul`, and that single
`polyMul` timer is still open at the last sample, 401 s after it opened.

The call chain, read from the source:
1. During Yun's coefficient arithmetic on the `r₂` polynomial over the `r₁`
   field, `Element.ofPoly` packs each new `r₁` result by calling the `r₁`
   context's `Context.signPoly`, whose query polynomial has `r₀`-field
   coefficients. The exact Yun operation was not recorded.
2. The stack places the product directly inside `Context.intervalSign?`
   (`HexRealClosure/Algebraic.lean`). By inference from the source, it is one
   of that function's `r₀` multiplications. The function evaluates
   polynomials at `r₀`-field points by Horner's rule: the linear query at
   the descriptor endpoints, and in `Context.rootSide` the defining polynomial
   at the query's zero (which `Context.rootSide` forms with one more
   multiplication) and, when that value is nonzero, at the upper endpoint.
3. Each Horner step includes an `r₀` `Element.mul`, which is a `DensePoly ℚ(ε)`
   product of the two stored `r₀` representatives followed by `Element.ofPoly`.

In [sizes.stderr](sizes.stderr) (600 s cap) the product open at the last
stack sample has the following operand sizes; the 900 s stack run recorded no sizes. In the separate capture below, the
captured operands are the same stored `r₀` value and share one
denominator:
- 11 coefficients in `r₀`'s variable, so degree 10 against a defining
  polynomial of degree 4;
- monic denominators of `ε`-degree 30;
- numerators of `ε`-degree 20–30;
- rational coefficients of up to 119 bits.

Degree 10 is permitted:
- `HexRealClosure/SPEC/hex-real-closure.md` imposes no unconditional bound `degree q < degree p` (only the monic clean retention path has it) on
  stored representatives.
- `SPEC/real-closure-execution.md` excludes a global degree bound.
- The ablation's clean arm is the arm in which no monic clean defining
  polynomial reduces stored values (`Context.reduce` returns its input when
  `canReduce` is false; `r₀` logs `canReduce=false`).

**Product with cleared denominators.** `clearMul` in the patch keeps the
`ℚ(ε)[X]` value. It works in three steps:
1. Multiply each operand by the lcm of its coefficient denominators, so the
   operand lies in `ℚ[ε][X]`.
2. Form the product and its sums with no polynomial gcds (the rational
   coefficient arithmetic still reduces integer fractions).
3. Normalize each output coefficient once, against the product of the two lcms.

For the 11×11 square that is 21 normalizations. Results:

- [lever-c.stderr](lever-c.stderr) (900 s cap): the
  `r₀` and `r₁` `STAGE` payloads are identical to those of the earlier
  diagnostic runs.
  - `r₁` takes 3.42 s, against 3.97 s in [sizes.stderr](sizes.stderr) on another
    CPU at the same time. This comparison is unpaired.
  - `r₂` does not complete. A product with the same operand sizes is open in the
    last stack sample, inside a `clearMul` timer still open 400 s after it opened.
- [capture.stderr](capture.stderr) (600 s cap) wrote
  to [operands.txt](operands.txt), before multiplying, the operands of the
  first product with at least 11 coefficients in each operand. Its size
  summaries match those of the open product in [sizes.stderr](sizes.stderr),
  a separate run; operand equality is established only for this capture.
  - [micro-full.stderr](micro-full.stderr): all 22 operand coefficients share
    one denominator of `ε`-degree 30. Neither the production product (`old`)
    nor `clearMul` (`new`) reported a completed product before its 1200 s
    cap, which covers the whole command including operand parsing.
    Each mode logged its start line. The standard output
    [micro-full.stdout](micro-full.stdout) is empty, and the job log
    [run13.log](run13.log) records exit status 124 (timeout) for both modes.
  - [micro-parts.stdout](micro-parts.stdout) gives two separate measurements: `prod`, the
    cleared convolution using the operands' common denominator directly
    (without the lcm setup of `clearMul`), and `gcd0`, the first output
    normalization. The cleared products and sums take 172 ms in `prod` and 170 ms again inside `gcd0`, and give 21
    numerators of `ε`-degree 40–60 over a denominator of `ε`-degree 60. The
    first full normalization, `RationalFn.ofFraction?` on the degree-56
    numerator and that denominator (gcd, exact divisions and monic scaling),
    takes 168 s.
- [gcdcheck.py](gcdcheck.py) ([gcdcheck.txt](gcdcheck.txt)) is a functional
  SymPy check of the same 21 fractions, with no timing. It confirms that
  the two operands are equal. Every numerator is coprime to the degree-60
  denominator, and the rational coefficients of the numerators reach 238
  bits. The operands' common degree-30 denominator has four irreducible
  factors, of degrees 4, 4, 6 and 6, with multiplicities 1, 2, 1 and 2.

**Disposition.** Diagnostic only.
- Reduction of the `ℚ(ε)` coefficients is not missing: every operand is coprime by construction and by [gcdcheck.txt](gcdcheck.txt).
- The 900 s clean run with the product with cleared denominators
  ([lever-c.stderr](lever-c.stderr)) logged no `r₂` completion and still had a
  `clearMul` call open at its final stack sample.
- On the captured operands, in separate measurements, the cleared
  convolution takes 0.17 s and the first full output normalization takes
  168 s.
- The production product's internal split was not timed.
