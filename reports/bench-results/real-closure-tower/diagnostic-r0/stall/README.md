# Clean-arm `r₂` stall in the modified-`r₀` diagnostic

**Measured.** The [modified-`r₀` diagnostic](../README.md), clean arm only
(no level reduces stored values), one run per command on one leased CPU.
This is not the Phase-4 tower and is outside decision D-D.

**Instrumentation.** [instrumentation-stall.patch](instrumentation-stall.patch)
is the final scratch diff against `a3631743541c4e289ffb20101001c12322d4b755`.
It adds three things to the timers of the diagnostic:
- a stack of open timers, printed every 30 s by a separate thread (`STACK` lines);
- operand sizes in the names of `r₀` product timers;
- a replacement `r₀` product enabled by `CLEARMUL`, with standalone `micro` modes.

The runs used the patch in stages:
- [stack.stderr](stack.stderr) ([run7.sh](run7.sh)) used the timers and the stack only.
- [sizes.stderr](sizes.stderr) ([run8.sh](run8.sh)) added the operand sizes.
- The remaining runs used the whole patch.

In a size entry `nA/dB/bC/g1`:
- `A` and `B` are the `ε`-degrees of the numerator and denominator of one `ℚ(ε)` coefficient.
- `C` is the largest bit length of any of their rational coefficients.
- `g1` records that the numerator and denominator were checked coprime at run time.

**Where the clean arm stalls.** In [stack.stderr](stack.stderr) (900 s cap) the
stack from about 465 s to the cap is
`assemble > yun > signPoly > intervalSign > polyMul`, and that single
`polyMul` timer stays open for at least 401 s.

Reading the call chain from the source:
1. `Yun` on the `r₂` polynomial over the `r₁` field zero-tests `r₁` elements.
   Each zero test calls the `r₁` context's `Context.signPoly`, whose query
   polynomial has `r₀`-field coefficients.
2. `Context.intervalSign?` (`HexRealClosure/Algebraic.lean`) evaluates
   polynomials at `r₀`-field points by Horner's rule: the linear query at
   the descriptor endpoints, and in `Context.rootSide` the defining polynomial.
3. Each Horner step is an `r₀` `Element.mul`, which is a `DensePoly ℚ(ε)`
   product of the two stored `r₀` representatives followed by `Element.ofPoly`.

[sizes.stderr](sizes.stderr) names the open product. Both operands are the same
stored `r₀` value:
- 11 coefficients in `r₀`'s variable, so degree 10 against a defining
  polynomial of degree 4;
- one common monic denominator of `ε`-degree 30;
- numerators of `ε`-degree 20–30;
- rational coefficients of up to 119 bits;
- every coefficient reduced.

Degree 10 is permitted:
- `HexRealClosure/SPEC/hex-real-closure.md` imposes no bound `degree q < degree p` on
  stored representatives.
- `SPEC/real-closure-execution.md` excludes a global degree bound.
- The ablation's clean arm is the arm in which no monic clean defining
  polynomial reduces stored values (`Context.reduce` returns its input when
  `canReduce` is false; `r₀` logs `canReduce=false`).

**Replacement product (lever (c)).** `clearMul` in the patch keeps the
`ℚ(ε)[X]` value. It works in three steps:
1. Multiply each operand by the lcm of its coefficient denominators, so the
   operand lies in `ℚ[ε][X]`.
2. Form the product and its sums with no gcds.
3. Normalize each output coefficient once, against the product of the two lcms.

For the 11×11 square that is 21 normalizations. Results:

- [lever-c.stderr](lever-c.stderr) ([run10.sh](run10.sh), 900 s cap): the
  `r₀` and `r₁` `STAGE` payloads are identical to those of the earlier
  diagnostic runs.
  - `r₁` takes 3.37 s. The earlier clean runs took 3.90, 3.89 and 3.94 s, but
    these runs are sequential and unpaired.
  - `r₂` does not complete. The same 11×11 product is open from about the
    same point in the run, and its `clearMul` timer is still open at the cap
    (at least 401 s).
- [capture.stderr](capture.stderr) ([run11.sh](run11.sh), 600 s cap) wrote
  that product's operands to [operands.txt](operands.txt) before multiplying.
  - [micro-full.stderr](micro-full.stderr): all 22 operand coefficients share
    one denominator of `ε`-degree 30. Neither the production product nor
    `clearMul` finished this one product within its 1200 s cap.
  - [micro-parts.stdout](micro-parts.stdout) ([run12.sh](run12.sh)) splits
    `clearMul`. The cleared products and sums take 0.1 s and give 21
    numerators of `ε`-degree 40–60 over a denominator of `ε`-degree 60. The
    first normalization alone (degree 56 against 60) takes 167 s.
- [gcdcheck.py](gcdcheck.py) ([gcdcheck.txt](gcdcheck.txt)) is a functional
  SymPy check of the same 21 fractions, with no timing. Every numerator is
  coprime to the denominator, and the rational coefficients of the
  numerators reach 238 bits. The four irreducible factors of the common
  denominator have degrees 4, 4, 6 and 6, with multiplicities 1, 2, 1 and 2.

**Disposition.** Diagnostic only.
- Reduction of the `ℚ(ε)` coefficients is not missing: every operand is coprime by construction and by the run-time check.
- Removing the per-term gcds does not let `r₂` finish.
- The measured cost of this product is the `ℚ[ε]` gcd used in normalization.
- The products and sums themselves take 0.1 s.
