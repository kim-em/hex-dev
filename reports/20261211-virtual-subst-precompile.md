# Precompiling HexVirtualSubst

`virtual_subst` runs the eliminator, the certificate producer and the
refutation producer while it elaborates a goal. Lean runs that code natively
only when the library sets `precompileModules` and the build loads its shared
libraries (`lake build` and `lake lean` do). Otherwise it runs in the
interpreter.

Measured on 2026-12-11, one process at a time. The goal is
`∀ a b c : ℝ, (∃ x : ℝ, a * x ^ 2 + b * x + c = 0) → (a = 0 ∧ (b ≠ 0 ∨ c = 0)) ∨ (a ≠ 0 ∧ b ^ 2 - 4 * a * c ≥ 0)`
with `(mode := .certificate)`. Its prenex form declines at `a` with degree 5,
the last of four eliminations. The file imports `HexVirtualSubstTheory`; an
otherwise empty file with the same import takes 5.3 s.

| build | `maxReplay` | tactic time | process wall time |
|---|---|---|---|
| interpreted (`lake env lean`) | 1000000 | about 100 s | 107 s |
| precompiled (`lake lean`) | 1000000 | 7.4 s | 12.6 s |
| precompiled (`lake lean`) | 243 | 0.33 s | 5.8 s |

With the compiled code in the same process, the four prenex eliminations, including the
final degree decline, take 8 ms. The remaining 7 s at the old `maxReplay`
were the producer's sign-table checks, which the lower default removes.

Kernel replay (the `type checking` profile line) of `(mode := .certificate)`
on the route probe goals, by `maxReplay`. A blank entry is under the
profiler's 100 ms threshold.

| goal | 81 | 243 | 729 | 6561 | 1000000 |
|---|---|---|---|---|---|
| `∀ x y, x² + y² ≥ 2xy` | | | | | |
| `∀ b, b² < 4 → ∀ x, x² + bx + 1 > 0` | 0.14 s | | 0.14 s | 0.14 s | 0.14 s |
| `∀ ε > 0, ∃ δ > 0, 2δ < ε` | | | | | |
| `∀ y, ∃ x, x > y ∧ x > 2y ∧ x > 3y` | 0.21 s | | 0.21 s | 0.21 s | 0.21 s |
| four lower bounds | 0.16 s | 0.16 s | 2.7 s | 2.4 s | 2.4 s |
| five lower bounds | 0.25 s | 0.24 s | 0.25 s | 30 s | 31 s |

The default `maxReplay` is `243 = 3^5`, the largest power of three that keeps
every row under a quarter of a second.

Each downstream user compiles and links HexVirtualSubst's native code once, on
their first build.
