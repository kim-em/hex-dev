# HexVirtualSubstTheory

Real-number correctness of [`HexVirtualSubst`](../HexVirtualSubst/README.md),
per the [SPEC](../SPEC/Libraries/hex-virtual-subst.md).

- `Eval`: list evaluation `ev` is a ring homomorphism on arbitrary term lists,
  and splits off the last coordinate as `α*x² + β*x + γ`.
- `Formula`, `Signs`: semantics of the folding constructors and the radical
  sign table for `U + V*√D`.
- `Local`: each test point determines a filter on `ℝ` (the principal filter of
  a root, the right-hand neighbourhoods of a root for `r + ε`, and `atBot` for
  `−∞`); the substituted sign formulas give the eventual sign of every atom
  (`Root.sign_correct`, `Root.epsSign_correct`, `negInfSign_correct`).
- `Correct`: the elimination-set theorem `eliminate_correct`, proved without
  computing or sorting roots: a satisfying point is an active root, lies right
  of the largest active root below it, or lies below every active root, and
  atom signs are constant there by the intermediate value theorem.
- `Soundness`: `Kernel.elim_sound`, `Kernel.qe_correct`, `Kernel.qe_residual`,
  `Kernel.decide_sound`, and the public `elim_sound`, `qe_correct` and
  `qe_residual` for `QF` and `Prenex`.
