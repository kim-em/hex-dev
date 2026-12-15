# HexVirtualSubstTheory

Real-number correctness of [`HexVirtualSubst`](../HexVirtualSubst/README.md),
per the [SPEC](../HexVirtualSubst/SPEC/hex-virtual-subst.md).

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
- `Gauss`: `Gauss.exists_iff`: for a pivot `b*x + c = 0` of `φ`, `∃ x, φ` holds
  exactly when the substitution `x := -c/b` holds (`holds_substFormula`; every
  witness is the root by `ev_of_mem_equations`).
- `Restricted`: `elimSet_correct`: the roots of such an equation are an
  elimination set by themselves, since every witness is one of them
  (`root_point`).
- `Order`: `holds_swap`: exchanging two coordinates of a formula is evaluation
  at the point with those entries exchanged.
- `Soundness`: `Kernel.elim_sound`, `Kernel.qe_correct`, `Kernel.qe_residual`,
  `Kernel.decide_sound`, `Kernel.nested_correct`, `decideScoped_correct` for the
  reifier's scoped formulas, and the public `elim_sound`, `qe_correct` and
  `qe_residual` for `QF` and `Prenex`. `Kernel.prenexToProp_swap` permutes a
  block of like quantifiers.
- `Arity`: every eliminator output is well formed at the reduced arity, so the
  public wrappers never decline as `malformed` (`elim_ne_malformed`).
- `Certificate`: `signEquiv_sound`, `applyTrace_holds`, `Kernel.checkElim_sound`,
  `Kernel.checkPrefix_correct` and `decideCert_correct`.
- `Refute`: `Kernel.refute_sound`, `Kernel.checkRefute_sound`,
  `Kernel.proveForall_sound` and `refuteSentence_correct`.
- `Residue`: the reverse translation of a parameter-free one-quantifier
  residual into RCF's sentence language (`toPoly`, `toCmp`, `toFormula`,
  `univariate?`, `residue?`, `sentence` and their equivalences, namespace
  `Hex.VirtualSubst.RCF`), and `RCF.check`, which runs the prenex eliminator
  and checks an `rcf` certificate for its one-quantifier residual, below a
  degree cap, with `RCF.check_sound`.
- `Meta`: `eliminate`, the meta-level QE API, returns the output formula (or
  residual) with a kernel-checked equivalence to the reified source.
- `Tactic`: `virtual_subst` and `virtual_subst?`. The goal, with its free real
  locals and any listed hypotheses universally closed, is reified by the shared
  `HexRealFormula` reifier; the kernel reduces `Kernel.decideTree` on its scoped
  form (or, failing that, `Kernel.decide?` on its prenex form) and
  `decideScoped_correct` (or `decide_correct`) transports the result. A prenex
  residual with one quantifier (hence no symbolic parameter) is handed to `rcf`
  (`RCF.check_sound`); any other residual, or a false closed result, is
  reported and leaves the goal open. `(mode := certificate)` instead
  has the kernel reduce `Kernel.decideCert` on produced certificates, and
  `(mode := refute)` has it reduce `Kernel.refuteSentence` on a produced
  refutation. Examples
  are in `Tests`; proof probes are in `bench/HexVirtualSubstTheory/ProofProbe`.
