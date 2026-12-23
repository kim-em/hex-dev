# hex-virtual-subst-theory (depends on hex-virtual-subst + Mathlib)

The Mathlib-facing companion of `HexVirtualSubst`. It proves the
elimination-set theorem for virtual substitution over `ℝ` (atoms of degree at
most two in the eliminated variable) and Gauss elimination on an equation
linear in it with a nonzero integer coefficient, the soundness of the
reflected eliminator and of its certificate and refutation checkers, and the
translation of a univariate residual into RCF's sentence language. It also
implements the `virtual_subst` tactic, whose proof terms the kernel checks.

The data types, algorithms, certificate formats, budgets and tactic API are
specified in [hex-virtual-subst](../../HexVirtualSubst/SPEC/hex-virtual-subst.md).

## Main correspondence theorems

Namespace `Hex.VirtualSubst`. Each equivalence holds at every valuation of
the free coordinates.

| Theorem | Statement | Module |
| --- | --- | --- |
| `toProp_iff_holds` | The kernel formula semantics `toProp` at `ρ` agrees with `holds (List.ofFn ρ)` | `HexVirtualSubstTheory.Formula` |
| `Root.value_eq` | For a `Quadratic` `q` and a formal root `(u + v√D)/w` satisfying `Root.Valid`, `Root.value` computes `(U, V)` with `U + V√D = w² · q((u + v√D)/w)` | `HexVirtualSubstTheory.Local` |
| `Point.sign_correct` | At a valid test point (finite root, root plus infinitesimal, or `−∞`) the computed sign of an atom polynomial is the eventual sign, along the point's filter, of the quadratic formed from its coefficients of degree 0, 1 and 2 in the eliminated coordinate | `HexVirtualSubstTheory.Local` |
| `substitute_eventually` | For a valid test point of a bounded formula, `holds (ρ ++ [x]) φ ↔ holds ρ (substitute ρ.length t φ)` eventually along the point's filter | `HexVirtualSubstTheory.Correct` |
| `eliminate_correct` | `(∃ x, holds (ρ ++ [x]) φ) ↔ holds ρ (eliminate ρ.length φ)` for `Bounded ρ.length φ` | `HexVirtualSubstTheory.Correct` |
| `elimSet_correct` | The same for the restricted elimination set `Kernel.elimSet` | `HexVirtualSubstTheory.Restricted` |
| `Gauss.exists_iff` | For an equation `p` of `φ` (from `equations false φ`) with `linear? ρ.length p = some (b, c)` (so `p` evaluates as `b*x + c` with `b` a nonzero integer), `∃ x, φ` is equivalent to substituting its root | `HexVirtualSubstTheory.Gauss` |
| `Gauss.batch_correct` | A successful `batch m sel φ` eliminates `∃` over the last `sel.length` coordinates, at valuations with `ρ.length + sel.length = m` | `HexVirtualSubstTheory.Gauss` |
| `Kernel.elimCore_sound`, `Kernel.elim_sound` | A successful list-form elimination step is equivalent to `∃ x` of its input | `HexVirtualSubstTheory.Soundness` |
| `Kernel.qe_correct`, `Kernel.qe_residual` | List-form prefix elimination: a success, or a residual, is equivalent to the input | `HexVirtualSubstTheory.Soundness` |
| `Kernel.nested_correct` | A successful nested elimination of a list-form `Kernel.Tree` is equivalent to it | `HexVirtualSubstTheory.Soundness` |
| `nestedScoped_correct` | The same for `toTree p` of a `Scoped n`, against `p.toPrenex` | `HexVirtualSubstTheory.Soundness` |
| `Kernel.prenexToProp_swap` | For a matrix valid at arity `n + b + 1` and `n ≤ j ≤ n + b`, exchanging coordinate `j` of a single block of `b + 1` like quantifiers with its last preserves meaning | `HexVirtualSubstTheory.Soundness` |
| `holds_simplify` | Formula simplification preserves `holds` | `HexVirtualSubstTheory.Simplify` |
| `elim_sound` | A successful elimination of `∃ x` over a `QF (n+1)` matrix is equivalent to it | `HexVirtualSubstTheory.Soundness` |
| `elim_ne_malformed` | The `QF` eliminator never declines with `.malformed` | `HexVirtualSubstTheory.Arity` |
| `qe_correct`, `qe_residual` | Prenex elimination: a success, or a residual, is equivalent to the input | `HexVirtualSubstTheory.Soundness` |
| `decideScoped_correct`, `decideLit_correct` | A closed nested or prenex decision of `true` proves the sentence | `HexVirtualSubstTheory.Soundness` |
| `qeParts_residual`, `qeLit_correct` | A list-form residual or success on the kernel parts of a `Prenex` is equivalent to it | `HexVirtualSubstTheory.Soundness` |
| `traceLit_correct` | An equivalence, supplied as a hypothesis, between a list-form output and the kernel parts of a `Prenex` transports to the `Prenex` | `HexVirtualSubstTheory.Soundness` |
| `Kernel.traceStep`, `Kernel.traceSwap`, `Kernel.traceBatch` | A checked elimination step, coordinate exchange or Gauss batch on the innermost quantifier block is an equivalence of list-form prefix and matrix pairs; composed, they give the hypothesis of `traceLit_correct` | `HexVirtualSubstTheory.Soundness` |
| `traceDecide` | Such a supplied equivalence with a closed output that evaluates to `true` proves the sentence | `HexVirtualSubstTheory.Soundness` |
| `Kernel.checkElim_sound` | An accepted proposal's output formula is equivalent to the quantified input | `HexVirtualSubstTheory.Certificate` |
| `Kernel.checkPrefix_correct` | A successfully checked prefix certificate gives an output equivalent to the prefix-quantified input | `HexVirtualSubstTheory.Certificate` |
| `decideCert_correct` | A certificate decision of `true` proves the sentence | `HexVirtualSubstTheory.Certificate` |
| `Leaf.check_sound` | An accepted leaf shows its conjuncts do not all hold at any valuation | `HexVirtualSubstTheory.Refute` |
| `Kernel.checkRefute_sound` | An accepted refutation proves `¬ ∃ x, φ` | `HexVirtualSubstTheory.Refute` |
| `Kernel.proveForall_sound` | An accepted refutation of the negated matrix proves the matrix at every valuation | `HexVirtualSubstTheory.Refute` |
| `refuteSentence_correct` | An accepted refutation of the negated matrix proves the universal sentence | `HexVirtualSubstTheory.Refute` |
| `RCF.toPoly_correct`, `RCF.toCmp_correct`, `RCF.toFormula_correct` | Translation of `Poly 1`, comparisons and `QF 1` to RCF syntax preserves evaluation | `HexVirtualSubstTheory.Residue` |
| `RCF.univariate_correct`, `RCF.residue_correct`, `RCF.sentence_correct` | Removing absent parameter coordinates, and the resulting one-quantifier RCF sentence, preserve meaning | `HexVirtualSubstTheory.Residue` |
| `RCF.check_sound` | If prenex elimination leaves exactly one quantifier over a decodable matrix and an `rcf` certificate for that sentence is accepted, the original sentence holds | `HexVirtualSubstTheory.Residue` |

## Headline correctness theorems

The headline is the family of six correctness theorems below, one for each
kind of check. Each successful call to the `virtual_subst` proof builder uses
one of them to prove the reified sentence from a check that the kernel
evaluates, and the tactic transports that result to the source goal through
the reifier's equivalence. The `rcf` virtual-substitution method calls the same
builder in its default reflection mode, and its `psatz` method uses
`refuteSentence_correct`.

Every row takes a valuation `ρ : Fin 0 → ℝ`. Where they occur, `budget : Budget`,
`plan : List (List Nat)` is the elimination order by quantifier block,
`qs : List Quantifier`, and `φ ψ : Formula`.

| Theorem | Input and further hypotheses | Check | Conclusion |
| --- | --- | --- | --- |
| `decideScoped_correct` | `s : Scoped 0`, `budget` | `Kernel.decideTree (toTree s) budget = some true` | `s.toPrenex.toProp ρ` |
| `decideLit_correct` | `p : Sentence`, `qs`, `φ`, `budget`, `plan`, and `kernelParts p = (qs, φ)` | `Kernel.decide? qs φ budget plan = some true` | `p.toProp ρ` |
| `traceDecide` | `p : Sentence`, `qs`, `φ`, `ψ`, `kernelParts p = (qs, φ)`, and `∀ ρ : Fin 0 → ℝ, Kernel.prenexToProp 0 [] ψ ρ ↔ Kernel.prenexToProp 0 qs φ ρ` | `Kernel.evalClosed ψ = true` | `p.toProp ρ` |
| `RCF.checkLit_sound` | `p : Sentence`, `qs`, `φ`, `budget`, `cert : Hex.RCF.Certificate`, `plan`, and `kernelParts p = (qs, φ)` | `RCF.check qs φ budget cert plan = true`: prenex elimination returns a one-quantifier residual whose matrix decodes and whose univariate sentence the certificate proves | `p.toProp ρ` |
| `decideCert_correct` (the standalone certificate mode; not used by `rcf`) | `p : Sentence`, `cert : List Proposal`, `budget`, `maxRows : Nat` | `Kernel.decideCert (kernelParts p).1 (kernelParts p).2 cert budget maxRows = some true` | `p.toProp ρ` |
| `refuteSentence_correct` | `p : Sentence`, `r : Refutation`, `budget` | `Kernel.refuteSentence (kernelParts p).1 (kernelParts p).2 r budget = true` | `p.toProp ρ` |

`Kernel.refuteSentence` checks a refutation of the negated matrix of a
universal sentence, and reaches `Leaf.check` through `Kernel.proveForall` and
`Kernel.refute`. The Positivstellensatz leaf `Leaf.psatz` is one of its cases,
so `refuteSentence_correct` is the headline of `psatz` as well.

For `traceDecide`, `Meta.traceItems` selects the steps and batches to replay,
and `Meta.traceProof` composes their equivalences with `Iff.trans`, citing
`Kernel.traceStep` for a checked elimination step, `Kernel.traceSwap` for an
exchange within the innermost quantifier block, and `Kernel.traceBatch` for a
batch of Gauss eliminations. The Gauss pass of `rcf` uses the same replay to
reduce quantifier blocks, with `Kernel.traceStep` for single eliminations and
`Kernel.traceBatch` for batches, preceded by `Kernel.traceSwap` where an exchange
is needed, and `Gauss.ofParts` returns from the kernel parts to the sentence
through the cited lemma `kernelParts_correct`. The pass's substitution from a
local hypothesis derives the equation with `linear_combination` and applies `subst`.

There is no single theorem: the six checks take different inputs (a nested
tree, prenex parts, a supplied trace, an `rcf` certificate, a list of
proposals and a refutation). Across fifteen `rcf` examples, scanning the proof
terms and their generated auxiliary declarations found three theorems in the
`Hex.VirtualSubst` namespace: the virtual-substitution examples use
`decideScoped_correct`, the `psatz` examples use `refuteSentence_correct`, and
the Gauss example uses `Kernel.traceStep`. The scan did not descend into
`HexRealTactic`'s `Gauss.ofParts`, through which that proof also uses
`kernelParts_correct`.

## Public API

- `eliminate_correct`: the elimination-set theorem, in both directions.
- `qe_correct` and `qe_residual`: `qe p budget = .success ψ` gives
  `ψ.toProp ρ ↔ p.toProp ρ`, and `qe p budget = .residual p' r` gives
  `p'.toProp ρ ↔ p.toProp ρ`, for every `ρ : Fin n → ℝ`.
- `Meta.eliminate`, for a formula with parameters, uses `nestedScoped_correct`
  for a nested success. On the prenex route it uses `traceLit_correct` for both
  a success and a residual when tracing is enabled, and `qeLit_correct` for a
  success and `qeLit_residual` for a residual when it is disabled.
- `ev_nil` completes the `@[simp]` equations of `ev` with `ev_cons`, and
  `SameSign.symm` completes the equivalence-relation API of `SameSign` with
  `SameSign.refl` and `SameSign.trans`.

The semantic theorems are stated over `ℝ`.
