# HexReflectTheory Phase 6 findings

[Phase 6 criteria](../../PLAN/Phase6.md) · [Declaration review](computational.md) · [Zero-reference dispositions](zero-references.md)

## 1. Mathlib linter

**Resolved.** `HexReflectTheory/LintTests.lean` linted only the Mathlib-free `HexReflect`. It now also runs the enabled environment linters, Batteries' and Mathlib's, plus theorem docstring coverage, over all six modules of `HexReflectTheory`, reporting each finding as an error, using the file's existing theorem linter, which skips only the enum `ofNat_ctorIdx` theorems. Its first run, after the docstrings below were added, reported one `unusedArguments` finding (section 4); it is fixed, and the run is clean.

## 2. Docstring coverage

**Resolved.** Thirteen public theorems had no docstring: in `Kernel.lean`, `unitExp_getD`, `mono_unitExp`, `denote_atom`, `denote_constant`, `denote_powBySq`, `mono_scaleExp`, `denote_power`, `eval_C` and `eval_smul`; in `KernelResidue.lean`, `denote_constantMod`, `denote_atomMod`, `denote_powBySqMod` and `denote_powerMod`. All are documented.

## 3. Unreferenced declarations

**Resolved.** The compiled inventory has 53 handwritten declarations, 11 with zero named users, each retained with a recorded reason in [zero-references.md](zero-references.md): eight SPEC theorems (`eval₂_equiv_classified`, `eval₂_equiv_classifiedC`, `eval₂_equiv_ofIntTerms`, `eval₂_equiv_ofIntTermsC`, `aeval_algEquiv_ofIntTerms`, `Kernel.eval_checked`, `Kernel.eval_checkedMod` and `residueHom_apply`), the proof term `residuePrime` and the registered provider `residueCoefficients`, both reached by name quotation or registration, and the characterising lemma `Kernel.eval_smul`. Nothing is deleted.

## 4. API notes

- **Signature change: unused instance removed.** `eval₂_ringHom_ofIntTerms` and `eval₂_ringHom_ofIntTermsC` no longer take the section's `[DecidableEq C]`, which their statements and proofs never used (`omit [DecidableEq C] in`). Removing a hypothesis strengthens both theorems; every caller passes its arguments by position without `@`, so none changes.
- **Characterising lemmas.** `Kernel.eval_X` and `Kernel.eval_XMod` (`@[simp]`) state that the evaluation homomorphisms `hom` and `homMod` send `X i` to the atom at `i`. The variable cases of `eval_ringList` and `eval_ringListMod`, and the constant cases of `eval_ringList` through `eval_C`, now use these laws instead of unfolding the evaluators.
- **Redundant tactic.** The linter flagged the `all_goals` in the `num`/`intCast` case of `Kernel.eval_ringList`, where each case has one goal. That case now closes by `eval_C` and the redundant tactic is gone.

## 5. Performance regression check

**Not applicable.** A `mathlib: true` library has no compiled track ([Phase 4, Theory libraries](../../PLAN/Phase4.md#L122)), and HexReflectTheory has no benchmark executable ([SPEC](../../HexReflectTheory/SPEC/hex-reflect-theory.md#L30)). Its proof-probe root, `bench/HexReflectTheory/ProofProbe`, is built by CI as Phase 4 evidence and carries no timing obligation.

## 6. Native computation and Lean-checked claims

HexReflectTheory has no standalone symbolic algorithm: its residue provider and display metaprograms run in Lean at elaboration time, and it uses no `native_decide` ([SPEC](../../HexReflectTheory/SPEC/hex-reflect-theory.md#L273)). The audited axiom union is `propext`, `Classical.choice` and `Quot.sound`. It exposes no irreducibility or field-construction claim. The residue provider's prime-modulus evidence is a Lean proof from Mathlib's `CharP` and `IsDomain` instances (`residuePrime`, [Residue.lean](../../HexReflectTheory/Residue.lean#L85)); its trial-division test only decides whether to attempt the provider.
