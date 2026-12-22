# HexReflectTheory Phase 6 findings

[Phase 6 criteria](../../PLAN/Phase6.md) · [Declaration review](computational.md) · [Zero-reference dispositions](zero-references.md)

## 1. Mathlib linter

**Resolved.** `HexReflectTheory/LintTests.lean` linted only the Mathlib-free `HexReflect`. It now also runs Batteries' default linter set with theorem docstring coverage over `HexReflectTheory`, using the file's existing theorem linter, which skips only the enum `ofNat_ctorIdx` theorems. Its first run, after the docstrings below were added, reported one `unusedArguments` finding (section 4); it is fixed, and the run is clean.

## 2. Docstring coverage

**Resolved.** Thirteen public theorems had no docstring: in `Kernel.lean`, `unitExp_getD`, `mono_unitExp`, `denote_atom`, `denote_constant`, `denote_powBySq`, `mono_scaleExp`, `denote_power`, `eval_C` and `eval_smul`; in `KernelResidue.lean`, `denote_constantMod`, `denote_atomMod`, `denote_powBySqMod` and `denote_powerMod`. All are documented.

## 3. Unreferenced declarations

**Resolved.** The compiled inventory has 53 handwritten declarations, 11 with zero named users, each retained with a recorded reason in [zero-references.md](zero-references.md): eight SPEC theorems (`eval₂_equiv_classified`, `eval₂_equiv_classifiedC`, `eval₂_equiv_ofIntTerms`, `eval₂_equiv_ofIntTermsC`, `aeval_algEquiv_ofIntTerms`, `Kernel.eval_checked`, `Kernel.eval_checkedMod` and `residueHom_apply`), the proof term `residuePrime` and the registered provider `residueCoefficients`, both reached by name quotation or registration, and the characterising lemma `Kernel.eval_smul`. Nothing is deleted.

## 4. API notes

- **Signature change: unused instance removed.** `eval₂_ringHom_ofIntTerms` and `eval₂_ringHom_ofIntTermsC` no longer take the section's `[DecidableEq C]`, which their statements and proofs never used (`omit [DecidableEq C] in`). Removing a hypothesis strengthens both theorems; every caller passes its arguments by position without `@`, so none changes.
- **Redundant tactic.** In `Kernel.eval_ringList`, the `num`/`intCast` alternative closed each case with `all_goals exact …` although each case has one goal; it is now a plain `exact`.

## 5. Performance regression check

**Not applicable.** A `mathlib: true` library has no compiled track ([Phase 4, Theory libraries](../../PLAN/Phase4.md#L122)), and HexReflectTheory has no benchmark executable ([SPEC](../../HexReflectTheory/SPEC/hex-reflect-theory.md#L30)). Its proof-probe root, `bench/HexReflectTheory/ProofProbe`, is built by CI as Phase 4 evidence and carries no timing obligation.

## 6. Native computation and Lean-checked claims

HexReflectTheory contains proofs and Mathlib correspondences only; it has no computational path of its own and uses no `native_decide` ([SPEC](../../HexReflectTheory/SPEC/hex-reflect-theory.md#L273)). It exposes no irreducibility or field-construction claim. The residue provider's prime-modulus evidence is a Lean proof from Mathlib's `CharP` and `IsDomain` instances (`residuePrime`, [Residue.lean](../../HexReflectTheory/Residue.lean#L85)); its trial-division test only decides whether to attempt the provider.
