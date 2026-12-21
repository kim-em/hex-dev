# HexRealFormula declaration review

This review covers the three modules of `HexRealFormula`, private helpers included. Field projections are assessed with their structures, and derived instances with the types that derive them. The [zero-reference dispositions](zero-references.md) record the retention evidence for declarations with no named user, and the [findings](findings.md) list what changed. [HexRealFormula SPEC](../../HexRealFormula/SPEC/hex-real-formula.md)

Each heading counts the module's handwritten inventory entries (`generated: false` in the [inventory](declaration-use.json)), derived instances and their `beq`, `decEq` and `repr` helpers included.

Two patterns recur and are assessed once here rather than in every row.

- **Specification and compiled form.** Each operation whose direct definition is slow has a specification definition that the theorems use (`degree`, `lift`, `drop`, `drop?`, `rename`, `moveLast`, `evalRat`, `Body.decode`, `Validated.evalRat`, `QF.kernelBody`, `Prenex.toKernel`, `Prenex.ofKernel?`, `Prenex.rename`, and the `Body.Valid` decision), a `…Fast` twin that compiled code runs, and an `@[csimp]` lemma equating them. Theorems in `HexRealFormulaTheory` and downstream are stated against the specification forms, so the fast forms can change without touching those proofs; the fast forms remain public, and conformance calls some directly (for example `decideValidFast`). The `csimp` lemmas have no named users by construction.
- **Structural equality.** The SPEC requires structural equality on both formula types and decidable equality on their kernel forms. `Cmp`, `Quantifier` and `Kernel.Body` derive `DecidableEq`, `BEq`, `ReflBEq`, `LawfulBEq` and `Repr`, so that `==` on them rewrites to `=` in proofs; `Atom`, `QF` and `Prenex` derive `DecidableEq` and `BEq`; `Kernel.QF` and `Kernel.Prenex` derive `DecidableEq` and `BEq`; `Validated` derives `DecidableEq`. `Kernel.Node` and `Kernel.Dag` derive only `Repr`, which the benchmark uses to hash certificates; a certificate is checked by `Dag.decode`, and its structural equality is not formula equality. `Prenex.View` derives nothing (see the findings).

## Syntax (125)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `Poly` | The SPEC's `Poly n`: integer polynomials in the one public lexicographic order. An `abbrev`, so `MvPoly` lemmas apply unchanged. | Retain. |
| `Cmp`, `Cmp.complement`, `Cmp.evalRat` | Comparison with zero, its logical complement for `nnf`, and exact rational evaluation. | Retain. |
| `Atom` (`p`, `cmp`), `QF` | The atom and quantifier-free syntax of the SPEC, `iff` included as a constructor. | Retain. |
| `QF.nodeCount`, `QF.map`, `QF.polys` (`go`), `polys_go_append`, `polys_atom`, `polys_tt`, `polys_ff`, `polys_not`, `polys_and`, `polys_or`, `polys_iff` | Size, polynomial map and the atom-order polynomial list. `polys` accumulates for linear time; the `simp` lemmas characterise it on every constructor, so callers can avoid unfolding `go`. `polys_tt` and `polys_ff` are new. | Retain. |
| `QF.degree`, `QF.support`, `mem_support`, private `mark_spec`, private `markTerms_spec` | SPEC queries. `support` marks a mask in one pass; the new `mem_support` characterises it (`i ∈ p.support ↔ p.degree i ≠ 0`), through the two private lemmas about the marking folds. | Retain. |
| `QF.rename`, `QF.exchange`, `exchange_involutive`, `QF.moveLast`, `QF.moveLast?`, `QF.lift`, `QF.drop` | Coordinate maps of the SPEC. `exchange` is the transposition used by `moveLast` and `Prenex.swap?`; `exchange_involutive` is its characterising lemma. `moveLast?` is the checked external entry. | Retain. |
| `Poly.mapMonos`, `termsList_mapMonos`, `get?_eq_opt`, `termsList_ofTerms_sorted`, `lex_append_zero`, `rename_castSucc`, `toList_insertVar`, `lex_insertVar`, `lex_removeVar`, `Poly.lift`, `lift_eq_rename`, `Poly.dropOf`, `dropOf_eq`, private `headD_le_of_compareLex`, private `getElem_eq_headD`, `Poly.degreeAt`, `degreeAt_eq` | One-atom fast paths for `lift`, `drop` and `degree`, each with the lemma equating it to the `MvPoly` operation. Several are general facts about `Mono.lex` and `MvPoly.ofTerms` (see the findings). | Retain. |
| `QF.degreeFast`, `QF.liftFast`, `QF.dropFast`, `dropFast_eq`, `QF.drop?`, `QF.absent`, `absent_iff`, private `foldl_max_eq_zero`, `QF.dropCheckedFast`, and the `csimp` lemmas | Compiled forms; `absent_iff` is the characterising lemma of the early-exit check. | Retain. |
| `QF.nnfWith`, `QF.nnf`, `QF.imp` | Polarity normalization and the frontend's implication expansion. | Retain. |
| `QF.evalRat`, `QF.evalRatTab`, `QF.evalRatFast` | Exact rational evaluation and its tabulated compiled form. | Retain. |
| `Quantifier`, `Prenex`, `Sentence`, `Prenex.nodeCount`, `extend`, `Prenex.rename` | Prenex syntax of the SPEC; `nodeCount` is the SPEC's size query, driven by the bench and conformance. | Retain. |
| `IndexMap` (`indices`, `size`, `bounds`), `IndexMap.get`, `IndexMap.ofFn`, `get_ofFn`, `get_ofFn_apply` | The constant-time coordinate table that `QF.renameFast` builds. | Retain. |
| `IndexMap.push`, `IndexMap.get_push` | `get_push`, the lookup law of `push`, was the sole user of `push`, and nothing used `get_push`, anywhere in the compiled import set or in source. | Deleted. |
| `QF.termCount`, `QF.renameFast` (`renameWith`), `renameWith_eq`, `Poly.mono_rename_id`, `QF.rename_id`, `QF.moveLastFast`, `shift`, `shift_zero`, `shift_succ`, `Prenex.renameFast` (`go`), `go_correct` | Compiled renaming and its correctness lemmas; `rename_id` is the identity law behind `moveLast_eq_fast`. | Retain. |

## Kernel (79)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `Kernel.Body`, `Body.Valid`, `instDecidableValid`, `hasLength`, `hasLength_iff`, `decideValidFast` | The unindexed list form and its length check, which the SPEC requires before normalization. `instDecidableValid` is the specification instance; `decideValidFast` stops at the first failing branch. | Retain. |
| `Body.decode`, `monoPush`, `monoPush_eq`, `monoOfList?`, `monoTerms?`, `monoOfList?_eq`, `monoTerms?_eq`, `Body.decodeFast` | Checked decoding: every exponent list is length-checked, then normalized by `MvPoly.ofTerms`. | Retain. |
| `evalMonoRat`, `evalTermsRat`, `Body.evalRat` | List-arithmetic evaluation, with no `MvPoly` values, as the SPEC requires of the kernel path. | Retain. |
| `Kernel.QF` (`version`, `arity`, `body`), `Validated` (`body`, `valid`), `QF.validate`, `Validated.evalRat`, `evalTermsOn`, `evalTermsOn_eq`, `Body.evalRatOn`, `evalRatOn_eq`, `Validated.evalRatFast` | Versioned kernel record, the validated tree and its on-demand evaluation. `Validated.valid` is the evidence field that makes the tree validated. | Retain. |
| `Node`, `Dag` (`version`, `arity`, `nodes`, `root`), `Dag.decode` | The SPEC's DAG certificate, decoded with every reference and input identifier checked. | Retain. |
| `QF.kernelBody`, `Poly.kernelTerms`, `kernelTerms_eq`, `QF.kernelBodyFast`, `QF.toKernel`, `QF.ofKernel?`, `kernelBody_valid`, `decode_kernelBody`, `ofKernel_toKernel` | Encoding and decoding with the round-trip theorem the SPEC asks for. | Retain. |

## Prenex (34)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `kernelBody_cast`, `ofKernel?_cast` | Arity transports, confined to the view conversion as the SPEC requires. | Retain. |
| `Prenex.View` (`prefix`, `matrix`), `View.cons`, `toView`, `ofPrefix`, `ofView`, `ofView_toView`, `toView_ofPrefix` | The checked prefix-and-matrix view. `ofView_toView` and `toView_ofPrefix` are its two round-trip laws; together they characterise the view as an equivalence. | Retain. |
| `Prenex.swap?` | Checked adjacent same-quantifier permutation with matrix renaming. | Retain. |
| `Kernel.Prenex` (`version`, `freeArity`, `prefix`, `matrix`), `Prenex.toKernel`, `Prenex.ofKernel?`, `kernelParts`, `kernelParts_eq`, `toKernelFast`, `ofKernelParts`, `ofKernelParts_eq`, `ofKernelFast?`, `ofKernel_toKernel` | Serialized prenex data, its one-walk compiled codecs and the round-trip theorem. | Retain. |
