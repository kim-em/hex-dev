# Virtual substitution theory declaration review

The review covers `HexVirtualSubstTheory`, the umbrella module and its sixteen submodules.

## Method

[audit.lean.txt](audit.lean.txt) imports `HexVirtualSubstTheory` and writes one row per
constant of the library's modules: its name, its kind, its module, whether Lean marks it as
an internal detail, and the constants of `Hex*` modules that its type and value name.

[closure.py.txt](closure.py.txt) reads those rows and computes the constants that its roots
reach through the type and value references. It is a textual search for the roots, followed by
the reference closure. The roots are:

- the headline theorems and the cited lemmas of the SPEC's §Headline correctness theorems,
  and the theorems of its §Public API, given on the command line below;
- every backticked name in the SPEC and the library README ([spec-names.txt](spec-names.txt));
- every word that the library's sources mark with one or two backticks, among them the names
  the meta code quotes to build a proof term ([quoted.txt](quoted.txt));
- the `@[csimp]` theorems ([csimp.txt](csimp.txt)) and the `@[tactic]` elaborators
  ([attr.txt](attr.txt)), which the compiler and the tactic framework use without naming them;
- every constant named by a Lean source outside the `HexVirtualSubstTheory/` directory: other
  libraries, conformance modules and probes. A one-component word counts only in a file that
  opens or enters the constant's namespace. `HexVirtualSubstTheory.Tests` is inside that
  directory, so the scan does not see it.

The committed lists are the exact inputs. They are textual candidates, extracted from the
sources at `bfb21fa5ae`, before the docstrings of this change, with

```
for f in $(git ls-tree --name-only bfb21fa5ae HexVirtualSubstTheory/ | grep '\.lean$'); do
  git show bfb21fa5ae:$f; done |
  grep -ohE '``?[A-Za-z_][A-Za-z0-9_.'"'"'?!]*' | sed 's/^`*//' | sort -u > quoted.txt
for f in HexVirtualSubstTheory/SPEC/hex-virtual-subst-theory.md HexVirtualSubstTheory/README.md; do
  git show bfb21fa5ae:$f; done |
  grep -ohE '`[A-Za-z_][A-Za-z0-9_.'"'"'?!]*`' | tr -d '`' | sort -u > spec-names.txt
```

The first also picks up backticked words of comments and docstrings, which can only add
roots. A candidate that names no constant of the library roots nothing.

The audit was run from the repository root, with `audit.lean.txt` copied to `audit.lean`,
`closure.py.txt` to `closure.py` and the four root lists beside them:

```
lake env lean --run audit.lean          # writes dump.tsv
python3 closure.py dump.tsv . HexVirtualSubstTheory Hex.VirtualSubst \
  decideScoped_correct,decideLit_correct,traceDecide,checkLit_sound,decideCert_correct,refuteSentence_correct,traceStep,traceSwap,traceBatch,kernelParts_correct,qe_correct,qe_residual,eliminate_correct,nestedScoped_correct,traceLit_correct,qeLit_correct,qeLit_residual \
  quoted.txt spec-names.txt csimp.txt attr.txt
```

The audit counts non-internal constants and leaves out the declarations that Lean generates:
equation lemmas, matchers, `proof_n` auxiliaries, `injEq`, `sizeOf_spec` and the like.
Constructors and recursors are not counted either.

A `rfl` lemma used by `simp` or `dsimp` leaves no constant in the proof term, so the audit
cannot see that use. A field read by dot notation in a file that does not open the
namespace is not seen either, nor is a use in `HexVirtualSubstTheory.Tests`. Each constant
outside the closure was therefore searched for by name across the repository; the readers
listed below are the findings of that search.

## Result

| Library | Constants | In the closure | Outside |
| --- | ---: | ---: | ---: |
| `HexVirtualSubstTheory` | 557 | 509 | 48 |

[outside.txt](outside.txt) lists the 48. Their dispositions:

- 40 are declarations that the structure and inductive commands generate (`casesOn`,
  `recOn`, `noConfusionType`, `ctorElim`, `ctorElimType` and the constructor `elim`s of
  `Root.Valid`, `Meta.Elimination`, `Meta.TraceItem`, `RCF.FormulaTask`, `TreeTask`,
  `Tactic.Config`, `Tactic.Mode` and `Tactic.Report`), which the audit's filter keeps;
- `Tactic.instReprMode` and `Tactic.instReprMode.repr`, derived by `deriving Repr`;
- the syntax kind `Tactic.virtualSubstQ` of `virtual_subst?`, which the parser table uses;
- the fields `proof`, `quantifiers`, `reason` and `route` of `Meta.Elimination`, read by
  dot notation: the conformance module reads all four, and `HexVirtualSubstTheory.Tests`
  reads `proof`, `quantifiers` and `route`;
- the field `Meta.Elimination.reified`, which nothing reads. It stays: it records the
  parameter order and binder names that `formula` is over, and the documented statement of
  `proof` is about `reified.source`.

This change removes no declaration. It renames `sameSign_mul_pos_iff`, which is not an
equivalence, to `SameSign.pos_mul`.

## Private declarations

The library has five private declarations: `quoteNatList` and `compose` in
`HexVirtualSubstTheory.Meta`, and `prod_congr`, `eval_congr` and `toProp_congr` in
`HexVirtualSubstTheory.Residue`. Each has a use in its module and a docstring except
`quoteNatList`, which quotes a list of natural numbers as its name says. No public
declaration is made private. A public declaration whose named users are all in its own
module stays public: the audit matches text without resolving Lean syntax or names, so it can
miss a projection written as `r.proof` downstream, or a reference whose declaration name never
appears in the scanned text. Making a declaration private would need a name-by-name search
with no gain for the library's users.

## Lint

`HexVirtualSubstTheory.LintTests` runs Batteries' `#lint` over `HexVirtualSubstTheory`,
with every default linter and also `docBlameThm`, so docstrings on the public definitions,
structures, inductive types, fields and theorems are enforced by the build. The docstring
linters skip private declarations, instances and some generated declarations; the private
helpers are reviewed above.
