# Virtual substitution declaration review

The review covers `HexVirtualSubst`, the umbrella module and its thirteen submodules. Every
`file:line` below refers to the sources at `6be711f9dc`.

## Method

[audit.lean.txt](audit.lean.txt) imports `HexVirtualSubst` and writes one row per constant of
the library's modules: its name, its kind, its module, whether Lean marks it as an internal
detail, and the constants of `Hex*` modules that its type and value name.

[closure.py.txt](closure.py.txt) is the script of the
[theory library's review](../hex-virtual-subst-theory-declaration-review/README.md), unchanged.
It reads those rows and computes the constants that its roots reach through the type and value
references. The roots are:

- every backticked name in the library's SPEC and README ([spec-names.txt](spec-names.txt));
- every word that the library's sources mark with one or two backticks ([quoted.txt](quoted.txt));
- every declaration that carries an attribute, and every `implemented_by` target
  ([attr.txt](attr.txt)), which the compiler and `simp` use without naming them;
- every instance ([insts.txt](insts.txt)), which instance resolution uses without naming it;
- every `HexVirtualSubst` constant that the type or value of a constant in a downstream module
  names ([down-refs.txt](down-refs.txt)). [down.lean.txt](down.lean.txt) computes this list from
  the elaborated downstream modules ([down-mods.txt](down-mods.txt): every module that imports
  `HexVirtualSubst` directly or transitively, except `HexManual`, which is documentation);
- every constant named by a Lean source outside the `HexVirtualSubst/` directory, which
  `closure.py` finds by a textual scan. A one-component word counts only in a file that opens or
  enters the constant's namespace.

The textual lists were extracted from the sources before the docstrings of this change, so
backticked words in the new docstrings add no roots:

```
for f in $(git ls-tree --name-only <base> HexVirtualSubst/ | grep '\.lean$') HexVirtualSubst.lean; do
  git show <base>:$f; done |
  grep -ohE '``?[A-Za-z_][A-Za-z0-9_.'"'"'?!]*' | sed 's/^`*//' | sort -u > quoted.txt
for f in HexVirtualSubst/SPEC/hex-virtual-subst.md HexVirtualSubst/README.md; do
  git show <base>:$f; done |
  grep -ohE '`[A-Za-z_][A-Za-z0-9_.'"'"'?!]*`' | tr -d '`' | sort -u > spec-names.txt
cut -f1 dump.tsv | awk -F. '$NF ~ /^inst/' > insts.txt
```

`attr.txt` lists the name of the declaration following each `@[...]` line, and the target of
each `implemented_by`. The downstream pass imports the modules of `down-mods.txt`, all built from
the same base, and records the `HexVirtualSubst` constants that they reference.

The audit was run from the repository root, with the `.txt` scripts copied to `audit.lean`,
`down.lean` and `closure.py` and the lists beside them:

```
lake env lean --run audit.lean          # writes dump.tsv
lake env lean --run down.lean           # writes down-refs.txt
python3 closure.py dump.tsv . HexVirtualSubst Hex.VirtualSubst "" \
  quoted.txt spec-names.txt attr.txt insts.txt down-refs.txt
```

The library's SPEC names its public API, and those names are roots through `spec-names.txt`, so
no theorem is given on the command line.

The constant closure has three blind spots, and each constant outside it was searched for by
name across the repository:

- A `rfl` lemma used by `simp` or `dsimp` leaves no constant in the proof term. Such a lemma that
  is `@[simp]` or named in a simp list counts as used.
- The kernel value of a `partial def` is opaque, so the constants that its body names are not
  references.
- A structure pattern such as `{ assumed := true, .. }` compiles to `casesOn`, not to the field's
  projection.

## Result

| Library | Constants | Roots | In the closure | Outside |
| --- | ---: | ---: | ---: | ---: |
| `HexVirtualSubst` | 2363 | 1394 | 2220 | 143 |

[outside.txt](outside.txt) lists the 143. Their dispositions:

- 130 are declarations that the structure, inductive and equation compilers generate
  (5 `brecOn.eq`, 15 `casesOn`, 1 `congr_simp`, 42 `noConfusionType`, 67 `recOn`). `closure.py`'s filter for generated names does not match these suffixes, so they appear
  in the list. This is a limitation of the script, not a finding.
- `Psatz.Scalar.toRepr` is the parent projection that `extends Repr` generates for the class
  `Scalar` (`HexVirtualSubst/Psatz.lean:331`).
- Six `rfl` lemmas are used by `simp` or `dsimp` and stay:
  - `Hex.VirtualSubst.Edit.wrap_fail` (`HexVirtualSubst/Certificate.lean:956`), named in simp lists; used at `HexVirtualSubst/Certificate.lean:980`.
  - `Hex.VirtualSubst.Gauss.equations_and_true` (`HexVirtualSubst/Gauss.lean:168`), named in simp lists; used at `HexVirtualSubst/Gauss.lean:1587`, `HexVirtualSubst/Gauss.lean:1818`, `HexVirtualSubst/Gauss.lean:2145`.
  - `Hex.VirtualSubst.Gauss.equations_or_false` (`HexVirtualSubst/Gauss.lean:172`), named in simp lists; used at `HexVirtualSubst/Gauss.lean:1593`, `HexVirtualSubst/Gauss.lean:1822`, `HexVirtualSubst/Gauss.lean:2151`.
  - `Hex.VirtualSubst.KeySeq.toList_empty` (`HexVirtualSubst/KeySeq.lean:1226`), named in simp lists; used at `HexVirtualSubst/SimplifyCompiled.lean:1283`, `HexVirtualSubst/SimplifyCompiled.lean:1284`, `HexVirtualSubst/SimplifyCompiled.lean:1285`, `HexVirtualSubst/SimplifyCompiled.lean:1289`.
  - `Hex.VirtualSubst.get_thunk` (`HexVirtualSubst/Refute.lean:1064`), named in simp lists; used at `HexVirtualSubst/Refute.lean:1098`, `HexVirtualSubst/Refute.lean:1114`, `HexVirtualSubst/Refute.lean:1129`.
  - `Hex.VirtualSubst.get_thunk_pure` (`HexVirtualSubst/Refute.lean:1068`), named in simp lists; used at `HexVirtualSubst/Refute.lean:1098`, `HexVirtualSubst/Refute.lean:1114`, `HexVirtualSubst/Refute.lean:1129`, `HexVirtualSubst/Refute.lean:1151`, `HexVirtualSubst/Refute.lean:1155`, `HexVirtualSubst/Refute.lean:1166`, `HexVirtualSubst/Refute.lean:1171`, `HexVirtualSubst/Refute.lean:1306`, `HexVirtualSubst/Refute.lean:1310`.
- Five constants are read only by the bodies of `partial def`s and stay:
  - `Task.open` (`HexVirtualSubst/Refute.lean:1602`), read as `t.open` in `produceRefuteLoop`
    (`HexVirtualSubst/Refute.lean:1611`, at `HexVirtualSubst/Refute.lean:1623`) and as `t.open` in `produceLoop`
    (`HexVirtualSubst/Psatz.lean:836`, at `HexVirtualSubst/Psatz.lean:846`);
  - `Pool.closed` (`HexVirtualSubst/Refute.lean:1561`), read as `cs.closed` in `produceRefuteLoop`
    (`HexVirtualSubst/Refute.lean:1624`) and in `produceLoop` (`HexVirtualSubst/Psatz.lean:851`);
  - `Pool.expandAt` (`HexVirtualSubst/Refute.lean:1576`), read as `cs.expandAt` in `produceRefuteLoop`
    (`HexVirtualSubst/Refute.lean:1668`, `HexVirtualSubst/Refute.lean:1673`), in `produceLoop`
    (`HexVirtualSubst/Psatz.lean:855`, `HexVirtualSubst/Psatz.lean:857`) and in `Task.open` (`HexVirtualSubst/Refute.lean:1605`);
  - `Tagged.closed` (`HexVirtualSubst/Refute.lean:1530`) and `Tagged.expandAt`
    (`HexVirtualSubst/Refute.lean:1522`), which only `Pool.closed` (`HexVirtualSubst/Refute.lean:1563`) and
    `Pool.expandAt` (`HexVirtualSubst/Refute.lean:1578`) call, on their `.seq` case.
- The field `Psatz.Item.assumed` (`HexVirtualSubst/Psatz.lean:224`) is read by the structure pattern
  `{ assumed := true, source := .inl c, .. }` (`HexVirtualSubst/Psatz.lean:650`).

This change removes one declaration, the field `Psatz.Scalar.ofInt` of the simplex's scalar
class, with its two instance definitions (`Float.ofLargeInt` and the coercion from `Int` to
`Rat`). No code read it, and no theorem mentions it. It renames nothing and makes nothing
private.

## Effect on compiled code

Removing `Scalar.ofInt` changes the generated C of `HexVirtualSubst.Psatz` only. The C of every
`HexVirtualSubst` module at `6be711f9dc` was compared with the C of the base, function by function.
[cdiff-fnorm.py.txt](cdiff-fnorm.py.txt) renames join-point parameters by their assignments and
compares each function's lines as a multiset; [cdiff-psatz.py.txt](cdiff-psatz.py.txt) also
renames the other locals by first occurrence and the `_closed_` constants by a placeholder.

| Module | C | Classification |
| --- | --- | --- |
| umbrella, `Elim`, `KeySeq`, `Order`, `Seq`, `Substitution` | identical | none |
| `Basic`, `Certificate`, `Gauss`, `Refute`, `Simplify`, `SimplifyCompiled`, `SimplifyTree` | differs | reordered `lean_dec` and permuted join-point parameters only |
| `Psatz` | differs | `Scalar` instances built with 14 fields instead of 15; projections of the fields that followed `ofInt` shifted down by one; the two instance closures removed; `attempt`'s `Rat.ofInt` closure, previously shared with the `Rat` instance, now its own constant with the same function |

The seven modules in the second row have no executable change, and `Basic` does not import
`Psatz`, so their differences are code generation order. The change has no performance effect to
measure.

Script checksums (md5): `cdiff-fnorm.py.txt` 6801f159a43749714dae67bf436597e6,
`cdiff-psatz.py.txt` 1b850230dff78902dc3978dd029aabda.

## Docstrings

This change adds 796 docstrings, after which every public declaration of `HexVirtualSubst` that
the docstring linters check has one; the lint run below enforces this in the build. Each states what its declaration says: for a
theorem its hypotheses and result, for a definition what it computes, for a field what it holds.

## Private declarations

The library has nine private theorems, none with a docstring:

- `modifyAt_not` through `modifyAt_iff₁` (`HexVirtualSubst/Certificate.lean:1037` to `HexVirtualSubst/Certificate.lean:1049`)
  are the `rfl` equations for one step of `modifyAt` into each child of `.not`, `.and`, `.or`
  and `.iff`;
- `getElem?_setIfInBounds_some` (`HexVirtualSubst/Substitution.lean:556`) says that an entry of an array after
  `setIfInBounds` is the written value or the old entry;
- `replicate_good` (`HexVirtualSubst/Substitution.lean:914`) says that arrays of `none` satisfy `CacheGood`.

Each statement is its whole content. No public declaration is made private.

## Phase 6 criteria

- Lint: clean, below.
- Docstrings: every public declaration that the docstring linters check, above.
- Dead declarations: the review above removes `Scalar.ofInt` and finds no other.
- Performance: the only executable change is the removed field, whose effect on the generated C
  is classified above, so there is no regression to measure.
- Native computation: the library's sources use no `native_decide`, `implemented_by` or external
  oracle; its compiled paths are `@[csimp]` replacements proved equal to the definitions.
- Deferrals: none.

## Lint

`HexVirtualSubstTheory.LintTests` runs Batteries' `#lint` over `HexVirtualSubst`, with every
default linter and also `docBlameThm`, so docstrings on the public definitions, structures,
inductive types, fields and theorems are enforced by the build. The docstring linters skip
private declarations, instances and some generated declarations.
