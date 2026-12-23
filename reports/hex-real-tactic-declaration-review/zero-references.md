# Zero-reference dispositions

The 81 source-located constants of `HexRealTactic` with no named user in the [inventory](declaration-use.json), grouped by the reason they stay. Each row gives one use or retention reason; a constant can have further uses. This change removes two further declarations, listed at the end.

## Named by a quoted name in the tactic's meta code (72)

Theorems that the meta code names by a quoted name (``` ``n ```): it applies them to build a proof term, or, for the statements of `Purify.Standard`, reads their statements to recognize the standard operations. A quoted name is a `Name` literal and leaves no reference in the constant's users. The evidence column gives one line that names each.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealTactic.Purify.pow_bound` | `HexRealTactic.Purify`:116 | `HexRealTactic/Purify.lean:880` |
| `Hex.RealTactic.Purify.natCast_bound` | `HexRealTactic.Purify`:127 | `HexRealTactic/Purify.lean:881` |
| `Hex.RealTactic.Purify.max_graph` | `HexRealTactic.Purify`:87 | `HexRealTactic/Purify.lean:866` |
| `Hex.RealTactic.Purify.inv_graph` | `HexRealTactic.Purify`:57 | `HexRealTactic/Purify.lean:860` |
| `Hex.RealTactic.Purify.Standard.sub_rat` | `HexRealTactic.Purify`:168 | `HexRealTactic/Purify.lean:340` |
| `Hex.RealTactic.Purify.Standard.natCast_nat` | `HexRealTactic.Purify`:197 | `HexRealTactic/Purify.lean:352` |
| `Hex.RealTactic.Purify.Standard.ratCast_real'` | `HexRealTactic.Purify`:163 | `HexRealTactic/Purify.lean:355` |
| `Hex.RealTactic.Purify.Standard.rpow_real` | `HexRealTactic.Purify`:150 | `HexRealTactic/Purify.lean:344` |
| `Hex.RealTactic.Purify.Standard.neg_rat` | `HexRealTactic.Purify`:171 | `HexRealTactic/Purify.lean:343` |
| `Hex.RealTactic.Purify.Standard.zero_real` | `HexRealTactic.Purify`:155 | `HexRealTactic/Separate.lean:147` |
| `Hex.RealTactic.Purify.Standard.ofNat_real` | `HexRealTactic.Purify`:157 | `HexRealTactic/Separate.lean:151` |
| `Hex.RealTactic.Purify.Standard.one_real` | `HexRealTactic.Purify`:156 | `HexRealTactic/Separate.lean:148` |
| `Hex.RealTactic.Purify.Standard.sub_nat` | `HexRealTactic.Purify`:192 | `HexRealTactic/Purify.lean:340` |
| `Hex.RealTactic.Purify.Standard.mul_nat` | `HexRealTactic.Purify`:193 | `HexRealTactic/Purify.lean:341` |
| `Hex.RealTactic.Purify.Standard.mul_rat` | `HexRealTactic.Purify`:169 | `HexRealTactic/Purify.lean:341` |
| `Hex.RealTactic.Purify.Standard.pow_rat` | `HexRealTactic.Purify`:172 | `HexRealTactic/Purify.lean:344` |
| `Hex.RealTactic.Purify.Standard.natCast_int` | `HexRealTactic.Purify`:188 | `HexRealTactic/Purify.lean:352` |
| `Hex.RealTactic.Purify.Standard.pow_int` | `HexRealTactic.Purify`:186 | `HexRealTactic/Purify.lean:344` |
| `Hex.RealTactic.Purify.Standard.neg_int` | `HexRealTactic.Purify`:185 | `HexRealTactic/Purify.lean:343` |
| `Hex.RealTactic.Purify.Standard.add_rat` | `HexRealTactic.Purify`:167 | `HexRealTactic/Purify.lean:339` |
| `Hex.RealTactic.Purify.Standard.div_nat` | `HexRealTactic.Purify`:194 | `HexRealTactic/Purify.lean:342` |
| `Hex.RealTactic.Purify.Standard.lt_real` | `HexRealTactic.Purify`:164 | `HexRealTactic/Separate.lean:185` |
| `Hex.RealTactic.Purify.Standard.ofScientific_rat` | `HexRealTactic.Purify`:174 | `HexRealTactic/Purify.lean:351` |
| `Hex.RealTactic.Purify.Standard.abs_real` | `HexRealTactic.Purify`:152 | `HexRealTactic/Purify.lean:346` |
| `Hex.RealTactic.Purify.Standard.add_real` | `HexRealTactic.Purify`:144 | `HexRealTactic/Purify.lean:339` |
| `Hex.RealTactic.Purify.Standard.neg_real` | `HexRealTactic.Purify`:148 | `HexRealTactic/Separate.lean:155` |
| `Hex.RealTactic.Purify.Standard.ofNat_rat` | `HexRealTactic.Purify`:173 | `HexRealTactic/Purify.lean:350` |
| `Hex.RealTactic.Purify.Standard.add_nat` | `HexRealTactic.Purify`:191 | `HexRealTactic/Purify.lean:339` |
| `Hex.RealTactic.Purify.Standard.lt_asymm` | `HexRealTactic.Purify`:218 | `HexRealTactic/Separate.lean:230` |
| `Hex.RealTactic.Purify.Standard.intCast_int` | `HexRealTactic.Purify`:189 | `HexRealTactic/Purify.lean:353` |
| `Hex.RealTactic.Purify.Standard.natCast_rat` | `HexRealTactic.Purify`:176 | `HexRealTactic/Purify.lean:352` |
| `Hex.RealTactic.Purify.Standard.not_le_of_lt` | `HexRealTactic.Purify`:220 | `HexRealTactic/Separate.lean:231` |
| `Hex.RealTactic.Purify.Standard.add_int` | `HexRealTactic.Purify`:181 | `HexRealTactic/Purify.lean:339` |
| `Hex.RealTactic.Purify.Standard.le_real` | `HexRealTactic.Purify`:165 | `HexRealTactic/Purify.lean:357` |
| `Hex.RealTactic.Purify.Standard.mul_int` | `HexRealTactic.Purify`:183 | `HexRealTactic/Purify.lean:341` |
| `Hex.RealTactic.Purify.Standard.max_real` | `HexRealTactic.Purify`:153 | `HexRealTactic/Purify.lean:347` |
| `Hex.RealTactic.Purify.Standard.le_of_lt` | `HexRealTactic.Purify`:212 | `HexRealTactic/Separate.lean:215` |
| `Hex.RealTactic.Purify.Standard.min_real` | `HexRealTactic.Purify`:154 | `HexRealTactic/Purify.lean:348` |
| `Hex.RealTactic.Purify.Standard.div_real` | `HexRealTactic.Purify`:147 | `HexRealTactic/Separate.lean:154` |
| `Hex.RealTactic.Purify.Standard.pow_real` | `HexRealTactic.Purify`:149 | `HexRealTactic/Purify.lean:344` |
| `Hex.RealTactic.Purify.Standard.div_int` | `HexRealTactic.Purify`:184 | `HexRealTactic/Purify.lean:342` |
| `Hex.RealTactic.Purify.Standard.ratCast_rat` | `HexRealTactic.Purify`:178 | `HexRealTactic/Purify.lean:354` |
| `Hex.RealTactic.Purify.Standard.intCast_rat` | `HexRealTactic.Purify`:177 | `HexRealTactic/Purify.lean:353` |
| `Hex.RealTactic.Purify.Standard.mul_real` | `HexRealTactic.Purify`:146 | `HexRealTactic/Purify.lean:341` |
| `Hex.RealTactic.Purify.Standard.ne_of_gt` | `HexRealTactic.Purify`:216 | `HexRealTactic/Separate.lean:221` |
| `Hex.RealTactic.Purify.Standard.sub_real` | `HexRealTactic.Purify`:145 | `HexRealTactic/Purify.lean:340` |
| `Hex.RealTactic.Purify.Standard.inv_real` | `HexRealTactic.Purify`:151 | `HexRealTactic/Purify.lean:345` |
| `Hex.RealTactic.Purify.Standard.div_rat` | `HexRealTactic.Purify`:170 | `HexRealTactic/Purify.lean:342` |
| `Hex.RealTactic.Purify.Standard.ratCast_real` | `HexRealTactic.Purify`:162 | `HexRealTactic/Purify.lean:354` |
| `Hex.RealTactic.Purify.Standard.sub_int` | `HexRealTactic.Purify`:182 | `HexRealTactic/Purify.lean:340` |
| `Hex.RealTactic.Purify.Standard.natCast_real` | `HexRealTactic.Purify`:160 | `HexRealTactic/Purify.lean:352` |
| `Hex.RealTactic.Purify.Standard.ofNat_nat` | `HexRealTactic.Purify`:196 | `HexRealTactic/Purify.lean:350` |
| `Hex.RealTactic.Purify.Standard.ratCast_rat'` | `HexRealTactic.Purify`:179 | `HexRealTactic/Purify.lean:355` |
| `Hex.RealTactic.Purify.Standard.ofNat_int` | `HexRealTactic.Purify`:187 | `HexRealTactic/Purify.lean:350` |
| `Hex.RealTactic.Purify.Standard.ne_of_lt` | `HexRealTactic.Purify`:214 | `HexRealTactic/Separate.lean:218` |
| `Hex.RealTactic.Purify.Standard.pow_nat` | `HexRealTactic.Purify`:195 | `HexRealTactic/Purify.lean:344` |
| `Hex.RealTactic.Purify.Standard.intCast_real` | `HexRealTactic.Purify`:161 | `HexRealTactic/Purify.lean:353` |
| `Hex.RealTactic.Purify.Standard.ofScientific_real` | `HexRealTactic.Purify`:158 | `HexRealTactic/Purify.lean:351` |
| `Hex.RealTactic.Purify.exp_bound` | `HexRealTactic.Purify`:130 | `HexRealTactic/Purify.lean:882` |
| `Hex.RealTactic.Purify.rpow_bound` | `HexRealTactic.Purify`:105 | `HexRealTactic/Purify.lean:879` |
| `Hex.RealTactic.Purify.rpow_nat_graph` | `HexRealTactic.Purify`:101 | `HexRealTactic/Purify.lean:870` |
| `Hex.RealTactic.Purify.inv_graph_of_ne` | `HexRealTactic.Purify`:64 | `HexRealTactic/Purify.lean:858` |
| `Hex.RealTactic.Purify.sqrt_graph` | `HexRealTactic.Purify`:68 | `HexRealTactic/Purify.lean:864` |
| `Hex.RealTactic.Purify.min_graph` | `HexRealTactic.Purify`:94 | `HexRealTactic/Purify.lean:867` |
| `Hex.RealTactic.Rational.Formula.iff_iff` | `HexRealTactic.Rational`:613 | `HexRealTactic/Transfer.lean:283` |
| `Hex.RealTactic.Rational.Formula.ne_iff` | `HexRealTactic.Rational`:642 | `HexRealTactic/Transfer.lean:300` |
| `Hex.RealTactic.Rational.Formula.true_iff'` | `HexRealTactic.Rational`:618 | `HexRealTactic/Transfer.lean:290` |
| `Hex.RealTactic.Rational.Formula.gt_iff` | `HexRealTactic.Rational`:647 | `HexRealTactic/Transfer.lean:230` |
| `Hex.RealTactic.Rational.Formula.false_iff'` | `HexRealTactic.Rational`:622 | `HexRealTactic/Transfer.lean:294` |
| `Hex.RealTactic.Rational.Formula.or_iff` | `HexRealTactic.Rational`:603 | `HexRealTactic/Transfer.lean:281` |
| `Hex.RealTactic.Rational.Formula.not_iff` | `HexRealTactic.Rational`:593 | `HexRealTactic/Transfer.lean:287` |
| `Hex.RealTactic.Rational.Formula.ge_iff` | `HexRealTactic.Rational`:651 | `HexRealTactic/Transfer.lean:230` |

## Instances generated by a `deriving` clause (5)

Instances generated by a `deriving` clause on the type. They are kept as part of the type's public interface (`Inhabited` for `partial def` and array defaults, `Repr` for `#eval`, `DecidableEq` for comparisons), whether or not a named declaration uses them now.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealTactic.Rational.instDecidableEqRel` | `HexRealTactic.Rational`:165 | `deriving` clause at `HexRealTactic/Rational.lean:165` |
| `Hex.RealTactic.instInhabitedEnding` | `HexRealTactic.Tactic`:735 | `deriving` clause at `HexRealTactic/Tactic.lean:735` |
| `Hex.RealTactic.instInhabitedRow` | `HexRealTactic.Tactic`:751 | `deriving` clause at `HexRealTactic/Tactic.lean:751` |
| `Hex.RealTactic.instInhabitedMethod` | `HexRealTactic.Tactic`:69 | `deriving` clause at `HexRealTactic/Tactic.lean:69` |
| `Hex.RealTactic.instReprMethod` | `HexRealTactic.Tactic`:69 | `deriving` clause at `HexRealTactic/Tactic.lean:69` |

## The tactic's syntax and elaborator (2)

The `rcf` syntax is the user-facing entry point, and `evalRcf` is registered for it by the `@[tactic rcf]` attribute. The parser and elaborator tables refer to them by name only.

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealTactic.rcf` | `HexRealTactic.Tactic`:1302 | the syntax that parses `rcf` wherever `HexRealTactic` is imported |
| `Hex.RealTactic.evalRcf` | `HexRealTactic.Tactic`:1319 | `@[tactic rcf]` at `HexRealTactic/Tactic.lean:1321` |

## Uses the inventory cannot see (2)

| Constant | Module:line | Evidence |
| --- | --- | --- |
| `Hex.RealTactic.Purify.find` | `HexRealTactic.Purify`:716 | called at `HexRealTactic/Tests/Sharing.lean:64`, inside an anonymous command |
| `Hex.RealTactic.Separate.estimate` | `HexRealTactic.Separate`:68 | called by `approx` at `HexRealTactic/Separate.lean:64`; both are `partial def`s in one `mutual` block, so the call is in `approx._unsafe_rec`, the executable body, and names `estimate._unsafe_rec` instead of `estimate` |

## Removed by this change (2)

- `Hex.RealTactic.Purify.generalizeTerms`, `generalizeAll` with no aliases, which nothing called. Its description is now part of `generalizeAll`'s docstring.
- The field `Hex.RealTactic.Purify.Entry.term`, which was set at its one construction site in `purify` and never read.
