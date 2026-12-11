#!/usr/bin/env python3
"""Parse HexGroebner interchange monomial-order names.

Names are `lex`, `grlex`, `grevlex`, or block (product) orders such as
`grevlex(2),grevlex`: consecutive leading variable blocks `name(size)`,
most significant first, followed by the component ordering every remaining
variable. As in Lean's `validBlocks`, a block order needs at least one block
and every declared width must be positive. Blocks are clipped to the arity,
and blocks past it are dropped.
"""
from __future__ import annotations

import re

BASES = ("lex", "grlex", "grevlex")


def blocks(name: str, variables: int) -> list[tuple[str, int, int]]:
    """Return `(component, start, stop)` for each nonempty block."""
    if name in BASES:
        return [(name, 0, variables)] if variables else []
    *heads, rest = name.split(",")
    if not heads or rest not in BASES:
        raise ValueError(f"unknown monomial order: {name}")
    result, start = [], 0
    for head in heads:
        match = re.fullmatch(r"(lex|grlex|grevlex)\((\d+)\)", head)
        if not match or int(match[2]) == 0:
            raise ValueError(f"unknown monomial order: {name}")
        stop = start + min(int(match[2]), variables - start)
        if stop > start:
            result.append((match[1], start, stop))
        start = stop
    if variables > start:
        result.append((rest, start, variables))
    return result


def singular(name: str, variables: int) -> str:
    """Singular ring ordering with the same variable precedence."""
    letter = {"lex": "lp", "grlex": "Dp", "grevlex": "dp"}
    parts = blocks(name, variables)
    if len(parts) == 1:
        return letter[parts[0][0]]
    return "(" + ",".join(f"{letter[o]}({stop - start})" for o, start, stop in parts) + ")"


def sympy_order(name: str, variables: int):
    """SymPy monomial order, using `ProductOrder` for block orders."""
    from sympy.polys.orderings import ProductOrder, grevlex, grlex, lex
    base = {"lex": lex, "grlex": grlex, "grevlex": grevlex}
    if name in BASES:
        return name
    parts = blocks(name, variables)
    if len(parts) == 1:
        return base[parts[0][0]]
    return ProductOrder(*((base[o], (lambda m, a=start, b=stop: m[a:b])) for o, start, stop in parts))
