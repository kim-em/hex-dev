#!/usr/bin/env python3
"""Replay `rcf`'s dispatch under other method orders from per-method runs.

    dispatch_order.py corpus.jsonl method-attempts.jsonl

`method-attempts.jsonl` holds the `m:<method>` arms of `run_corpus.py` (each
method run alone, stage by stage, on every goal) and the `rcf` arm (the front
end itself) of the same run.

The front end tries the applicable methods of its order (`order` in
`HexRealTactic/Tactic.lean`) until one proves the goal or one returns a
decisive false verdict; when none proves it, it purifies the goal once and
tries `virtual_subst`, `nra` and `cad` on it, in a fixed order of its own. The
replay takes a main order and a purified order and charges each stage its
measured time. A method that proves the goal ends the replay with the rest of
its declaration's measured time (elaboration and kernel check); if its
declaration was rejected or timed out after the tactic succeeded, the replay
ends there too, without a proof. A stage still running when its run was killed
at the timeout was running for at least the rest of the budget, so it ends the
replay as a timeout; the replay caps every total at 60 s.

Two approximations: each isolated purified stage includes its own purification,
which the front end does once, so purified stages after the first are
overcharged by that time; and the replay omits the front end's bookkeeping
between stages. The `rcf` arm measures both, and the replay of the default
orders is compared with it.
"""
from __future__ import annotations

import itertools
import json
import statistics
import sys
from collections import Counter, defaultdict

TIMEOUT_MS = 60_000.0
METHODS = ("rcf", "psatz", "virtual_subst", "nra", "cad")
PURIFIED = ("virtual_subst", "nra", "cad")
SWAP = ("rcf", "psatz", "nra", "virtual_subst", "cad")
SWAP_PURIFIED = ("nra", "virtual_subst", "cad")


def last(path: str) -> dict[tuple[str, str], dict]:
    out: dict[tuple[str, str], dict] = {}
    for ln in open(path):
        r = json.loads(ln)
        out[(r["id"], r["arm"])] = r
    return out


def stages(rec: dict) -> dict:
    """The stages of one method run. Each has `status` `n/a`, `proved`,
    `failed`, `false` (a decisive false verdict) or `killed` (still running when
    the run ended), and `ms`. `after` is the declaration's time beyond its
    stages; `accepted` whether it was proved without `sorry`; `broken` whether
    the run crashed or its stage log is missing or cut off, so that its stages
    are unknown."""
    out: dict = {}
    broken = rec["status"] == "crash" or not rec.get("steps")
    for st in rec.get("steps") or []:
        stage, status = st["stage"], st["status"]
        if status == "partial":
            broken = True
            continue
        if status == "start":
            out[stage] = {"status": "killed", "ms": 0.0}
        elif status == "failed" and st.get("false") and st.get("decisive"):
            out[stage] = {"status": "false", "ms": st["ms"]}
        else:
            out[stage] = {"status": status, "ms": st.get("ms", 0.0)}
    spent = sum(v["ms"] for v in out.values())
    out["after"] = max(0.0, rec.get("ms", TIMEOUT_MS) - spent)
    out["accepted"] = rec["status"] == "proved"
    out["killed"] = rec["status"] == "timeout"
    out["broken"] = broken
    return out


def simulate(order: tuple[str, ...], runs: dict[str, dict],
             purified: tuple[str, ...] = PURIFIED) -> tuple[str, float, str]:
    """(`proved`, `false`, `timeout`, `rejected` or `failed`; time in ms; the
    method that decided, `*` marking the purified stage). Raises `Incomplete`
    on reaching a stage whose outcome a `broken` run did not record."""
    t = 0.0

    def stage(m: str, name: str, tag: str) -> tuple[str, float, str] | None:
        nonlocal t
        st = runs[m].get(name)
        if runs[m]["broken"] and (st is None or st["status"] == "killed"):
            raise Incomplete(tag)
        if st is None:
            st = {"status": "n/a", "ms": 0.0}
        if st["status"] == "killed":
            return "timeout", TIMEOUT_MS, tag
        t += st["ms"]
        if st["status"] == "proved":
            t += runs[m]["after"]
            if not runs[m]["accepted"]:
                if runs[m]["killed"] or t > TIMEOUT_MS:
                    return "timeout", TIMEOUT_MS, tag
                return "rejected", t, tag
        if t > TIMEOUT_MS:
            return "timeout", TIMEOUT_MS, tag
        if st["status"] == "proved":
            return "proved", t, tag
        if st["status"] == "false":
            return "false", t, tag
        return None

    for m in order:
        if (r := stage(m, "main", m)) is not None:
            return r
    searched = False
    for m in purified:
        st = runs[m].get("purified")
        # Nothing to purify: the front end looks once.
        if st is not None and st["status"] == "n/a" and searched:
            continue
        searched = True
        if (r := stage(m, "purified", m + "*")) is not None:
            return r
    return "failed", t, ""


class Incomplete(Exception):
    """A replay reached a stage that the method runs did not record."""


def median(xs: list[float]) -> float:
    return statistics.median(xs) if xs else 0.0


def main() -> None:
    corpus = [json.loads(ln) for ln in open(sys.argv[1])]
    recs = last(sys.argv[2])
    goals: dict[str, dict[str, dict]] = {}
    missing = 0
    for row in corpus:
        rs = {m: recs.get((row["id"], "m:" + m)) for m in METHODS}
        if any(r is None or r["status"] == "n/a" for r in rs.values()):
            missing += 1
            continue
        goals[row["id"]] = {m: stages(r) for m, r in rs.items()}
    source = {row["id"]: row["id"].split(":")[0] for row in corpus}
    print(f"goals with all five method runs: {len(goals)} ({missing} without)")

    default = {g: simulate(METHODS, runs) for g, runs in goals.items()}

    # Agreement of the replayed default order with the measured front end.
    agree = Counter()
    ratios = []
    for g, (res, t, _) in default.items():
        f = recs.get((g, "rcf"))
        if not f:
            continue
        agree[(res == "proved", f["status"] == "proved")] += 1
        if res == "proved" and f["status"] == "proved":
            ratios.append(f["ms"] / t)
    print("replayed default vs measured rcf, (replay proves, rcf proves): "
          + ", ".join(f"{k}: {v}" for k, v in sorted(agree.items())))
    if len(ratios) >= 2:
        q = statistics.quantiles(ratios, n=4)
        print(f"measured / replayed time on goals both prove: median {q[1]:.2f}, "
              f"quartiles {q[0]:.2f} and {q[2]:.2f}")

    # Which method proves each goal, and the time spent before it.
    winners: dict[str, list[float]] = defaultdict(list)
    for g, (res, t, who) in default.items():
        if res == "proved":
            m = who.rstrip("*")
            own = goals[g][m]["purified" if who.endswith("*") else "main"]["ms"]
            winners[who].append(t - own - goals[g][m]["after"])
    print("\ndefault order: method that proves the goal (* on the purified goal), "
          "goals, median and total ms spent before it")
    for who, b in sorted(winners.items(), key=lambda kv: -len(kv[1])):
        print(f"  {who:16s} {len(b):4d}  median {median(b):9.1f}  total {sum(b):10.1f}")
    ends = Counter((res, who) for res, _, who in default.values() if res != "proved")
    print("default order, goals not proved, by outcome and stage: "
          + ", ".join(f"{r}/{w or '-'} {n}" for (r, w), n in ends.most_common()))

    # Goals each method proves on its own (declaration accepted), and those only it proves.
    alone = {m: {g for g, runs in goals.items() if runs[m]["accepted"]} for m in METHODS}
    only = {m: len(alone[m] - set().union(*(alone[o] for o in METHODS if o != m)))
            for m in METHODS}
    print("\nproved by the method alone (only by it): "
          + ", ".join(f"{m} {len(alone[m])} ({only[m]})" for m in METHODS))

    def summary(order: tuple[str, ...], purified: tuple[str, ...] = PURIFIED):
        res = [simulate(order, runs, purified) for runs in goals.values()]
        proved = [t for r, t, _ in res if r == "proved"]
        return len(proved), median(proved), sum(proved) / 1000, sum(t for _, t, _ in res) / 1000

    def line(label: str, r: tuple[int, float, float, float]) -> None:
        print(f"  {label:44s} {r[0]:4d} {r[1]:9.1f} {r[2]:9.1f} {r[3]:9.1f}")

    print("\nmain order (purified order virtual_subst nra cad unless stated): goals proved, "
          "median ms over proofs, total s over proofs, total s over all goals")
    named = {
        "default": (METHODS, PURIFIED),
        "swap virtual_subst/nra in the main order": (SWAP, PURIFIED),
        "swap virtual_subst/nra in both orders": (SWAP, SWAP_PURIFIED),
    }
    for pos in range(5):
        o = [m for m in METHODS if m != "psatz"]
        o.insert(pos, "psatz")
        if tuple(o) != METHODS:
            named[f"psatz at position {pos + 1}"] = (tuple(o), PURIFIED)
    for label, (o, p) in named.items():
        line(label, summary(o, p))
    rows = [(o, summary(o)) for o in itertools.permutations(METHODS)]
    print("  the five main orders with most proofs, then least total time over proofs:")
    for o, r in sorted(rows, key=lambda x: (-x[1][0], x[1][2]))[:5]:
        line(" ".join(o), r)
    print("  the five main orders with least total time over all goals:")
    for o, r in sorted(rows, key=lambda x: x[1][3])[:5]:
        line(" ".join(o), r)
    print("  purified orders under the default main order:")
    for p in itertools.permutations(PURIFIED):
        line("purified " + " ".join(p), summary(METHODS, p))

    print("\nper source, default | swap in the main order | swap in both: "
          "goals proved, median ms over proofs, total s over all goals")
    by: dict[str, list[str]] = defaultdict(list)
    for g in goals:
        by[source[g]].append(g)
    for src, ids in sorted(by.items()):
        cells = []
        for o, p in ((METHODS, PURIFIED), (SWAP, PURIFIED), (SWAP, SWAP_PURIFIED)):
            res = [simulate(o, goals[g], p) for g in ids]
            pr = [t for r, t, _ in res if r == "proved"]
            cells.append(f"{len(pr):3d} {median(pr):8.1f} {sum(t for _, t, _ in res) / 1000:7.1f}")
        print(f"  {src:10s} " + " | ".join(cells))

    for label, (o, p) in (("swap in the main order", (SWAP, PURIFIED)),
                          ("swap in both orders", (SWAP, SWAP_PURIFIED))):
        print(f"\nlargest changes under the {label}, ms default -> swapped:")
        diffs = []
        for g, runs in goals.items():
            a, b = default[g], simulate(o, runs, p)
            diffs.append((b[1] - a[1], g, a, b))
        diffs.sort()
        for d, g, a, b in diffs[:5] + diffs[-5:]:
            print(f"  {d:+10.1f}  {g}  {a[0]}/{a[2]} {a[1]:.0f} -> {b[0]}/{b[2]} {b[1]:.0f}")


if __name__ == "__main__":
    try:
        main()
    except Incomplete as e:
        sys.exit(f"dispatch_order: a replay reached stage {e} of a run that crashed or "
                 "was cut off; rerun that goal's attempts")
