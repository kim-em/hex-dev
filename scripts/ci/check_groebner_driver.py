#!/usr/bin/env python3
"""Check the standalone candidate driver against the independently checked corpus.

No timing threshold or scientific performance claim belongs in this check.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.groebner_json import loads


def check(binary: Path) -> list[dict]:
    responses = []
    with tempfile.TemporaryDirectory(prefix="groebner-driver-") as directory:
        path = Path(directory) / "input.json"

        def invoke(payload, options=(), code=0, kind="unchecked_candidate"):
            path.write_text(json.dumps(payload) + "\n")
            result = subprocess.run([str(binary), *options, str(path)], capture_output=True,
                                    text=True, timeout=30)
            assert result.returncode == code, (result.returncode, result.stdout, result.stderr)
            value = loads(result.stdout)
            assert value["kind"] == kind, value
            assert "basis" in value if code == 0 else "basis" not in value, value
            responses.append({key: item for key, item in value.items() if key not in ("candidateNanos", "basisNanos")})
            return value

        records = [loads(line) for line in
                   (ROOT / "conformance-fixtures/HexGroebner/f4.jsonl").read_text().splitlines()]
        assert records, "empty F4 conformance corpus"
        assert len({record["case"] for record in records}) == len(records), "duplicate case names"
        for record in records:
            expected = record["value"]
            scheduling = expected["scheduling"]
            assert scheduling in ["degree", "sugar"]
            # Degree profiles deliberately check the unflagged default scheduling;
            # the fixtures pin plain F4's counters.
            selection = ["--route", "f4"] + ([] if scheduling == "degree" else ["--scheduling", scheduling])
            value = invoke({key: expected[key] for key in ["p", "variables", "order", "generators"]}, selection)
            assert value["basis"] == expected["basis"], record["case"]
            assert value["batchSize"] == expected["batchSize"], record["case"]
            serial = invoke({key: expected[key] for key in ["p", "variables", "order", "generators"]},
                            [*selection, "--batch-size", "1", "--batch-probe", "0"])
            assert value["scheduling"] == serial["scheduling"] == scheduling, record["case"]
            assert serial["basis"] == expected["basis"], record["case"]
            for response in [value, serial]:
                assert response["statistics"]["matrixZeroRows"] <= response["statistics"]["matrixTargets"], record["case"]
            for key, fixture in [("work", "serialWork"), ("rounds", "serialRounds"),
                                 ("chainPairs", "serialChainPairs"), ("matrixTargets", "serialMatrixTargets"),
                                 ("matrixReductions", "serialMatrixReductions"), ("matrixZeroRows", "serialMatrixZeroRows")]:
                assert serial["statistics"][key] == expected[fixture], (record["case"], fixture)
            assert (value["p"], value["variables"], value["order"], value["randomState"]) == (
                expected["p"], expected["variables"], expected["order"], 0)
            for key in ["work", "pairs", "rounds", "largestBatch", "peakMatrixRows", "peakMatrixEntries",
                        "productPairs", "chainPairs", "gmPairs", "matrixEntries",
                        "matrixTargets", "matrixReductions", "matrixZeroRows"]:
                assert value["statistics"][key] == expected[key], (record["case"], key)

        unit = {"p": 7, "variables": 1, "order": "grevlex", "generators": [[[[0], 2]]]}
        default = invoke(unit)
        assert default["scheduling"] == "degree" and default["basis"] == [[[[0], 1]]]
        assert default["delayedReduction"] is True
        for modulus in [2,3,251,257,65521,65537,2147483647]:
            canonical = {**unit,"p":modulus,"generators":[[[[0],1]]]}
            enabled = invoke(canonical, ["--delayed-reduction","true"])
            disabled = invoke(canonical, ["--delayed-reduction","false"])
            assert enabled["delayedReduction"] is True and disabled["delayedReduction"] is False
            assert {k:v for k,v in enabled.items() if k not in ["candidateNanos","delayedReduction"]} == {
                k:v for k,v in disabled.items() if k not in ["candidateNanos","delayedReduction"]}

        # `--basis-nanos` adds only the basis time, at most the candidate time.
        assert "basisNanos" not in default
        timed = invoke(unit, ["--basis-nanos"])
        assert 0 <= timed.pop("basisNanos") <= timed["candidateNanos"]
        assert {k: v for k, v in timed.items() if k != "candidateNanos"} == {
            k: v for k, v in default.items() if k != "candidateNanos"}
        invoke(unit, ["--work", "--basis-nanos", "100000000"], code=2, kind="invalid_input")
        assert invoke(unit, ["--scheduling", "sugar", "--scheduling", "degree"])["scheduling"] == "degree"
        assert invoke({**unit, "generators": []})["basis"] == []
        assert invoke({**unit, "generators": [[]]})["basis"] == []
        ordinary_two = {**unit, "p": 2, "generators": [[[[2], 1], [[1], 1]]]}
        assert invoke(ordinary_two)["basis"] == ordinary_two["generators"]
        for order in ["lex", "grlex", "grevlex"]:
            assert invoke({**unit, "order": order})["order"] == order
        for modulus in [0, 1, 4, 2**31, 2**200]:
            invoke({**unit, "p": modulus}, code=2, kind="invalid_input")
        for malformed in [{}, {**unit, "order": "unknown"}, {**unit, "p": -7},
                          {**unit, "generators": [[[[0], 2**64]]]},
                          {**unit, "generators": [[[[0], 7]]]},
                          {**unit, "generators": [[[[0, 0], 1]]]},
                          {**unit, "generators": [[[[0], -1]]]}]:
            invoke(malformed, code=2, kind="invalid_input")
        invoke({**unit, "generators": [[[[2**32], 1]]]}, code=4, kind="representation")
        for option in ["--work", "--packed-bytes", "--monomials", "--matrix-entries", "--matrix-rows", "--basis", "--variables"]:
            invoke(unit, [option, "0"], code=3, kind="exhausted")
        pair_input = {"p": 7, "variables": 2, "order": "grevlex", "generators": [
            [[[2, 0], 1], [[0, 1], 6]], [[[1, 1], 1], [[0, 0], 6]]]}
        for option in ["--pairs", "--rounds"]:
            invoke(pair_input, [option, "0"], code=3, kind="exhausted")
        invoke({**unit, "variables": 10001, "generators": []}, code=3, kind="exhausted")
        assert invoke({**unit, "variables": 10001, "generators": []},
                      ["--variables", "10001"])["basis"] == []
        assert invoke(unit, ["--basis", "1"])["basis"] == [[[[0], 1]]]
        for options in [["--delayed-reduction", "unknown"], ["--scheduling", "unknown"], ["--unknown", "1"], ["--work", "bad"], ["--work", "-1"]]:
            invoke(unit, options, code=2, kind="invalid_input")
        result = subprocess.run([str(binary), str(path.with_name("missing.json"))],
                                capture_output=True, text=True, timeout=30)
        assert result.returncode == 2 and loads(result.stdout)["kind"] == "invalid_input"
        path.write_text("{malformed json")
        result = subprocess.run([str(binary), str(path)], capture_output=True, text=True, timeout=30)
        assert result.returncode == 2 and loads(result.stdout)["kind"] == "invalid_input"
        for batch in ["0", "1"]:
            assert invoke(unit, ["--batch-size", batch])["batchSize"] == 1
        help_result = subprocess.run([str(binary), "--help"], capture_output=True, text=True, timeout=30)
        assert help_result.returncode == 0 and "--variables" in help_result.stdout
        result = subprocess.run([str(binary), str(path), "--work", "5"],
                                capture_output=True, text=True, timeout=30)
        assert result.returncode == 2 and "options must precede" in loads(result.stdout)["message"]
    print(f"candidate driver: {len(records)} complete corpus outputs/counters and input/resource boundaries passed")
    return responses


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, action="append")
    args = parser.parse_args()
    binaries = args.binary or [ROOT / ".lake/build/bin/hexgroebner_compute",
                               ROOT / ".lake/build/bin/hexgroebner_compute_full"]
    baseline = None
    for binary in binaries:
        print(f"Checking {binary.name}", flush=True)
        responses = check(binary.resolve())
        if baseline is not None:
            assert responses == baseline, "default/reference non-timing responses differ"
        baseline = responses


if __name__ == "__main__":
    main()
