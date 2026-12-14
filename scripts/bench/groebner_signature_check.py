#!/usr/bin/env python3
"""Compare signature-based F4 with plain F4 on standalone driver inputs.

Each input JSON is run through `hexgroebner_compute` with `--route f4` and
`--route signature` (or `--route auto` with `--route-under-test auto`) under the
corpus ceilings. Complete reduced bases must be identical; with `--singular`,
the tested basis is also checked against Singular's reduced basis. Contexts the
signature route rejects (characteristic two, orders other than grevlex) must
report `ComputeError.route`; `auto` runs plain F4 on them. The labelled round cap
`Signature.F4.roundCap` lies far above every corpus run, so reaching it (`auto`
handover `rounds`, or `ComputeError.route` from `signature` on a supported
context) is reported as `capped`, a failure. Correctness checks run in
parallel and are not timing measurements. One JSON line per input is written.
"""

from pathlib import Path
import argparse, concurrent.futures, json, os, subprocess, sys, time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.oracle import groebner_singular
from scripts.bench.neutral import neutral

CEILING = str(2 ** 50)
LIMITS = ["--work", CEILING, "--packed-bytes", CEILING, "--monomials", CEILING, "--pairs", CEILING,
          "--rounds", CEILING, "--matrix-entries", CEILING, "--matrix-rows", CEILING,
          "--basis", CEILING, "--variables", "1000000"]
COUNTERS = ["rounds", "matrixTargets", "matrixZeroRows", "matrixReductions", "peakMatrixRows",
            "peakMatrixEntries", "matrixEntries", "work"]


def run(binary, route, path, timeout, extra):
    start = time.monotonic()
    try:
        result = subprocess.run([str(binary), "--route", route, *LIMITS, *extra, str(path)],
                                capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"kind": "timeout", "seconds": time.monotonic() - start}
    try:
        value = json.loads(result.stdout)
    except json.JSONDecodeError:
        return {"kind": "crash", "returncode": result.returncode, "stderr": result.stderr[-2000:]}
    value["seconds"] = time.monotonic() - start
    return value


def check(args, path):
    data = json.loads(path.read_text())
    supported = (data["order"] == "grevlex" and data["p"] > 2) or args.route_under_test == "auto"
    plain = run(args.hex, "f4", path, args.timeout, args.option)
    signature = run(args.hex, args.route_under_test, path, args.timeout, args.option)
    record = {"case": path.stem, "p": data["p"], "order": data["order"],
              "plain": plain["kind"], "signature": signature["kind"],
              "plainSeconds": plain.get("seconds"), "signatureSeconds": signature.get("seconds")}
    for name, value in [("plainStatistics", plain), ("signatureStatistics", signature)]:
        if "statistics" in value:
            record[name] = {key: value["statistics"].get(key) for key in COUNTERS + ["signature"]}
            record[name]["candidateNanos"] = value.get("candidateNanos")
    if not supported:
        record["status"] = "ok" if signature["kind"] == "invalid_input" and \
            signature.get("message") == "Hex.Groebner.ComputeError.route" else "unexpected"
        return record
    if signature.get("statistics", {}).get("signature", {}).get("handover") == "rounds" or \
            (signature["kind"] == "invalid_input" and
             signature.get("message") == "Hex.Groebner.ComputeError.route"):
        record["status"] = "capped"
        return record
    if plain["kind"] != "unchecked_candidate" or signature["kind"] != "unchecked_candidate":
        record["status"] = "incomplete"
        return record
    same = plain["basis"] == signature["basis"]
    record["status"] = "ok" if same else "mismatch"
    if same and args.singular:
        item = {"case": path.stem, "value": {"p": data["p"], "variables": data["variables"],
                "order": data["order"], "generators": data["generators"], "basis": signature["basis"]}}
        try:
            groebner_singular.run([item], args.singular)
            record["singular"] = "ok"
        except Exception as error:  # retained as a failure, never as agreement
            record["singular"] = f"failed: {error}"[:500]
            record["status"] = "singular"
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hex", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--timeout", type=float, default=300)
    parser.add_argument("--singular", default=os.environ.get("HEX_CMP_SINGULAR"))
    parser.add_argument("--route-under-test", choices=["signature", "auto"], default="signature")
    parser.add_argument("--option", action="append", default=[],
                        help="extra driver argument passed to both routes")
    parser.add_argument("inputs", type=Path, nargs="+")
    args = parser.parse_args()
    inputs = sorted(p for p in args.inputs if p.suffix == ".json")
    failed = 0
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool, args.output.open("w") as out:
        futures = [pool.submit(check, args, p) for p in inputs]
        for future in concurrent.futures.as_completed(futures):
            record = future.result()
            out.write(json.dumps(neutral(record)) + "\n")
            out.flush()
            failed += record["status"] not in ["ok", "incomplete"]
            print(record["case"], record["status"], record.get("singular", ""),
                  record["plain"], record["signature"], file=sys.stderr)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
