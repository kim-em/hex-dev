"""External comparator arms for `groebner_cli_measure.py`.

Each comparator reads the same frozen corpus JSON input (rendered here into
its own input language), computes the complete reduced grevlex basis over the
same prime field with the written variable precedence, and writes the whole
basis. `parse` returns it in the oracle's canonical form so the harness
compares every coefficient and exponent with Hex's output.

Thread counts are explicit. `threads == 1` is the primary single-thread route.
A larger count is a separate parallel mode; engines without a parallel route
are rejected rather than silently run on one thread.

Routes:

- msolve: `-g 2 -l <mode> -t <threads>`, full reduced grevlex basis, no FGLM.
- groebnerjl: Groebner.jl low-level `groebner(ring, monoms, coeffs)`,
  `ordering=DegRevLex()`, `reduced=true`, `linalg=:deterministic` by default,
  `tasks=<threads>`, Julia started with `-t <threads>`; see
  `groebner_julia_driver.jl` for the separately reported in-process boundary.
  An optional PackageCompiler sysimage (`--julia-sysimage`) removes package
  loading and most compilation from the process boundary.
- giac: `threads(<threads>)`, then `gbasis([...] % p, [x0,...], revlex)`.
- singular: `option(redSB); option(redTail);` then the selected algorithm in
  ring `(p),(x0,...),dp`. `slimgb` is the default: it is Singular's fastest
  route for these prime-field grevlex inputs among `std`, `slimgb` and
  `groebner` (cyclic-7 over F_32003: 0.34 s versus 0.96 s and 0.99 s on the
  measurement host); `sba` rejects the default exponent bound. Singular has
  no parallel Groebner-basis route.

mathicgb's `mgb gb` F4 reducer was surveyed and is not wired: its command
line writes a minimal but not reduced basis (no tail reduction, even with
`-autoTailReduce on`) and supports only primes below 2^16.
"""
from __future__ import annotations

import hashlib
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
JULIA_DRIVER = ROOT / "scripts/bench/groebner_julia_driver.jl"
NAMES = ("msolve", "groebnerjl", "giac", "singular")
SINGULAR_ALGORITHMS = ("slimgb", "std", "groebner")
PARALLEL = {"msolve", "groebnerjl", "giac"}
EXTENSION = {"msolve": ".ms", "groebnerjl": ".gjl", "giac": ".cas", "singular": ".sing"}


def sha(path: Path) -> str:
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def expression(terms) -> str:
    """Expanded polynomial text with coefficients already reduced mod p."""
    parts = []
    for powers, c in terms:
        factors = [str(c)] + [f"x{i}^{e}" if e > 1 else f"x{i}" for i, e in enumerate(powers) if e]
        parts.append("*".join(factors))
    return "+".join(parts) or "0"


def render(name, payload, threads, options):
    """The comparator's input file for one corpus case."""
    p, n = payload["p"], payload["variables"]
    assert payload["order"] == "grevlex", "comparators are wired for grevlex only"
    gens = payload["generators"]
    names = ",".join(f"x{i}" for i in range(n))
    if name == "msolve":
        return f"{names}\n{p}\n" + ",\n".join(expression(f) for f in gens) + "\n"
    if name == "groebnerjl":
        lines = [f"{p} {n}"]
        for f in gens:
            lines.append(str(len(f)))
            lines += [" ".join(map(str, [c % p, *powers])) for powers, c in f]
        return "\n".join(lines) + "\n"
    if name == "giac":
        return (f"threads({threads});\nthreads();\n"
                f"B:=gbasis([{','.join(expression(f) for f in gens)}] % {p},[{names}],revlex):;\n"
                "B;\n")
    if name == "singular":
        algorithm = options["singular_algorithm"]
        return "\n".join([
            "option(redSB);", "option(redTail);",
            f"ring r={p},({names}),dp;",
            f"ideal I={','.join(expression(f) for f in gens)};",
            f"ideal B={algorithm}(I);",
            'print("BASIS_BEGIN");', "int k;",
            'for(k=1;k<=ncols(B);k++){if(B[k]!=0){print("POLY "+string(B[k]/leadcoef(B[k])));}}',
            'print("BASIS_END");', "quit;", ""])
    raise ValueError(name)


def command(name, binary, source, basis, threads, options):
    if name == "msolve":
        return [str(binary), "-g", "2", "-t", str(threads), "-l", str(options["msolve_mode"]),
                "-v", "2", "-f", str(source), "-o", str(basis)]
    if name == "groebnerjl":
        sysimage = [f"--sysimage={options['julia_sysimage']}"] if options.get("julia_sysimage") else []
        return [str(binary), *sysimage, f"--project={options['julia_project']}", "--startup-file=no",
                "--history-file=no", "-t", str(threads), str(JULIA_DRIVER), str(source), str(basis),
                str(threads), options["groebnerjl_linalg"]]
    if name == "giac":
        return [str(binary), str(source)]
    if name == "singular":
        return [str(binary), "-q", "--no-rc", "--no-warn", str(source)]
    raise ValueError(name)


def environment(name, base, threads, options):
    env = dict(base, OMP_NUM_THREADS=str(threads), OPENBLAS_NUM_THREADS="1")
    if name == "groebnerjl":
        env.update(JULIA_DEPOT_PATH=str(options["julia_depot"]), JULIA_NUM_THREADS=str(threads),
                   JULIA_PKG_OFFLINE="true")
    return env


def grevlex_key(powers):
    return (sum(powers), tuple(-e for e in reversed(powers)))


def monic(poly, p):
    """Scale by the inverse grevlex leading coefficient; report whether needed."""
    if not poly:
        return poly, False
    lead = max(poly, key=lambda term: grevlex_key(term[0]))[1]
    if lead == 1:
        return poly, False
    inverse = pow(lead, -1, p)
    return sorted((powers, c * inverse % p) for powers, c in poly), True


def parse(name, stdout_path, basis_path, case, threads):
    """Canonical complete basis and any comparator-reported extras."""
    from scripts.oracle.groebner_singular import polynomial
    n, p = case["variables"], case["p"]
    extras = {}
    if name == "msolve":
        data = "".join(line for line in Path(basis_path).read_text().splitlines()
                       if not line.startswith("#")).strip()
        assert data.startswith("[") and data.endswith("]:"), "invalid msolve output"
        body = data[1:-2].strip()
        polys = [polynomial(text, n, p) for text in body.split(",")] if body else []
    elif name == "groebnerjl":
        lines = Path(basis_path).read_text().splitlines()
        assert lines[0].split() == [str(p), str(n)], "Groebner.jl output header differs"
        polys, i = [], 1
        while i < len(lines):
            count = int(lines[i]); i += 1
            terms = {}
            for _ in range(count):
                fields = list(map(int, lines[i].split())); i += 1
                assert len(fields) == n + 1, "Groebner.jl term arity differs"
                key = tuple(fields[1:])
                terms[key] = (terms.get(key, 0) + fields[0]) % p
            polys.append(sorted((k, c) for k, c in terms.items() if c))
        for line in Path(stdout_path).read_text().splitlines():
            key, _, value = line.partition("=")
            if key == "comparator_nanos":
                extras["comparator_nanos"] = int(value)
            elif key in ("julia_threads", "basis_size"):
                extras[key] = int(value)
            elif key == "groebner_version":
                extras[key] = value
    elif name == "giac":
        text = Path(stdout_path).read_text()
        lines = text.splitlines()
        assert lines[:2] == [f"{threads},"] * 2, "Giac did not acknowledge the requested thread count"
        # stdout: two thread acknowledgements, "Done" for the silenced assignment, then B.
        assert lines[2:3] == ['"Done",'], "unexpected Giac output"
        vectors = [line.strip() for line in lines[3:] if line.startswith("[")]
        assert len(vectors) == 1 and len(lines) == 4, "expected one complete Giac vector"
        vector = vectors[0].rstrip(",")
        assert vector.startswith("[") and vector.endswith("]"), "expected one complete Giac vector"
        body = re.sub(r"%\s*\d+", "", vector[1:-1])
        polys = [polynomial(f, n, p) for f in body.split(",") if f.strip()]
    elif name == "singular":
        polys, inside = [], False
        for line in Path(stdout_path).read_text().splitlines():
            if line == "BASIS_BEGIN":
                inside = True
            elif line == "BASIS_END":
                inside = False
                extras["complete"] = True
            elif inside and line.startswith("POLY "):
                polys.append(polynomial(line[5:], n, p))
            elif line.strip():
                raise AssertionError(f"unexpected Singular output: {line}")
        assert extras.pop("complete", False), "truncated Singular output"
    else:
        raise ValueError(name)
    scaled = 0
    basis = []
    for f in polys:
        if f:
            f, changed = monic(f, p)
            scaled += changed
            basis.append(f)
    extras["monic_normalized"] = scaled
    return sorted(basis), extras


def ldd(binary):
    """Resolved shared libraries and their hashes."""
    result = subprocess.run(["ldd", str(binary)], capture_output=True, text=True)
    libs = {}
    for line in result.stdout.splitlines():
        match = re.search(r"=>\s*(\S+)", line)
        if match and Path(match[1]).is_file():
            libs[match[1]] = sha(Path(match[1]))
    return libs


def provenance(name, binary, options):
    binary = Path(binary).resolve()
    record = {"comparator": name, "binary": str(binary), "binary_sha256": sha(binary),
              "shared_libraries": ldd(binary)}
    if name == "groebnerjl":
        project = Path(options["julia_project"])
        record.update(
            julia_version=subprocess.check_output([str(binary), "--version"], text=True).strip(),
            project_toml=(project / "Project.toml").read_text(),
            manifest_toml=(project / "Manifest.toml").read_text(),
            manifest_sha256=sha(project / "Manifest.toml"),
            driver_sha256=sha(JULIA_DRIVER), linalg=options["groebnerjl_linalg"],
            sysimage=str(options["julia_sysimage"]) if options.get("julia_sysimage") else None,
            sysimage_sha256=sha(options["julia_sysimage"]) if options.get("julia_sysimage") else None)
    elif name == "giac":
        result = subprocess.run([str(binary), "--version"], capture_output=True, text=True)
        record["version"] = (result.stdout + result.stderr).strip()
        lib = binary.parent.parent / "lib/libgiac.so.0"
        if lib.exists():
            record["libgiac_sha256"] = sha(lib.resolve())
            recorded = subprocess.run(["readelf", "-p", ".GCC.command.line", str(lib.resolve())],
                                      capture_output=True, text=True)
            record["engine_recorded_compile_commands"] = (
                recorded.stdout if "String dump" in recorded.stdout else None)
    elif name == "singular":
        result = subprocess.run([str(binary), "-q", "--no-rc"], input='system("--version");\nquit;\n',
                                capture_output=True, text=True)
        record.update(version=result.stdout.strip(), algorithm=options["singular_algorithm"])
    return record
