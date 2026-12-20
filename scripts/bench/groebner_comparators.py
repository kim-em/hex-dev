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
  Without `--msolve-signature-f4`, msolve runs its default, which over prime
  fields below 2^31 starts with signature-based F4 (`--signature-f4 -1`);
  `--msolve-signature-f4 0` is the plain F4 variant.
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

- mathicgb: `mgb gb <stem> -reducer R -threadCount 1 -printInterval 0
  -outputResult on` (no statistics on stderr) on
  the `.ideal` file (ring line `p n 1 1...1`, grevlex with x0 > x1 > ...,
  variables written a, b, c, ...). R is the F4 matrix reducer (26) below
  2^16, where it applies, and mgb's default classic Buchberger reducer
  (geobucket, 21) above, since the F4 reducer stores 16-bit coefficients.
  `mgb` writes a minimal Groebner basis whose tails are not reduced (its
  final tail reduction is disabled upstream, and `-autoTailReduce` only
  affects the classic reducer's insertions), so `parse` interreduces it
  outside timing before the comparison: mathicgb's process time is that of
  a minimal, not a reduced, basis. mgb has no parallel route in this build
  (configured without TBB).
"""
from __future__ import annotations

import contextlib
import hashlib
import json
import os
import re
import struct
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
JULIA_DRIVER = ROOT / "scripts/bench/groebner_julia_driver.jl"
NAMES = ("msolve", "groebnerjl", "giac", "singular", "mathicgb")
SINGULAR_ALGORITHMS = ("slimgb", "std", "groebner")
PARALLEL = {"msolve", "groebnerjl", "giac"}
EXTENSION = {"msolve": ".ms", "groebnerjl": ".gjl", "giac": ".cas", "singular": ".sing",
             "mathicgb": ".ideal"}
# mgb reducer codes (`mgb help gb`): the F4 matrix reducer and the default
# classic geobucket reducer; F4 stores coefficients in 16 bits.
MATHICGB_F4, MATHICGB_CLASSIC, MATHICGB_F4_PRIMES = 26, 21, 1 << 16
_mathicgb_reduced: dict = {}  # (variables, p, minimal-basis digest) -> reduced basis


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
            'for(k=1;k<=ncols(B);k++){if(B[k]!=0){print("POLY "+string(B[k]));}}',
            'print("BASIS_END");', "quit;", ""])
    if name == "mathicgb":
        assert n <= 52, "mgb names variables a-z, A-Z"
        lines = [f"{p} {n} 1", " ".join(["1"] * n), str(len(gens))]
        lines += [mathicgb_poly(f, p) for f in gens]
        return "\n".join(lines) + "\n"
    raise ValueError(name)


def mathicgb_letter(i):
    return chr(ord("a") + i) if i < 26 else chr(ord("A") + i - 26)


def mathicgb_poly(terms, p) -> str:
    """mgb's term syntax: coefficient then letters with exponents, no spaces."""
    out = []
    for powers, c in terms:
        c %= p
        if not c:
            continue
        mono = "".join(mathicgb_letter(i) + (str(e) if e > 1 else "") for i, e in enumerate(powers) if e)
        out.append(("+" if out else "") + (str(c) if c != 1 or not mono else "") + mono)
    return "".join(out) or "0"


def mathicgb_reducer(p, options):
    chosen = options.get("mathicgb_reducer")
    return chosen if chosen is not None else MATHICGB_F4 if p < MATHICGB_F4_PRIMES else MATHICGB_CLASSIC


def parse_mathicgb(text, n, p):
    """The polynomials of an `mgb -outputResult` `.gb` file: a count, then one per line."""
    lines = text.split("\n")
    count = int(lines[0])
    body = [line.strip() for line in lines[1:] if line.strip()]
    assert len(body) == count, "mgb basis count differs from its output"
    term = re.compile(r"([+-]?)(\d*)((?:[a-zA-Z]\d*)*)")
    polys = []
    for line in body:
        poly, pos = {}, 0
        while pos < len(line):
            match = term.match(line, pos)
            assert match and match.end() > pos, f"malformed mgb polynomial {line[:80]}"
            sign, digits, mono = match.groups()
            assert sign or pos == 0, "mgb terms must be signed"
            c = int(digits) if digits else 1
            powers = [0] * n
            for letter, e in re.findall(r"([a-zA-Z])(\d*)", mono):
                i = ord(letter) - ord("a") if letter.islower() else ord(letter) - ord("A") + 26
                assert i < n and not powers[i], "mgb variable out of range or repeated"
                powers[i] = int(e) if e else 1
            if mono == "" and not digits:
                raise AssertionError("empty mgb term")
            key = tuple(powers)
            poly[key] = (poly.get(key, 0) + (-c if sign == "-" else c)) % p
            pos = match.end()
        polys.append({k: v for k, v in poly.items() if v})
    return polys


def interreduce(polys, p):
    """The reduced Groebner basis of a minimal Groebner basis (dict polynomials).

    Elements are tail-reduced in increasing leading-monomial order by the
    already-reduced smaller ones, which suffices: every tail monomial is below
    its own leading monomial. Leading monomials must be pairwise non-dividing.
    Returns the monic reduced basis and the number of elements whose tails changed."""
    import heapq
    lead = lambda f: max(f, key=grevlex_key)
    # Heap key: smallest for the grevlex-largest monomial.
    descending = lambda k: (-sum(k), tuple(reversed(k)))
    items = sorted(((lead(f), f) for f in polys if f), key=lambda x: grevlex_key(x[0]))
    leads = [m for m, _ in items]
    divides = lambda a, b: all(x <= y for x, y in zip(a, b))
    for i, a in enumerate(leads):
        assert not any(i != j and divides(b, a) for j, b in enumerate(leads)), "mgb basis is not minimal"
    reduced, changed = [], 0
    # monomial -> (reducers already scanned, index of a divisor or None); the
    # reducer list only grows, so a miss is rescanned from where it stopped.
    memo = {}

    def divisor(t):
        start, found = memo.get(t, (0, None))
        if found is not None:
            return found
        for i in range(start, len(reduced)):
            if divides(reduced[i][0], t):
                memo[t] = (i, i)
                return i
        memo[t] = (len(reduced), None)
        return None

    for m, f in items:
        inverse = pow(f[m], -1, p)
        g = {k: v * inverse % p for k, v in f.items()}
        heap = [(descending(k), k) for k in g if k != m]
        heapq.heapify(heap)
        touched = False
        while heap:
            _, t = heapq.heappop(heap)
            c = g.get(t)
            if not c:
                continue
            i = divisor(t)
            if i is None:
                continue
            rm, rf = reduced[i]
            shift = tuple(x - y for x, y in zip(t, rm))
            for k, v in rf.items():
                k2 = tuple(x + y for x, y in zip(k, shift))
                old = g.get(k2)
                new = ((old or 0) - c * v) % p
                if new:
                    g[k2] = new
                    if old is None:
                        heapq.heappush(heap, (descending(k2), k2))
                else:
                    g.pop(k2, None)
            touched = True
        changed += touched
        reduced.append((m, g))
    return [sorted(g.items()) for _, g in reduced], changed


def command(name, binary, source, basis, threads, options):
    if name == "msolve":
        signature = ([] if options.get("msolve_signature_f4") is None
                     else ["--signature-f4", str(options["msolve_signature_f4"])])
        return [str(binary), "-g", "2", "-t", str(threads), "-l", str(options["msolve_mode"]),
                *signature, "-v", "2", "-f", str(source), "-o", str(basis)]
    if name == "groebnerjl":
        sysimage = [f"--sysimage={options['julia_sysimage']}"] if options.get("julia_sysimage") else []
        return [str(binary), *sysimage, f"--project={options['julia_project']}", "--startup-file=no",
                "--history-file=no", "-t", str(threads), str(JULIA_DRIVER), str(source), str(basis),
                str(threads), options["groebnerjl_linalg"]]
    if name == "giac":
        return [str(binary), str(source)]
    if name == "singular":
        return [str(binary), "-q", "--no-rc", "--no-warn", str(source)]
    if name == "mathicgb":
        # mgb reads <stem>.ideal and writes <stem>.gb; the stem is the sample's
        # own basis path, so each process gets a private copy of the input
        # (written here, before the timed process starts).
        stem = Path(basis).with_suffix("")
        stem.with_suffix(".ideal").write_bytes(Path(source).read_bytes())
        p = int(Path(source).read_text().split(None, 1)[0])
        return [str(binary), "gb", str(stem), "-reducer", str(mathicgb_reducer(p, options)),
                "-threadCount", str(threads), "-printInterval", "0", "-outputResult", "on"]
    raise ValueError(name)


def environment(name, base, threads, options):
    env = dict(base, OMP_NUM_THREADS=str(threads), OPENBLAS_NUM_THREADS="1")
    if name == "groebnerjl":
        env.update(JULIA_DEPOT_PATH=str(options["julia_depot"]), JULIA_NUM_THREADS=str(threads),
                   JULIA_PKG_OFFLINE="true")
        env.pop("GROEBNER_NO_THREADED", None)  # would make Groebner.jl ignore tasks=T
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


class Unrepresentable(ValueError):
    """A basis term that `CompactBasis` cannot hold exactly."""


class CompactBasis:
    """A canonical basis held as one byte string per polynomial.

    Each polynomial's terms are sorted as `canonical` sorts them and packed as
    fixed-width big-endian fields: one unsigned 32-bit field per exponent and an
    unsigned 64-bit coefficient. Every exponent vector has `variables` entries,
    so comparing two packed polynomials as bytes compares them as `canonical`'s
    lists of `(exponents, coefficient)` pairs, and sorting the packed strings
    gives `canonical`'s polynomial order. `digest()` is the SHA-256 of
    `json.dumps(canonical(basis), separators=(",", ":"))`, encoded one polynomial
    at a time. A term outside those fields raises `Unrepresentable`.
    """

    def __init__(self, variables):
        if type(variables) is not int or variables < 0:
            raise Unrepresentable("variable count")
        self.variables = variables
        self.term = struct.Struct(f">{variables}IQ")
        self.polynomials = []

    def add(self, terms):
        """Add one polynomial given as `(exponents, coefficient)` pairs; a zero polynomial is dropped."""
        n, rows = self.variables, []
        for powers, c in terms:
            if (len(powers) != n or type(c) is not int or not 0 <= c < 1 << 64
                    or not all(type(e) is int and 0 <= e < 1 << 32 for e in powers)):
                raise Unrepresentable("term outside the packed fields")
            rows.append((tuple(powers), c))
        if rows:
            rows.sort()
            self.polynomials.append(b"".join(self.term.pack(*powers, c) for powers, c in rows))

    def __len__(self):
        return len(self.polynomials)

    def encode(self, packed):
        """`json.dumps` of one canonical polynomial, compact separators."""
        return ("[" + ",".join("[[" + ",".join(map(str, t[:-1])) + "]," + str(t[-1]) + "]"
                               for t in self.term.iter_unpack(packed)) + "]").encode()

    def digest(self):
        self.polynomials.sort()
        digest = hashlib.sha256(b"[")
        for i, packed in enumerate(self.polynomials):
            if i:
                digest.update(b",")
            digest.update(self.encode(packed))
        digest.update(b"]")
        return digest.hexdigest()


def parse(name, stdout_path, basis_path, case, threads):
    """Canonical complete basis and any comparator-reported extras."""
    from scripts.oracle.groebner_singular import polynomial
    n, p = case["variables"], case["p"]
    extras = {}
    if name == "msolve":
        lines = Path(basis_path).read_text().splitlines()
        header = {key.strip("# "): value.strip() for key, _, value in
                  (line.partition(":") for line in lines if line.startswith("#") and ":" in line)}
        assert header.get("field characteristic") == str(p), "msolve field differs"
        assert header.get("variable order") == ", ".join(f"x{i}" for i in range(n)), (
            "msolve variable order differs")
        assert header.get("monomial order") == "graded reverse lexicographical", "msolve order differs"
        length = re.fullmatch(r"(\d+) elements?( sorted.*)?", header.get("length of basis", ""))
        assert length, "msolve basis length missing"
        data = "".join(line for line in lines if not line.startswith("#")).strip()
        assert data.startswith("[") and data.endswith("]:"), "invalid msolve output"
        body = data[1:-2].strip()
        texts = body.split(",") if body else []
        assert all(t.strip() and not t.strip().endswith(("+", "-", "*", "^")) for t in texts), (
            "malformed msolve polynomial")
        polys = [polynomial(text, n, p) for text in texts]
        assert len(polys) == int(length[1]), "msolve basis length differs from its header"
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
        assert extras.get("basis_size") == len(polys), "Groebner.jl basis size differs from its output"
        assert extras.get("julia_threads") == threads, "Julia did not start the requested threads"
        assert extras.get("comparator_nanos", 0) > 0, "missing Groebner.jl in-process time"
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
        assert all(int(m) == p for m in re.findall(r"%\s*(\d+)", vector)), "Giac modulus differs"
        body = re.sub(r"%\s*\d+", "", vector[1:-1])
        elements = body.split(",") if body.strip() else []
        assert all(f.strip() for f in elements), "empty Giac basis element"
        polys = [polynomial(f, n, p) for f in elements]
    elif name == "singular":
        polys, state = [], "before"
        for line in Path(stdout_path).read_text().splitlines():
            if line == "BASIS_BEGIN" and state == "before":
                state = "inside"
            elif line == "BASIS_END" and state == "inside":
                state = "after"
            elif state == "inside" and line.startswith("POLY "):
                polys.append(polynomial(line[5:], n, p))
            elif line.strip():
                raise AssertionError(f"unexpected Singular output: {line}")
        assert state == "after", "truncated Singular output"
    elif name == "mathicgb":
        text = Path(basis_path).with_suffix(".gb").read_text()
        digest = hashlib.sha256(text.encode()).hexdigest()
        # The same text (for example the unit ideal's "1") means different
        # polynomials in another ring.
        key = (n, p, digest)
        if key not in _mathicgb_reduced:
            minimal = parse_mathicgb(text, n, p)
            _mathicgb_reduced[key] = interreduce(minimal, p) + (len(minimal),)
        basis, changed, size = _mathicgb_reduced[key]
        return sorted(basis), {"monic_normalized": 0, "mathicgb_minimal_sha256": digest,
                               "mathicgb_minimal_size": size, "mathicgb_tails_reduced": changed}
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


def msolve_compact(source, n, p):
    """msolve's basis read line by line into a `CompactBasis`, with `parse`'s checks.

    `parse` joins every non-comment line, so a polynomial may span lines and
    only the commas between polynomials separate them; neither the text nor the
    parsed polynomials are held whole here. `source` is a path or an open text
    stream."""
    from scripts.oracle.groebner_singular import polynomial
    header, basis, scaled, count = {}, CompactBasis(n), 0, 0
    pending, started = "", False

    def element(text):
        nonlocal scaled, count
        stripped = text.strip()
        assert stripped and not stripped.endswith(("+", "-", "*", "^")), "malformed msolve polynomial"
        f = polynomial(text, n, p)
        count += 1
        if f:
            f, changed = monic(f, p)
            scaled += changed
            basis.add(f)

    with (open(source, newline=None) if isinstance(source, (str, os.PathLike))
          else contextlib.nullcontext(source)) as stream:
        for line in stream:
            line = line[:-1] if line.endswith("\n") else line
            if len(line.splitlines()) > 1:
                raise Unrepresentable("line separator other than a newline")
            if line.startswith("#"):
                if ":" in line:
                    key, _, value = line.partition(":")
                    header[key.strip("# ")] = value.strip()
                continue
            if not started:
                line = (pending + line).lstrip()
                pending = ""
                if not line:
                    continue
                assert line.startswith("["), "invalid msolve output"
                started, line = True, line[1:]
            pending += line
            *texts, pending = pending.split(",")
            for text in texts:
                element(text)
    rest = pending.rstrip()
    assert started and rest.endswith("]:"), "invalid msolve output"
    rest = rest[:-2]
    if count or rest.strip():
        element(rest)
    assert header.get("field characteristic") == str(p), "msolve field differs"
    assert header.get("variable order") == ", ".join(f"x{i}" for i in range(n)), (
        "msolve variable order differs")
    assert header.get("monomial order") == "graded reverse lexicographical", "msolve order differs"
    length = re.fullmatch(r"(\d+) elements?( sorted.*)?", header.get("length of basis", ""))
    assert length, "msolve basis length missing"
    assert count == int(length[1]), "msolve basis length differs from its header"
    return basis, {"monic_normalized": scaled}


def parse_compact(name, stdout_path, basis_path, case, threads, basis=None, materialise=None):
    """`parse`, with msolve's basis streamed into a `CompactBasis` of the same digest.

    `basis` is the basis as an open text stream when it is held in memory
    rather than at `basis_path`; `materialise()` then writes the outputs to
    their paths. Any output the streamed reader does not accept is parsed again
    by `parse` from those files, so invalid outputs fail with `parse`'s error."""
    if name == "msolve":
        try:
            return msolve_compact(basis_path if basis is None else basis, case["variables"], case["p"])
        except (ValueError, TypeError, KeyError, AssertionError, IndexError):
            pass
    if materialise:
        materialise()
    return parse(name, stdout_path, basis_path, case, threads)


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
        # The engine is the libgiac the dynamic loader resolves, which must be
        # the one installed beside the binary (not, e.g., a conda package's).
        loaded = [path for path in record["shared_libraries"] if Path(path).name == "libgiac.so.0"]
        lib = binary.parent.parent / "lib/libgiac.so.0"
        if len(loaded) != 1 or Path(loaded[0]).resolve() != lib.resolve():
            raise ValueError(f"Giac loads {loaded}, not its own {lib}")
        if lib.exists():
            record["libgiac_sha256"] = sha(lib.resolve())
            recorded = subprocess.run(["readelf", "-p", ".GCC.command.line", str(lib.resolve())],
                                      capture_output=True, text=True)
            record["engine_recorded_compile_commands"] = (
                recorded.stdout if "String dump" in recorded.stdout else None)
    elif name == "mathicgb":
        result = subprocess.run([str(binary), "version"], capture_output=True, text=True)
        record["version"] = (result.stdout + result.stderr).strip()
        record["reducers"] = {"p < 2^16": options.get("mathicgb_reducer") or MATHICGB_F4,
                              "p >= 2^16": options.get("mathicgb_reducer") or MATHICGB_CLASSIC}
        recorded = subprocess.run(["readelf", "-p", ".GCC.command.line", str(binary)],
                                  capture_output=True, text=True)
        record["recorded_compile_commands"] = (
            recorded.stdout if "String dump" in recorded.stdout else None)
        # The install script's prefix: src/<repo> clones at the pinned commits.
        sources = binary.parent.parent.parent / "src"
        record["commits"] = {repo: subprocess.run(["git", "-C", str(sources / repo), "rev-parse", "HEAD"],
                                                  capture_output=True, text=True).stdout.strip() or None
                             for repo in ("memtailor", "mathic", "mathicgb")}
    elif name == "singular":
        result = subprocess.run([str(binary), "-q", "--no-rc"], input='system("--version");\nquit;\n',
                                capture_output=True, text=True)
        record.update(version=result.stdout.strip(), algorithm=options["singular_algorithm"])
    return record
