#!/usr/bin/env python3
"""Content-fingerprint freshness checking for published performance figures.

Every published figure is rendered from committed sweep data, and that
data has to keep describing the source it measured. This module is the
one mechanism all such checks are built from.

A **family** declares the source whose content the figures depend on: a
set of include paths (exact files, directory prefixes, or a prefix with a
single ``*`` suffix glob such as ``HexArith/*.lean``) minus a set of
exclusions. Its **listing** is the ``mode blob stage\tpath`` lines for
exactly those files, in path order, and its **fingerprint** is the first
twelve hex digits of the sha256 of that listing.

Keying on content rather than on the measuring commit is deliberate. A
recorded commit has to stay resolvable forever, which fails for data
regenerated inside the pull request that changes the code: a squash merge
rewrites the measuring commit, and so does any rebase. A fingerprint
depends only on what was measured, and history rewrites preserve content.

Content keying alone cannot absorb runtime-neutral edits, though: a
docstring change moves the fingerprint just as a hot-loop rewrite does.
That is why each observation also commits its listing verbatim as a
**manifest** next to the data. When no committed observation matches the
current fingerprint, the check diffs the current listing against the
newest manifest path by path, and accepts the difference only when every
differing path is covered by a blob-transition exemption. Exemptions name
both the baseline and the current blob, so they expire automatically when
the file changes again, and they live one-per-file so that concurrent
pull requests never collide on a shared list. A family may also use a
checked rule; the factorization Lake rule can follow an exact exemption
with a transition that preserves its approved measured build declarations.
Both Lake rules compare declarations through ``normalise_block``, so comments,
blank lines and trailing whitespace inside them never invalidate a sweep.

The pay-off is that a broad relevant set (the Hex factor service spans
HexBasic through HexPolyZ, and re-measuring needs a manual shared-host
session) stays enforceable, while a tight one re-measures instead. So a
family opts into the exemption channel only when its relevant set is
broad enough to need one: today that is Hex's own factorization curve,
and not the comparator curves or the hex-graph-iso figures, which fail
until they are re-measured.

A family may also pass ``assess`` an ``allow`` rule, which differs from
an exemption in what it costs to trust. An exemption is an assertion a
reviewer has to weigh; a rule decides from the two blobs themselves.
``lean_comment_only`` is one such rule: it reads both versions
of a ``.lean`` path and accepts the difference when they are equal with
their comments removed. Editing a docstring therefore does not force a
sweep, and no file records a claim that could go stale. The graph checker
also verifies narrowly defined additions of independent literal Lake targets;
it additionally compares the declarations that build the measured executable
so unrelated compiler helpers cannot invalidate its measurements. Those
family-specific rules live in ``check_graphiso_sweep_freshness.py``.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
RESULTS = ROOT / "reports" / "bench-results"
FIGURES = ROOT / "reports" / "figures"

MANIFEST_SUFFIX = ".manifest"
FINGERPRINT_DIGITS = 12

# Lines that begin a top-level Lake declaration.
# Comments and attributes preceding a declaration belong to it. Expression
# continuations can start at column zero inside brackets and stay with the
# current declaration.
LAKE_DECL = re.compile(
    r"^(?:(?:private|protected|public|partial|unsafe|noncomputable|nonrec|meta)\s+)*"
    r"(package|require|lean_lib|lean_exe|extern_lib|target|script|def"
    r'|abbrev|opaque|input_file|module_facet|library_facet|package_facet)\s+("[^"\n]*"|«[^»\n]*»|[A-Za-z_][\w\'.]*[!?]*|\S+)')

CI_MARKER = re.compile(r"^--\s*ci:")

LAKE_COMMAND = re.compile(
    r"^(?:(?:private|protected|public|partial|unsafe|noncomputable|nonrec|meta|local|scoped)\s+)*"
    r"(?:namespace|section|end|open|export|set_option|attribute|variable|universe"
    r"|mutual|instance|macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix"
    r"|elab|elab_rules|run_cmd|run_elab|run_meta|initialize|deriving|declare_syntax_cat"
    r"|theorem|example|structure|class|inductive|omit|include)(?![\w'!?])|^#[A-Za-z]")


def lake_target_attribute(body: str, kinds: str = "target|lean_lib|lean_exe|extern_lib") -> bool:
    """Recognize handwritten Lake target registrations conservatively."""
    return re.search(r"@\[[^\]]*\b(?:" + kinds + r")\b",
                     strip_lean_comments(body)) is not None


def _bracket_delta(code: str) -> int:
    code = re.sub(r'"(?:\\.|[^"\\])*"', '""', code)
    code = re.sub(r"'(?:\\.|[^'\\])'", "''", code)
    return sum(code.count(c) for c in "([{") - sum(code.count(c) for c in ")]}")


def lakefile_blocks(text: str) -> dict[str, str]:
    """Split a lakefile into top-level declaration blocks, keyed by name."""
    blocks: dict[str, str] = {}
    key: str | None = None
    pending: list[str] = []
    current: list[str] = []
    depth = 0
    continuation = False
    commands = 0
    uncertain = False
    for line, code in zip(text.split("\n"), strip_lean_comments(text, preserve_lines=True).split("\n"), strict=True):
        if CI_MARKER.match(line) and not code.strip():
            # A `-- ci:` comment states a target's CI membership (SPEC/CI.md
            # § Target lists) and cannot change how Lake builds it, so the
            # blocks read as if it were absent. The same text inside a
            # string literal is code and stays.
            continue
        declaration = re.sub(r"^(?:@\[[^\]]*\]\s*)+", "", code.lstrip())
        candidate = LAKE_DECL.match(declaration)
        if candidate and depth != 0 and not line.startswith((" ", "\t")):
            uncertain = True
        match = candidate if depth == 0 else None
        if depth == 0 and not candidate and declaration.strip() and (
                code.lstrip().startswith("@[") or re.fullmatch(
                    r"(?:(?:private|protected|public|partial|unsafe|noncomputable|nonrec|meta)\s*)+",
                    declaration.strip())):
            # An incomplete attributed or modifier header has ambiguous
            # ownership. Keep the whole file rather than dropping its body.
            uncertain = True
        if key is not None and depth == 0 and not continuation and not match and LAKE_COMMAND.match(declaration):
            uncertain = True
        if match:
            if key is not None:
                blocks[key] = "\n".join(current).rstrip()
            kind, name = match.group(1), match.group(2)
            if kind != "require":
                if name.startswith(('"', '«')):
                    name = name[1:-1]
                if not re.fullmatch(r"[A-Za-z_][\w'.]*[!?]*", name):
                    uncertain = True
            key = f"{kind} {name}"
            if key in blocks:
                uncertain = True
            current = pending + [line]
            pending = []
            depth = _bracket_delta(code)
            continuation = code.rstrip().endswith((":=", "++", "<|", "=>", ","))
        elif key is None:
            pending.append(line)
        elif (not code.strip() and line.strip() and
              (pending or not line.startswith((" ", "\t")))) or (code.lstrip().startswith("@[") and not declaration.strip()):
            pending.append(line)
        elif line.startswith((" ", "\t")) or not line.strip():
            if code.strip() and pending:
                current.extend(pending)
                pending = []
            current.append(line)
        else:
            if depth > 0 or continuation:
                current.extend(pending)
                pending = []
                current.append(line)
            else:
                blocks[key] = "\n".join(current).rstrip()
                uncertain = True
                key = f"command {commands}"
                commands += 1
                current = pending + [line]
                pending = []
        if not match and code.strip():
            depth += _bracket_delta(code)
            continuation = code.rstrip().endswith((":=", "++", "<|", "=>", ","))
    if key is not None:
        current.extend(pending)
        blocks[key] = "\n".join(current).rstrip()
    if depth != 0 or uncertain:
        blocks["command uncertain"] = text
    return blocks


def layout_safe(text: str) -> bool:
    """Whether removing `text`'s comments and blank tails keeps every token.

    False when a string literal spans a line (its trailing blanks and blank
    lines are data), when a raw string, an interpolated string, a
    character literal or a guillemet-quoted name could be misread by the
    comment scanner, or when code follows a block comment on its closing
    line (removing the comment would move that code to another column).
    """
    if (re.search(r"(?<![\w'])r#*\"", text) or "'\"'" in text or "'\\\"'" in text
            or '!"' in text or "\u00ab" in text):
        return False
    i, n = 0, len(text)
    while i < n:
        if text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                if text[i] == "\n" or text.startswith("\\\n", i):
                    return False
                i += 2 if text[i] == "\\" else 1
            i += 1
        elif text.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            rest = text[i:].split("\n", 1)[0]
            if rest.strip():
                return False
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
        else:
            i += 1
    return True


def normalise_block(name: str, body: str) -> str:
    """A declaration block without comments, blank lines or trailing blanks.

    Two blocks that normalise equally build the same thing: comments are
    removed with string literals stepped over, and only blank lines and
    trailing whitespace go. Leading indentation stays, since it decides which
    `do` branch or field a line belongs to. A block where that removal could
    touch a string's contents or move code to another column (see
    `layout_safe`) is returned unchanged, as is the whole-file fallback that
    `lakefile_blocks` records as ``command uncertain``, so a lakefile it
    cannot split is compared byte for byte.
    """
    if name == "command uncertain" or not layout_safe(body):
        return body
    lines = (line.rstrip() for line in
             strip_lean_comments(body, preserve_lines=True).split("\n"))
    return "\n".join(line for line in lines if line)


def git(*args: str) -> str:
    # `core.quotePath=false` so a non-ASCII path is listed under the name
    # the family declarations match against, rather than as an escape.
    result = subprocess.run(
        ["git", "-c", "core.quotePath=false", *args],
        cwd=ROOT, text=True, capture_output=True, check=False)
    if result.returncode:
        raise SystemExit(result.stderr.strip() or f"git {' '.join(args)} failed")
    return result.stdout


@dataclass(frozen=True)
class Family:
    """The source a plot family's measurements depend on, and where they live.

    An ``include`` or ``exclude`` entry is either a plain path, which
    matches that path and everything under it exactly as a git pathspec
    does, or a directory followed by one ``*`` glob standing for the file
    name below it, as in ``HexArith/*.lean``. Keep both sets as tight as
    honesty allows: everything listed here forces a re-measurement (or an
    exemption) when it changes, and everything omitted is a claim that it
    cannot move the curves.
    """

    name: str
    include: tuple[str, ...]
    exclude: tuple[str, ...] = ()
    exemptions: Path | None = None
    exemption_paths: tuple[str, ...] = ()
    figures: tuple[str, ...] = ()
    regenerate: str = ""

    def matches(self, path: str) -> bool:
        path = unquote(path)
        return (any(_entry_matches(entry, path) for entry in self.include)
                and not any(_entry_matches(entry, path)
                            for entry in self.exclude))

    def pathspec(self) -> list[str]:
        """A git pathspec covering the include set, before Python filtering.

        Deliberately coarse: `git ls-tree` rejects exclude magic, so both
        the index and the tree listing filter with `matches` instead, and
        the pathspec only has to avoid walking the whole repository. A
        glob entry contributes the directory it globs inside, which is a
        superset of it however the glob is written.
        """
        coarse = set()
        for entry in self.include:
            head, star, _tail = entry.partition("*")
            coarse.add(head.rpartition("/")[0] + "/" if star else head)
        return sorted(coarse - {"", "/"})

    def staging_pathspec(self) -> list[str]:
        """The exact pathspec, for staging the relevant source before a sweep.

        Unlike `pathspec` this carries the exclusions, so regenerating a
        family never stages documentation the author had not staged.
        """
        return list(self.include) + [f":!{entry}" for entry in self.exclude]

    def permits_exemption(self, path: str) -> bool:
        """Whether a recorded runtime-neutral transition may cover ``path``."""
        return not self.exemption_paths or any(
            _entry_matches(entry, path) for entry in self.exemption_paths
        )


def unquote(path: str) -> str:
    """The plain name of a path git C-quoted because of a control character.

    `core.quotePath=false` already prints non-ASCII names plainly, but a
    name containing a tab, newline, quote or backslash is still quoted.
    Matching the quoted form against a family declaration would silently
    drop such a file out of the relevant set, so undo the quoting for the
    comparison while the listing keeps git's bytes.
    """
    if len(path) > 1 and path.startswith('"') and path.endswith('"'):
        return path[1:-1].encode(
            "latin-1", "backslashreplace").decode("unicode_escape")
    return path


def _entry_matches(entry: str, path: str) -> bool:
    if entry.endswith("/"):
        return path.startswith(entry)
    prefix, star, suffix = entry.partition("*")
    if star:
        return path.startswith(prefix) and path.endswith(suffix)
    return path == entry or path.startswith(entry + "/")


def index_listing(family: Family) -> str:
    """The family's listing as the index has it, i.e. what a sweep measures."""
    raw = git("ls-files", "-s", "--", *family.pathspec())
    kept = []
    for line in raw.splitlines():
        meta, _, path = line.partition("\t")
        _mode, _blob, stage = meta.split()
        if stage != "0":
            raise SystemExit(
                f"{path} is unmerged in the index; resolve the conflict "
                f"before fingerprinting {family.name}")
        if family.matches(path):
            kept.append(line + "\n")
    return "".join(kept)


def tree_listing(family: Family, ref: str) -> str:
    """The family's listing at a commit, in the same format as the index one.

    Gitlinks count as entries just as `git ls-files -s` reports them, so
    that a submodule under a family path cannot make the two listings of
    the same content disagree.
    """
    raw = git("ls-tree", "-r", ref, "--", *family.pathspec())
    rows = []
    for line in raw.splitlines():
        meta, _, path = line.partition("\t")
        mode, kind, blob = meta.split()
        if kind in ("blob", "commit") and family.matches(path):
            rows.append((path, mode, blob))
    rows.sort(key=lambda row: row[0].encode())
    return "".join(f"{mode} {blob} 0\t{path}\n" for path, mode, blob in rows)


def fingerprint(listing: str) -> str:
    return hashlib.sha256(
        listing.encode()).hexdigest()[:FINGERPRINT_DIGITS]


def parse_listing(listing: str) -> dict[str, tuple[str, str]]:
    """Map each listed path to the (mode, blob) the listing records for it."""
    entries = {}
    for line in listing.splitlines():
        meta, _, path = line.partition("\t")
        mode, blob, _stage = meta.split()
        entries[path] = (mode, blob)
    return entries


def manifest_path(family: Family, digest: str) -> Path:
    return RESULTS / f"{family.name}-{digest}{MANIFEST_SUFFIX}"


def record(family: Family, listing: str | None = None) -> str:
    """Commit the current listing as a manifest; return its fingerprint."""
    listing = index_listing(family) if listing is None else listing
    digest = fingerprint(listing)
    path = manifest_path(family, digest)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(listing)
    return digest


@dataclass(frozen=True)
class Observation:
    """A committed measurement, and the source fingerprint it was taken at.

    ``timestamp`` only has to order one family's observations against each
    other, so a family may use whatever it records: epoch milliseconds,
    an ISO date string, anything sortable and consistent within the family.
    """

    fingerprint: str
    label: str
    timestamp: float | str = 0.0


@dataclass(frozen=True)
class Difference:
    """One path whose recorded entry moved between two listings."""

    path: str
    baseline: str | None
    current: str | None
    baseline_mode: str | None = None
    current_mode: str | None = None

    def render(self) -> str:
        if self.baseline == self.current:
            # Same content, different file mode: an executable bit or a
            # symlink, which changes how the file is used, not its bytes.
            return (f"{self.path} (mode {self.baseline_mode or 'absent'}"
                    f" -> {self.current_mode or 'absent'})")
        return (f"{self.path} ({(self.baseline or 'absent')[:12]}"
                f" -> {(self.current or 'absent')[:12]})")


def differences(baseline: str, current: str) -> list[Difference]:
    """Every path whose mode or blob differs between two listings.

    Mode matters as much as content: the fingerprint hashes it, so
    ignoring it would let a chmod move the fingerprint with nothing left
    for the check to name.
    """
    before, after = parse_listing(baseline), parse_listing(current)
    found = []
    for path in sorted(set(before) | set(after)):
        was, now = before.get(path), after.get(path)
        if was != now:
            found.append(Difference(
                path, was[1] if was else None, now[1] if now else None,
                was[0] if was else None, now[0] if now else None))
    return found


def load_exemptions(directory: Path | None) -> set[tuple[str, str, str]]:
    """Load exact, reviewer-auditable source transitions with no runtime effect.

    Both blob ids are required so an exemption expires automatically as
    soon as the file changes again. This is intentionally narrower than
    exempting a path or trusting a commit-message marker. A null blob id
    is the absent side of an addition or a deletion, so removing a file
    that declared no executable definition is exemptible too.

    The factorization lakefile rule can separately compose this exact claim
    with a checked transition from its endpoint: the measured build
    declarations must remain unchanged and the original baseline must match.

    One file per exemption. A single shared list cannot be merged:
    entries are appended by whichever branches happen to be open, so
    concurrent pull requests collide on it textually even when their
    exemptions are unrelated.
    """
    exemptions: set[tuple[str, str, str]] = set()
    if directory is None or not directory.is_dir():
        return exemptions
    for entry_path in sorted(directory.glob("*.json")):
        entry = json.loads(entry_path.read_text())
        required = {"path", "baseline_blob", "current_blob", "reason"}
        missing = required - entry.keys()
        if missing:
            raise SystemExit(
                f"{entry_path}: missing {', '.join(sorted(missing))}")
        exemptions.add((
            entry["path"], entry["baseline_blob"], entry["current_blob"]))
    return exemptions


def blob_text(blob: str) -> str:
    """The contents of a blob, as text."""
    return git("cat-file", "blob", blob)


def strip_lean_comments(text: str, *, preserve_lines: bool = False) -> str:
    """`text` with every Lean comment replaced by a single space.

    Handles line comments and nested block comments; the doc forms need
    no special case, since ``/--`` and ``/-!`` open with ``/-``. String
    literals are stepped over, so a ``--`` inside one survives. Nothing
    outside a comment is ever removed.
    With `preserve_lines`, retain block-comment newlines for linewise parsing.
    """
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        if text[i] == '"':
            out.append(text[i])
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    out.append(text[i:i + 2])
                    i += 2
                    continue
                out.append(text[i])
                i += 1
                if text[i - 1] == '"':
                    break
            continue
        if text.startswith("/-", i):
            start = i
            depth, i = 1, i + 2
            while i < n and depth:
                if text.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif text.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            out.append(" " + ("\n" * text[start:i].count("\n") + " " if preserve_lines else ""))
            continue
        if text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
            out.append(" ")
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def lean_comment_only(difference: Difference) -> bool:
    """Whether a `.lean` path's two blobs differ only inside comments.

    Checked rather than asserted: both blobs are read and compared with
    their comments removed, so this cannot outlive the transition it
    describes the way a written exemption could. Everything a comment
    does not cover still counts, whitespace included, because Lean
    indentation carries meaning; the rule therefore errs towards asking
    for a sweep it does not need over missing one it does.
    """
    if not difference.path.endswith(".lean") or difference.path == "lakefile.lean":
        # The Lake configuration is judged by the declaration rules, which
        # also check that removing a comment moves no code.
        return False
    if difference.baseline is None or difference.current is None:
        return False
    if difference.baseline_mode != difference.current_mode:
        return False
    return (strip_lean_comments(blob_text(difference.baseline))
            == strip_lean_comments(blob_text(difference.current)))



def legacy_from_module_header(text: str) -> str | None:
    """Undo a legacy-to-module header conversion, or return ``None``.

    The conversion inserts ``module`` before the imports, turns each
    ``import X`` into ``public import X`` and opens ``public section`` after
    them, which preserves legacy visibility. Anything else in the header
    (``meta`` or ``all`` imports, attributes, other sections) is not this
    conversion.
    """
    lines = text.split("\n")
    k = 0
    depth = 0
    while k < len(lines):
        t = lines[k].strip()
        if depth:
            depth += t.count("/-") - t.count("-/")
        elif t == "" or t.startswith("--"):
            pass
        elif t.startswith("/-") and not t.startswith(("/-!", "/--")):
            depth = t.count("/-") - t.count("-/")
        else:
            break
        k += 1
    if k + 1 >= len(lines) or lines[k] != "module" or lines[k + 1] != "":
        return None
    try:
        p = lines.index("public section", k + 2)
    except ValueError:
        return None
    header = lines[k + 2:p]
    if not header or header == [""]:
        imports = []
    elif header[-1] == "":
        imports = header[:-1]
    else:
        return None
    legacy = []
    for line in imports:
        match = re.fullmatch(r"public import ([A-Za-z0-9_.']+)(\s*--.*)?", line)
        if match:
            legacy.append("import " + line[len("public import "):])
        elif line == "" or line.lstrip().startswith("--"):
            legacy.append(line)
        else:
            return None
    if not imports:
        if p + 1 >= len(lines) or lines[p + 1] != "":
            return None
        return "\n".join(lines[:k] + lines[p + 2:])
    return "\n".join(lines[:k] + legacy + lines[p + 1:])


def module_header_only(difference: Difference) -> bool:
    """Whether a `.lean` path changed only by a legacy-to-module header conversion.

    Checked like ``lean_comment_only``: undoing the conversion on the current
    blob must reproduce the baseline blob byte for byte, so a body edit, a
    ``meta`` import or any added attribute does not qualify.
    """
    if not difference.path.endswith(".lean"):
        return False
    if difference.baseline is None or difference.current is None:
        return False
    if difference.baseline_mode != difference.current_mode:
        return False
    return legacy_from_module_header(blob_text(difference.current)) == blob_text(difference.baseline)

@dataclass
class Verdict:
    """Why a family's figures are current, or how they went stale."""

    fingerprint: str
    matched: Observation | None = None
    baseline: Observation | None = None
    exempted: list[Difference] = field(default_factory=list)
    errors: list[str] = field(default_factory=list)

    @property
    def fresh(self) -> bool:
        return not self.errors

    def summary(self) -> str:
        if self.matched is not None:
            return f"{self.fingerprint} measured by {self.matched.label}"
        if self.baseline is not None:
            return (f"{self.fingerprint} differs from {self.baseline.label}"
                    f" only in {len(self.exempted)} exempted path(s): "
                    + ", ".join(diff.path for diff in self.exempted))
        return self.fingerprint


def assess(family: Family, observations: list[Observation],
           allow=None, listing: str | None = None) -> Verdict:
    """Decide whether committed measurements still cover the current source.

    Fresh when some observation was taken at the current fingerprint.
    Otherwise the newest observation that committed a manifest becomes the
    baseline, and every path whose blob differs must be covered by an
    exemption or by ``allow(difference)``, a family-specific rule for
    paths whose content changes without changing what was measured.
    """
    listing = index_listing(family) if listing is None else listing
    digest = fingerprint(listing)
    verdict = Verdict(fingerprint=digest)

    for observation in observations:
        if observation.fingerprint != digest:
            continue
        verdict.matched = observation
        recorded = manifest_path(family, digest)
        if not recorded.exists():
            verdict.errors.append(
                f"{observation.label} claims the current source "
                f"(fingerprint {digest}) but committed no manifest; record "
                f"it with sweep_freshness.py --record {family.name}")
        elif recorded.read_text() != listing:
            verdict.errors.append(
                f"the manifest for {digest} is not the current listing, so "
                f"{observation.label} does not describe this source")
        return verdict

    with_manifest = [
        observation for observation in sorted(
            observations, key=lambda o: o.timestamp, reverse=True)
        if manifest_path(family, observation.fingerprint).exists()]
    if not with_manifest:
        verdict.errors.append(
            f"no measurement covers the current source (fingerprint "
            f"{digest}), and none of the {len(observations)} committed "
            f"measurement(s) carries a manifest to compare against")
        return verdict

    verdict.baseline = with_manifest[0]
    baseline = manifest_path(
        family, verdict.baseline.fingerprint).read_text()
    if fingerprint(baseline) != verdict.baseline.fingerprint:
        # The manifest is the whole evidence that the baseline listing is
        # the one that was measured. A manifest that does not hash to the
        # fingerprint it is filed under proves nothing.
        verdict.errors.append(
            f"manifest for {verdict.baseline.fingerprint} does not hash to "
            f"its own fingerprint; it no longer records what "
            f"{verdict.baseline.label} measured")
        return verdict
    exemptions = load_exemptions(family.exemptions)
    unexplained = []
    for difference in differences(baseline, listing):
        key = (difference.path, difference.baseline, difference.current)
        if ((key in exemptions and family.permits_exemption(difference.path))
                or (allow is not None and allow(difference))):
            verdict.exempted.append(difference)
        else:
            unexplained.append(difference)
    if unexplained:
        verdict.errors.append(
            f"source differs from {verdict.baseline.label} (fingerprint "
            f"{verdict.baseline.fingerprint}) in paths with no runtime-neutral "
            f"exemption: " + ", ".join(
                difference.render() for difference in unexplained))
    return verdict


def missing_figures(family: Family) -> list[str]:
    return [f"reports/figures/{name} is missing"
            for name in family.figures
            if not (FIGURES / name).exists()]


# --- Families -------------------------------------------------------------

# Documentation under a library tree cannot affect measured performance, so
# SPECs and READMEs are excluded: a doc-only change must not force a sweep.

# A test module outside the measured import closure cannot move a curve.
# The criterion is import reachability, not the file name. Both libraries'
# boundary tests are built explicitly, without importing them from the public
# umbrellas. The tests check the real closure for every excluded path and a
# synthetic import of a test module that must remain tracked.
GRAPHISO_TESTS = (
    "HexGraphIso/TacticTests.lean",
    "HexGraphIso/ModuleBoundaryTests.lean",
)

FACTOR_TESTS = (
    "HexBasic/ModuleBoundaryTests.lean",
    "HexBerlekamp/FactorTacticTests.lean",
    "HexBerlekampZassenhaus/FactorTacticTests.lean",
)

GRAPHISO = Family(
    name="hexgraphiso-cactus",
    include=(
        "HexGraphIso/",
        "HexGraphIso.lean",
        "HexGraph/",
        "HexGraph.lean",
        "lakefile.lean",
        "lean-toolchain",
        "HexPermGroup/Perm.lean",
        "bench/HexGraphIso/Cactus.lean",
        "scripts/plots/hexgraphiso-cactus.py",
        "Hex/BenchOracle/Nauty.lean",
        "Hex/BenchOracle/ffi/nauty_canon.c",
        "vendor/nauty-2.9.3/*.c",
        "vendor/nauty-2.9.3/*.h",
    ),
    exclude=("HexGraphIso/SPEC", "HexGraphIso/README.md") + GRAPHISO_TESTS,
    figures=(
        "hexgraphiso-canon-cactus.svg",
        "hexgraphiso-pairs-cactus.svg",
        "hexgraphiso-tactic-times.json",
    ),
    regenerate="scripts/bench/graphiso_cactus_sweep.sh",
)

FACTOR_EXEMPTIONS = ROOT / "scripts" / "bench" / "proof_only_runtime_exemptions"

# Everything every factorization system's measurement depends on: the corpus
# it runs and the sweep protocol that drives it.
FACTOR_COMMON = (
    "bench/corpus/hexbz-factor-corpus.jsonl",
    "scripts/bench/factor_sweep.py",
)

# The Hex factorization service call graph, as Lean libraries. Only their
# `.lean` sources count; the C sources under `<library>/ffi/` do reach the
# binary but are not listed, because `Hex/BenchOracle/ffi/` sits in the same
# trees and belongs to the oracles rather than to factorization. Splitting
# those apart is worth doing, and independent of how the data is keyed.
FACTOR_LIBRARIES = (
    "Hex", "HexArith", "HexBareiss", "HexBerlekamp", "HexBerlekampZassenhaus",
    "HexHensel", "HexLLL", "HexMatrix", "HexModArith", "HexPoly", "HexPolyFp",
    "HexPolyZ", "HexBasic", "HexPolyFast", "HexModular", "HexTruncatedSeries",
    "HexDeterminant", "HexGramSchmidt", "HexRowReduce",
)

FACTOR_SYSTEM_PATHS = {
    "hex-factor": tuple(
        path for library in FACTOR_LIBRARIES
        for path in (f"{library}/*.lean", f"{library}.lean")) + (
        "bench/HexBench/FactorService.lean",
        "bench/HexBench/BerlekampKernel.lean",
        "HexPrimality/Table.lean",
        "HexPrimality/Sieve.lean",
        "lakefile.lean",
        "lake-manifest.json",
        "lean-toolchain",
    ),
    "flint": ("scripts/oracle/bz_flint_service.py",),
    "ntl": (
        "scripts/oracle/bz_ntl_service.cc",
        "scripts/oracle/setup_bz_ntl_driver.sh",
    ),
    "pari": ("scripts/oracle/bz_pari_service.py",),
    "isabelle-bz": (
        "scripts/oracle/setup_bz_isabelle.sh",
        "scripts/oracle/bz-isabelle/",
    ),
    "isabelle-lll": (
        "scripts/oracle/setup_bz_lll_isabelle.sh",
        "scripts/oracle/bz-lll-isabelle/",
    ),
}

FACTOR_SYSTEMS = (
    "hex-factor", "flint", "ntl", "pari", "isabelle-bz", "isabelle-lll")


def factor_family(system: str) -> Family:
    """The source one comparator system's factorization curve depends on.

    Every system uses exact blob-transition exemptions for reviewed edits
    that cannot affect runtime. The shared driver belongs to every relevant
    set, so one documentation-only transition may correctly cover all six
    records without forcing six identical remeasurements.
    """
    return Family(
        name=f"hexbz-factor-{system}",
        include=FACTOR_COMMON + FACTOR_SYSTEM_PATHS[system],
        # Only Hex's own set spans Lean libraries, so only it has test
        # modules to leave out; a comparator's adapter files have none.
        exclude=FACTOR_TESTS if system == "hex-factor" else (),
        exemptions=FACTOR_EXEMPTIONS,
        exemption_paths=(
            () if system == "hex-factor"
            else ("scripts/bench/factor_sweep.py",)
        ),
        regenerate=(
            "scripts/bench/factor_sweep.py on the shared host"),
    )


FAMILIES = {GRAPHISO.name: GRAPHISO} | {
    factor_family(system).name: factor_family(system)
    for system in FACTOR_SYSTEMS}


MODES = ("--fingerprint", "--record", "--stage")


def main(argv: list[str]) -> int:
    """Print, record or stage a family's source; regeneration scripts use this."""
    usage = (f"usage: sweep_freshness.py ({' | '.join(MODES)})"
             " <family> [--ref REF]")
    if len(argv) < 2 or argv[0] not in MODES:
        print(usage, file=sys.stderr)
        return 2
    mode, name, *rest = argv
    family = FAMILIES.get(name)
    if family is None:
        print(f"unknown family {name}; known: {', '.join(sorted(FAMILIES))}",
              file=sys.stderr)
        return 2
    if mode == "--stage":
        # Staged here rather than by the caller: a pathspec interpolated
        # into a shell command line is glob-expanded and word-split before
        # git sees it, which silently narrows what gets staged.
        git("add", "--", *family.staging_pathspec())
        return 0
    if rest and (len(rest) != 2 or rest[0] != "--ref"):
        print(usage, file=sys.stderr)
        return 2
    ref = rest[1] if rest else None
    listing = tree_listing(family, ref) if ref else index_listing(family)
    if mode == "--record":
        print(record(family, listing))
    else:
        print(fingerprint(listing))
    return 0


# Import closure for checked build-configuration rules.
NAME = r"[A-Za-z_][A-Za-z0-9_']*"
MODULE = rf"{NAME}(?:\.{NAME})*"
TOOLCHAIN_NAMESPACES = {"Init", "Lean", "Std", "Lake"}

IMPORT = re.compile(
    rf"[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?"
    rf"({MODULE}(?:[ \t]+{MODULE})*)[ \t]*")
IMPORT_START = re.compile(r"[ \t]*(?:(?:public|private|meta)[ \t]+)*import\b")


def index_lean_sources() -> tuple[dict[Path, list[str]], set[str]]:
    """Tracked Lean modules by path suffix, using the index's exact blobs."""
    sources: dict[Path, list[str]] = {}
    local_prefixes: set[str] = set()
    listing = git("ls-files", "-s", "--", "*.lean")
    for line in listing.splitlines():
        metadata, separator, path_text = line.partition("\t")
        if not separator:
            raise ValueError("git ls-files returned a malformed Lean source entry")
        _mode, blob, stage = metadata.split()
        if stage != "0":
            raise ValueError(f"{path_text} is unmerged in the index")
        path = Path(path_text)
        parts = path.with_suffix("").parts
        for start, part in enumerate(parts):
            if re.fullmatch(NAME, part):
                suffix = Path(*parts[start:]).with_suffix(".lean")
                sources.setdefault(suffix, []).append(blob)
                # Every component might be the first module component after a
                # source directory. Extra entries only make resolution more
                # conservative when an import has no tracked source.
                local_prefixes.add(part)
    return sources, local_prefixes


def lean_import_modules(roots: list[str], source_index=None) -> set[str] | None:
    """Over-approximate the specified roots' imported modules.

    Inspect every tracked source whose path suffix matches an imported module,
    so every declared source directory is covered and ambiguity only widens
    the closure. Read the index's blobs, matching the source fingerprint.
    Nonlocal imports still contribute their namespace. Unsupported import
    syntax and unresolved local modules fail closed.
    """
    try:
        sources, local_prefixes = (source_index or index_lean_sources)()
    except ValueError:
        return None
    stack = list(roots)
    seen = set()
    while stack:
        module = stack.pop()
        if module in seen:
            continue
        seen.add(module)
        relative = Path(*module.split(".")).with_suffix(".lean")
        blobs = sources.get(relative, [])
        if not blobs:
            prefix = module.split(".")[0]
            # A nested Init.lean does not make the toolchain Init namespace
            # local. Tracked sources in these namespaces are still followed.
            if prefix in local_prefixes and prefix not in TOOLCHAIN_NAMESPACES:
                return None
            continue
        for blob in blobs:
            for line in strip_lean_comments(
                    blob_text(blob)).splitlines():
                if not IMPORT_START.match(line):
                    continue
                match = IMPORT.fullmatch(line)
                if match is None:
                    return None
                for imported_module in match[1].split():
                    stack.append(imported_module)
    return seen


def lean_import_prefixes(roots: list[str], source_index=None) -> set[str] | None:
    """Imported namespaces, with the same conservative resolution checks."""
    modules = lean_import_modules(roots, source_index)
    return None if modules is None else {module.split(".")[0] for module in modules} | TOOLCHAIN_NAMESPACES


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
