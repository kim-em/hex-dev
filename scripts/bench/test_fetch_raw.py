"""Tests for the raw-archive manifest, cache and CI guard."""
import contextlib
import hashlib
import io
import json
import os
import shutil
from pathlib import Path
import sys
import tarfile
import tempfile
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench import fetch_raw  # noqa: E402
from scripts.bench.groebner_parts import load_capsule  # noqa: E402
from scripts.ci import check_raw_manifest  # noqa: E402

HEADER = "\t".join(fetch_raw.COLUMNS) + "\n"


def capsule_bytes(top="cap"):
    payload = b"payload\n"
    manifest = json.dumps({"data.txt": hashlib.sha256(payload).hexdigest()}).encode()
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:xz") as tar:
        for name, data in [("sha256.json", manifest), ("data.txt", payload)]:
            info = tarfile.TarInfo(f"{top}/{name}")
            info.size = len(data)
            tar.addfile(info, io.BytesIO(data))
    return buf.getvalue()


class Fixture(unittest.TestCase):
    """A repository raw directory whose assets are served from `remote/`."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)
        self.raw = self.tmp / "raw"
        self.remote = self.tmp / "downloads" / "bench-data"
        self.cache = self.tmp / "cache"
        self.raw.mkdir()
        self.remote.mkdir(parents=True)
        self.manifest = self.raw / "MANIFEST.tsv"
        for patch in [mock.patch.object(fetch_raw, "RAW", self.raw),
                      mock.patch.object(fetch_raw, "MANIFEST", self.manifest),
                      mock.patch.object(fetch_raw, "DOWNLOADS", self.remote.parent.as_uri() + "/"),
                      mock.patch.object(fetch_raw, "ASSET_BASE", self.remote.as_uri() + "/"),
                      mock.patch.dict(os.environ, {"HEX_BENCH_RAW_CACHE": str(self.cache)}),
                      mock.patch.object(fetch_raw, "_verified", set()),
                      mock.patch.object(fetch_raw.shutil, "which", lambda _: None)]:
            patch.start()
            self.addCleanup(patch.stop)

    def publish(self, files: dict[str, bytes]):
        lines = []
        for path, data in sorted(files.items()):
            (self.remote / fetch_raw.asset_name(path)).write_bytes(data)
            lines.append(fetch_raw.Entry(path, hashlib.sha256(data).hexdigest(), len(data),
                                         fetch_raw.asset_url(path)).line())
        self.manifest.write_text(HEADER + "".join(lines))


class TestParse(unittest.TestCase):
    def line(self, path="a.tar.xz", digest="0" * 64, size="1", url=None):
        return "\t".join([path, digest, size, url or fetch_raw.asset_url(path)]) + "\n"

    def test_accepts_sorted_entries(self):
        entries = fetch_raw.parse(HEADER + self.line("a.tar.xz") + self.line("b/c.tar.gz"))
        self.assertEqual(list(entries), ["a.tar.xz", "b/c.tar.gz"])
        self.assertEqual(entries["b/c.tar.gz"].asset_url, fetch_raw.ASSET_BASE + "b__c.tar.gz")
        other = fetch_raw.DOWNLOADS + "bench-data-2/a.tar.xz"
        self.assertEqual(fetch_raw.parse(HEADER + self.line(url=other))["a.tar.xz"].asset_url, other)

    def test_rejects_malformed(self):
        for text in ["", "path\tsha256\n", HEADER + self.line(digest="xyz"),
                     HEADER + self.line(size="0"), HEADER + self.line(url="https://example.com/a"),
                     HEADER + self.line(url=fetch_raw.ASSET_BASE + "b.tar.xz"),
                     HEADER + self.line("../a"), HEADER + self.line("a__b"),
                     HEADER + self.line("MANIFEST.tsv"),
                     HEADER + self.line("b") + self.line("a"),
                     HEADER + self.line("a") + self.line("a")]:
            with self.subTest(text=text), self.assertRaises(ValueError):
                fetch_raw.parse(text)

    def test_committed_manifest_parses(self):
        self.assertTrue(fetch_raw.parse(fetch_raw.MANIFEST.read_text()))


class TestResolve(Fixture):
    def test_local_file_wins(self):
        local = self.raw / "x.tar.xz"
        local.write_bytes(b"local")
        self.assertEqual(fetch_raw.resolve(local), local)
        outside = self.tmp / "elsewhere"
        outside.write_bytes(b"x")
        self.assertEqual(fetch_raw.resolve(outside), outside)

    def test_downloads_verifies_and_caches(self):
        self.publish({"x.tar.xz": b"remote"})
        got = fetch_raw.resolve(self.raw / "x.tar.xz")
        digest = hashlib.sha256(b"remote").hexdigest()
        self.assertEqual(got, self.cache / digest)
        self.assertEqual(got.read_bytes(), b"remote")
        (self.remote / "x.tar.xz").unlink()
        fetch_raw._verified.clear()
        self.assertEqual(fetch_raw.resolve(self.raw / "x.tar.xz"), got)  # served from the cache
        with contextlib.redirect_stdout(io.StringIO()) as out:
            self.assertEqual(fetch_raw.main(["x.tar.xz"]), 0)
        self.assertEqual(out.getvalue(), f"{got}\n")

    def test_corrupt_cache_is_refetched(self):
        self.publish({"x.tar.xz": b"remote"})
        target = self.cache / hashlib.sha256(b"remote").hexdigest()
        self.cache.mkdir()
        target.write_bytes(b"rotten")
        self.assertEqual(fetch_raw.resolve(self.raw / "x.tar.xz").read_bytes(), b"remote")

    def test_digest_mismatch_fails(self):
        self.publish({"x.tar.xz": b"remote"})
        (self.remote / "x.tar.xz").write_bytes(b"tampered")
        with mock.patch.object(fetch_raw.time, "sleep"), self.assertRaises(RuntimeError):
            fetch_raw.resolve(self.raw / "x.tar.xz")
        self.assertEqual([p for p in self.cache.iterdir()], [])

    def test_unlisted_path_fails(self):
        self.publish({})
        with self.assertRaises(FileNotFoundError):
            fetch_raw.resolve(self.raw / "missing.tar.xz")

    def test_split_capsule_parts_resolve_individually(self):
        data = capsule_bytes()
        parts = [data[:100], data[100:]]
        index = dict(format=1, bytes=len(data), sha256=hashlib.sha256(data).hexdigest(),
                     parts=[dict(file=f"c.tar.xz.part{i:02}", bytes=len(p),
                                 sha256=hashlib.sha256(p).hexdigest()) for i, p in enumerate(parts)])
        self.publish({"c.parts.json": json.dumps(index).encode(),
                      **{f"c.tar.xz.part{i:02}": p for i, p in enumerate(parts)}})
        capsule = load_capsule(self.raw / "c.parts.json")
        self.assertEqual(capsule.path, self.raw / "c.parts.json")
        self.assertEqual(capsule.read("data.txt"), b"payload\n")


class TestGuard(unittest.TestCase):
    MANIFEST = check_raw_manifest.MANIFEST

    def entry(self, path, digest="0" * 64):
        return "\t".join([path, digest, "1", fetch_raw.asset_url(path)]) + "\n"

    def test_only_manifest_tracked(self):
        self.assertEqual(check_raw_manifest.problems([self.MANIFEST], HEADER, None), [])
        found = check_raw_manifest.problems([self.MANIFEST, "reports/bench-results/raw/x.tar.xz"],
                                            HEADER, None)
        self.assertEqual(len(found), 1)
        self.assertIn("upload_raw.py", found[0])

    def test_append_only(self):
        base = HEADER + self.entry("a")
        self.assertEqual(check_raw_manifest.problems([], base + self.entry("b"), base), [])
        self.assertTrue(check_raw_manifest.problems([], HEADER + self.entry("b"), base))
        self.assertTrue(check_raw_manifest.problems([], HEADER + self.entry("a", "1" * 64), base))

    def test_malformed_and_missing(self):
        self.assertTrue(check_raw_manifest.problems([], "nonsense\n", None))
        self.assertTrue(check_raw_manifest.problems([], None, None))


if __name__ == "__main__":
    unittest.main()
