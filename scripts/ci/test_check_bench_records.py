"""Tests for scripts/ci/check_bench_records.py and scripts/bench/neutral.py."""
from __future__ import annotations

import io
import os
import shutil
import sys
import tarfile
import tempfile
import unittest
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from scripts.bench import neutral  # noqa: E402
from scripts.ci import check_bench_records as check  # noqa: E402


def tar(members: dict[str, bytes], **owner) -> bytes:
    buffer = io.BytesIO()
    with tarfile.open(fileobj=buffer, mode="w:gz", format=tarfile.PAX_FORMAT) as archive:
        for name, data in members.items():
            info = tarfile.TarInfo(name)
            for key, value in owner.items():
                setattr(info, key, value)
            info.size = len(data)
            archive.addfile(info, io.BytesIO(data))
    return buffer.getvalue()


class PatternTest(unittest.TestCase):
    def test_rejects_private_strings(self):
        for text in [b'"host": "dev-dsk-someone-1a.example"', b"cd /local/home/someone/x",
                     b"/home/someone/opt/msolve", b"HOME=/home/alice\0", b"HOME=/home/kim\0",
                     b"/home/ki\0"]:
            self.assertTrue(check.findings("f", text), text)

    def test_accepts_neutral_and_public_strings(self):
        for text in [b'"host": "dev-desktop"', b"~/opt/msolve", b".lake/build/bin/x",
                     b"/home/runner/work/hex", b"/home/ru\0",
                     b"-fdebug-prefix-map=/home/conda/feedstock_root"]:
            self.assertFalse(check.findings("f", text), text)

    def test_ec2_hostnames(self):
        for text in [b"ip-10-0-0-1.us-west-2.compute.internal", b'"host": "ip-10-0-0-1"',
                     b"ssh ip-172-31-5-9.ec2.internal", b"node-ip-10-0-0-1"]:
            self.assertTrue(check.findings("f", text), text)
        for text in [b'{"host": "dev-desktop", "note": "skip-1-2-3-4 zip-10-0-0-1"}',
                     b"ip-10-0-1", b"chip-10-0-0-1"]:
            self.assertFalse(check.findings("f", text), text)

    def test_ec2_hostname_not_printed(self):
        hits = check.findings("f", b"on ip-10-0-0-1.us-west-2.compute.internal")
        self.assertEqual(len(hits), 1)
        self.assertNotIn("10-0-0-1", hits[0])
        hits = check.findings("f", b"cd /home/ip-10-0-0-1/x")
        self.assertEqual(len(hits), 1)
        self.assertNotIn("10-0-0-1", hits[0])
        # The hostname is only in the member name of a root-owned archive.
        data = tar({"logs/ip-10-0-0-1.us-west-2.compute.internal.txt": b"{}"})
        hits = check.scan_archive(Path("capsule.tar.gz"), data)
        self.assertEqual(len(hits), 1)
        self.assertIn("EC2-style hostname", hits[0])
        self.assertNotIn("10-0-0-1", hits[0])
        hits = check.scan_archive(Path("capsule.tar.gz"), tar({"ip-10-0-0-1.txt": b"{}"}, uname="x"))
        self.assertTrue(any("owner is not root" in hit for hit in hits))
        for hit in hits:
            self.assertNotIn("10-0-0-1", hit)
        # Reading an encrypted ZIP member raises RuntimeError naming the member.
        from unittest import mock
        buffer = io.BytesIO()
        with zipfile.ZipFile(buffer, "w") as archive:
            archive.writestr("x.txt", b"{}")
        (root := Path(tempfile.mkdtemp())).joinpath("a.zip").write_bytes(buffer.getvalue())
        error = RuntimeError("File %r is encrypted, password required for extraction"
                             % "\tip-10-0-0-1.txt")
        try:
            with mock.patch.object(zipfile.ZipFile, "read", side_effect=error):
                hits = check.scan("a.zip", root)
        finally:
            shutil.rmtree(root)
        self.assertEqual(len(hits), 1)
        self.assertIn("unreadable archive", hits[0])
        self.assertNotIn("10-0-0-1", hits[0])
        # A read error (here a symlink loop) names the path in its message.
        root = Path(tempfile.mkdtemp())
        try:
            (root / "ip-10-0-0-1.json").symlink_to("ip-10-0-0-1.json")
            hits = check.scan_contents("ip-10-0-0-1.json", root)
        finally:
            shutil.rmtree(root)
        self.assertEqual(len(hits), 1)
        self.assertIn("unreadable", hits[0])
        self.assertNotIn("10-0-0-1", hits[0])
        # A hostname only in a tracked file's name.
        root = Path(tempfile.mkdtemp())
        try:
            (root / "ip-10-0-0-1.json").write_text("{}")
            hits = check.scan("ip-10-0-0-1.json", root)
        finally:
            shutil.rmtree(root)
        self.assertEqual(len(hits), 1)
        self.assertIn("EC2-style hostname", hits[0])
        self.assertNotIn("10-0-0-1", hits[0])
        # A non-ASCII letter before the name is a boundary for the bytes scan and the label.
        self.assertNotIn("10-0-0-1", check.redact("é-ip-10-0-0-1"))
        self.assertTrue(check.findings("f", "éip-10-0-0-1".encode()))
        self.assertNotIn("10-0-0-1", check.redact("éip-10-0-0-1"))

    def test_scrub_text_replaces_ec2_hostnames(self):
        from scripts.bench import phase6_compare
        text = phase6_compare.scrub_text("on ip-10-0-0-1.us-west-2.compute.internal:")
        self.assertEqual(text, f"on {neutral.host()}:")

    def test_archive_members(self):
        data = tar({"ok.json": b"{}", "run/metadata.json": b'{"host": "dev-dsk-x"}'})
        hits = check.scan_archive(Path("capsule.tar.gz"), data)
        self.assertEqual(len(hits), 1)
        self.assertIn("run/metadata.json", hits[0])

    def test_archive_owners(self):
        for owner in [{}, {"uname": "root", "gname": "root"}, {"uname": "0", "gname": "0"}]:
            self.assertFalse(check.scan_archive(Path("a.tar.gz"), tar({"x": b""}, **owner)), owner)
        for owner in [{"uname": "someone"}, {"gname": "staff"}, {"uid": 1000}, {"gid": 100},
                      {"pax_headers": {"uname": "someone"}}, {"pax_headers": {"gid": "100"}}]:
            hits = check.scan_archive(Path("a.tar.gz"), tar({"x": b""}, **owner))
            self.assertEqual(len(hits), 1, owner)
            self.assertNotIn("someone", hits[0])


class BaseTest(unittest.TestCase):
    def test_base_checks_only_changed_reports(self):
        import subprocess
        import tempfile
        from unittest import mock

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            git = ["git", "-C", directory, "-c", "user.name=t", "-c", "user.email=t@example.com"]
            subprocess.run(["git", "init", "-q", directory], check=True)
            (root / "reports").mkdir()
            (root / "reports/old.txt").write_text("/local/home/someone\n")
            (root / "reports/kept.txt").write_text("clean\n")
            subprocess.run([*git, "add", "."], check=True)
            subprocess.run([*git, "commit", "-qm", "base"], check=True)
            base = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
            with mock.patch.object(check, "ROOT", root):
                self.assertEqual(check.main(["--base", base]), 0)
                (root / "reports/kept.txt").write_text("cd /local/home/someone\n")
                (root / "reports/new.txt").write_text("clean\n")
                subprocess.run([*git, "add", "."], check=True)
                subprocess.run([*git, "commit", "-qm", "head"], check=True)
                self.assertEqual(check.changed("reports", base), ["reports/kept.txt", "reports/new.txt"])
                self.assertEqual(check.main(["--base", base]), 1)


class NeutralTest(unittest.TestCase):
    def test_host_label(self):
        saved = os.environ.pop(neutral.HOST_ENV, None)
        try:
            self.assertEqual(neutral.host(), "dev-desktop")
            os.environ[neutral.HOST_ENV] = "lab-a"
            self.assertEqual(neutral.host(), "lab-a")
        finally:
            os.environ.pop(neutral.HOST_ENV, None)
            if saved is not None:
                os.environ[neutral.HOST_ENV] = saved

    def test_record_rewrite(self):
        home = Path.home()
        record = {"host": os.uname().nodename,
                  "command": [str(ROOT / ".lake/build/bin/x"), str(home / "opt/msolve"), "-t", 1],
                  "cwd": ROOT}
        out = neutral.neutral(record)
        self.assertEqual(out["command"], [".lake/build/bin/x", "~/opt/msolve", "-t", 1])
        self.assertEqual(out["cwd"], ".")
        self.assertEqual(out["host"], neutral.host())
        self.assertEqual(neutral.uname()[1], neutral.host())


if __name__ == "__main__":
    unittest.main()
