import json
import tarfile
import tempfile
import unittest
from pathlib import Path

from scripts.bench import groebner_route_campaign as route
from scripts.bench import groebner_cactus as cactus
from scripts.bench.groebner_cactus import FAMILIES
from scripts.bench.groebner_cli_measure import check_orders

FACTOR = {"A": 1.0, "R": 0.8, "B": 0.5, "M": 0.6}  # wall seconds relative to arm A


def write_unit(sweep: Path, family: str, case: str, orders: list[str], times: dict, digest="d"):
    out = sweep / family / case / "msolve"
    out.mkdir(parents=True)
    samples = []
    for block in range(len(orders)):
        for arm in orders[block]:
            t = times[arm][block] if isinstance(times[arm], list) else times[arm]
            samples.append(dict(case=case, family=family, block=block, arm=arm,
                                status="timeout" if t is None else "ok",
                                wall_nanos=int((t or 300) * 1e9), user_nanos=int((t or 300) * 0.9e9),
                                system_nanos=int((t or 300) * 0.1e9),
                                canonical_basis_sha256=None if t is None else digest))
    (out / "metadata.json").write_text(json.dumps(dict(
        campaign_status="completed", source_unchanged=True, arms="ABRM", orders=orders, warmed=True,
        requested_route={"A": "f4", "R": "auto"}, second_comparator_options={"msolve_signature_f4": 0},
        binary_sha256={"A": "hex"}, samples=samples, load_start=[50.0], load_end=[60.0])))


def campaign(root: Path, coverage=("cov",)) -> Path:
    sweep = root / "sweep"
    sweep.mkdir()
    cases = []
    for family in FAMILIES:
        for i in range(2):
            case = f"{family}-{i}"
            cases.append(case)
            write_unit(sweep, family, case, route.ORDERS, {a: 2.0 * f for a, f in FACTOR.items()})
    write_unit(sweep, FAMILIES[0], "cov", route.COVERAGE_ORDERS, {"A": None, "R": 8.0, "B": 5.0, "M": 6.0})
    cases.append("cov")
    (sweep / "campaign.json").write_text(json.dumps(dict(
        commit="c" * 40, compute_sha256="hex", orders=route.ORDERS, coverage_orders=route.COVERAGE_ORDERS,
        coverage=list(coverage), coverage_source="p" * 40, cases=cases)))
    return sweep


class RouteCampaignTests(unittest.TestCase):
    def test_orders_balance(self):
        check_orders(route.ORDERS, "ABRM")
        check_orders(route.COVERAGE_ORDERS, "ABRM")
        adjacent = {(o[i], o[i + 1]) for o in route.SQUARE for i in range(3)}
        self.assertEqual(len(adjacent), 12)  # every ordered pair of arms is adjacent once

    def test_report(self):
        with tempfile.TemporaryDirectory() as tmp:
            summary = route.summarize(campaign(Path(tmp)))
        wall = {label: summary["ratios"][label]["wall"]["balanced"] for _, _, label in route.RATIOS}
        self.assertAlmostEqual(wall[".auto/.f4"], 0.8)
        self.assertAlmostEqual(wall[".auto/default msolve"], 1.6)
        self.assertAlmostEqual(wall[".f4/plain msolve"], 1 / 0.6)
        self.assertAlmostEqual(summary["ratios"][".auto/.f4"]["cpu"]["balanced"], 0.8)
        self.assertEqual(summary["beats"], dict(default=True, plain=True))
        self.assertEqual(summary["gained"], ["cov"])
        self.assertEqual(summary["lost"], [])
        self.assertEqual(summary["solved"]["A"][FAMILIES[0]], 2)
        self.assertEqual(summary["solved"]["R"][FAMILIES[0]], 3)
        self.assertEqual(len(summary["spread"]), len(route.ORDERS))
        text = route.markdown(summary)
        self.assertIn("against default msolve yes, against plain msolve yes", text)

    def test_capsule_observations(self):
        """A committed (packed) campaign reads the same as its extracted directory."""
        with tempfile.TemporaryDirectory() as tmp:
            sweep = campaign(Path(tmp))
            packed = Path(tmp) / "campaign.tar.xz"
            with tarfile.open(packed, "w:xz") as tar:
                tar.add(sweep, arcname="top")
            self.assertEqual(route.observations(cactus.Capsule(packed)), route.observations(sweep))

    def test_output_limit_counts_as_completed(self):
        with tempfile.TemporaryDirectory() as tmp:
            sweep = campaign(Path(tmp))
            meta = sweep / FAMILIES[0] / "cov" / "msolve" / "metadata.json"
            data = json.loads(meta.read_text())
            for sample in data["samples"]:
                if sample["arm"] == "A":
                    sample.update(status="output_limit", wall_nanos=7 * 10**9)
            meta.write_text(json.dumps(data))
            strict = route.observations(sweep)["cases"]["cov"]
            self.assertEqual(strict["wall"]["A"], [None, None])
            summary = route.summarize(sweep)
        self.assertEqual(summary["solved"]["A"][FAMILIES[0]], 3)
        self.assertEqual(summary["gained"], [])
        self.assertEqual(summary["stopped"], [("A", "cov", 2, 2)])
        self.assertIn("output-file limit", route.markdown(summary))

    def test_rejects_disagreeing_bases(self):
        with tempfile.TemporaryDirectory() as tmp:
            sweep = campaign(Path(tmp))
            meta = sweep / FAMILIES[1] / f"{FAMILIES[1]}-0" / "msolve" / "metadata.json"
            data = json.loads(meta.read_text())
            data["samples"][0]["canonical_basis_sha256"] = "other"
            meta.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "bases differ"):
                route.summarize(sweep)

    def test_rejects_other_build_or_orders(self):
        for key, value in [("binary_sha256", {"A": "other"}), ("orders", route.COVERAGE_ORDERS),
                           ("requested_route", {"A": "f4", "R": "signature"})]:
            with tempfile.TemporaryDirectory() as tmp:
                sweep = campaign(Path(tmp))
                meta = sweep / FAMILIES[2] / f"{FAMILIES[2]}-1" / "msolve" / "metadata.json"
                data = json.loads(meta.read_text())
                data[key] = value
                meta.write_text(json.dumps(data))
                with self.assertRaisesRegex(ValueError, "four-arm"):
                    route.summarize(sweep)


if __name__ == "__main__":
    unittest.main()
