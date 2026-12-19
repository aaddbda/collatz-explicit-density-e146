"""Small synthetic fixtures only. No kernel or compiler calls."""
import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from compare_exports import NAMES
from resources import available, check, GIB

HERE = Path(__file__).resolve().parent


class Reproduction(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)

    def test_nested_limits(self):
        p = self.path
        (p / "self").mkdir()
        (p / "meminfo").write_text("MemTotal: 134217728 kB\nMemAvailable: 67108864 kB\n")
        (p / "self/cgroup").write_text("0::/group/job\n")
        group = p / "group"
        (group / "job").mkdir(parents=True)
        (group / "job/memory.max").write_text("max")
        self.assertEqual(available(p, p), 64 * GIB)
        (group / "memory.max").write_text(str(48 * GIB))
        (group / "memory.current").write_text(str(17 * GIB))
        self.assertEqual(available(p, p), 31 * GIB)
        (p / "memory.max").write_text(str(16 * GIB))
        (p / "memory.current").write_text(str(18 * GIB))
        self.assertEqual(available(p, p), 0)

    def test_policy(self):
        for workers, minimum in [(1, 24), (16, 24), (17, 64), (38, 64)]:
            env = dict(NANODA_THREADS=str(workers), NANODA_AS_GIB="96")
            check(env, minimum * GIB)
            with self.assertRaises(ValueError):
                check(env, minimum * GIB - 1)
            for key, value in [('NANODA_AS_GIB','19'), ('NANODA_THREADS','39'), ('ALLOW_EXPORT_DIFF','true')]:
                with self.assertRaises(ValueError):
                    check({**env, key: value}, 128 * GIB)

    def test_replay_modes(self):
        def run(flag):
            return subprocess.run(["python3", "-B", str(HERE / "compare_exports.py"), "reference"],
                                  cwd=self.path, env={**os.environ, "ALLOW_EXPORT_DIFF": flag},
                                  capture_output=True, text=True)
        def generate(data):
            rows = []
            for name in NAMES:
                (self.path / name).write_bytes(data)
                rows.append(hashlib.sha256(data).hexdigest() + "  " + name + "\n")
            (self.path / "proof.sha256").write_text("".join(rows))
            return "".join(reversed(rows))
        ref = self.path / "reference"
        ref.write_text(generate(b"original"))
        self.assertEqual(run("0").returncode, 0)
        self.assertEqual((self.path / "export-match.txt").read_text(), "yes\n")
        generate(b"changed")
        self.assertNotEqual(run("0").returncode, 0)
        self.assertIn("Solution130.ndjson", (self.path / "export.diff").read_text())
        self.assertEqual(run("1").returncode, 0)
        self.assertEqual((self.path / "export-match.txt").read_text(), "no\n")
        (self.path / NAMES[0]).write_bytes(b"corrupt")
        self.assertNotEqual(run("1").returncode, 0)
        ref.write_text("bad manifest")
        self.assertIn("two records", run("1").stderr)

    def test_fork_usage(self):
        for args in [[], ["."], ["a", "b"]]:
            result = subprocess.run(["bash", str(HERE.parents[1] / "review.sh"), *args],
                                    cwd=self.path, capture_output=True, text=True)
            self.assertEqual(result.returncode, 2)
            self.assertIn("CollatzPositiveDensity", result.stderr)


if __name__ == "__main__":
    unittest.main()
