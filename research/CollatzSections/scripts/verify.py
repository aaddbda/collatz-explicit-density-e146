#!/usr/bin/env python3
"""Check a standalone challenge against the solution using both kernels."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

base = Path(__file__).resolve().parent.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--threads", type=int, default=4)
parser.add_argument("--show-config", action="store_true", help="print the local config and exit")
args = parser.parse_args()
if args.threads < 1:
    parser.error("use a positive number of threads")
spec = json.loads((base / "comparator.json").read_text())
checker = subprocess.check_output(["lake", "env", "which", "nanoda_bin"],
                                  text=True, cwd=base).strip()
spec["external_kernels"] = {"nanoda": [str(base/"scripts"/"nanoda-threads"),
                                      checker, str(args.threads)]}
if args.show_config:
    print(json.dumps(spec, indent=2))
else:
    with tempfile.NamedTemporaryFile(mode="w", suffix=".json") as fp:
        json.dump(spec, fp)
        fp.flush()
        subprocess.run(["lake", "comparator", "--config", fp.name], cwd=base, check=True)
