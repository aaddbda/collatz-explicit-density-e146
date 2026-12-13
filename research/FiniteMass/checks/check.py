"""Check the snapshot and archived evidence. No kernel execution."""
import ast
import csv
import hashlib
import json
from pathlib import Path
import re
import tomllib

root = Path(__file__).resolve().parents[1]
def require(ok, what):
    if not ok:
        raise SystemExit("check failed for " + str(what))

seen = set()
def visit(name):
    if name in seen or name == "Mathlib" or name.startswith("Mathlib."):
        return
    path = root / (name.replace(".", "/") + ".lean")
    if name.startswith("CollatzPosDens."):
        require((root.parent / "CollatzSections" / path.relative_to(root)).is_file(), name)
        return
    require(path.is_file(), name)
    seen.add(name)
    src = path.read_text()
    require(not re.search(r'\b(sorry|admit|native_decide|unsafe|axiom)\b', src), name)
    for dep in re.findall(r'^(?:public )?import\s+([\w.]+)', src, re.M):
        visit(dep)

visit("Statements")
with (root/"sources.tsv").open() as f:
    index = list(csv.DictReader(f, delimiter="\t"))
require(len(index) == len(seen) == 64, "source count")
require({row["module"] for row in index} == seen, "module list")
for row in index:
    path = root / (row["module"] + ".lean")
    require(hashlib.sha256(path.read_bytes()).hexdigest() == row["sha256"], path)
config = tomllib.loads((root/"lakefile.toml").read_text())
require({lib["name"] for lib in config["lean_lib"]} == seen | {"CollatzPosDens"}, "Lake libraries")
require(json.loads((root/"lake-manifest.json").read_text())["packages"][0]["rev"] ==
        "065356127b1dc0016f66b7283ce0ce2c4055aa55", "Mathlib")
lines = (root/"verification/full.log").read_text().splitlines()
requested = ast.literal_eval(lines[1])
reported = ast.literal_eval(next(x.removeprefix("checked names ") for x in lines if x.startswith("checked names ")))
require(len(requested) == len(set(requested)) == 42 and sorted(requested) == reported, "declarations")
require({"Audit99.joint","Audit99.height","Audit99.projected"} <= set(reported), "public claims")
require("axioms ['Classical.choice', 'Quot.sound', 'propext']" in lines, "axioms")
for k in ("Lean", "Nanoda"):
    require(any(x.startswith(k+" exit 0 ") for x in lines), k)
require(lines[-1] == "Both kernels accepted the same export", "completion")
require(sum("848370788b337d61b21be1677e5a7d93983e27a794b2ff05f1567966c5f7ae56" in x for x in lines)==2, "digest records")
require(requested == json.loads((root/"verification/export_names.json").read_text()), "fresh export list")
digest = (root/"verification/export.sha256").read_text().strip()
require(digest == "848370788b337d61b21be1677e5a7d93983e27a794b2ff05f1567966c5f7ae56  solution.ndjson", "export digest")
print("64 local modules scanned. quick.sh checks shared sources separately by hashes, excluded from token scan.")
print("Archive lists 42 declarations, three permitted axioms and two zero exit codes.")
stage = (root/"verification/foundation.log").read_text().splitlines()
require(stage[0].startswith("revision 759b2211"), "foundation revision")
require("checked names ['R91.joined', 'R97.firstBound']" in stage, "foundation selection")
require(sum("b8734eda0f8fc94f379127c5bf1e8a2dc5fb17fdcce05a5d71f6815219182af0" in x for x in stage)==2, "foundation digest")
require("Both kernels accepted the same export" in stage, "foundation completion")
for m in "Iteration Lags Orbit Spectrum Weights Bridge Join Fourier97".split():
    require(hashlib.sha256((root/(m+".lean")).read_bytes()).hexdigest()+"  "+m+".lean" in stage, m)
    require(any(x.startswith(m+" wall_s=") and x.endswith(" exit=0") for x in stage), m)
