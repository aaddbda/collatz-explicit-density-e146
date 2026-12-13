"""Generate the path-level provenance report using a local copy of the proof fork."""
from pathlib import Path
import sys, subprocess
here = Path(__file__).resolve().parent
base = "c2e1f71e5ac8f54292d633cda70d23853c4e2c42"
tip = "b85933d191c99774e059a963785a32c6e2c8f3c8"
def tree(repo, ref):
    lines = subprocess.check_output(["git", "-C", repo, "ls-tree", "-r", ref], text=True)
    return {p: (mode, oid) for mode, typ, oid, p in (x.split(None, 3) for x in lines.splitlines())}
up = tree(sys.argv[1], base)
fork = tree(sys.argv[1], tip)
local = tree(here.parent, "HEAD:research/CollatzSections")
print("scope\tstatus\tpath\tupstream_blob\treview_blob")
count = 0
for p, v in sorted(local.items()):
    copy = p.startswith("CollatzPosDens/") or p in {"CollatzPosDens.lean","lean-toolchain","lake-manifest.json","LICENSE"}
    if copy:
        assert up[p] == v, p
        count += 1
    print("R70","upstream" if copy else "review",p,up.get(p,("", "-"))[1],v[1],sep="\t")
assert count == 1049 and len(local) == 1102
assert all(p in local for p in up if p.startswith("CollatzPosDens/"))
for p in sorted(set(up)|set(fork)):
    if up.get(p) == fork.get(p):
        continue
    status = "added" if p not in up else "deleted" if p not in fork else "modified"
    print("E135",status,p,up.get(p,("", "-"))[1],fork.get(p,("", "-"))[1],sep="\t")
