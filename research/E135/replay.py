"""Replay the tagged E135 comparison in a separate proof checkout."""
import argparse, json, subprocess, tempfile
from pathlib import Path

p = argparse.ArgumentParser(description=__doc__)
p.add_argument("fork", type=Path)
p.add_argument("--threads", type=int, default=24)
p.add_argument("--show-config", action="store_true")
a = p.parse_args()
root = a.fork.resolve()
if a.threads < 1:
    p.error("threads must be positive")
def run(*cmd):
    return subprocess.check_output(cmd, cwd=root, text=True).strip()
if run("git","rev-parse","HEAD") != "b85933d191c99774e059a963785a32c6e2c8f3c8":
    p.error("Check out e135-v1 in the proof fork first")
if run("git","status","--porcelain","--untracked-files=normal"):
    p.error("Use a clean checkout of e135-v1")
config = json.loads((root/"Comparator/comparator_e135.json").read_text())
if config.pop("enable_nanoda") is not True:
    p.error("Expected the Nanoda configuration from e135-v1")
wrapper = Path(__file__).resolve().parents[1]/"CollatzSections/scripts/nanoda-threads"
config["external_kernels"] = {"nanoda":[str(wrapper), run("lake","env","which","nanoda_bin"), str(a.threads)]}
if a.show_config:
    print(json.dumps(config,indent=2))
else:
    with tempfile.NamedTemporaryFile(mode="w", suffix=".json") as fp:
        json.dump(config,fp)
        fp.flush()
        subprocess.run(["lake","comparator","--config="+fp.name],cwd=root,check=True)
