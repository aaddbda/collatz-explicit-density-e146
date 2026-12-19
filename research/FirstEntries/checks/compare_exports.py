"""Check integrity separately from reproduction of archived export bytes."""
import difflib
import hashlib
import os
from pathlib import Path
import re
import sys

NAMES = ("Challenge130.ndjson", "Solution130.ndjson")


def manifest(path):
    rows = path.read_text(encoding="ascii").splitlines()
    if len(rows) != 2:
        raise ValueError(f"Expected two records in {path}")
    result = {}
    for row in rows:
        digest, _, name = row.partition("  ")
        if name not in NAMES or name in result or not re.fullmatch("[0-9a-f]{64}", digest):
            raise ValueError(f"Malformed or duplicate entry in {path}")
        result[name] = digest
    return [f"{result[name]}  {name}\n" for name in NAMES]


def compare(reference, directory, allow):
    if allow not in ("0", "1"):
        raise ValueError("ALLOW_EXPORT_DIFF must be 0 or 1")
    expected = manifest(reference)
    actual = manifest(directory / "proof.sha256")
    for name, row in zip(NAMES, actual):
        with (directory / name).open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != row[:64]:
                raise ValueError(f"Generated manifest does not match {name}")
    delta = "".join(difflib.unified_diff(expected, actual, "RC4", "generated"))
    (directory / "export.diff").write_text(delta)
    (directory / "export-match.txt").write_text("no\n" if delta else "yes\n")
    if delta:
        print(delta, file=sys.stderr, end="")
        if allow != "1":
            raise ValueError("RC4 mismatch. Inspect export.diff before using ALLOW_EXPORT_DIFF=1 on a fresh run.")
        print("WARNING: different exports. This run cannot establish byte-for-byte RC4 reproduction.", file=sys.stderr)


if __name__ == "__main__":
    try:
        compare(Path(sys.argv[1]), Path.cwd(), os.getenv("ALLOW_EXPORT_DIFF", "0"))
    except (ValueError, OSError) as error:
        sys.exit(str(error))
