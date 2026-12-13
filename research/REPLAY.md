# Reproducing the comparisons

Use Linux, Git, Elan, Python 3.10+, GNU coreutils and bubblewrap with user namespaces enabled. The projects pin Lean v4.35.0-rc2. Network access is required for uncached dependencies. Run each block from the paper repository root, using a fresh destination for each clone. For all three projects the comparator entry point is `lake comparator --config=FILE`. A successful build alone does not establish kernel acceptance.

The [evidence index](EVIDENCE.md) distinguishes archived checks from fresh runs. **Run each entire block.** E135 and E146 revisions belong to the Lean fork. The paper checkout does not contain those commits. The timing comments below are separate warm-cache observations. Leave memory for both checkers.

## E135 for individual targets

```bash
set -e
FORK="$(mktemp -d)/proof"
git clone --branch e135-v1 https://github.com/aaddbda/CollatzPositiveDensity.git "$FORK"
test "$(git -C "$FORK" rev-parse HEAD)" = b85933d191c99774e059a963785a32c6e2c8f3c8
python3 research/E135/check_constants.py
(
  cd "$FORK"
  lake exe cache get
  lake build Challenge.E135 Solution.E135
  lake env which nanoda_bin
)
python3 research/E135/replay.py "$FORK" --threads 24 --show-config
python3 research/E135/replay.py "$FORK" --threads 24  # allow about 63 min for E135
```

The [archived log](E135/full-e135.log) records 24 Nanoda workers and acceptance by both kernels. It did not capture a shell command. The portable wrapper above reconstructs the check using the tagged inputs and the local toolchain's Nanoda path. It changes the worker count and preserves the names and permitted axioms. For the default worker count use this alternative in the same shell after preparation.

```bash
(cd "$FORK" && export PATH="$(dirname "$(lake env which nanoda_bin)"):$PATH" && lake comparator --config=Comparator/comparator_e135.json)
```

## E146 and the upstream Basic challenge

```bash
set -e
DIR="$(mktemp -d)/proof"
git clone https://github.com/aaddbda/CollatzPositiveDensity.git "$DIR"
(
  cd "$DIR"
  revision=6c161770363aaa00e6829a12d4350d9b5b71ffd8
  git checkout --detach "$revision"
  test "$(git rev-parse HEAD)" = "$revision"
  test -f Challenge/Basic.lean
  test -f Challenge/E146.lean
  lake exe cache get
  lake build Solution Solution.E146
  export PATH="$(dirname "$(lake env which nanoda_bin)"):$PATH"
  lake comparator --config=Comparator/comparator.json       # about 51 min
  lake comparator --config=Comparator/comparator_e146.json  # about 52 min
)
```

[Basic and E146 logs](../verification/comparator_status.md)

## R70 finite windows

```bash
set -e
(
  cd research/CollatzSections
  sha256sum --quiet -c verification/source.sha256
  lake exe cache get
  bash scripts/check.sh
  python3 scripts/verify.py --threads 24 --show-config
  python3 scripts/verify.py --threads 24
)
```

The shell script checks hashes, compiles the modules, audits axioms and compares sample outputs. The Python wrapper runs the actual comparator with a temporary configuration derived from comparator.json. For the default worker count, run `lake comparator --config=comparator.json` in research/CollatzSections with the toolchain bin directory on PATH. Check for acceptance by both kernels and exit code 0. Challenge placeholders are intentional. [Eleven statements and proof locations](DECLARATIONS.md) · [Recorded comparison](CollatzSections/verification/comparison.log)

## R99 finite model

From the paper checkout on review-r99-finite-mass, inspect the scope before allocating memory.

```bash
bash research/FiniteMass/kernels_fresh.sh --dry-run
bash research/FiniteMass/quick.sh
```

Both are lightweight. The [build guide](FiniteMass/README.md) describes a fresh sequential export check. The [archived concurrent run](FiniteMass/verification/full.log) used a different layout.
