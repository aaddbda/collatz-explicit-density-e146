# Comparator status

Checked on 2026-12-11 at Lean revision `6c161770363aaa00e6829a12d4350d9b5b71ffd8`, using Lean `v4.35.0-rc2` and `bwrap`. The toolchain's `bin/` directory was on PATH.

| Configuration | Lean kernel | Nanoda kernel | Evidence |
| --- | --- | --- | --- |
| `Comparator/comparator.json` | Passed | Passed | [Comparator log](comparator_basic.log), exit code 0 |
| `Comparator/comparator_e146.json` | Passed | Passed | [Comparator log](comparator_e146.log), exit code 0 |

Both configurations were run with `enable_nanoda: true`.

The `sorry` warnings in the challenge builds come from statement placeholders. The comparator checks the corresponding proof modules.
