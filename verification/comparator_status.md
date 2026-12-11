# Comparator status

Checked on 2026-12-11 at Lean revision `6c161770363aaa00e6829a12d4350d9b5b71ffd8`, using Lean `v4.35.0-rc2` and `bwrap`. The toolchain's `bin/` directory was on PATH.

| Configuration | Lean kernel | Nanoda kernel | Evidence |
| --- | --- | --- | --- |
| `Comparator/comparator.json` | Passed | Passed | [Archived comparator log](comparator_basic.log) |
| `Comparator/comparator_e146.json` | Pending | Pending | Build, export, and statement comparison completed |

The archived upstream log records both kernel acceptances and the comparator's final success message. The previous shell exit code was not retained.

The `sorry` warnings in the challenge builds come from statement placeholders. The comparator checks the corresponding proof modules.
