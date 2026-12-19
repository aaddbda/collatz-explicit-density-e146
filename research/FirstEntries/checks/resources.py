"""Linux host and visible cgroup v2 headroom. All internal units are bytes."""
import os
import sys
from pathlib import Path

GIB = 1 << 30


def available(proc=Path("/proc"), root=Path("/sys/fs/cgroup")):
    mem = {line.split()[0]: int(line.split()[1]) * 1024
           for line in (proc / "meminfo").read_text().splitlines()
           if line.startswith(("MemAvailable:", "MemTotal:"))}
    room = min(mem["MemAvailable:"], mem["MemTotal:"])
    group = next((line[3:] for line in (proc / "self/cgroup").read_text().splitlines()
                  if line.startswith("0::")), None)
    if group is None or not group.startswith("/") or ".." in Path(group).parts:
        raise ValueError("Cannot resolve cgroup v2. Check the host or container mount.")
    current = root / group.lstrip("/")
    if not current.is_dir():
        raise ValueError("Current cgroup is not visible under /sys/fs/cgroup")
    while True:
        maximum = current / "memory.max"
        if maximum.exists():
            limit = maximum.read_text().strip()
            if limit != "max":
                used = int((current / "memory.current").read_text())
                room = min(room, max(0, int(limit) - used))
        if current == root:
            break
        current = current.parent
    return room


def check(env, room):
    if env.get("ALLOW_EXPORT_DIFF", "0") not in ("0", "1"):
        raise ValueError("ALLOW_EXPORT_DIFF must be 0 or 1")
    values = []
    for name, maximum in (("NANODA_THREADS", 38), ("NANODA_AS_GIB", 4096)):
        raw = env[name]
        if not (raw.isascii() and raw.isdecimal() and not raw.startswith("0")
                and 1 <= int(raw) <= maximum):
            raise ValueError(f"{name} must be an integer from 1 to {maximum} without leading zeros")
        values.append(int(raw))
    threads, cap = values
    minimum = 64 if threads > 16 else 24
    if cap < minimum or room < minimum * GIB:
        raise ValueError(f"For {threads} workers the minimum is {minimum} GiB for both available "
                         f"memory and NANODA_AS_GIB under this preflight policy. "
                         f"Available {room/GIB:.1f} GiB, address cap {cap} GiB.")
    print(f"Workers {threads}, effective available {room/GIB:.1f} GiB, virtual address cap {cap} GiB")


if __name__ == "__main__":
    if sys.version_info < (3, 11):
        sys.exit("Python 3.11 or newer is required")
    try:
        check(os.environ, available())
    except (KeyError, ValueError, OSError) as exc:
        sys.exit(f"Preflight failed. {exc}")
