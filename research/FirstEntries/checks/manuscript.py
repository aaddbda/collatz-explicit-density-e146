"""Keep the manuscript tables and local proof references aligned with the supplement."""
import re
from pathlib import Path

md = Path("Paper.md").read_text()
tex = Path("Paper.tex").read_text()
rows = [[x.strip() for x in line.strip("|").split("|")]
        for line in md.splitlines() if re.match(r"^\| (?:R)?\d", line)]
tables = [[x.strip() for x in line[:-2].split("&")]
          for line in tex.splitlines() if re.match(r"^R?\d+\w*&", line)]
if len(rows) != 18 or rows != tables:
    raise SystemExit("Paper.tex and Paper.md have different numerical tables")
steps = [line.split() for line in Path("sources/R130/numeric.log").read_text().splitlines()[:9]]
R, C = 2376, 305654
for row, step in zip(rows[:9], steps):
    R += 13 * int(row[1])
    C += int(row[3])
    if step != [row[0], str(R), str(C), row[5]] or C != int(row[4]):
        raise SystemExit(f"Unexpected routing row {row}")
for number, name in re.findall(r"\\src\{(\d+)\}\{(\w+)\}", tex):
    file = Path(f"sources/R{number}/{name}{number}.lean")
    if not file.is_file():
        raise SystemExit(f"Missing {file}")
if not Path("Paper.pdf").read_bytes().startswith(b"%PDF-"):
    raise SystemExit("Missing PDF header")
print("Both manuscript tables match the Markdown, and sweep totals agree with the arithmetic log.")
