"""Order the flat, uniquely named local Lean modules by import dependencies."""
from pathlib import Path
from graphlib import TopologicalSorter
import re
files=sorted(Path('sources').glob('R*/*.lean'))
paths={p.stem:p for p in files}
if len(paths)!=len(files) or len(files)!=55:
    raise SystemExit("unexpected local module set")
deps={}
for name,path in paths.items():
    edges=re.findall(r'^(?:public )?import (?:all )?([\w.]+)',path.read_text(),re.M)
    deps[name]=[e for e in edges if e in paths]
    for edge in edges:
        if edge not in paths and not edge.startswith(('Mathlib.','Level.','CollatzPosDens.')):
            raise SystemExit('unresolved import '+edge)
for name in TopologicalSorter(deps).static_order():
    print(paths[name])
