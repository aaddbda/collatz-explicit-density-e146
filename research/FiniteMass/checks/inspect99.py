"""Read the Lean NDJSON export, verify declarations and inventory axioms."""
import json,sys,hashlib
from pathlib import Path
required = set(json.loads((Path(__file__).resolve().parents[1]/"verification/export_names.json").read_text()))
if sys.argv[2:] == ["--foundation"]:
    required = {"R91.joined", "R97.firstBound"}
elif sys.argv[2:]:
    raise SystemExit("unknown selection")
allowed={'propext','Classical.choice','Quot.sound'}
seen=set()
axioms=set()
names={0:''}
sha=hashlib.sha256()
with Path(sys.argv[1]).open('rb') as fp:
    for line in fp:
        sha.update(line)
        if not line.startswith((b'{"in":',b'{"thm":',b'{"axiom":',b'{"meta":')):
            continue
        o=json.loads(line)
        if 'meta' in o:
            print(o['meta']['lean'])
        if 'in' in o:
            a=o.get('str') or o['num']
            pre=names[a['pre']]
            names[o['in']]=(pre+'.' if pre else '')+str(a.get('str',a.get('i')))
        if 'thm' in o:
            n=names[o['thm']['name']]
            if n in required: seen.add(n)
        if 'axiom' in o:
            axioms.add(names[o['axiom']['name']])
print('SHA256',sha.hexdigest())
print('checked names',sorted(seen))
print('axioms',sorted(axioms))
if seen!=required or not axioms<=allowed:
    raise SystemExit(1)
