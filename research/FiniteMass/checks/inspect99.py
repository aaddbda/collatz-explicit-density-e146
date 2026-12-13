"""Read the Lean NDJSON export, verify declarations and inventory axioms."""
import json,sys,hashlib
from pathlib import Path
required={'R99.'+n for n in 'compatF childRed gateRed asSum startObs nextObs project blocked shiftGate mass codeEq mid endEq terminal rotate iterate lastRot peel launch endObs tailProof routePoint upSet splitEnergy projectFreq bottom partialEnergy parse centered distCenter distinct restricted lowDigit compare comparison path99 low99 boost99 done99'.split()}
required.update(['Audit99.joint','Audit99.height','Audit99.projected'])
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
