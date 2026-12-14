"""Structural checks on the solution stream. Kernel verification is separate."""
import json,sys,hashlib
from pathlib import Path
smoke=sys.argv[1:]==['smoke']
def require(p,m):
    if not p: raise SystemExit(m)
cfg=json.loads(Path('comparator.json').read_text())
need=set(cfg['theorem_names'])
private={}
if not smoke:
    need.update('R130.'+x for x in ('first_entry fast_landing fixedTarget grow crossing rich select half_error half_residue_count twelve_layer low_budget recover Ceiling.fixed_iff_average Ceiling.repeats_of_small_means Descent.meet_above Descent.first_landing Ceiling.count_minima Ceiling.cost_of_escape Ceiling.bottom Ceiling.marked_minimum').split())
    need.add('R127.route')
    need.update("R121.reset R121.cut R121.synchronize R127.Reverse.threshold R128.weighted_layers".split())
    for i in range(162,181):
        private[f'CollatzLocal.Narrow.LiftReplay.Optimized.verified{i}']='LiftOptimizedJoint'
    for x in 'odd_iterate unit_step future_bottom lift_time'.split():
        private['CollatzLocal.Passage.'+x]='PassageEscape'
names={0:''}
axioms=set()
seen=set()
digest=hashlib.sha256()
n=0
with open('Solution130.ndjson','rb') as f:
    for i,line in enumerate(f,1):
        digest.update(line)
        if i==1:
            meta=json.loads(line)['meta']
            require(meta['lean']['version']=='4.35.0-rc2' and meta['format']['version']=='3.1.0','unexpected format')
        if not line.startswith((b'{"in":',b'{"thm":',b'{"axiom":')):continue
        row=json.loads(line)
        if 'in' in row:
            b=row.get('str') or row['num']
            pre=names[b['pre']]
            names[row['in']]=(pre+'.' if pre else '')+str(b.get('str',b.get('i')))
        elif 'axiom' in row:axioms.add(names[row['axiom']['name']])
        else:
            n+=1
            t=row['thm']
            name=names[t['name']]
            if name in need or ('_private.' in name and any(name.endswith('.'+k) and m in name for k,m in private.items())):
                require('value' in t and 'type' in t,'missing theorem body')
                seen.add(name)
                print(i,name,t['type'],t['value'])
miss=need-seen
for k,m in private.items():
    if not any(x.endswith('.'+k) and m in x for x in seen):miss.add(k)
print('theorems',n,'axioms',sorted(axioms),'missing',sorted(miss),'SHA256',digest.hexdigest())
require(axioms=={'Classical.choice','Quot.sound','propext'} and not miss,'unexpected closure')
require(digest.hexdigest()==next(x.split()[0] for x in Path('proof.sha256').read_text().splitlines() if x.endswith('  Solution130.ndjson')),'digest mismatch')
