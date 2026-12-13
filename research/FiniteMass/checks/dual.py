"""Check an export of the actual R99 declarations using two independent kernels."""
import hashlib, json, os, subprocess as sp, time, tempfile
from pathlib import Path
names = ['R99.'+k for k in 'compatF childRed gateRed asSum startObs nextObs project blocked shiftGate mass codeEq mid endEq terminal rotate iterate lastRot peel launch endObs tailProof routePoint upSet splitEnergy projectFreq bottom partialEnergy parse centered distCenter distinct restricted lowDigit compare comparison path99 low99 boost99 done99'.split()]
names += ['Audit99.joint','Audit99.height','Audit99.projected']
axioms=['propext','Classical.choice','Quot.sound']
prims='Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam'.split()
def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()
start=time.monotonic()
with tempfile.TemporaryDirectory(dir=os.environ['TMPDIR']) as tmp:
    export=Path(tmp)/'solution.ndjson'
    config=Path(tmp)/'nanoda.json'
    print(names, flush=True)
    with export.open('wb') as dst:
        sp.run(['leanexport','Statements','--',*names,*axioms,*prims],stdout=dst,check=True)
    export.chmod(0o400)
    sp.run(["python3","inspect99.py",export],check=True)
    fingerprint=sha(export)
    print('Bytes',export.stat().st_size,'SHA256',fingerprint,flush=True)
    config.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(export),
        permitted_axioms=axioms,unpermitted_axiom_hard_error=True,num_threads=2,
        nat_extension=True,string_extension=True)))
    for name,cmd in [('Lean',['leanchecker','--silent','--from-export',export]),
                     ('Nanoda',['nanoda_bin',config])]:
        sp.run(cmd,check=True)
        print(name,'exit 0 elapsed',round(time.monotonic()-start,1),flush=True)
    if sha(export)!=fingerprint: raise SystemExit('Export changed')
    print('Both kernels accepted the same export')
