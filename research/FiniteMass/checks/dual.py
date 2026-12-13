"""Check an export of the actual R99 declarations using two independent kernels."""
import sys, hashlib, json, os, subprocess as sp, time, tempfile
from pathlib import Path
names = json.loads((Path(__file__).resolve().parents[1]/"verification/export_names.json").read_text())
if sys.argv[1:] not in ([], ["--foundation"]):
    raise SystemExit("unknown selection")
module = "Statements"
if sys.argv[1:]:
    module = "Foundation"
    names = ["R91.joined", "R97.firstBound"]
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
        sp.run(['leanexport',module,'--',*names,*axioms,*prims],stdout=dst,check=True)
    export.chmod(0o400)
    sp.run(["python3",str(Path(__file__).with_name("inspect99.py")),export,*sys.argv[1:]],check=True)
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
