import subprocess,os,sys,math,time
from pathlib import Path
out=Path(__file__).resolve().parent
exe=Path(sys.argv[1]).resolve()
os.environ['OMP_NUM_THREADS']='24'
cols='k N lo hi cap period zeros longest start mean p001 p01 p10 median p90 p99'.split()
for L in [1,2,4,8,16,32,64,256,1024,4096]:cols.extend([f'm{L}',f'i{L}'])
cases=set()
for k in range(8,16):
 for n in range(1,4 if k<=14 else 3):
    packing=(3**(k+n+1)-1).bit_length()
    for lo in {2*k,packing}:
        cases.add((k,n,lo,2*k+4,16))
    if k<=12:
        cases.add((k,n,packing,2*k+math.ceil(math.sqrt(2*k)),16))
        cases.add((k,n,packing,2*k+4,2**24))
for n in range(1,4):cases.add((10,n,21,24,16))
with open(out/'results.csv','w') as f:
 print(','.join(cols),file=f)
 for a in sorted(cases):
    t=time.time()
    row=subprocess.check_output([exe,*map(str,a)],text=True).strip()
    print(row,file=f,flush=True)
    print(a,round(time.time()-t,2),row.split(',')[6:8],flush=True)
