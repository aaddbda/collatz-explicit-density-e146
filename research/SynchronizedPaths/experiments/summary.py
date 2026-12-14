import csv,statistics
rows=list(csv.DictReader(open("data.csv")))
assert len(rows)==432
print("n D minM maxM minN maxN minU maxK maxrho medianRho minGain maxLoss maxCross pass")
for n in (4,6,8,10):
    for d in [6,8,10,12,14,16,20,25,31]:
        R=[r for r in rows if int(r['n'])==n and int(r['D'])==d]
        assert len(R)==12
        def vals(k):return [float(r[k]) for r in R]
        print(n,d,int(min(vals('m'))),int(max(vals('m'))),int(min(vals('N'))),int(max(vals('N'))),int(min(vals('union'))),'%.4g %.4g %.4g %.4g %.5g'% (max(vals('K')),max(vals('rho')),statistics.median(vals('rho')),min(vals('gain')),max(1-int(r['union'])/int(r['N']) for r in R)),int(max(vals('cross'))),sum(3**d*int(r['C'])<=15096*int(r['N'])**2 for r in R))
