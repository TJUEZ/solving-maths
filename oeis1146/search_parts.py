from multiprocessing import Pool
N=10**7; CH=250000
def w(s):
    o=[]
    for k in range(max(s,2),min(s+CH,N+1),2):
        t=pow(2,k,(k*k+1)*(k*k-1))
        a=(t-1)%(k*k+1)==0; b=(t-1)%(k-1)==0; c=(t-1)%(k+1)==0
        if a: o.append(("k2+1",k))
        if a and b: o.append(("k2+1&k-1",k))
        if a and c: o.append(("k2+1&k+1",k))
        if b and c: o.append(("k2-1",k))
    return o
with Pool(32) as p: r=[x for l in p.imap(w,range(0,N+1,CH)) for x in l]
from collections import defaultdict
d=defaultdict(list)
for t,k in r: d[t].append(k)
for t,v in d.items(): print(t,len(v),v[:25])
