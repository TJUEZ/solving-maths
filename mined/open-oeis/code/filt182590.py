from sympy import factorint, divisors, isprime
import sys
MERS=[3,5,7,13,17,19,31,61,89,107,127,521,607,1279,2203,2281,3217,4253,4423,9689,9941,11213,19937,21701,23209,44497,86243]
pq={}
for line in open(sys.argv[1]):
    q,p=map(int,line.split()); pq[q]=p
Q=max(pq)
def G(q):  # a number that every valid n (with q|n) must divide, or None if unknown
    if q in MERS: return 2**q-2
    p=pq.get(q,0)
    return p-1 if p else None
surv=[]
for q in sorted(pq):
    g=G(q)
    if g is None: continue
    if q in MERS and q>127: continue
    for n in divisors(g):
        if n%2==0 or n%q or isprime(n) or n==q: continue
        f=factorint(n); ok=True; unk=[]
        for r in f:
            if r==q: continue
            if r>Q: unk.append(r); continue
            gr=G(r)
            if gr is None: unk.append(r); continue
            if gr%n: ok=False;break
        if ok: surv.append((n,f,unk))
for s in sorted(set((n,tuple(sorted(f.items())),tuple(u)) for n,f,u in surv)): print(s)
print("count",len(surv))
