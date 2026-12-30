import sys
from sympy import primerange, n_order
def count(lo,hi):
    sqs=[q*q for q in primerange(2,3001)]
    rs=[]
    for r in primerange(7,3001):
        if r%3!=1: continue
        roots=[x for x in range(r) if (x*x+x+1)%r==0]
        e=n_order(3,r)
        sf=all(e%(d*d) for d in range(2,int(e**0.5)+1))
        rs.append((r,roots,e,(e%3==0) or not sf))
    c=0
    for p in range(lo,hi):
        if p%3!=2 or p<5: continue
        if any(p%q2==0 for q2 in sqs if q2<=p): continue
        ok=True
        for r,roots,e,bad in rs:
            if p%r in roots:
                if bad or p%e: ok=False;break
        if ok: c+=1
    return c
print(count(5,200000), count(10**10,10**10+200000))
