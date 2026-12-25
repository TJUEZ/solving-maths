# Davis-style search for fixed points of A067599: n = m*P, P prime > all primes of m.
# fixed point  <=>  P*(m-10) = C(m)*10^(L+1) + 1, L = #digits(P)
import sys
from sympy import factorint, isprime
M=int(sys.argv[1]); LMAX=int(sys.argv[2])
def enc(f):
    s=''.join(str(p)+str(e) for p,e in sorted(f.items()))
    return int(s)
def A(n):
    return enc(factorint(n)) if n>1 else 0
sols=[]
for m in range(11,M):
    f=factorint(m); C=enc(f); d=m-10
    if not (10*C < d+1 and d <= 100*C+1): continue
    mp=max(f)
    for L in range(1,LMAX+1):
        t=C*10**(L+1)+1
        if t%d: continue
        P=t//d
        if len(str(P))!=L or P<=mp: continue
        if isprime(P):
            n=m*P
            ok = A(n)==n
            print("SOL m=",m,f,"P=",P,"n=",n,"check",ok,flush=True)
            sols.append(n)
print("done",len(sols))
