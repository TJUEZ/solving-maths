# Compute Phi_i(n) exactly (exponents via high-precision floor(log_p(arg))), flag near-boundary cases.
import sys
from mpmath import mp, mpf, log, floor, power
from sympy import primerange, factorint, divisor_sigma
mp.dps=60
def arg(i,n,p):
    n=mpf(n); p=mpf(p)
    if i==0: return n/(power(p,1/p)-1)
    if i==1: return n/(power(p,1/(p-1))-1)
    return n*(p-1)/(p*(power(p,1/p)-1))
def phi(i,n):
    exps={}; near=[]
    for p in primerange(2,n+1):
        L=log(arg(i,n,p))/log(p)
        f=int(floor(L))
        if abs(L-round(float(L)))<1e-20: near.append((p,L))
        exps[p]=f-1
    return exps,near
if __name__=='__main__':
    nmax=int(sys.argv[1])
    for i in range(3):
        for n in range(1,nmax+1):
            ex,near=phi(i,n)
            N=1
            for p,e in ex.items(): N*=p**e
            print(i,n,N,' '.join('%d^%d'%(p,e) for p,e in ex.items() if e), 'NEAR' if near else '')
