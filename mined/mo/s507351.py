# A(n)=sigma2(|n-sigma2(n)|); conjecture: if A-1=k^2 then k prime
import sys,time
from ntools import factor as factorint,isprime
from math import isqrt
def s2(m):
    r=1
    for p,e in factorint(m).items(): r*=(p**(2*e+2)-1)//(p*p-1)
    return r
t=time.time();n=2;bad=[];hits=0
while time.time()-t<55:
    m=abs(n-s2(n))
    if m:
        A=s2(m);k=isqrt(A-1)
        if k*k==A-1:
            hits+=1
            if not isprime(k): bad.append((n,k)); print('COUNTER',n,k,flush=True)
    n+=1
print('507351 checked n<',n,'square hits',hits,'counter',bad[:5])
