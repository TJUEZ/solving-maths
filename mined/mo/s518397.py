import time
from ntools import primes,det
P=primes(400000);t=time.time();n=3;bad=[]
while time.time()-t<55:
    off=sum(range(2,n))
    if off+n>len(P):break
    b=P[off:off+n]
    d=det([[1 if pow(2,b[i]-1,b[j])==1 else 0 for j in range(n)] for i in range(n)])
    if d!=1: bad.append((n,d)); print('COUNTER',n,d,b[:3],flush=True)
    n+=1
print('518397 checked n<',n,'bad',bad[:5])
