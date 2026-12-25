import sys, math
from sympy import isprime, n_order
from sympy.ntheory import discrete_log
M=int(sys.argv[1]); LMAX=int(sys.argv[2])
spf=list(range(M+1))
for i in range(2,int(M**0.5)+1):
    if spf[i]==i:
        for j in range(i*i,M+1,i):
            if spf[j]==j: spf[j]=i
def fac(n):
    f={}
    while n>1:
        p=spf[n]; f[p]=f.get(p,0)+1; n//=p
    return f
def enc(f): return int(''.join(str(p)+str(e) for p,e in sorted(f.items())))
cnt=0;cand=0;S=[]
for m in range(11,M+1):
    d=m-10
    if d%2==0 or d%5==0: continue
    f=fac(m); C=enc(f)
    if not (10*C < d+1 and d <= 100*C+1): continue
    cnt+=1
    if math.gcd(C,d)!=1: continue
    # need 10^(L+1) == -C^{-1} mod d
    target=(-pow(C,-1,d))%d
    if d==1: continue
    try:
        k=discrete_log(d,target,10)
    except ValueError:
        continue
    o=n_order(10,d); S.append((m,o,k))
    cand+=1
    mp=max(f)
    L=k-1
    while L<1: L+=o
    tries=0
    while L<=LMAX:
        t=C*10**(L+1)+1
        assert t%d==0
        P=t//d
        if len(str(P))==L and P>mp and isprime(P):
            print("SOL",m,f,"L=",L,"P=",P,"n=",m*P,flush=True)
        L+=o
print("filter",cnt,"dlog-ok",cand)
print("sum1/o",sum(1/o for _,o,_ in S)); print(sorted(S,key=lambda x:x[1])[:15])
