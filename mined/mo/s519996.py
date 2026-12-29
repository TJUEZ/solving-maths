import time
N=3*10**6
spf=list(range(N+1))
for i in range(2,int(N**.5)+1):
    if spf[i]==i:
        for j in range(i*i,N+1,i):
            if spf[j]==j: spf[j]=i
def pp(a):
    r=[]
    while a>1:
        p=spf[a];q=1
        while a%p==0:a//=p;q*=p
        r.append(q)
    return r
def T(A):
    S=set(A);return [a for a in A if all(any(b!=a and b%q==0 for b in A) for q in pp(a))]
# quicker: for each prime power q of a, need another multiple of q in A
def T2(A):
    out=[]
    for a in A:
        ok=True
        for q in pp(a):
            lo=A[0]; f=(lo+q-1)//q*q; c=0
            while f<=A[-1]:
                if f!=a: c=1;break
                f+=q
            if not c: ok=False;break
        if ok: out.append(a)
    return out
def T3(A):
    S=set(A);out=[]
    for a in A:
        ok=True
        for q in pp(a):
            if not any(b!=a and b%q==0 for b in A): ok=False;break
        if ok: out.append(a)
    return out
t=time.time();p=2;bad=[]
for q in range(3,N+1):
    if spf[q]==q:
        A=list(range(p+1,q))
        if len(A)>1:
            B=T2(A)
            if len(B)>1 and T3(B): bad.append((p,q,B)); print('COUNTER',p,q,B,flush=True)
        p=q
    if time.time()-t>55: break
print('519996 checked primes up to',p,'bad',bad[:3])
