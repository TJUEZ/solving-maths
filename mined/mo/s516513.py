import time
N=3*10**6
sd=[0]*(N+1)
for d in range(1,N//2+1):
    for m in range(2*d,N+1,d): sd[m]+=d
ab=[sd[m]>m for m in range(N+1)]
# primitive: no proper divisor abundant; mark multiples of abundant
nonprim=[False]*(N+1)
for a in range(1,N+1):
    if ab[a]:
        for m in range(2*a,N+1,a): nonprim[m]=True
t=time.time();cnt=0;bad=[]
for n in range(1,N+1,2):
    if ab[n] and not nonprim[n]:
        cnt+=1
        ds=[d for d in range(1,int(n**.5)+1) if n%d==0];ds=sorted(set(ds+[n//d for d in ds]))
        tgt=(n+1)//2; bits=1; mask=(1<<(tgt+1))-1
        for d in ds:
            if d<=tgt: bits=(bits|(bits<<d))&mask
        if not bits>>tgt&1: bad.append(n);print('COUNTER',n,flush=True)
print('516513 odd primitive abundant up to',N,'count',cnt,'bad',bad[:5])
