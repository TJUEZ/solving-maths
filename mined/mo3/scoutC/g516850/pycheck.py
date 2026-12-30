import sys
sys.setrecursionlimit(10000)
def conn_count(n, E):
    adj=[0]*n
    for u,v in E: adj[u]|=1<<v; adj[v]|=1<<u
    N=1<<n; e=[0]*N
    for S in range(1,N):
        v=(S&-S).bit_length()-1; R=S&(S-1); e[S]=e[R]+bin(adj[v]&R).count("1")
    c=[0]*N
    for S in range(1,N,2):
        tot=1<<e[S]; sub=0; Sp=S^1
        if Sp:
            T1=(Sp-1)&Sp
            while True:
                T=T1|1; sub+=c[T]<<e[S&~T]
                if T1==0: break
                T1=(T1-1)&Sp
        c[S]=tot-sub
    return c[N-1]
ok=0; bad=0
for line in open(sys.argv[1]):
    a=list(map(int,line.split())); n,m=a[0],a[1]
    if n<int(sys.argv[2]): continue
    E=[(a[2+2*i],a[3+2*i]) for i in range(m)]
    C=conn_count(n,E)
    if 2*C==2**m: ok+=1
    else: bad+=1; print("BAD",line)
print("python check n>=%s: ok=%d bad=%d"%(sys.argv[2],ok,bad))
