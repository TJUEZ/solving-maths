from fractions import Fraction
import itertools
def conn_count(n, E):
    adj=[0]*n
    for u,v in E: adj[u]|=1<<v; adj[v]|=1<<u
    N=1<<n; e=[0]*N
    for S in range(1,N):
        v=(S&-S).bit_length()-1; R=S&(S-1); e[S]=e[R]+bin(adj[v]&R).count('1')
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
def R(n,E): return Fraction(conn_count(n,E),2**len(E))
def fan(k): return k+1,[(0,i) for i in range(1,k+1)]+[(i,i+1) for i in range(1,k)]
def wheel(k): return k+1,[(0,i) for i in range(1,k+1)]+[(i,i%k+1) for i in range(1,k+1)]
def ladder(k): # P2 x Pk
    E=[(i,i+k) for i in range(k)]+[(i,i+1) for i in range(k-1)]+[(i+k,i+k+1) for i in range(k-1)]
    return 2*k,E
def prism(k):
    n,E=ladder(k); return n,E+[(0,k-1),(k,2*k-1)]
def k2k(k): return k+2,[(0,i) for i in range(2,k+2)]+[(1,i) for i in range(2,k+2)]
def k2ke(k): n,E=k2k(k); return n,E+[(0,1)]
def dfan(k): # two hubs adjacent to path of k
    return k+2,[(0,i) for i in range(2,k+2)]+[(1,i) for i in range(2,k+2)]+[(i,i+1) for i in range(2,k+1)]
def dfane(k): n,E=dfan(k); return n,E+[(0,1)]
def trichain(k): # triangles 0-1-2, 2-3-4? strip of triangles = path squared P_k^2
    return k,[(i,i+1) for i in range(k-1)]+[(i,i+2) for i in range(k-2)]
def cyc2(k): # C_k^2
    return k,[(i,(i+1)%k) for i in range(k)]+[(i,(i+2)%k) for i in range(k)]
fams={'fan':fan,'wheel':wheel,'ladder':ladder,'prism':prism,'K2k':k2k,'K2k+e':k2ke,'dfan':dfan,'dfan+e':dfane,'P_k^2':trichain,'C_k^2':cyc2}
for name,f in fams.items():
    out=[]
    for k in range(2,13):
        n,E=f(k)
        if n>16: break
        E=list({tuple(sorted(x)) for x in E})
        r=R(n,E); out.append('%d:%s'%(k, ('%d/2^%d'%(r.numerator, r.denominator.bit_length()-1))))
    print(name, ' '.join(out))
