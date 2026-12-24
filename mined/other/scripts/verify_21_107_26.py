import itertools,math
from fractions import Fraction as F
def info(n,E):
    A=[[0]*n for _ in range(n)]
    for a,b in E:A[a][b]=A[b][a]=1
    D=[]
    for s in range(n):
        d={s:0};q=[s]
        for u in q:
            for w in range(n):
                if A[u][w] and w not in d:d[w]=d[u]+1;q.append(w)
        assert len(d)==n;D.append([d[i] for i in range(n)])
    ec=[max(r) for r in D];B=[v for v in range(n) if ec[v]==max(ec)]
    pos=[D[b][v] for b in B for v in range(n) if D[b][v]>0]
    avg=F(sum(pos),len(pos))
    def bip(s):
        c={}
        for r in s:
            if r in c: continue
            c[r]=0;q=[r]
            for u in q:
                for w in s:
                    if A[u][w]:
                        if w not in c:c[w]=1-c[u];q.append(w)
                        elif c[w]==c[u]:return False
        return True
    b=max(k for k in range(n+1) for s in itertools.combinations(range(n),k) if bip(s))
    al=max(k for k in range(n+1) for s in itertools.combinations(range(n),k) if all(not A[x][y] for x in s for y in s))
    de=[sum(1 for x in r if x%2==0) for r in D]
    tri=[t for t in itertools.combinations(range(n),3) if A[t[0]][t[1]] and A[t[1]][t[2]] and A[t[0]][t[2]]]
    print("b",b,"alpha",al,"ecc",ec,"B",B,"avg",avg,len(pos),"distEven",de,"tri",tri)
    for r in D: print(r)
    return b,al,avg,max(de)
b,al,avg,_=info(10,[(0,4),(0,7),(0,9),(1,5),(1,8),(2,6),(2,8),(3,7),(4,7),(4,9),(5,8),(6,9),(7,9)])
print("21: ",math.ceil(2*avg),"<=",b)
b,al,avg,de=info(10,[(0,6),(1,6),(2,7),(2,8),(2,9),(3,7),(3,8),(3,9),(4,7),(4,8),(4,9),(5,9),(6,7),(6,8),(6,9)])
print("107:",al,"<=",de,"*",math.ceil(avg/2))
n=163
adj=lambda a,b: a!=b and ((a<82)==(b<82) or (lambda i,j:j<i)(min(a,b),max(a,b)-82))
deg=[sum(adj(a,b) for b in range(n)) for a in range(n)]
print("26: dd",len(set(deg)),"ceil",math.ceil(1+len(set(deg))**.25),"symmetric",all(adj(a,b)==adj(b,a) for a in range(n) for b in range(n)),"connected via 1-82",adj(1,82), "b<=4 by cliques")
