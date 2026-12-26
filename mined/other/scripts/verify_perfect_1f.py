# independent check of the two colourings: proper, m-1 colours, any two classes form one cycle of length m
from itertools import combinations
def ok(V,f):
    m=len(V); mate={}
    for u,v in combinations(V,2):
        assert f(u,v)==f(v,u)
        for a,b in((u,v),(v,u)):
            d=mate.setdefault(f(u,v),{}); assert a not in d; d[a]=b
    assert len(mate)==m-1 and all(len(d)==m for d in mate.values())
    for c,d in combinations(mate,2):
        x=V[0];n=0
        while True:
            x=mate[d][mate[c][x]];n+=2
            if x==V[0]:break
        assert n==m,(c,d,n)
    return m
for p in(3,5,7,11,13,17,19,23):
    I='inf'
    k=lambda u,v:(2*(v if u==I else u))%p if I in(u,v) else (u+v)%p
    def a(u,v):
        if u[1]==v[1] or u[0]==v[0]: return('s',(u[0]+v[0])%p)
        return('d',((u[0]-v[0]) if u[1] else (v[0]-u[0]))%p)
    print(p,ok([I,*range(p)],k),ok([(x,b) for x in range(p) for b in(0,1)],a))
