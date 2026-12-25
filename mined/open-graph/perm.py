# For pattern length k: look for p s.t. sigma = p + long monotone run (inserted at a position/value gap) contains p and p^r,
# and every one-run extension tau of p with all k-patterns in T(sigma) u reverse contains p^r.
import sys, itertools
k=int(sys.argv[1])
def std(t):
    s=sorted(t); r={x:i for i,x in enumerate(s)}; return tuple(r[x] for x in t)
def ext(p,i,v,d,L):
    big=1000
    run=[ (v-0.5)+ (j+1)/(L+2)*0.9 -0.45 for j in range(L)]
    if d<0: run=run[::-1]
    return std(list(p[:i])+run+list(p[i:]))
def pats(p,i,v,d):
    s=ext(p,i,v,d,k); idx=range(len(s)); out=set()
    F=[j for j in idx if not(i<=j<i+k)]
    # choose subset of F and number of run elements (run elements interchangeable)
    for m in range(k+1):
        for A in itertools.combinations(F,k-m):
            c=sorted(list(A)+list(range(i,i+m))); out.add(std([s[j] for j in c]))
    return frozenset(out)
hits=0;cnt=0
for p in itertools.permutations(range(k)):
    if p==tuple(range(k)) or p==tuple(range(k))[::-1]: continue
    r=p[::-1]
    E=[((i,v,d),pats(p,i,v,d)) for i in range(k+1) for v in range(k+1) for d in(1,-1)]
    good=[P for _,P in E if r not in P]
    for key,P in E:
        if r in P:
            cnt+=1
            T=P|{q[::-1] for q in P}
            if not any(G<=T for G in good):
                hits+=1
                if hits<=10: print('HIT',p,key,len(T))
print(k,'hits',hits,'cases',cnt)
