"""Families of regular states, and a backward search for starts that are literally an array a over b (b distinct).
A page {i: c_i} is such an array iff its size is even and at most 2*(number of distinct entries)."""
import sys,time
from itertools import permutations
from collections import Counter
def fwd(c):
    d={i:c[i]+1 for i in c}
    for v in c.values(): d[v]=d.get(v,0)+1
    return d
def family(p,r,perm):
    # S = {1,3,..,2p+1} + {2p+2,...,2p+2r}; r evens; youngest even M has level 1, then 3,..,2p+1,2p+2,2p+4,...
    M=2*p+2*r; lev=[2*a+1 for a in range(p+1)]+[2*a for a in range(p+1,p+r+3)]
    c={M-2*a:lev[a] for a in range(r)}
    for k in range(p+1): c[2*k+1]=M+2-2*perm[k]
    return c
def pre(C):
    """all states c with fwd(c)==C"""
    keys=sorted(C); out=[]
    # h_i = number of j with c_j = i
    def rec(k,hits,S,vals):
        if k<0:
            if sum(hits.values())==len(S) and Counter(vals)==Counter({i:h for i,h in hits.items() if h}): out.append(dict(zip(S,vals)))
            return
        i=keys[k]; 
        hits[i]=C[i]; rec(k-1,hits,S,vals)            # i was new
        for h in range(0,min(C[i]-2,len(keys))+1):
            v=C[i]-1-h
            if v not in C: continue
            hits[i]=h; rec(k-1,hits,S+[i],vals+[v])
        del hits[i]
    rec(len(keys)-1,{},[],[])
    return out
if __name__=="__main__":
    t0=time.time(); ok=0
    for p in range(4):
        for r in range(1,9):
            for perm in permutations(range(p+1)):
                c=family(p,r,perm); d=fwd(c)
                if d==family(p,r+1,perm): ok+=1
                elif r>p: print("not regular",p,r,perm)
    print("regular steps",ok)
    seen=set(); lit=0
    for p in range(4):
        for r in range(1,p+3):
            for perm in permutations(range(p+1)):
                st=[family(p,r,perm)]
                while st and time.time()-t0<80:
                    c=st.pop(); key=tuple(sorted(c.items()))
                    if key in seen or min(c.values())<1: continue
                    seen.add(key); s=sum(c.values())
                    if s%2==0 and s<=2*len(c): lit+=1; print("LITERAL",p,c)
                    if len(c)<=8: st+=pre(c)
    print("states",len(seen),"literal",lit,"time",round(time.time()-t0))
    print("roots p=0,1:",[k for k in sorted(seen,key=lambda k:sum(v for _,v in k))[:12]])
