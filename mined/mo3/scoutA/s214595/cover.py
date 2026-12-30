import sys, itertools, math
# read hits: q e P H k:c ...
prims=[(7,1,2,[(3,0)])]  # 7 | 10^(2^r)+3 for even r>=2 (e=1 for q=7, class r=0 mod 2)
for line in open(sys.argv[1]):
    t=line.split()
    if len(t)<4 or t[3]!='H': continue
    q,e,P=int(t[0]),int(t[1]),int(t[2])
    hs=[(int(x.split(':')[0]),int(x.split(':')[1])) for x in t[4:]]
    prims.append((q,e,P,hs))
byP={}
for q,e,P,hs in prims:
    byP.setdefault(P,[]).append((q,e,hs))
Ps=sorted(byP)
def coverage(L):
    cov=bytearray(L)
    used=[]
    for P in Ps:
        if L%P: continue
        for q,e,hs in byP[P]:
            for k,c in hs:
                for x in range(c%P,L,P): cov[x]=1
            used.append(q)
    return L-sum(cov), used
# candidate L: smooth numbers multiple of 6
cands=set()
for a in range(1,8):
  for b in range(1,5):
    for c in range(0,3):
      for d in range(0,3):
        for e in range(0,2):
          for f in range(0,2):
            for g in range(0,2):
              L=2**a*3**b*5**c*7**d*11**e*13**f*17**g
              if L<=3_000_000: cands.add(L)
res=[]
for L in sorted(cands):
    unc,used=coverage(L)
    res.append((unc/L,unc,L,len(used)))
res.sort()
for r in res[:25]: print("uncovered frac %.5f  count %d  L=%d  nprimes=%d"%r)
