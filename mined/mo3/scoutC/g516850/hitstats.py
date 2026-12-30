import sys
from collections import Counter
rows=[]
for line in sys.stdin:
    if not line.startswith('HIT'): continue
    p=line.split(); n=int(p[1][2:]); m=int(p[2][2:]); Rb=float(p[3][6:]); i=p.index("edges:"); nums=list(map(int,p[i+1:]))
    E=[(nums[2*k],nums[2*k+1]) for k in range(len(nums)//2)]
    d=sum(1 for e in E if e[1]==n-1)
    rows.append((n,m,d,m-d,(m-d)/((n-1)*(n-2)/2),Rb))
for n in sorted(set(r[0] for r in rows)):
    rs=[r for r in rows if r[0]==n]
    print('n=%d hits=%d m:%s d:%s basedens %.3f-%.3f Rbase %.3f-%.3f'%(n,len(rs),sorted(Counter(r[1] for r in rs).items()),sorted(Counter(r[2] for r in rs).items()),min(r[4] for r in rs),max(r[4] for r in rs),min(r[5] for r in rs),max(r[5] for r in rs)))
