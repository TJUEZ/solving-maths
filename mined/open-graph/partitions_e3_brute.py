# 独立核对: 直接枚举分拆, 比较 d3(n) 与 o3(n)
from itertools import combinations
def parts(n,m=None):
    m=m or n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in parts(n-k,k): yield (k,)+r
out=[]
for n in range(1,43):
    O=set();D=set()
    for p in parts(n):
        odd=all(x%2 for x in p)
        if len(p)<3: D.add(()); O.add(()); continue
        # nodup 要求: 长度>=4 时各部分互异 (长度>=5 或 4 时重复部分必产生重复乘积)
        if not odd and len(p)>3 and len(set(p))<len(p): continue
        m=tuple(sorted(a*b*c for a,b,c in combinations(p,3)))
        if all(x%2 for x in m): O.add(m)
        if len(set(m))==len(m): D.add(m)
    out.append((n,len(D),len(O),len(D)<=len(O)))
print([x for x in out if not x[3]]); print(out[20:])
