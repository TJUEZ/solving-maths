import sys
N=int(sys.argv[1]);P={0,1};Dn=set();Dp=set();x=1;ln=lp=low=1;H=[(1,0)]
def avail(x):
    return [s for s in range(ln,x) if s not in Dn and x-s not in P]
for k in range(2,N+1):
    while ln in Dn: ln+=1
    while lp in Dp: lp+=1
    while low in P: low+=1
    h=next((s for s in range(ln,x-low+1) if s not in Dn and x-s not in P),0)
    d=[t[1] for t in H[-2:]]
    if len(d)==2 and h and d[1]<0:
        a=avail(x); up=H[-2]; w=H[-3]
        print(f"k={k} 上一起点{w[0]} +{up[1]}→{up[0]} {d[1]}→{x} 可用{len(a)}个 s={a[:6]}..{a[-3:]} 落点={[x-s for s in a[:4]]} ln={ln} lp={lp} low={low} maxDn={max(Dn)} maxDp={max(Dp)}")
        x2=x-h; print("     第二步后",x2,"unused<=x2:",sum(1 for s in range(1,x2) if s not in Dn),"unvisited<x2:",sum(1 for z in range(1,x2) if z not in P), 'maxP',max(P))
    if h: Dn.add(h);x-=h;H.append((x,-h))
    else:
        h=lp
        while h in Dp or x+h in P:h+=1
        Dp.add(h);x+=h;H.append((x,h))
    P.add(x); H=H[-4:]
