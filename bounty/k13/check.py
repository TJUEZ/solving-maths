# Independent naive check: finite starts of the Kimberling-13 rule that reach three equal signs late.
import json,sys
def late(st,N):
    x=st['x'];V=set(st['V'])|{x};D=set(st['D']);U=set(st['U']);ln=lp=1;run=0;out=[]
    for k in range(1,N):
        while ln in D: ln+=1
        while lp in U: lp+=1
        f=next((s for s in range(ln,x) if s not in D and x-s not in V),0)
        if f: D.add(f);x-=f;run=run-1 if run<0 else -1
        else:
            h=lp
            while h in U or x+h in V:h+=1
            U.add(h);x+=h;run=run+1 if run>0 else 1
        V.add(x)
        if abs(run)>=3: out.append((k,run))
    return out
for l in open(sys.argv[1]):
    st=json.loads(l);r=late(st,st['N']);print('start x =',st['x'],'N =',st['N'],'triples (step, signed run):',r[-4:])
