# exists k: sum_{A∈F,k∉A} e_m(x|A) <= sum_{A∈F,k∈A} e_m(x|A\{k})
import random,time,itertools
def closure(S):
    F=set(S);ch=True
    while ch:
        ch=False;L=list(F)
        for a in L:
            for b in L:
                if a|b not in F:F.add(a|b);ch=True
    return F
def em(x,A,m):
    e=[1.0]+[0.0]*m
    for i,xi in enumerate(x):
        if A>>i&1:
            for j in range(m,0,-1):e[j]+=e[j-1]*xi
    return e[m]
def margin(F,x,m,n):
    best=-1e18
    for k in range(n):
        l=sum(em(x,A,m) for A in F if not A>>k&1)
        r=sum(em(x,A&~(1<<k),m) for A in F if A>>k&1)
        best=max(best,r-l)
    return best
random.seed(2);t=time.time();tried=0;worst=(1e9,None)
while time.time()-t<55:
    n=random.randint(2,6);m=random.randint(1,n-1)
    S=[random.randrange(0,1<<n) for _ in range(random.randint(1,6))]
    F=closure(S)
    if not any(F):continue
    x=[random.choice([0,0.1,1,1,3,10,random.random()*5]) for _ in range(n)]
    g=margin(F,x,m,n);tried+=1
    # local improvement of x to minimize margin
    for it in range(30):
        i=random.randrange(n);old=x[i];x[i]=max(0,x[i]*random.choice([0,0.5,2,1.3,0.7])+random.random()*0.1)
        g2=margin(F,x,m,n)
        if g2<g:g=g2
        else:x[i]=old
    if g<worst[0]:worst=(g,(n,m,sorted(F),x))
    if g<-1e-9:print('COUNTER',n,m,sorted(F),x,g,flush=True);break
print('514705 tried',tried,'min margin',worst[0],worst[1])
