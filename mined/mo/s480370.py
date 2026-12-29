# strengthening of union-closed: exists A,B in F with A\B nonempty and |{C: A\B ⊆ C}| >= |F|/2
import random,time,itertools,sys
def closure(S):
    F=set(S)
    ch=True
    while ch:
        ch=False
        L=list(F)
        for a in L:
            for b in L:
                c=a|b
                if c not in F:F.add(c);ch=True
    return F
def ok(F):
    F=list(F);n=len(F)
    D={a&~b for a in F for b in F if a&~b}
    return any(2*sum(1 for C in F if d&C==d)>=n for d in D)
t=time.time();tried=0;bad=None
# exhaustive over generator sets on ground {0..3}: all families = closures; enumerate subsets of 16 sets is 65536
for mask in range(1,1<<16):
    S=[i for i in range(16) if mask>>i&1]
    F=closure(S)
    if len(F)>1 and not ok(F): bad=sorted(F);print('COUNTER4',bad,flush=True);break
print('ground 4 exhaustive done',time.time()-t,flush=True)
random.seed(1)
while time.time()-t<55 and not bad:
    n=random.randint(5,8);k=random.randint(2,7)
    S=[random.randrange(1,1<<n) for _ in range(k)]
    if random.random()<.5:S.append(0)
    F=closure(S);tried+=1
    if len(F)>1 and not ok(F): bad=sorted(F);print('COUNTER',n,bad,flush=True)
print('480370 random tried',tried,'bad',bad)
