# Hardy-Ramanujan numbers (nonincreasing exponents on 2,3,5,...) up to LIM; find HCNs n and
# HR numbers m<n with s(m)=sigma(m)-m >= s(n).
import sys
LIM=10**int(sys.argv[1])
P=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251]
L=[]
def rec(i,n,sg,d,maxe):
    L.append((n,sg,d))
    p=P[i]; q=n; ps=1; pp=1
    for e in range(1,maxe+1):
        q*=p
        if q>LIM: break
        pp*=p; ps+=pp
        rec(i+1,q,sg*ps,d*(e+1),e)
rec(0,1,1,1,200)
L.sort()
print(len(L),file=sys.stderr)
best_d=0; best_s=-1; bestm=None; bad=0; hcn=0
for n,sg,d in L:
    s=sg-n
    if d>best_d:   # HCN are HR numbers, so HCN among HR = records of d in sorted HR list
        hcn+=1; best_d=d
        if s<=best_s:
            bad+=1; print("COUNTER n=",n,"s(n)=",s,"m=",bestm,"s(m)=",best_s)
    if s>best_s: best_s=s; bestm=n
print("HCN checked",hcn,"counterexamples",bad)
