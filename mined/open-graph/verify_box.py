# independent full check: all factorizations a<=b<=c of n, no ratio restriction
import sys
def fac(n):
    r={};p=2
    while p*p<=n:
        while n%p==0:r[p]=r.get(p,0)+1;n//=p
        p+=1
    if n>1:r[n]=r.get(n,0)+1
    return r
def divs(n):
    d=[1]
    for p,e in fac(n).items(): d=[x*p**i for x in d for i in range(e+1)]
    return sorted(d)
for n in map(int,sys.argv[1:]):
    D=divs(n);L=[]
    for a in D:
        if a**3>n:break
        m=n//a
        for b in D:
            if b*b>m:break
            if b>=a and m%b==0:
                c=m//b;L.append((a*b+b*c+c*a,a,b,c))
    L.sort();print(n,fac(n),len(D),len(L),L[:5])
