# Coefficients c_i of A_n = n(1 + sum c_i / log^i n) from x = n + li(x), li(x) ~ x sum_{j>=1} (j-1)!/log^j x
from fractions import Fraction as F
from math import factorial
K=10  # truncation order in t = 1/log n
def mul(a,b):
    r=[F(0)]*(K+1)
    for i,x in enumerate(a):
        if x==0: continue
        for j,y in enumerate(b):
            if i+j>K: break
            r[i+j]+=x*y
    return r
def add(a,b): return [x+y for x,y in zip(a,b)]
def scal(c,a): return [c*x for x in a]
def log1p(u):  # u has zero constant term
    r=[F(0)]*(K+1); p=[F(1)]+[F(0)]*K
    for k in range(1,K+1):
        p=mul(p,u); r=add(r,scal(F((-1)**(k+1),k),p))
    return r
def powneg(d,j):  # (1 + d)^(-j), d has zero const term
    r=[F(0)]*(K+1); p=[F(1)]+[F(0)]*K
    for k in range(0,K+1):
        # binom(-j,k)
        b=F(1)
        for i in range(k): b*=F(-j-i, i+1)
        r=add(r,scal(b,p)); p=mul(p,d)
    return r
t=[F(0),F(1)]+[F(0)]*(K-1)
u=[F(0)]*(K+1)
for it in range(K+2):
    delta=log1p(u)               # log(1+u), as series in t
    dt=mul(delta,t)              # delta * t  (since 1/(L+delta) = t/(1+delta t))
    S=[F(0)]*(K+1)
    tj=[F(1)]+[F(0)]*K
    for j in range(1,K+1):
        tj=mul(tj,t)
        S=add(S,scal(F(factorial(j-1)),mul(tj,powneg(dt,j))))
    one_plus_u=add([F(1)]+[F(0)]*K,u)
    u=mul(one_plus_u,S)
print([str(x) for x in u[1:]])
