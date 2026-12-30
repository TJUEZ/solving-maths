# R(K_{a,b}) = 1/2 ?  C(K_{a,b}) = sum over set partitions sigma of [a]: mu(sigma,1) * (sum_B (2^|B|-1))^b
# Also complete split graph K_a v \bar K_b: extra factor 2^{e_in_blocks} ... (clique edges inside blocks free, cross edges absent)
from math import comb, factorial
from fractions import Fraction
from collections import Counter
def int_partitions(n, maxp=None):
    if maxp is None: maxp=n
    if n==0: yield []; return
    for k in range(min(n,maxp),0,-1):
        for rest in int_partitions(n-k,k): yield [k]+rest
def num_set_partitions(lam):
    n=sum(lam); c=factorial(n)
    for x in lam: c//=factorial(x)
    for v in Counter(lam).values(): c//=factorial(v)
    return c
def check(amax,bmax):
    for a in range(1,amax+1):
        types=[]
        for lam in int_partitions(a):
            l=len(lam); mu=(-1)**(l-1)*factorial(l-1)
            K=sum(2**x-1 for x in lam)
            inblock=sum(comb(x,2) for x in lam)
            types.append((num_set_partitions(lam)*mu,K,inblock))
        ca=comb(a,2)
        for b in range(1,bmax+1):
            C=sum(c*K**b for c,K,_ in types)              # K_{a,b}
            m=a*b
            if 2*C==2**m: print('K_{%d,%d} HALF'%(a,b))
            # complete split graph: clique on a-side: count = sum mu * 2^{inblock} * K^b ; m = ca + a*b
            Cs=sum(c*(2**ib)*K**b for c,K,ib in types)
            if 2*Cs==2**(ca+m): print('K_%d v co-K_%d HALF'%(a,b))
check(14,3000)
print('done')
