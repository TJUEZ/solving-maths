# numerically evaluate the two HasSum statements of upstream Mathoverflow/495096 exactly as written
from mpmath import mp, mpf, sqrt, pi
mp.dps = 80
def apery(n):
    from math import comb
    return sum(comb(n,k)**2*comb(n+k,k)**2 for k in range(n+1))
A=[apery(k) for k in range(200)]
def series(c1, s, c0, base):   # sum (c1*sqrt(s)*(2k+1) - c0) (-1)^k A_k / base^k
    tot=mpf(0)
    for k in range(200):
        tot += (c1*sqrt(s)*(2*k+1)-c0)*(-1)**k*A[k]/base**k
    return tot
v1=series(6,11,13, 199+60*sqrt(11)); t1=(10+3*sqrt(11))/pi
v2=series(38,3,49, 1351+780*sqrt(3)); t2=(26+15*sqrt(3))/pi
print("series1", mp.nstr(v1,40)); print("target1", mp.nstr(t1,40)); print("diff1", mp.nstr(v1-t1,5))
print("series2", mp.nstr(v2,40)); print("target2", mp.nstr(t2,40)); print("diff2", mp.nstr(v2-t2,5))
