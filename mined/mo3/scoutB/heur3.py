# empirical density of p (p == 2 mod 3, squarefree) with N = p^2+p+1 prime, near several heights
from sympy import isprime
from sympy.ntheory import factorint
import math
def sqf(n):
    for q in range(2, 1000):
        if n % (q*q) == 0: return False
    return True
for P in [10**4, 10**6, 10**8, 10**10, 10**11]:
    cnt = 0; tot = 0; L = 200000
    for p in range(P, P+L):
        if p % 3 != 2 or not sqf(p): continue
        tot += 1
        if isprime(p*p+p+1): cnt += 1
    dens = cnt / L                      # N-prime p per unit length
    # expected hits in [P, 10P] ~ integral of dens(p)/(p+1) ~ dens * ln(10) (dens ~ 1/log p varies slowly)
    print(P, "candidates", tot, "Nprime", cnt, "density/unit", dens, "E[P,10P] approx", dens*math.log(10))
