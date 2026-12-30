# independent check for MO 432432: z with |z^3+1| powerful, |z| <= Z, by direct trial-division factorization
import sys
Z = int(sys.argv[1])
def powerful(n):
    n = abs(n)
    if n == 0: return True   # z = -1 gives 0 (excluded upstream separately)
    d = 2
    while d * d <= n:
        if n % d == 0:
            v = 0
            while n % d == 0: n //= d; v += 1
            if v == 1: return False
        d += 1 if d == 2 else 2
    return n == 1
sols = [z for z in range(-Z, Z + 1) if powerful(z ** 3 + 1)]
print("z with z^3+1 powerful, |z| <=", Z, ":", sols)
