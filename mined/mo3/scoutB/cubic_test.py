# test: for p == 2 (mod 3), if 3 is a cubic residue modulo every prime r | N = p^2+p+1, then p == 8 (mod 9)?
#       and if (for odd p) 3 is a QR mod every r | N then p == 3 (mod 4)?
from sympy import factorint
cub_ok = 0; cub_bad = 0; q_ok = 0; q_bad = 0; prime_cases = 0
for p in range(5, 40000, 3):   # p == 2 mod 3
    N = p*p + p + 1
    f = factorint(N)
    if all(pow(3, (r-1)//3, r) == 1 for r in f):
        if p % 9 == 8: cub_ok += 1
        else: cub_bad += 1; print("cubic counterexample", p, f)
    if p % 2 == 1 and all(pow(3, (r-1)//2, r) == 1 for r in f):
        if p % 4 == 3: q_ok += 1
        else: q_bad += 1; print("quadratic counterexample", p, f)
print("cubic: ok", cub_ok, "bad", cub_bad, " quadratic: ok", q_ok, "bad", q_bad)
