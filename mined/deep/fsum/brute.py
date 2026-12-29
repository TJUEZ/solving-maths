# Independent brute force: all sums of distinct factorials from {0..N}, test e-th powers.
import sys, math
N = int(sys.argv[1]); E = [int(a) for a in sys.argv[2:]]
f = [math.factorial(i) for i in range(N + 1)]
def iroot(x, e):
    y = int(round(x ** (1.0 / e))) if x < 2**1000 else math.isqrt(x)
    while y ** e > x: y -= 1
    while (y + 1) ** e <= x: y += 1
    return y
out = set()
for mask in range(1, 1 << (N + 1)):
    s = sum(f[i] for i in range(N + 1) if mask >> i & 1)
    S = tuple(i for i in range(N + 1) if mask >> i & 1)
    for e in E:
        y = math.isqrt(s) if e == 2 else iroot(s, e)
        if y ** e == s: out.add((e, y, S))
for t in sorted(out, key=lambda t: (t[2][-1], t)): print(t)
