"""Numerical check, without Lean, of the bounds in Erdos256Atkinson.lean (grid search on the circle)."""
import numpy as np
from math import log, sqrt
for n in [3, 4, 6, 10, 17, 30, 55, 100, 210, 500, 1000, 3000]:
    m = 0
    while (m+1)*(m+2)//2 <= n: m += 1
    r = n - m*(m+1)//2
    assert 0 <= r <= m
    G = 200*m + 1001
    t = np.linspace(0, np.pi, G+1)[1:]; z = np.exp(1j*t)
    L = np.zeros(G); fej = np.zeros(G); damp = np.zeros(G); rho = m/(m+1)
    with np.errstate(divide='ignore'):
        for j in range(1, m+1):
            w = z**j
            L += (m+1-j)*np.log(abs(1-w)); fej += (m+1-j)*w.real; damp += (m+1-j)*np.log(abs(1-rho*w))
        L += r*np.log(abs(1-z))
    b = 2*m + (m+1)/2*log(m+1)
    assert fej.min() >= -(m+1)/2 - 1e-6
    assert damp.max() <= (m+1)/2*log(m+1) + 1e-6
    assert L.max() <= b <= 5*sqrt(n)*log(n)
    print(f"n={n:5d} m={m:3d} r={r:3d} log sup={L.max():8.3f}  bound={b:8.3f}  5 sqrt(n) log n={5*sqrt(n)*log(n):8.3f}")
print("ok")
