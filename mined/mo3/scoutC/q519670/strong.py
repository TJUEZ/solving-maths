# For n>=4: find prime t in (p_n, p_{n+1}^2) with P_n - t = q*r, q,r primes (> p_n automatically, since coprime to P_n).
import sys, time
from sympy import prime, primerange, isprime, primorial, factorint
from sympy.ntheory import pollard_rho
from sympy.ntheory.ecm import ecm
def semiprime_split(N, tlimit=5.0):
    # return (q,r) if N=q*r with q,r prime, None if definitely not, 'unknown' if gave up
    if isprime(N): return None
    # find a factor
    f=None
    for B in (10**4,10**5,10**6):
        try:
            fs=ecm(N, B1=B, B2=100*B, max_curve=50)
        except Exception:
            fs=None
        if fs:
            f=min(fs)
            break
    if f is None: return 'unknown'
    q=f; r=N//q
    if q*r==N and isprime(q) and isprime(r): return (q,r)
    return None
nmax=int(sys.argv[1])
for n in range(4,nmax+1):
    pn=prime(n); pn1=prime(n+1); P=primorial(n)  # primorial(n) = product of first n primes
    found=None; unknown=0; tried=0; t0=time.time()
    for t in primerange(pn+1, pn1*pn1):
        N=P-t
        if N<=1: break
        tried+=1
        res=semiprime_split(N)
        if res=='unknown': unknown+=1; continue
        if res: found=(t,res); break
    print(n, pn, 'P_n digits',len(str(P)), 'found' if found else 'NONE', found if found else '', 'tried',tried,'unknown',unknown, '%.1fs'%(time.time()-t0)); sys.stdout.flush()
