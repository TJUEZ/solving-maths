# 301624: is there a prime p>3 such that 2^q-1 is a square mod p for every prime q?
# Since q mod d (d = ord_p 2) ranges over {r: gcd(r,d)=1} (Dirichlet) plus prime divisors of d,
# p is a counterexample iff legendre(2^r-1, p) != -1 for all such r.
import math, random, sys
def is_probable_prime(n):
    if n<2: return False
    for p in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if n%p==0: return n==p
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in [2,3,5,7,11,13,17,19,23,29,31,37,41]:
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def rho(n):
    if n%2==0: return 2
    while True:
        c=random.randrange(1,n); y=random.randrange(0,n); m=128; g=r=q=1
        while g==1:
            x=y
            for _ in range(r): y=(y*y+c)%n
            k=0
            while k<r and g==1:
                ys=y
                for _ in range(min(m,r-k)):
                    y=(y*y+c)%n; q=q*abs(x-y)%n
                g=math.gcd(q,n); k+=m
            r*=2
        if g==n:
            g=1
            while g==1:
                ys=(ys*ys+c)%n; g=math.gcd(abs(x-ys),n)
        if g!=n: return g
def factor(n,out):
    if n==1: return
    if is_probable_prime(n): out.append(n); return
    for p in range(2,10000):
        if n%p==0:
            out.append(p); factor(n//p,out); return
    g=rho(n); factor(g,out); factor(n//g,out)
def leg(a,p):
    a%=p
    if a==0: return 0
    return 1 if pow(a,(p-1)//2,p)==1 else -1
def primes_dividing(n):
    f=[]; factor(n,f); return sorted(set(f))
maxd=int(sys.argv[1]) if len(sys.argv)>1 else 64
cnt=0
for d in range(2,maxd+1):
    ps=primes_dividing(2**d-1)
    for p in ps:
        if p<=3: continue
        # ord_p(2) == d ?
        if any(pow(2,e,p)==1 for e in range(1,d) if d%e==0): continue
        cnt+=1
        R=[r for r in range(1,d) if math.gcd(r,d)==1]+[q for q in primes_dividing(d) if q<d]
        vals=[leg(pow(2,r,p)-1,p) for r in R]
        if -1 not in vals:
            print("COUNTEREXAMPLE candidate p=%d d=%d"%(p,d)); sys.stdout.flush()
        else:
            # record the smallest working prime q
            pass
print("checked primes with ord_p(2)=d for d<=%d: %d"%(maxd,cnt))
