import sys
sys.path.insert(0,'.')
from phi import phi
from sympy import factorint
ha=[int(l.split()[1]) for l in open('b002093.txt') if l.strip() and not l.startswith('#')]
haset=set(ha); HAMAX=ha[-1]
def sigma_from_exps(ex):
    s=1
    for p,e in ex.items(): s*= (p**(e+1)-1)//(p-1)
    return s
def sigma(n):
    return sigma_from_exps(factorint(n))
res={}
for i in range(3):
    n=1
    while True:
        ex,near=phi(i,n)
        N=1
        for p,e in ex.items(): N*=p**e
        if N>HAMAX: print('i=%d stop at n=%d (N>%e)'%(i,n,HAMAX)); break
        isha = N in haset
        if not isha:
            sN=sigma_from_exps(ex)
            # witness: HA number h<N with sigma(h)>=sigma(N)
            w=None
            for h in ha:
                if h>=N: break
                if sigma(h)>=sN: w=h
            print('NOT HA: i=%d n=%d N=%d exps=%s near=%s witness=%s'%(i,n,N,ex,near,w))
        n+=1
