# Lean-independent check of the lower-bound graph for prime q, and the numeric elimination leaving q=5
import itertools,math
for q in (2,3,5,7,11):
    pts=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
    N=[{j for j,y in enumerate(pts) if j!=i and sum(u*v for u,v in zip(x,y))%q==0} for i,x in enumerate(pts)]
    assert len(pts)==q*q+q+1 and min(map(len,N))==q and all(len(a&b)<=1 for a,b in itertools.combinations(N,2))
def sq(a,b): # a/b a square
    return a%b==0 and math.isqrt(a//b)**2==a//b
print('graphs ok; surviving q<10^5:',[q for q in range(2,10**5) if (sq((q*q+q+2)**2,4*(q+1)) if q%2==0 else sq((q+1)**2,q-1))])
