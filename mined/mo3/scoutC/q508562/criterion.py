# Verify: for odd prime p>3 and prime q | W(p)=(2^p+1)/3, E(q) = ((2^(q-1)-1) mod q^2)/q is odd
# iff floor((floor(3W/q^2) - 3)/p) is odd.  Also check E(q) == (3*(W/q)*p^{-1}) mod q.
from sympy import factorint, primerange
bad=0; tot=0; oddcount=0
for p in primerange(5,140):
    W=(2**p+1)//3
    f=factorint(W, limit=None)
    for q,e in f.items():
        E=((pow(2,q-1,q*q)-1)%(q*q))//q
        A=(3*W)//(q*q)
        s=(A-3)//p
        pred_par = s%2
        alt=(3*(W//q)*pow(p,-1,q))%q
        tot+=1
        if E%2!=pred_par or E!=alt: bad+=1; print('MISMATCH',p,q,e,E,alt,A,s)
    anyodd=any(((((pow(2,q-1,q*q)-1)%(q*q))//q)%2==1) for q in f)
    big=max(f); 
    print(p, 'factors:',len(f), 'largest>sqrt(W):', big*big>W, 'some E odd:', anyodd)
print('checked',tot,'prime factors; mismatches',bad)
