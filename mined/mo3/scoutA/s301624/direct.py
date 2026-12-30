import sys
N=int(sys.argv[1])
sieve=bytearray([1])*(N+1); sieve[0]=sieve[1]=0
for i in range(2,int(N**0.5)+1):
    if sieve[i]: sieve[i*i::i]=bytearray(len(sieve[i*i::i]))
primes=[i for i in range(N+1) if sieve[i]]
best=(0,0)
for p in primes:
    if p<=3: continue
    h=(p-1)//2
    for q in primes:
        m=(pow(2,q,p)-1)%p
        if m and pow(m,h,p)==p-1:
            if q>best[0]: best=(q,p); print("new max smallest q:",q,"at p=",p); sys.stdout.flush()
            break
        if q>p*2+100: print("NO q found up to",q,"for p",p); break
print("done up to",N,"max smallest q",best)
