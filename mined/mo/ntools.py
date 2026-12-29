import random,math
def isprime(n):
    if n<2:return False
    for p in(2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:return n==p
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in(2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in(1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True
def rho(n):
    if n%2==0:return 2
    while True:
        c=random.randrange(1,n);f=lambda x:(x*x+c)%n
        x=y=random.randrange(2,n);d=1
        while d==1:x=f(x);y=f(f(y));d=math.gcd(abs(x-y),n)
        if d!=n:return d
def factor(n,out=None):
    out={} if out is None else out
    for p in(2,3,5,7,11,13):
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
    if n==1:return out
    if isprime(n):out[n]=out.get(n,0)+1;return out
    d=rho(n);factor(d,out);factor(n//d,out);return out
def primes(N):
    s=bytearray([1])*(N+1);s[0]=s[1]=0
    for i in range(2,int(N**.5)+1):
        if s[i]:s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(N+1) if s[i]]
def det(M):
    n=len(M);M=[r[:] for r in M];sign=1;prev=1
    for k in range(n-1):
        if M[k][k]==0:
            for i in range(k+1,n):
                if M[i][k]:M[k],M[i]=M[i],M[k];sign=-sign;break
            else:return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                M[i][j]=(M[i][j]*M[k][k]-M[i][k]*M[k][j])//prev
        prev=M[k][k]
    return sign*M[n-1][n-1]
