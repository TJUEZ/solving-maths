import time
J=lambda m:(pow(2,m-1,m*m)-1)%(m*m)
t=time.time();n=2;bad=[]
while time.time()-t<55:
    if not J(n*n+1)<J(n**4+1): bad.append(n);print('COUNTER',n,flush=True)
    n+=2
print('470571 checked even n<',n,'bad',bad[:5])
