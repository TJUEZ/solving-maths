from itertools import permutations
def ok(p,n):
    r=[];k=0
    for i in range(n): r.append(p[k:k+i+1]);k+=i+1
    return all(min(r[i+1][j],r[i+1][j+1])<r[i][j]<max(r[i+1][j],r[i+1][j+1]) for i in range(n-1) for j in range(i+1))
for n in (1,2,3): print(n,sum(ok(p,n) for p in permutations(range(1,n*(n+1)//2+1))))
