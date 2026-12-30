# Build the Ulam spiral (1 at centre, 2 to the right, counter-clockwise as in the MO picture) and compare
# the central-cross and diagonal entries at distance k with the formulas used in t5_*.c.
def spiral(n):
    m=2*n+1; g=[[0]*m for _ in range(m)]; r=c=n; v=1; g[r][c]=1
    dirs=[(0,1),(-1,0),(0,-1),(1,0)]  # right, up, left, down
    step=1; d=0
    while v<m*m:
        for _ in range(2):
            dr,dc=dirs[d%4]
            for _ in range(step):
                if v>=m*m: break
                r+=dr; c+=dc; v+=1; g[r][c]=v
            d+=1
        step+=1
    return g
n=30; g=spiral(n); ok=True
print("5x5 check:", spiral(2))
for k in range(1,n+1):
    cross={g[n][n+k],g[n][n-k],g[n+k][n],g[n-k][n]}
    diag={g[n+k][n+k],g[n-k][n-k],g[n+k][n-k],g[n-k][n+k]}
    a=4*k*k
    if cross!={a-3*k+1,a-k+1,a+k+1,a+3*k+1} or diag!={a-2*k+1,a+1,a+2*k+1,a+4*k+1}: ok=False; print("mismatch at k",k)
print("formulas match spiral for k<=%d:"%n, ok)
isp=lambda x: x>1 and all(x%d for d in range(2,int(x**0.5)+1))
S=sum(v for k in range(1,19) for v in (4*k*k-3*k+1,4*k*k-k+1,4*k*k+k+1,4*k*k+3*k+1) if isp(v))
print("S(18) =",S)
