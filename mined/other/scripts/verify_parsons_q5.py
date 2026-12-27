import itertools
def test(adj):
    V=range(16);E=[(i,j) for i in V for j in V if i<j and adj(i,j)];ix={e:k for k,e in enumerate(E)}
    f=lambda a,b:1<<ix[min(a,b),max(a,b)]
    piv={}
    for i,j in itertools.combinations(V,2):
        c=[k for k in V if k not in(i,j) and adj(i,k) and adj(j,k)]
        assert len(c)==2
        r=1<<len(E)
        for k in c:r^=f(i,k)^f(j,k)
        while r:
            h=(r&((1<<len(E))-1)).bit_length()
            if h==0:return 'no signing'
            if h in piv:r^=piv[h]
            else:piv[h]=r;break
    return 'signing exists'
D={(1,0),(3,0),(0,1),(0,3),(1,1),(3,3)}
print('shrikhande',test(lambda i,j:((i//4-j//4)%4,(i-j)%4) in D))
print('rook',test(lambda i,j:i!=j and (i//4==j//4 or i%4==j%4)))
