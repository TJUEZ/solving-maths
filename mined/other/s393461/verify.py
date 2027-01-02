n=63958700287529729226024480000; m=63842411741552402445613526400
def fac(x):
    f={};p=2
    while x>1 and p<1000:
        while x%p==0: f[p]=f.get(p,0)+1; x//=p
        p+=1
    assert x==1, x
    return f
def sig(f):
    r=1
    for p,e in f.items(): r*= (p**(e+1)-1)//(p-1)
    return r
def nd(f):
    r=1
    for e in f.values(): r*=e+1
    return r
for x in (n,m):
    f=fac(x); print(x, f, "d=",nd(f), "aliquot=",sig(f)-x)
print("m<n",m<n,"aliquot(m)>aliquot(n)", sig(fac(m))-m > sig(fac(n))-n)
