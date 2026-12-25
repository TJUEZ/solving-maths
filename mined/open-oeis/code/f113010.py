# n = L^s, L = #digits(n), s = digitsum(n). For each L, try s with L^s having L digits.
import sys, math
sys.set_int_max_str_digits(10**7)
LMAX=int(sys.argv[1]); hits=[]
for L in range(1,LMAX+1):
    if L==1:
        cands=[1]  # 1^s=1
        for s in range(0,10):
            n=1**s
            if len(str(n))==1 and sum(map(int,str(n)))==s: hits.append(n)
        continue
    lo=math.ceil((L-1)/math.log10(L))-1; hi=int(L/math.log10(L))+1
    for s in range(max(lo,1),hi+1):
        if s>9*L: break
        n=L**s; t=str(n)
        if len(t)==L and sum(map(int,t))==s: hits.append(n); print("HIT",L,s,n,flush=True)
print("L<=",LMAX,"hits",sorted(set(hits)))
