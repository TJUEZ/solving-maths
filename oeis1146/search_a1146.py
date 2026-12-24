import sys
from multiprocessing import Pool
N=int(sys.argv[1]); P=64; CH=10**6
def work(s):
    out=[]
    for k in range(max(s,2), min(s+CH,N+1)):
        if k&1 or (k%4 and k%5): continue  # proved filters: k even; 5∤k ⇒ 4∣k
        if pow(2,k,k**4-1)==1: out.append(k)
    return out
if __name__=="__main__":
    with Pool(P) as p:
        res=sorted(x for r in p.imap_unordered(work, range(0,N+1,CH)) for x in r)
    print(N, res)
