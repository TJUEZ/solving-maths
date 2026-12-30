# For k >= 2: 6 k-subsets C_1..C_6 of a 2k-set such that every pair of points lies in a common C_j.
# Points get 3-subsets of {0..5}: G (6 sets, each element in 3) used once if k odd, H (4 sets, each element in 2) used (k-3)/2 or k/2 times.
# Then the complements of the C_j form 6 k-sets with no 2-point transversal.
from itertools import combinations
G=[{0,1,4},{2,3,4},{1,4,5},{0,2,5},{0,3,5},{1,2,3}]
H=[{0,1,2},{0,3,4},{1,3,5},{2,4,5}]
def design(k):
    pts=(G if k%2 else [])+H*((k-3)//2 if k%2 else k//2)
    assert len(pts)==2*k
    C=[{i for i,s in enumerate(pts) if j in s} for j in range(6)]
    return pts,C
for k in range(2,30):
    pts,C=design(k)
    assert all(len(c)==k for c in C),k
    W=set(range(2*k))
    comp=[W-c for c in C]
    # no transversal of size <= 2 inside W
    for u in W:
        for v in W:
            assert any(u not in e and v not in e for e in comp),(k,u,v)
    # pairwise intersecting complements
    pass
print("design ok for k=2..29")
