# Read HIT lines, verify with conncount output (optional), dedupe up to isomorphism (networkx), print classes.
import sys, networkx as nx, subprocess
def parse(line):
    parts=line.split()
    n=int(parts[1].split('=')[1]); m=int(parts[2].split('=')[1])
    i=parts.index('edges:'); nums=list(map(int,parts[i+1:]))
    E=[(nums[2*k],nums[2*k+1]) for k in range(len(nums)//2)]
    assert len(E)==m
    return n,E
classes={}  # key (n,m,wlhash) -> list of graphs
out=[]
for line in sys.stdin:
    if not line.startswith('HIT'): continue
    n,E=parse(line)
    G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E)
    h=(n,len(E),nx.weisfeiler_lehman_graph_hash(G,iterations=4))
    lst=classes.setdefault(h,[])
    if any(nx.is_isomorphic(G,H) for H in lst): continue
    lst.append(G); out.append((n,E))
with open(sys.argv[1],'w') as f:
    for n,E in out:
        f.write('%d %d %s\n'%(n,len(E),' '.join('%d %d'%e for e in E)))
from collections import Counter
print(Counter(n for n,E in out))
