import sys, networkx as nx
from fractions import Fraction
from itertools import combinations
def conn_count(G):
    # exact via subset DP on vertices (n<=14)
    nodes=list(G.nodes()); n=len(nodes); idx={v:i for i,v in enumerate(nodes)}
    adj=[0]*n
    for u,v in G.edges(): adj[idx[u]]|=1<<idx[v]; adj[idx[v]]|=1<<idx[u]
    N=1<<n; e=[0]*N
    for S in range(1,N):
        v=(S&-S).bit_length()-1; R=S&(S-1); e[S]=e[R]+bin(adj[v]&R).count('1')
    c={}
    for S in range(1,N,2):
        tot=1<<e[S]; sub=0; Sp=S^1; T1=Sp
        # strict subsets T of S containing 0
        T1=(Sp-1)&Sp if Sp else None
        if Sp:
            while True:
                T=T1|1; sub+=c[T]<<e[S&~T]
                if T1==0: break
                T1=(T1-1)&Sp
        c[S]=tot-sub
    return c[N-1]
def R(G): return Fraction(conn_count(G),2**G.number_of_edges())
gs=[]
for line in open(sys.argv[1]):
    a=list(map(int,line.split())); n,m=a[0],a[1]; E=[(a[2+2*i],a[3+2*i]) for i in range(m)]
    G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E); gs.append(G)
for G in gs:
    n=G.number_of_nodes(); m=G.number_of_edges()
    degs=sorted((d for _,d in G.degree()),reverse=True)
    planar=nx.check_planarity(G)[0]
    kappa=nx.node_connectivity(G); lam=nx.edge_connectivity(G)
    sub=[]
    for v in G.nodes():
        H=G.copy(); H.remove_node(v)
        r=R(H); sub.append(str(r) if r.denominator<=2**6 else '%.3f'%float(r))
    print('n=%d m=%d R=%s degs=%s planar=%s kappa=%d lambda=%d'%(n,m,R(G),degs,planar,kappa,lam))
    print('   E=',sorted(G.edges()))
    print('   R(G-v)=',sub)
