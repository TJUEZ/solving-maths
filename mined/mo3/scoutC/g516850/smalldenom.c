// Enumerate all labeled graphs on n vertices (n<=7); compute c(S) for all vertex subsets S (connected spanning subgraph counts of G[S]).
// Report (a) connected graphs with R = C/2^m of reduced denominator <= 2^D (with min degree >= 2), up to labeled duplicates (print canonical-ish key later)
// (b) 2-terminal networks (terminals 0,1) with a=C/2^m and b=B/2^m both of denominator <= 2^D, all vertices of degree>=1.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
int n, D; unsigned adj[8];
u64 c[256]; int e[256];
static int v2(u64 x){ if(!x) return 99; return __builtin_ctzll(x); }
int main(int argc,char**argv){
  n=atoi(argv[1]); D=atoi(argv[2]);
  int pairs[28][2], np=0; for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){pairs[np][0]=i;pairs[np][1]=j;np++;}
  unsigned N=1u<<n;
  for(u64 g=0; g<(1ULL<<np); g++){
    memset(adj,0,sizeof adj); int m=0;
    for(int k=0;k<np;k++) if(g>>k&1){adj[pairs[k][0]]|=1u<<pairs[k][1]; adj[pairs[k][1]]|=1u<<pairs[k][0]; m++;}
    int mindeg=99; for(int i=0;i<n;i++){int d=__builtin_popcount(adj[i]); if(d<mindeg) mindeg=d;}
    if(mindeg<1) continue;
    e[0]=0; for(unsigned S=1;S<N;S++){int v=__builtin_ctz(S); unsigned R=S&(S-1); e[S]=e[R]+__builtin_popcount(adj[v]&R);}
    c[0]=0;
    for(unsigned S=1;S<N;S++){
      int v=__builtin_ctz(S); unsigned vb=1u<<v, Sp=S&~vb; u64 sub=0;
      if(Sp){ for(unsigned T1=(Sp-1)&Sp;;T1=(T1-1)&Sp){ unsigned T=T1|vb; sub+=c[T]<<e[S&~T]; if(T1==0) break; } }
      c[S]=(1ULL<<e[S])-sub;
    }
    u64 C=c[N-1];
    // (a)
    if(mindeg>=2 && C>0 && m - v2(C) <= D){
      printf("G n=%d m=%d C=%llu den=2^%d edges:",n,m,C,m-v2(C));
      for(int k=0;k<np;k++) if(g>>k&1) printf(" %d%d",pairs[k][0],pairs[k][1]);
      printf("\n");
    }
    // (b) terminals 0,1 ; require 0,1 nonadjacent? allow both; require all internal vertices degree>=2
    int okint=1; for(int i=2;i<n;i++) if(__builtin_popcount(adj[i])<2) okint=0;
    if(okint){
      u64 B=0; unsigned rest=N-1;
      // T contains 0, not 1
      unsigned others=rest&~3u;
      for(unsigned X=others;;X=(X-1)&others){ unsigned T=X|1u, U=rest&~T; B+=c[T]*c[U]; if(X==0) break; }
      if(C>0 && B>0 && m - v2(C) <= D && m - v2(B) <= D){
        printf("K n=%d m=%d a=%llu/2^%d b=%llu/2^%d st=%d edges:",n,m,C,m,B,m,(adj[0]>>1)&1);
        for(int k=0;k<np;k++) if(g>>k&1) printf(" %d%d",pairs[k][0],pairs[k][1]);
        printf("\n");
      }
    }
  }
  return 0;
}
