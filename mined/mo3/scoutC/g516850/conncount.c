// Exact count of connected spanning subgraphs C(G) of a simple graph, n <= 24, m <= 127.
// Input (stdin): lines "n m u1 v1 u2 v2 ..." (0-based vertices). Output: n m C 2^(m-1) flag
// DP: for S containing vertex 0: c(S) = 2^{e(S)} - sum_{0 in T strict subset S} c(T) 2^{e(S\T)}
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static void pr128(u128 x, char *buf){ char t[64]; int i=0; if(x==0){strcpy(buf,"0");return;} while(x){t[i++]='0'+(int)(x%10); x/=10;} int j=0; while(i) buf[j++]=t[--i]; buf[j]=0; }
int main(void){
  int n,m;
  while(scanf("%d %d",&n,&m)==2){
    unsigned adj[32]; memset(adj,0,sizeof adj);
    for(int i=0;i<m;i++){int u,v; if(scanf("%d %d",&u,&v)!=2) return 1; if(u==v||(adj[u]>>v&1)){fprintf(stderr,"bad edge %d %d\n",u,v); return 1;} adj[u]|=1u<<v; adj[v]|=1u<<u;}
    if(m>127){printf("%d %d TOO_MANY_EDGES\n",n,m); continue;}
    unsigned N=1u<<n;
    unsigned char *e=malloc(N);
    e[0]=0;
    for(unsigned S=1;S<N;S++){ int v=__builtin_ctz(S); unsigned R=S&(S-1); e[S]=e[R]+__builtin_popcount(adj[v]&R); }
    // c indexed by S>>1 for S containing bit 0
    u128 *c=malloc(sizeof(u128)*(N>>1));
    for(unsigned S1=0;S1<(N>>1);S1++){
      unsigned S=(S1<<1)|1u;
      u128 tot=((u128)1)<<e[S];
      u128 sub=0;
      unsigned Sp=S1; // rest bits (shifted)
      if(Sp){
        for(unsigned T1=(Sp-1)&Sp;;T1=(T1-1)&Sp){
          unsigned T=(T1<<1)|1u; unsigned Rr=S&~T;
          sub+=c[T1]*(((u128)1)<<e[Rr]);
          if(T1==0) break;
        }
      }
      c[S1]=tot-sub;
    }
    u128 C=c[(N>>1)-1];
    char b1[64],b2[64]; pr128(C,b1); pr128(((u128)1)<<(m-1),b2);
    printf("%d %d %s %s %s\n",n,m,b1,b2,(C==(((u128)1)<<(m-1)))?"HALF":"no");
    free(e); free(c);
  }
  return 0;
}
