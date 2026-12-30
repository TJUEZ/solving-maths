// One-vertex-extension search for graphs G' = G + v_N with exactly half of spanning subgraphs connected.
// For a base graph G on n0 vertices, computes C(G + v_N) mod P and R(G+v_N) (double) for ALL N subset V(G)
// via C(G+v_N) = sum_U W(U) 2^{|N \ U|}, W(U) = F(U) 2^{e(V\U)}, F(U) = sum_{H subset E(U)} (-1)^{c(H)}.
// usage: extsearch n0 trials seed pmin pmax [rmin rmax]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
static const u64 P=(1ULL<<61)-1;
static inline u64 addm(u64 a,u64 b){u64 s=a+b; if(s>=P) s-=P; return s;}
static inline u64 subm(u64 a,u64 b){return a>=b? a-b : a+P-b;}
static inline u64 mulm(u64 a,u64 b){u128 z=(u128)a*b; u64 lo=(u64)(z&P), hi=(u64)(z>>61); u64 s=lo+hi; if(s>=P) s-=P; return s;}
static u64 rng_s[2];
static inline u64 rotl(u64 x,int k){return (x<<k)|(x>>(64-k));}
static u64 nxt(void){u64 s0=rng_s[0],s1=rng_s[1],r=s0+s1; s1^=s0; rng_s[0]=rotl(s0,55)^s1^(s1<<14); rng_s[1]=rotl(s1,36); return r;}
static double urand(void){return (nxt()>>11)*(1.0/9007199254740992.0);}

int n0; unsigned NN; unsigned adj[32];
unsigned char *e; u64 *pw2m; double *pw2d; u64 *cm; double *cr; u64 *Fm; double *hd; u64 *Wm; double *wd;

static void compute_all(int m){
  e[0]=0;
  for(unsigned S=1;S<NN;S++){int v=__builtin_ctz(S); unsigned R=S&(S-1); e[S]=e[R]+__builtin_popcount(adj[v]&R);}
  // conn counts for all S
  cm[0]=0; cr[0]=0;
  for(unsigned S=1;S<NN;S++){
    int v=__builtin_ctz(S); unsigned vb=1u<<v; unsigned Sp=S&~vb;
    u64 sub=0; double sd=0;
    if(Sp){
      for(unsigned T1=(Sp-1)&Sp;;T1=(T1-1)&Sp){
        unsigned T=T1|vb, Rr=S&~T;
        sub=addm(sub,mulm(cm[T],pw2m[e[Rr]]));
        sd+=cr[T]*pw2d[e[S]-e[T]-e[Rr]]; // 2^{-cut}
        if(T1==0) break;
      }
    }
    cm[S]=subm(pw2m[e[S]],sub); cr[S]=1.0-sd;
  }
  // F(U) = - sum_{v in T subset U} conn(T) F(U\T); h(U)=F(U)/2^{e(U)}
  Fm[0]=1; hd[0]=1.0;
  for(unsigned U=1;U<NN;U++){
    int v=__builtin_ctz(U); unsigned vb=1u<<v; unsigned Up=U&~vb;
    u64 s=0; double sd=0;
    for(unsigned T1=Up;;T1=(T1-1)&Up){
      unsigned T=T1|vb, Rr=U&~T;
      s=addm(s,mulm(cm[T],Fm[Rr]));
      sd+=cr[T]*hd[Rr]*pw2d[e[U]-e[T]-e[Rr]];
      if(T1==0) break;
    }
    Fm[U]=subm(0,s); hd[U]=-sd;
  }
  unsigned ALL=NN-1;
  for(unsigned U=0;U<NN;U++){
    unsigned Uc=ALL&~U;
    Wm[U]=mulm(Fm[U],pw2m[e[Uc]]);
    wd[U]=hd[U]*pw2d[m-e[U]-e[Uc]];
  }
  // transforms
  for(int i=0;i<n0;i++){
    unsigned bit=1u<<i;
    for(unsigned U=0;U<NN;U++) if(!(U&bit)){
      u64 a=Wm[U], b=Wm[U|bit]; Wm[U]=addm(a,b); Wm[U|bit]=addm(addm(a,a),b);
      double x=wd[U], y=wd[U|bit]; wd[U]=x+y; wd[U|bit]=x+0.5*y;
    }
  }
}

int main(int argc,char**argv){
  if(argc<6){fprintf(stderr,"usage\n");return 1;}
  n0=atoi(argv[1]); long trials=atol(argv[2]); u64 seed=strtoull(argv[3],0,10); double pmin=atof(argv[4]), pmax=atof(argv[5]);
  double rmin=argc>6?atof(argv[6]):0.0, rmax=argc>7?atof(argv[7]):1.0;
  rng_s[0]=seed*0x9E3779B97F4A7C15ULL+1; rng_s[1]=seed^0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++) nxt();
  NN=1u<<n0;
  e=malloc(NN); cm=malloc(8*NN); cr=malloc(8*NN); Fm=malloc(8*NN); hd=malloc(8*NN); Wm=malloc(8*NN); wd=malloc(8*NN);
  pw2m=malloc(8*1024); pw2d=malloc(8*1024);
  pw2m[0]=1; pw2d[0]=1.0; for(int i=1;i<1024;i++){pw2m[i]=addm(pw2m[i-1],pw2m[i-1]); pw2d[i]=pw2d[i-1]*0.5;}
  long hits=0, used=0;
  for(long t=0;t<trials;t++){
    double p=pmin+(pmax-pmin)*urand();
    memset(adj,0,sizeof adj); int m=0;
    for(int i=0;i<n0;i++) for(int j=i+1;j<n0;j++) if(urand()<p){adj[i]|=1u<<j; adj[j]|=1u<<i; m++;}
    compute_all(m);
    double Rb=cr[NN-1];
    if(Rb<rmin||Rb>rmax) continue;
    used++;
    for(unsigned N=0;N<NN;N++){
      int d=__builtin_popcount(N); if(d<2) continue;
      double R=wd[N];
      if(fabs(R-0.5)<1e-9){
        u64 target=pw2m[m+d-1];
        if(Wm[N]==target){
          hits++;
          printf("HIT n=%d m=%d Rbase=%.6f edges:",n0+1,m+d,Rb);
          for(int i=0;i<n0;i++) for(int j=i+1;j<n0;j++) if(adj[i]>>j&1) printf(" %d %d",i,j);
          for(int i=0;i<n0;i++) if(N>>i&1) printf(" %d %d",i,n0);
          printf("\n"); fflush(stdout);
        }
      }
    }
  }
  fprintf(stderr,"done trials=%ld used=%ld hits=%ld\n",trials,used,hits);
  return 0;
}
