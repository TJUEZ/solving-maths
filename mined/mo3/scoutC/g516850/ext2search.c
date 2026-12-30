// Two-vertex extension search: base G on n0 vertices; add u (nbhd A), v (nbhd B), with or without edge uv.
// C(G') via Term1 - lambda*Term2 (exact mod P = 2^61-1), all (A,B) at once by base-4 transforms.
// usage: ext2search n0 trials seed pmin pmax
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static const u64 P=(1ULL<<61)-1;
static inline u64 addm(u64 a,u64 b){u64 s=a+b; if(s>=P) s-=P; return s;}
static inline u64 subm(u64 a,u64 b){return a>=b? a-b : a+P-b;}
static inline u64 mulm(u64 a,u64 b){u128 z=(u128)a*b; u64 lo=(u64)(z&P), hi=(u64)(z>>61); u64 s=lo+hi; if(s>=P) s-=P; return s;}
static u64 rng_s[2];
static inline u64 rotl(u64 x,int k){return (x<<k)|(x>>(64-k));}
static u64 nxt(void){u64 s0=rng_s[0],s1=rng_s[1],r=s0+s1; s1^=s0; rng_s[0]=rotl(s0,55)^s1^(s1<<14); rng_s[1]=rotl(s1,36); return r;}
static double urand(void){return (nxt()>>11)*(1.0/9007199254740992.0);}
int n0; unsigned NN; unsigned adj[32]; u64 pw2[2048];
unsigned char *e; u64 *cm,*Fm,*F2m,*T1,*T2; u64 *spread;
int main(int argc,char**argv){
  n0=atoi(argv[1]); long trials=atol(argv[2]); u64 seed=strtoull(argv[3],0,10); double pmin=atof(argv[4]), pmax=atof(argv[5]);
  rng_s[0]=seed*0x9E3779B97F4A7C15ULL+7; rng_s[1]=seed^0xD1B54A32D192ED03ULL; for(int i=0;i<20;i++) nxt();
  NN=1u<<n0; u64 M4=1ULL<<(2*n0);
  pw2[0]=1; for(int i=1;i<2048;i++) pw2[i]=addm(pw2[i-1],pw2[i-1]);
  e=malloc(NN); cm=malloc(8*NN); Fm=malloc(8*NN); F2m=malloc(8*NN); spread=malloc(8*NN);
  T1=malloc(8*M4); T2=malloc(8*M4);
  if(!T1||!T2){fprintf(stderr,"oom\n");return 1;}
  for(unsigned S=0;S<NN;S++){u64 s=0; for(int i=0;i<n0;i++) if(S>>i&1) s|=1ULL<<(2*i); spread[S]=s;}
  u64 TWOm=subm(0,2); // -2 mod P
  long hits=0;
  for(long t=0;t<trials;t++){
    double p=pmin+(pmax-pmin)*urand();
    memset(adj,0,sizeof adj); int m=0;
    for(int i=0;i<n0;i++) for(int j=i+1;j<n0;j++) if(urand()<p){adj[i]|=1u<<j; adj[j]|=1u<<i; m++;}
    e[0]=0; for(unsigned S=1;S<NN;S++){int v=__builtin_ctz(S); unsigned R=S&(S-1); e[S]=e[R]+__builtin_popcount(adj[v]&R);}
    cm[0]=0;
    for(unsigned S=1;S<NN;S++){ int v=__builtin_ctz(S); unsigned vb=1u<<v, Sp=S&~vb; u64 sub=0;
      if(Sp){ for(unsigned T1b=(Sp-1)&Sp;;T1b=(T1b-1)&Sp){ unsigned T=T1b|vb; sub=addm(sub,mulm(cm[T],pw2[e[S&~T]])); if(T1b==0) break; } }
      cm[S]=subm(pw2[e[S]],sub); }
    Fm[0]=1; F2m[0]=1;
    for(unsigned U=1;U<NN;U++){ int v=__builtin_ctz(U); unsigned vb=1u<<v, Up=U&~vb; u64 s=0;
      for(unsigned X=Up;;X=(X-1)&Up){ unsigned T=X|vb; s=addm(s,mulm(cm[T],Fm[U&~T])); if(X==0) break; }
      Fm[U]=subm(0,s);
      u64 s2=0;
      for(unsigned X=Up;;X=(X-1)&Up){ unsigned T=X|vb; s2=addm(s2,mulm(cm[T],F2m[U&~T])); if(X==0) break; }
      F2m[U]=mulm(TWOm,s2); }
    unsigned ALL=NN-1;
    // Term1 init: digits 0/1 at index spread(U)
    memset(T1,0,8*M4); memset(T2,0,8*M4);
    for(unsigned U=0;U<NN;U++) T1[spread[U]]=mulm(Fm[U],pw2[e[ALL&~U]]);
    // Term2 init: index spread(U1)+2spread(U2)+3spread(U3), value 2^{e(U1)+e(U2)} F2(U3)
    for(unsigned U3=0;U3<NN;U3++){ unsigned Rr=ALL&~U3; u64 base3=3*spread[U3];
      for(unsigned U1=Rr;;U1=(U1-1)&Rr){ unsigned U2=Rr&~U1;
        T2[base3+spread[U1]+2*spread[U2]]=mulm(F2m[U3],pw2[e[U1]+e[U2]]);
        if(U1==0) break; } }
    // transforms per coordinate (base-4 digit i)
    for(int i=0;i<n0;i++){ u64 st=1ULL<<(2*i);
      for(u64 hi=0; hi<M4; hi+=4*st) for(u64 lo=0; lo<st; lo++){ u64 b=hi+lo;
        u64 y0=T1[b], y1=T1[b+st]; u64 y02=addm(y0,y0);
        T1[b]=addm(y0,y1); T1[b+st]=addm(y02,y1); T1[b+2*st]=addm(y02,y1); T1[b+3*st]=addm(addm(y02,y02),y1);
        u64 x1=T2[b+st], x2=T2[b+2*st], x3=T2[b+3*st]; u64 s=addm(addm(x1,x2),x3);
        T2[b]=s; T2[b+st]=addm(s,x2); T2[b+2*st]=addm(s,x1); T2[b+3*st]=addm(addm(s,x1),x2);
      } }
    for(u64 c=0;c<M4;c++){
      // decode A (bit a_i = digit&1), B (digit>>1)
      unsigned A=0,B=0; u64 cc=c; for(int i=0;i<n0;i++){ unsigned d=cc&3; cc>>=2; if(d&1) A|=1u<<i; if(d&2) B|=1u<<i; }
      int da=__builtin_popcount(A), db=__builtin_popcount(B);
      if(da==0||db==0) continue;
      if(A>B) continue; // symmetry (A,B)~(B,A)
      u64 t1=T1[c], t2=T2[c];
      int mm=m+da+db;
      if(da>=2&&db>=2){ u64 C0=subm(t1,t2); if(C0==pw2[mm-1]){ hits++; printf("HIT n=%d m=%d uv=0 edges:",n0+2,mm);
          for(int i=0;i<n0;i++) for(int j=i+1;j<n0;j++) if(adj[i]>>j&1) printf(" %d %d",i,j);
          for(int i=0;i<n0;i++) if(A>>i&1) printf(" %d %d",i,n0); for(int i=0;i<n0;i++) if(B>>i&1) printf(" %d %d",i,n0+1); printf("\n"); fflush(stdout);} }
      { u64 C1=subm(addm(t1,t1),t2); if(C1==pw2[mm]){ hits++; printf("HIT n=%d m=%d uv=1 edges:",n0+2,mm+1);
          for(int i=0;i<n0;i++) for(int j=i+1;j<n0;j++) if(adj[i]>>j&1) printf(" %d %d",i,j);
          for(int i=0;i<n0;i++) if(A>>i&1) printf(" %d %d",i,n0); for(int i=0;i<n0;i++) if(B>>i&1) printf(" %d %d",i,n0+1); printf(" %d %d\n",n0,n0+1); fflush(stdout);} }
    }
  }
  fprintf(stderr,"done trials=%ld hits=%ld\n",trials,hits);
  return 0;
}
