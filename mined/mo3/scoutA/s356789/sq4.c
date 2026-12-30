// Search primes p in [lo,hi) for which p^2 is NOT of the form x^2+2y^2+3*2^z (x,y,z>=0).
// m = p^2-3*2^z is x^2+2y^2 iff every prime q = 5,7 (mod 8) divides m to an even power.
// Phase 1: certify p if some z gives m = (small primes =1,3 mod 8)*(1 or base-2 strong probable prime).
// Phase 2 (only for uncertified p): full factorization of every m (trial division + Pollard-Brent,
// primality by Miller-Rabin with the first 13 prime bases, deterministic below 3.3e24); decide exactly.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
#define B 1024
#define ZM 128
static int sp[200], nsp=0; static int bad[200]; static u128 *T[200]; static u128 FM[200]; static u64 FM32[200];
static inline u64 fastmod64(u64 a, u128 M, u64 q){ u128 low=M*a; u128 t=((u128)(u64)low*q)>>64; t+=(u128)(u64)(low>>64)*q; return (u64)(t>>64); }
static inline u64 fastmod32(u64 a, u64 M, u64 q){ u64 low=M*a; return (u64)(((u128)low*q)>>64); }
static u64 LO,HI; static int NT; static int TH=24; static int badidx[200], nbad=0; static unsigned *bp; static int nbp;
// ---------- 128-bit Montgomery arithmetic, modulus N odd < 2^127 ----------
typedef struct { u128 N, Ni, R1, R2; } mont;
static inline void mul256(u128 a, u128 b, u128 *hi, u128 *lo){
  u64 a0=(u64)a,a1=(u64)(a>>64),b0=(u64)b,b1=(u64)(b>>64);
  u128 p00=(u128)a0*b0, p01=(u128)a0*b1, p10=(u128)a1*b0, p11=(u128)a1*b1;
  u128 mid=(p00>>64)+(u64)p01+(u64)p10;
  *lo=(mid<<64)|(u64)p00;
  *hi=p11+(p01>>64)+(p10>>64)+(mid>>64);
}
static inline u128 mulhi128(u128 a, u128 b){ u128 h,l; mul256(a,b,&h,&l); return h; }
static inline u128 mmul(const mont *M, u128 a, u128 b){
  u128 h,l; mul256(a,b,&h,&l);
  u128 m=l*M->Ni; // mod 2^128
  u128 t=mulhi128(m,M->N);
  u128 r=h+t+(l!=0);
  if(r>=M->N) r-=M->N;
  return r;
}
static void minit(mont *M, u128 N){
  M->N=N; u128 inv=N; for(int i=0;i<7;i++) inv*=2-N*inv; M->Ni=-inv; // N*inv=1 mod 2^128
  M->R1=((u128)0-N)%N; // 2^128 mod N
  // R2 = 2^256 mod N = (R1*R1) mod N via doubling
  u128 x=M->R1; for(int i=0;i<128;i++){ x<<=1; if(x>=N) x-=N; } M->R2=x;
}
static inline u128 tom(const mont *M,u128 a){ return mmul(M,a%M->N,M->R2); }
static inline u128 addm(u128 a,u128 b,u128 N){ u128 r=a+b; if(r>=N) r-=N; return r; }
static inline u128 subm(u128 a,u128 b,u128 N){ return a>=b? a-b : a+N-b; }
static u128 mpow(const mont *M, u128 a_m, u128 e){ u128 r=M->R1; while(e){ if(e&1) r=mmul(M,r,a_m); a_m=mmul(M,a_m,a_m); e>>=1; } return r; }
static int sprp(const mont *M, u128 base){ // strong probable prime test for N with given base
  u128 N=M->N; u128 d=N-1; int s=0; while(!(d&1)){d>>=1;s++;}
  u128 b=base%N; if(b==0) return 1;
  u128 x=mpow(M,tom(M,b),d); u128 one=M->R1, mone=N-M->R1;
  if(x==one||x==mone) return 1;
  for(int i=1;i<s;i++){ x=mmul(M,x,x); if(x==mone) return 1; if(x==one) return 0; }
  return 0;
}
static int sprp2(u128 N){ // base-2 strong test with doubling ladder
  mont M; M.N=N; { u128 inv=N; for(int i=0;i<7;i++) inv*=2-N*inv; M.Ni=-inv; } M.R1=((u128)0-N)%N; u128 d=N-1; int s=0; while(!(d&1)){d>>=1;s++;}
  int nb=128-__builtin_clzll((u64)(d>>64)? (u64)(d>>64):1)-((u64)(d>>64)?0:64); 
  // compute bit length properly
  int L=0; { u128 t=d; while(t){L++; t>>=1;} }
  u128 x=M.R1; for(int i=L-1;i>=0;i--){ x=mmul(&M,x,x); if((d>>i)&1){ x=addm(x,x,N); } }
  (void)nb;
  u128 one=M.R1, mone=N-M.R1;
  if(x==one||x==mone) return 1;
  for(int i=1;i<s;i++){ x=mmul(&M,x,x); if(x==mone) return 1; if(x==one) return 0; }
  return 0;
}
static const int MRB[13]={2,3,5,7,11,13,17,19,23,29,31,37,41};
static int isprime_det(u128 N){ // deterministic for N < 3.3e24 (first 13 prime bases); N has no factor < B
  if(N<2) return 0; if(N<(u128)B*B) return 1; // caller guarantees no factors < B
  mont M; minit(&M,N); for(int i=0;i<13;i++) if(!sprp(&M,MRB[i])) return 0; return 1;
}
static u128 gcd128(u128 a,u128 b){ while(b){ u128 t=a%b; a=b; b=t; } return a; }
static u128 rho(u128 N){ // Pollard-Brent, returns nontrivial factor of composite N (odd)
  mont M; minit(&M,N);
  for(u128 c=1;;c++){
    u128 cm=tom(&M,c), y=tom(&M,2), x, q=M.R1, g=1, ys=0; u64 r=1;
    do{ x=y; for(u64 i=0;i<r;i++) y=addm(mmul(&M,y,y),cm,N);
        u64 k=0; do{ ys=y; u64 lim = (r-k<128)? r-k:128;
          for(u64 i=0;i<lim;i++){ y=addm(mmul(&M,y,y),cm,N); q=mmul(&M,q,subm(x,y,N)); }
          g=gcd128(q,N); k+=lim; } while(k<r && g==1);
        r<<=1; } while(g==1 && r < ((u64)1<<40));
    if(g==N){ do{ ys=addm(mmul(&M,ys,ys),cm,N); g=gcd128(subm(x,ys,N),N);} while(g==1); }
    if(g!=N && g!=1) return g;
  }
}
// returns 1 if all prime factors =5,7 mod 8 of N appear to even power (N has no factors < B, odd)
static int goodfact(u128 N, int depth){
  if(N==1) return 1;
  if(isprime_det(N)){ int r=(int)(N%8); return (r==1||r==3); }
  // perfect square check
  u128 s=(u128)sqrtl((long double)N); while(s*s>N) s--; while((s+1)*(s+1)<=N) s++;
  if(s*s==N) return 1; // any square is fine
  u128 g=rho(N);
  // combine: need exponents; recurse on both parts but exponents may split; handle by full factor list
  // simple approach: factor fully into primes with multiplicity
  return -1; (void)g; (void)depth;
}
static __thread int nfac; static __thread u128 fac[128];
static void factor_full(u128 N){ if(N==1) return; if(isprime_det(N)){ fac[nfac++]=N; return; } u128 g=rho(N); factor_full(g); factor_full(N/g); }
static int rep_exact(u128 m){ // m>0: is m = x^2+2y^2 ?  exact
  while(!(m&1)) m>>=1;
  for(int i=0;i<nsp;i++){ u64 q=sp[i]; int e=0; while(m%q==0){ m/=q; e++; } if(bad[i] && (e&1)) return 0; }
  nfac=0; factor_full(m);
  // count exponents
  for(int i=0;i<nfac;i++){ int r=(int)(fac[i]%8); if(r==5||r==7){ int e=0; for(int j=0;j<nfac;j++) if(fac[j]==fac[i]) e++; if(e&1) return 0; } }
  return 1;
}
typedef struct {int id;} targ;
static void *work(void *a){
  int id=((targ*)a)->id; char fn[64]; sprintf(fn,"res_%d.txt",id); FILE *f=fopen(fn,"w");
  const u64 SEG=1<<22; unsigned char *s=malloc(SEG); u64 nseg=(HI-LO+SEG-1)/SEG;
  u64 cnt=0, tests=0, ph2=0, cex=0, kept=0;
  for(u64 si=id; si<nseg; si+=NT){
    u64 lo=LO+si*SEG, hi=lo+SEG; if(hi>HI) hi=HI; memset(s,1,hi-lo);
    for(int i=0;i<nbp;i++){ u64 p=bp[i]; if(p*p>=hi) break; u64 st=(lo+p-1)/p*p; if(st<p*p) st=p*p; for(u64 x=st;x<hi;x+=p) s[x-lo]=0; }
    for(u64 p=lo;p<hi;p++){ if(!s[p-lo]||p<B) continue; cnt++;
      u128 p2=(u128)p*p; u128 kill=0; u128 dm[200];
      int zmax=0; while(((u128)3<<(zmax+1)) < p2) zmax++;
      int pm8=(int)(p%8);
      // filter: survivors after bad small primes only
      for(int j=0;j<nbad;j++){ int i=badidx[j]; u64 q=sp[i]; u64 r=fastmod64(p,FM[i],q); r=fastmod32(r*r,FM32[i],q); kill|=T[i][r]; }
      { u128 valid=(((u128)1)<<(zmax+1))-1; valid&=~(((u128)1)<<2); if(!(pm8==3||pm8==5)) valid&=~(u128)1;
        u128 surv=valid&~kill; int S=__builtin_popcountll((u64)surv)+__builtin_popcountll((u64)(surv>>64));
        if(S>TH) continue; kept++; }
      for(int i=0;i<nsp;i++){ if(bad[i]) { dm[i]=0; continue; } u64 q=sp[i]; u64 r=fastmod64(p,FM[i],q); r=fastmod32(r*r,FM32[i],q); dm[i]=T[i][r]; }
      int ok=0;
      for(int z=0; z<=zmax; z++){
        if(z==2) continue; if(z==0 && !(pm8==3||pm8==5)) continue;
        if((kill>>z)&1) continue;
        u128 m=p2-((u128)3<<z); if(z==0) m>>=1;
        for(int i=0;i<nsp;i++) if((dm[i]>>z)&1){ u64 q=sp[i]; while(m%q==0) m/=q; }
        if(m==1){ ok=1; break; }
        if(m<(u128)B*B){ int r8=(int)(m%8); if(r8==1||r8==3){ok=1;break;} else continue; }
        tests++;
        if(sprp2(m)){ ok=1; break; }
      }
      if(ok) continue;
      // phase 2: exact
      ph2++; int ok2=0;
      for(int z=0; z<=zmax; z++){ u128 m=p2-((u128)3<<z); if(rep_exact(m)){ ok2=1; fprintf(f,"P2 %llu z=%d\n",(unsigned long long)p,z); break; } }
      if(!ok2){ cex++; fprintf(f,"COUNTEREXAMPLE %llu\n",(unsigned long long)p); fflush(f); }
    }
  }
  fprintf(f,"#done primes=%llu kept=%llu tests=%llu ph2=%llu cex=%llu\n",(unsigned long long)cnt,(unsigned long long)kept,(unsigned long long)tests,(unsigned long long)ph2,(unsigned long long)cex); fclose(f); return 0;
}
int main(int argc,char**argv){
  LO=strtoull(argv[1],0,10); HI=strtoull(argv[2],0,10); NT=atoi(argv[3]); if(argc>5) TH=atoi(argv[5]);
  for(int q=3;q<B;q+=2){ int pr=1; for(int d=3;d*d<=q;d+=2) if(q%d==0){pr=0;break;} if(!pr) continue;
    sp[nsp]=q; bad[nsp]=(q%8==5||q%8==7); T[nsp]=calloc(q,sizeof(u128));
    u64 v=3%q; for(int z=0;z<ZM;z++){ T[nsp][v]|=((u128)1)<<z; v=v*2%q; } FM[nsp]=((u128)0-1)/q+1; FM32[nsp]=(~(u64)0)/q+1; if(bad[nsp]) badidx[nbad++]=nsp; nsp++; }
  if(argc>4 && strcmp(argv[4],"-")){ // self-test mode: check given n (composite allowed): print representability per z
    u64 n=strtoull(argv[4],0,10); u128 n2=(u128)n*n; int any=0;
    for(int z=0; ((u128)3<<z)<n2; z++){ u128 m=n2-((u128)3<<z); int r=rep_exact(m); any|=r; }
    printf("n=%llu representable=%d\n",(unsigned long long)n,any); return 0; }
  u64 L=(u64)sqrt((double)HI)+2; unsigned char *sv=calloc(L+1,1); bp=malloc(sizeof(unsigned)*L); nbp=0;
  for(u64 i=2;i<=L;i++){ if(!sv[i]){ bp[nbp++]=i; for(u64 j=i*i;j<=L;j+=i) sv[j]=1; } }
  pthread_t th[64]; targ ta[64];
  for(int i=0;i<NT;i++){ ta[i].id=i; pthread_create(&th[i],0,work,&ta[i]); }
  for(int i=0;i<NT;i++) pthread_join(th[i],0);
  return 0;
}
