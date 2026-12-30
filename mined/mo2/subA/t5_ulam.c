// MO 515132 (Ulam spiral).  S(n) = sum of primes among 4k^2-3k+1, 4k^2-k+1, 4k^2+k+1, 4k^2+3k+1 (1<=k<=n);
// P(n) = product of primes among 4k^2-2k+1, 4k^2+1, 4k^2+2k+1 (1<=k<=n)  (distinct numbers, so P squarefree).
// S(n) | P(n)  <=>  S(n) squarefree and every prime factor of S(n) is a diagonal value with k <= n.
// Decision for each n:
//  1. trial division by primes p <= B1: p must be diagonal with k<=n, p^2 must not divide, else REJECT.
//  2. cofactor R (no prime factor <= B1).  R==1 -> ACCEPT.  If R is a diagonal value with k<=n and prime -> ACCEPT.
//  3. trial division of R by diagonal primes q in (B1, min(sqrt R, 4n^2+2n+1)] ascending; each hit q: q^2|R -> REJECT,
//     else R/=q and re-test step 2.  If the loop ends with R>1 -> REJECT (any composite R whose prime factors are all
//     allowed has an allowed factor <= sqrt R; a prime R must itself be a diagonal value with k<=n).
// Usage: t5_ulam NMAX threads
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
#define B1 1000

static inline u64 mulmod(u64 a,u64 b,u64 m){ return (u64)((u128)a*b%m); }
static u64 powmod(u64 a,u64 e,u64 m){ u64 r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1; } return r; }
static int isprime64(u64 n){
  static const u64 B[12]={2,3,5,7,11,13,17,19,23,29,31,37};
  if(n<2) return 0; for(int i=0;i<12;i++){ if(n%B[i]==0) return n==B[i]; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){ u64 x=powmod(B[i],d,n); if(x==1||x==n-1) continue; int ok=0; for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){ok=1;break;} } if(!ok) return 0; }
  return 1;
}
static inline u64 isqrt64(u64 v){ u64 s=(u64)sqrtl((long double)v); while(s*s>v) s--; while((s+1)*(s+1)<=v) s++; return s; }
// k if v is a diagonal value 4k^2-2k+1, 4k^2+1, 4k^2+2k+1 with 1<=k<=n, else 0
static u64 diag_k(u64 v,u64 n){
  if(v<3 || v>4*n*n+2*n+1) return 0;
  u64 t=v-1; if(t%4==0){ u64 k=isqrt64(t/4); if(4*k*k==t && k>=1 && k<=n) return k; }
  u64 w=4*v-3, s=isqrt64(w); if(s*s==w){ u64 k = (s%4==3) ? (s+1)/4 : (s-1)/4; if(k>=1 && k<=n) return k; }
  return 0;
}
static inline u64 mod128(u128 x,u64 q){ u64 hi=(u64)(x>>64), lo=(u64)x, r; hi%=q; u64 qq; __asm__("divq %4":"=a"(qq),"=d"(r):"a"(lo),"d"(hi),"rm"(q)); return r; }

static u64 *dq; static u64 ndq;   // diagonal primes > B1, ascending
static u64 sp[200]; static int nsp;

// returns 1 if S | P(n)
static int decide(u128 S,u64 n,int *reason){
  u128 R=S;
  for(int i=0;i<nsp;i++){ u64 p=sp[i];
    if(mod128(R,p)==0){
      if(!diag_k(p,n)){ *reason=1; return 0; }      // non-diagonal (or k>n) small prime factor
      R/=p; if(mod128(R,p)==0){ *reason=2; return 0; } // square factor
    }
  }
  for(u64 j=0;;j++){
    if(R==1){ *reason=0; return 1; }
    if((R>>64)==0 && diag_k((u64)R,n) && isprime64((u64)R)){ *reason=0; return 1; }
    if(j>=ndq){ *reason=9; return -1; }             // ran out of diagonal primes: undecided
    u64 q=dq[j];
    if(q>4*n*n+2*n+1 || (u128)q*q>R){ *reason=3; return 0; }
    if(mod128(R,q)==0){ R/=q; if(mod128(R,q)==0){ *reason=2; return 0; } }
  }
}

int main(int argc,char**argv){
  u64 NMAX=strtoull(argv[1],0,10); int th=atoi(argv[2]);
  double t0=omp_get_wtime();
  // S(n)
  u64 *inc=calloc(NMAX+1,8);   // sum of prime cross values at k (fits: < 4*(4k^2+3k+1))
  #pragma omp parallel for schedule(dynamic,4096) num_threads(th)
  for(u64 k=1;k<=NMAX;k++){
    if(k>1 && (k&1)) continue;
    u64 a=4*k*k, v[4]={a-3*k+1,a-k+1,a+k+1,a+3*k+1}, s=0;
    for(int i=0;i<4;i++) if(isprime64(v[i])) s+=v[i];
    inc[k]=s;
  }
  u128 *S=malloc((NMAX+1)*sizeof(u128)); S[0]=0; for(u64 k=1;k<=NMAX;k++) S[k]=S[k-1]+inc[k];
  // small primes
  nsp=0; for(u64 p=2;p<=B1;p++){ int pr=1; for(u64 d=2;d*d<=p;d++) if(p%d==0){pr=0;break;} if(pr) sp[nsp++]=p; }
  // diagonal primes > B1 up to sqrt(S(NMAX))
  long double smax=(long double)S[NMAX]; u64 DM=(u64)sqrtl(smax)+2;
  u64 kmax=(u64)(sqrt((double)DM)/2)+2; dq=malloc(3*kmax*8); ndq=0;
  for(u64 k=1;k<=kmax;k++){ u64 a=4*k*k, v[3]={a-2*k+1,a+1,a+2*k+1}; for(int i=0;i<3;i++) if(v[i]>B1 && v[i]<=DM && isprime64(v[i])) dq[ndq++]=v[i]; }
  fprintf(stderr,"S(%llu) ~ %.3Le, diagonal primes in (%d, %llu]: %llu, setup %.1fs\n",(unsigned long long)NMAX,smax,B1,(unsigned long long)DM,(unsigned long long)ndq,omp_get_wtime()-t0);
  u64 cnt[10]={0}, acc=0, und=0; u64 chk=0;
  for(u64 n=1;n<=NMAX;n++) chk+=(u64)S[n]*(2*n+1)+(u64)(S[n]>>64);
  #pragma omp parallel for schedule(dynamic,1024) num_threads(th) reduction(+:acc,und)
  for(u64 n=1;n<=NMAX;n++){
    int reason; int r=decide(S[n],n,&reason);
    #pragma omp atomic
    cnt[reason]++;
    if(r==1){ acc++;
      #pragma omp critical
      { printf("ACCEPT n=%llu S(n)=%llu%s\n",(unsigned long long)n,(unsigned long long)S[n],(S[n]>>64)?" (>2^64)":""); fflush(stdout); }
    }
    if(r<0){ und++;
      #pragma omp critical
      { printf("UNDECIDED n=%llu\n",(unsigned long long)n); fflush(stdout); }
    }
  }
  printf("DONE n in [1,%llu]: S|P for %llu values of n, undecided=%llu; reject reasons: small non-diagonal prime=%llu, square factor=%llu, cofactor test=%llu; checksum=%llu; time=%.1fs threads=%d\n",
    (unsigned long long)NMAX,(unsigned long long)acc,(unsigned long long)und,(unsigned long long)cnt[1],(unsigned long long)cnt[2],(unsigned long long)cnt[3],
    (unsigned long long)chk,omp_get_wtime()-t0,th);
  return 0;
}
