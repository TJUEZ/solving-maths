// MO 518465: certify S(n) = n^(n+1) + (n+1)^(n+2) is not a perfect power, 2 <= n <= N (or [NA, N]).
// S(n) = y^k, k>=2  =>  S(n) is a p-th power for a prime p <= log2 S(n) < (n+2)log2(n+1) + 1.
// For each such (n,p) we find a prime q = 1 (mod p) with S(n) mod q != 0 and S(n)^((q-1)/p) != 1 (mod q):
// then S(n) is not a p-th power mod q, hence not a p-th power.  (p = 2: q runs over odd primes.)
// T(m) = m^(m+1) mod q, S(n) = T(n) + T(n+1).  Loop: p outer, n inner (T shared by consecutive n).
// Usage: t2_pow NA N threads [testmode]
//   testmode=1: replaces S by S^3 mod q for n == NA (sanity check: p=3 must survive for n=NA).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>
typedef uint64_t u64; typedef uint32_t u32;

static inline u64 pw(u64 a, u64 e, u64 q){ u64 r=1; a%=q; while(e){ if(e&1) r=r*a%q; a=a*a%q; e>>=1; } return r; }
static int isprime32(u64 n){ // deterministic for n < 4,759,123,141 (bases 2,7,61)
  if(n<2) return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61};
  for(int i=0;i<18;i++){ if(n%sp[i]==0) return n==sp[i]; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  static const u64 B[3]={2,7,61};
  for(int i=0;i<3;i++){ u64 x=pw(B[i],d,n); if(x==1||x==n-1) continue; int ok=0; for(int r=1;r<s;r++){ x=x*x%n; if(x==n-1){ok=1;break;} } if(!ok) return 0; }
  return 1;
}
static double bnd(u64 n){ return (n+2)*log2((double)(n+1)) + 1.0 + 1e-6; } // > log2 S(n)

int main(int argc,char**argv){
  u64 NA=strtoull(argv[1],0,10), N=strtoull(argv[2],0,10); int th=atoi(argv[3]); int test = argc>4 ? atoi(argv[4]) : 0;
  if(NA<1) NA=1;
  u64 PB=(u64)bnd(N)+1;
  char *comp=calloc(PB+1,1); u32 *pr=malloc(sizeof(u32)*(PB/2+10)); u64 np=0;
  for(u64 i=2;i<=PB;i++){ if(!comp[i]){ pr[np++]=i; for(u64 j=i*i;j<=PB;j+=i) comp[j]=1; } }
  u64 totpairs=0, maxqidx=0, maxq=0, surv=0, argmaxq_n=0, argmaxq_p=0;
  const int KMAX=200;
  double t0=omp_get_wtime();
  #pragma omp parallel for schedule(dynamic,1) num_threads(th) reduction(+:totpairs,surv)
  for(u64 ip=0; ip<np; ip++){
    u64 p=pr[ip];
    // first n >= NA with bnd(n) >= p
    u64 lo=NA, hi=N+1; while(lo<hi){ u64 mid=(lo+hi)/2; if(bnd(mid)>=p) hi=mid; else lo=mid+1; }
    u64 nmin=lo; if(nmin>N) continue;
    u64 cnt=N-nmin+1;
    // list of q's
    u64 qs[KMAX]; int nq=0;
    if(p==2){ for(u64 q=3; nq<KMAX; q+=2) if(isprime32(q)) qs[nq++]=q; }
    else { for(u64 q=2*p+1; nq<KMAX && q<4000000000ULL; q+=2*p) if(isprime32(q)) qs[nq++]=q; }
    u64 *fail=malloc(cnt*8); u64 nf=0;
    { // first q: shared T values
      u64 q=qs[0], e=(q-1)/p; u64 Tprev=pw(nmin%q, nmin+1, q);
      for(u64 n=nmin;n<=N;n++){
        u64 Tn1=pw((n+1)%q, n+2, q);
        u64 s=(Tprev+Tn1)%q; if(test && n==NA) s=s*s%q*s%q;
        if(s==0 || pw(s,e,q)==1) fail[nf++]=n;
        Tprev=Tn1;
      }
    }
    int used=1;
    for(int j=1;j<nq && nf>0;j++){
      u64 q=qs[j], e=(q-1)/p, nf2=0; used=j+1;
      for(u64 a=0;a<nf;a++){ u64 n=fail[a];
        u64 s=(pw(n%q,n+1,q)+pw((n+1)%q,n+2,q))%q; if(test && n==NA) s=s*s%q*s%q;
        if(s==0 || pw(s,e,q)==1) fail[nf2++]=n; else {
          #pragma omp critical
          { if((u64)j>maxqidx){ maxqidx=j; maxq=q; argmaxq_n=n; argmaxq_p=p; } }
        }
      }
      nf=nf2;
    }
    for(u64 a=0;a<nf;a++){
      #pragma omp critical
      { printf("SURVIVOR n=%llu p=%llu (passed %d q's, nq=%d)\n",(unsigned long long)fail[a],(unsigned long long)p,used,nq); fflush(stdout); }
    }
    surv+=nf; totpairs+=cnt; free(fail);
  }
  printf("DONE n in [%llu,%llu]: primes p <= %llu (%llu primes), (n,p) pairs=%llu, survivors=%llu, max q-index needed=%llu (q=%llu at n=%llu p=%llu), time=%.1fs threads=%d\n",
    (unsigned long long)NA,(unsigned long long)N,(unsigned long long)PB,(unsigned long long)np,(unsigned long long)totpairs,(unsigned long long)surv,
    (unsigned long long)maxqidx+1,(unsigned long long)maxq,(unsigned long long)argmaxq_n,(unsigned long long)argmaxq_p,omp_get_wtime()-t0,th);
  return 0;
}
