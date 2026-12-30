// MO 418213 reference checker (simple, slow): Eberhard recurrence with gcd scanning.
// x_0 = 2n-1, x_m = x_{m-1} + gcd(x_{m-1}, n-m) - 1, stop at first prime x_m.
// Usage: t1_ref N0 N1 [validate_original]
//   checks n in [N0, N1); if validate_original=1 also runs the original a(m,n) recurrence
//   and compares (only sensible for small n).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned __int128 u128;
static inline uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m){ return (uint64_t)((u128)a*b % m); }
static uint64_t powmod(uint64_t a, uint64_t e, uint64_t m){ uint64_t r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1;} return r; }
// deterministic for all 64-bit n (first 12 prime bases)
static int is_prime(uint64_t n){
  static const uint64_t B[12]={2,3,5,7,11,13,17,19,23,29,31,37};
  if(n<2) return 0;
  for(int i=0;i<12;i++){ if(n%B[i]==0) return n==B[i]; }
  uint64_t d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){
    uint64_t x=powmod(B[i],d,n);
    if(x==1||x==n-1) continue;
    int ok=0; for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){ok=1;break;} }
    if(!ok) return 0;
  }
  return 1;
}
static uint64_t gcd(uint64_t a, uint64_t b){ while(b){ uint64_t t=a%b; a=b; b=t;} return a; }
int main(int argc,char**argv){
  uint64_t N0=strtoull(argv[1],0,10), N1=strtoull(argv[2],0,10);
  int val = argc>3 ? atoi(argv[3]) : 0;
  uint64_t maxsteps=0, argmax=0, bad=0, maxdrift=0, argdrift=0, sumsteps=0, sumjumps=0, maxjumps=0, argjumps=0, sumx=0;
  for(uint64_t n=N0;n<N1;n++){
    uint64_t x=2*n-1, m=0, jumps=0;
    if(!is_prime(x)){
      for(m=1;m<n;m++){
        uint64_t g=gcd(x,n-m);
        if(g>1){ x+=g-1; jumps++; if(is_prime(x)) break; }
      }
      if(m==n) m=n-1;
    }
    int pr=is_prime(x);
    if(!pr){ bad++; printf("COUNTEREXAMPLE n=%llu x=%llu\n",(unsigned long long)n,(unsigned long long)x); }
    if(m>maxsteps){maxsteps=m;argmax=n;}
    if(jumps>maxjumps){maxjumps=jumps;argjumps=n;}
    if(x-(2*n-1)>maxdrift){maxdrift=x-(2*n-1);argdrift=n;}
    sumsteps+=m; sumjumps+=jumps; sumx+=x;
    if(val){
      uint64_t a=n; for(uint64_t i=1;i<n;i++) a+=gcd(a,n-i);
      if(a!=x){ printf("MISMATCH n=%llu orig=%llu fast=%llu\n",(unsigned long long)n,(unsigned long long)a,(unsigned long long)x); return 1; }
    }
    if(val && n<=21) printf("%llu ",(unsigned long long)x);
  }
  if(val) printf("\n");
  printf("range [%llu,%llu): counterexamples=%llu maxsteps=%llu at n=%llu maxjumps=%llu at n=%llu maxdrift=%llu at n=%llu avgsteps=%.2f avgjumps=%.3f\nCHECKSUM sumx=%llu sumsteps=%llu sumjumps=%llu\n",
    (unsigned long long)N0,(unsigned long long)N1,(unsigned long long)bad,(unsigned long long)maxsteps,(unsigned long long)argmax,
    (unsigned long long)maxjumps,(unsigned long long)argjumps,(unsigned long long)maxdrift,(unsigned long long)argdrift,
    (double)sumsteps/(N1-N0),(double)sumjumps/(N1-N0),(unsigned long long)sumx,(unsigned long long)sumsteps,(unsigned long long)sumjumps);
  return 0;
}
