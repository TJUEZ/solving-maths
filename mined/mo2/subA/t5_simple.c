// MO 515132 independent simple check for small n: S(n) | P(n) iff (product of diagonal primes with k<=n) mod S(n) == 0.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static int isprime(u64 n){ if(n<2) return 0; for(u64 d=2;d*d<=n;d++) if(n%d==0) return 0; return 1; }
int main(int argc,char**argv){
  u64 NMAX=strtoull(argv[1],0,10);
  u64 *dp=malloc(3*(NMAX+1)*8), *dk=malloc(3*(NMAX+1)*8), nd=0;
  u64 S=0, chk=0, acc=0;
  for(u64 n=1;n<=NMAX;n++){
    u64 a=4*n*n, c[4]={a-3*n+1,a-n+1,a+n+1,a+3*n+1}, d[3]={a-2*n+1,a+1,a+2*n+1};
    for(int i=0;i<4;i++) if(isprime(c[i])) S+=c[i];
    for(int i=0;i<3;i++) if(isprime(d[i])){ dp[nd]=d[i]; dk[nd++]=n; }
    chk+=S*(2*n+1);
    u64 prod=1%S; for(u64 j=0;j<nd;j++) prod=(u64)((u128)prod*dp[j]%S);
    if(prod==0){ acc++; printf("S|P at n=%llu, S=%llu\n",(unsigned long long)n,(unsigned long long)S); }
  }
  printf("SIMPLE DONE n in [1,%llu]: S|P count=%llu checksum=%llu\n",(unsigned long long)NMAX,(unsigned long long)acc,(unsigned long long)chk);
  return 0;
}
