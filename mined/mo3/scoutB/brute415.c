// brute415.c -- independent brute force for MO 415350 test: print x < X with dmin(x) < LAM*x,
// dmin(x) = (x^3+1)/(largest cube dividing x^3+1). Uses a=x+1, b=x^2-x+1 (gcd | 3).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
int main(int argc,char**argv){
  u64 X=strtoull(argv[1],0,10), LAM=strtoull(argv[2],0,10);
  int np=0; static u64 pr[200000]; static char c[2000001];
  for(u64 i=2;i<=2000000;i++) if(!c[i]){pr[np++]=i; for(u64 j=i*i;j<=2000000;j+=i)c[j]=1;}
  u64 cnt=0;
  for(u64 x=2;x<X;x++){
    u128 n=(u128)x*x*x+1; u128 C=1; u128 t=n;
    int v3=0; while(t%3==0){t/=3;v3++;} for(int k=0;k<v3/3;k++) C*=27;
    u64 a=x+1; while(a%3==0)a/=3; u128 b=(u128)x*x-x+1; while(b%3==0)b/=3;
    for(int i=0;i<np;i++){ u64 p=pr[i]; if(p==3) continue; if((u128)p*p*p>a) break; if(a%p==0){int e=0; while(a%p==0){a/=p;e++;} for(int k=0;k<e/3;k++) C*=(u128)p*p*p;} }
    for(int i=0;i<np;i++){ u64 p=pr[i]; if(p==3) continue; if((u128)p*p*p>b) break; if(b%p==0){int e=0; while(b%p==0){b/=p;e++;} for(int k=0;k<e/3;k++) C*=(u128)p*p*p;} }
    u128 d=n/C;
    if(d<(u128)LAM*x){ printf("x=%llu d=%llu\n",(unsigned long long)x,(unsigned long long)d); cnt++; }
  }
  fprintf(stderr,"brute X=%llu LAM=%llu count=%llu\n",(unsigned long long)X,(unsigned long long)LAM,(unsigned long long)cnt);
}
