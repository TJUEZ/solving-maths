// Kimberling problem 12: N = numbers > 1 that are not (first row) x (first column) products.
// Elements of N go alternately to row 1 (R) and column 1 (C). Prints density and gaps of N and R.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
using namespace std; typedef uint64_t u64;
int main(int c,char**v){ u64 X=atoll(v[1]); vector<u64> b(X/64+1);
  vector<uint32_t> L[2]; int t=0; u64 cnt=0,lastN=1,lastR=1,gN=0,gNat=0,gR=0,gRat=0,next=1000; 
  for(u64 n=2;n<=X;n++){
    if(!(b[n>>6]>>(n&63)&1)){
      if(n-lastN>gN){gN=n-lastN;gNat=lastN; }
      lastN=n; cnt++;
      if(t==0){ if(n-lastR>gR){gR=n-lastR;gRat=lastR;} lastR=n; if(L[0].size()<14) fprintf(stderr,"%llu ",(unsigned long long)n);}
      if(n<=X/2) L[t].push_back(n);
      for(uint32_t m:L[1-t]){ u64 z=n*m; if(z>X) break; b[z>>6]|=1ull<<(z&63);}
      t^=1; }
    if(n==next||n==X){ printf("%llu density %.6f maxgapN %llu@%llu maxgapR %llu@%llu\n",(unsigned long long)n,(double)cnt/n,(unsigned long long)gN,(unsigned long long)gNat,(unsigned long long)gR,(unsigned long long)gRat); fflush(stdout); if(n==next) next*=10; }
  } }
