// Brute force for A245211 (g(n)=n*(tau+1)) and A245212 (2n*tau = g(n)+sigma(n)), n in [lo,hi)
// g(n)=sum_{d|n} d*tau(d) multiplicative; g(p^k)=sum_{j<=k}(j+1)p^j
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128;
int main(int argc,char**argv){
  u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10); int T=atoi(argv[3]);
  u64 sq=sqrtl((long double)hi)+2; vector<char> c(sq+1,0); vector<u64> pr;
  for(u64 i=2;i<=sq;i++) if(!c[i]){pr.push_back(i); for(u64 j=i*i;j<=sq;j+=i)c[j]=1;}
  const u64 S=1<<20; u64 nseg=(hi-lo+S-1)/S; atomic<u64> next(0); mutex mu;
  auto work=[&](){
    vector<u64> rem(S); vector<u128> g(S),sg; vector<u64> tau(S); vector<u128> sig(S);
    for(;;){ u64 s=next++; if(s>=nseg) break; u64 a=lo+s*S, b=min(hi,a+S), len=b-a;
      for(u64 i=0;i<len;i++){rem[i]=a+i; g[i]=1; tau[i]=1; sig[i]=1;}
      for(u64 p:pr){ if(p*p>=b) break; u64 st=((a+p-1)/p)*p;
        for(u64 x=st;x<b;x+=p){ u64 i=x-a; if(rem[i]==0) continue; int k=0; while(rem[i]%p==0){rem[i]/=p;k++;}
          u128 pw=1, gg=0, ss=0; for(int j=0;j<=k;j++){gg+=(u128)(j+1)*pw; ss+=pw; pw*=p;}
          g[i]*=gg; sig[i]*=ss; tau[i]*=(k+1);} }
      for(u64 i=0;i<len;i++){ u64 n=a+i; if(n<2) continue; if(rem[i]>1){u64 p=rem[i]; g[i]*=(u128)(1+2*p); sig[i]*=(u128)(1+p); tau[i]*=2;}
        u128 N=n; if(g[i]==N*(tau[i]+1)){lock_guard<mutex> l(mu); printf("A245211 n=%llu\n",n); fflush(stdout);}
        if(2*N*tau[i]==g[i]+sig[i] && (n&(n-1))){lock_guard<mutex> l(mu); printf("A245212 n=%llu\n",n); fflush(stdout);} }
    }};
  vector<thread> th; for(int t=0;t<T;t++) th.emplace_back(work); for(auto&t:th)t.join(); printf("done %llu %llu\n",lo,hi);
}
