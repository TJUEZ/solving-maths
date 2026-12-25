#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
vector<uint32_t> spf;
bool practical(u64 n){ // Stewart: n=p1^a1...; p1=2 (or n=1); p_{i+1} <= 1+sigma(p1^a1...pi^ai)
  if(n==1) return true; if(n&1) return false; u64 s=1; u64 x=n; 
  while(x>1){u64 p=spf[x]; if(p>s+1) return false; u64 pp=1,t=1; while(x%p==0){x/=p;pp*=p;t+=pp;} s*=t;} return true;}
int main(int c,char**v){u64 N=atoll(v[1]); spf.assign(N+1,0); for(u64 i=2;i<=N;i++) if(!spf[i]) for(u64 j=i;j<=N;j+=i) if(!spf[j]) spf[j]=i;
 u64 cnt=0;
 for(u64 n=1;n<=N;n++){ u64 x=n,s=1; while(x>1){u64 p=spf[x];u64 pp=1,t=1;while(x%p==0){x/=p;pp*=p;t+=pp;} s*=t;}
   u64 d=n/__gcd(n,s); if(practical(d) && !practical(n)){printf("COUNTEREX n=%llu den=%llu\n",n,d); if(++cnt>20)break;} }
 printf("done %llu\n",N);}
