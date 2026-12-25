#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128;
u64 sqpp(u64 p,int e){ // number of squares mod p^e
  u64 cnt=1; for(int j=0;2*j<e;j++){int m=e-2*j; u64 U; if(p==2){U=(m<=2)?1:(1ULL<<(m-3));} else {u64 pm=1;for(int i=0;i<m;i++)pm*=p; U=(pm/p*(p-1))/2;} cnt+=U;} return cnt;}
int main(int c,char**v){u64 N=atoll(v[1]);
 // brute check small
 for(u64 n=2;n<=3000;n++){ set<u64> s; for(u64 k=0;k<n;k++) s.insert(k*k%n); u64 x=n,a=1; for(u64 p=2;p*p<=x;p++) if(x%p==0){int e=0;while(x%p==0){x/=p;e++;}a*=sqpp(p,e);} if(x>1)a*=sqpp(x,1); if(a!=s.size()){printf("formula fail %llu\n",n);return 1;}}
 vector<uint32_t> spf(N+1,0); for(u64 i=2;i<=N;i++) if(!spf[i]) for(u64 j=i;j<=N;j+=i) if(!spf[j]) spf[j]=i;
 for(u64 n=2;n<=N;n++){ u64 x=n,a=1; bool prime=(spf[n]==n); while(x>1){u64 p=spf[x];int e=0;while(x%p==0){x/=p;e++;}a*=sqpp(p,e);} 
   u128 m=(u128)a*(a-1); bool cond = (m==0)? false : (((u128)n*n-1)%m==0);
   if(m==0) cond=false;
   bool odd_prime = prime && n!=2;
   if(cond!=odd_prime) printf("MISMATCH n=%llu a=%llu prime=%d cond=%d\n",n,a,(int)prime,(int)cond);}
 printf("done %llu\n",N);}
