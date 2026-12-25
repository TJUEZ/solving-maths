// k in [1,K]: phi(k^2+1) == k*phi(k+1) with k+1 composite. Sieve k^2+1 by primes p<=K (p=2 or p=1 mod 4).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128;
u64 pw(u64 b,u64 e,u64 m){u64 r=1;b%=m;while(e){if(e&1)r=(u128)r*b%m;b=(u128)b*b%m;e>>=1;}return r;}
int main(int c,char**v){u64 K=atoll(v[1]);int T=atoi(v[2]); u64 S=1<<22;
 vector<char> comp(K+2,0); vector<uint32_t> pr; for(u64 i=2;i<=K+1;i++){ if(!comp[i]){pr.push_back(i); for(u64 j=i*i;j<=K+1;j+=i)comp[j]=1;} }
 vector<uint32_t> P,R; // p=1 mod 4 with root r (other root p-r)
 for(uint32_t p:pr) if(p%4==1){ u64 cc=2; while(pw(cc,(p-1)/2,p)==1)cc++; u64 r=pw(cc,(p-1)/4,p); P.push_back(p); R.push_back(min<u64>(r,p-r)); }
 fprintf(stderr,"primes %zu\n",P.size());
 u64 nseg=(K+S)/S; atomic<u64> nx(0); mutex mu;
 auto w=[&](){ vector<u64> rem(S), ph(S), rk1(S), phk1(S);
  for(;;){u64 s=nx++; if(s>=nseg)break; u64 a=s*S+1, b=min(K+1,a+S); u64 len=b-a; if(a>K)break;
   for(u64 i=0;i<len;i++){u64 k=a+i; rem[i]=k*k+1; ph[i]=1; rk1[i]=k+1; phk1[i]=1;}
   // p=2: k odd -> 2 || k^2+1
   for(u64 i=0;i<len;i++){u64 k=a+i; if(k&1){rem[i]/=2;} }
   for(size_t t=0;t<P.size();t++){u64 p=P[t]; for(int z=0;z<2;z++){u64 r=z?p-R[t]:R[t]; if(z&&r==R[t])continue;
     u64 st=a+((r+p-(a%p))%p); for(u64 k=st;k<b;k+=p){u64 i=k-a; u64 pp=1; while(rem[i]%p==0){rem[i]/=p;pp*=p;} ph[i]*=pp/p*(p-1);} } }
   // phi(k+1) via primes
   for(uint32_t p:pr){ if((u64)p>b) break; u64 st=((a+1+p-1)/p)*p; for(u64 m=st;m<=b;m+=p){u64 i=m-a-1; u64 pp=1; while(rk1[i]%p==0){rk1[i]/=p;pp*=p;} phk1[i]*=pp/p*(p-1);} }
   for(u64 i=0;i<len;i++){u64 k=a+i; u64 f=ph[i]; if(rem[i]>1) f*=(rem[i]-1); u64 g=phk1[i]; if(rk1[i]>1) g*=(rk1[i]-1);
     if(f==(u128)k*g && comp[k+1]) {lock_guard<mutex> l(mu); printf("HIT k=%llu\n",k); fflush(stdout);} } } };
 vector<thread> th; for(int t=0;t<T;t++)th.emplace_back(w); for(auto&t:th)t.join(); printf("done K=%llu\n",K);}
