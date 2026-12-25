// smallest prime factor p<=B of 2^q-1 for primes 3<=q<=Q (p = 2kq+1, p = +-1 mod 8)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128;
u64 pw(u64 b,u64 e,u64 m){u64 r=1;b%=m;while(e){if(e&1)r=(u128)r*b%m;b=(u128)b*b%m;e>>=1;}return r;}
int main(int c,char**v){u64 Q=atoll(v[1]),B=atoll(v[2]);int T=atoi(v[3]);
 vector<char> s(Q+1,1); vector<u64> ps; for(u64 i=2;i<=Q;i++) if(s[i]){ if(i>2)ps.push_back(i); for(u64 j=i*i;j<=Q;j+=i)s[j]=0;}
 vector<u64> res(ps.size(),0); atomic<size_t> nx(0);
 auto w=[&](){for(;;){size_t i=nx++; if(i>=ps.size())break; u64 q=ps[i];
   for(u64 p=2*q+1;p<=B;p+=2*q){u64 r=p&7; if(r!=1&&r!=7)continue; if(pw(2,q,p)==1){res[i]=p;break;}}}};
 vector<thread> th; for(int t=0;t<T;t++)th.emplace_back(w); for(auto&t:th)t.join();
 for(size_t i=0;i<ps.size();i++) printf("%llu %llu\n",ps[i],res[i]);
}
