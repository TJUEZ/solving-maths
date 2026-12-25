#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){ll N=atoll(v[1]); ll a0=0,a1=1; vector<ll> z={0}; ll mx=1,pos=1,neg=0; ll lastsign=0, cross=0;
 for(ll n=2;n<=N;n++){ ll a2=(a1^n)-a0; a0=a1;a1=a2; if(a2==0){z.push_back(n); if(z.size()<=20)printf("zero at %lld\n",n);} if(llabs(a2)>mx)mx=llabs(a2); if(a2>0)pos++; else if(a2<0)neg++;
  if((n&(n-1))==0 && n>=(1LL<<20)) printf("n=%lld a=%lld zeros=%zu pos-neg=%lld max=%lld\n",n,a2,z.size(),pos-neg,mx);}
 printf("total zeros %zu\n",z.size());}
