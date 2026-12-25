// iterate f(n)=n+1+sum of distinct prime factors p<n, from 5 starts; report common values
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128;
u64 mm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
u64 pw(u64 b,u64 e,u64 m){u64 r=1;b%=m;while(e){if(e&1)r=mm(r,b,m);b=mm(b,b,m);e>>=1;}return r;}
bool isp(u64 n){if(n<2)return false;for(u64 p:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%p==0)return n==p;}
 u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(u64 a:{2,3,5,7,11,13,17,19,23,29,31,37}){u64 x=pw(a,d,n);if(x==1||x==n-1)continue;bool ok=false;for(int i=1;i<s;i++){x=mm(x,x,n);if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
mt19937_64 rng(1);
u64 rho(u64 n){if(n%2==0)return 2;for(;;){u64 x=rng()%n,y=x,c=rng()%(n-1)+1,d=1;auto f=[&](u64 v){return (mm(v,v,n)+c)%n;};
 while(d==1){x=f(x);y=f(f(y));d=__gcd(x>y?x-y:y-x,n);} if(d!=n)return d;}}
void fac(u64 n,set<u64>&s){if(n==1)return;if(isp(n)){s.insert(n);return;}
 for(u64 p:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}) if(n%p==0){s.insert(p);while(n%p==0)n/=p;return fac(n,s);}
 u64 d=rho(n);fac(d,s);fac(n/d,s);}
u64 f(u64 n){set<u64> s;fac(n,s);u64 t=0;for(u64 p:s)if(p<n)t+=p;return n+1+t;}
int main(int c,char**v){u64 X=strtoull(v[1],0,10);
 vector<u64> st={1,393,412,668,932}, cur=st; vector<u64> cnt(5,1);
 // advance smallest; check equality
 for(;;){ int i=min_element(cur.begin(),cur.end())-cur.begin(); u64 m=cur[i]; if(m>X)break;
   for(int j=0;j<5;j++) if(j!=i&&cur[j]==m){printf("MERGE starts %llu %llu at %llu (steps %llu %llu)\n",st[i],st[j],m,cnt[i],cnt[j]);fflush(stdout);return 0;}
   cur[i]=f(m);cnt[i]++; }
 for(int j=0;j<5;j++)printf("start %llu terms %llu last %llu\n",st[j],cnt[j],cur[j]);
}
