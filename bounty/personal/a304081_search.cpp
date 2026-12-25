// OEIS A304081 (Zhi-Wei Sun): n = p + 2^k + (1+(n mod 2))*5^m, p odd prime, 2^k+(1+(n mod 2))*5^m squarefree.
// Lists every n in [A,B) with no representation. usage: a304081 A B threads [H]
// Small shifts are handled with a sieve, survivors with deterministic Miller-Rabin.
// H=1 also prints the histogram of the exact number of representations (slow; use short ranges).
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
using namespace std; typedef unsigned long long u64; typedef __uint128_t u128;
static u64 pw(u64 a,u64 e,u64 m){u64 r=1;a%=m;for(;e;e>>=1,a=(u128)a*a%m)if(e&1)r=(u128)r*a%m;return r;}
static bool prime(u64 n){ if(n<2)return 0; for(u64 p:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%p==0)return n==p;}
 u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(u64 a:{2,3,5,7,11,13,17,19,23,29,31,37}){u64 x=pw(a,d,n);if(x==1||x==n-1)continue;bool c=1;for(int i=1;i<s&&c;i++){x=(u128)x*x%n;if(x==n-1)c=0;}if(c)return 0;}return 1;}
static bool sqfree(u64 n){for(u64 p=2;p*p*p<=n;p++){if(n%p==0){n/=p;if(n%p==0)return 0;}}u64 r=sqrtl((long double)n);while(r*r>n)r--;while((r+1)*(r+1)<=n)r++;return n==1||r*r!=n;}
int main(int c,char**v){u64 A=strtoull(v[1],0,10),B=strtoull(v[2],0,10);int T=atoi(v[3]);bool H=c>4&&atoi(v[4]);int MM=c>5?atoi(v[5]):0;
 vector<u64> S[2];for(int o=0;o<2;o++){for(u64 a=1;a<B;a*=2){int m=0;for(u64 b=1+o;a+b<B;b*=5)if(m++>=MM&&sqfree(a+b))S[o].push_back(a+b);}
  sort(S[o].begin(),S[o].end());}   // representations are counted as (k,m) pairs, so duplicates stay
 const u64 W=1<<20,L=1<<23; u64 R=sqrtl((long double)B)+2; vector<char> q(R+1,1);vector<u64> P;
 for(u64 i=2;i<=R;i++)if(q[i]){if(i>2)P.push_back(i);for(u64 j=i*i;j<=R;j+=i)q[j]=0;}
 atomic<u64> next{A};mutex M;map<int,u64> hist;u64 bad=0,surv=0;
 auto job=[&]{vector<char> s;map<int,u64> h;u64 sv=0;for(;;){u64 lo=next.fetch_add(L);if(lo>=B)break;u64 hi=min(B,lo+L);
  u64 base=lo>W?lo-W:0;s.assign(hi-base,1);
  for(u64 p:P){if(p*p>=hi)break;u64 j=max(p*p,(base+p-1)/p*p);if(!(j&1))j+=p;for(;j<hi;j+=2*p)s[j-base]=0;}
  for(u64 x=base;x<hi&&x<3;x++)s[x-base]=0; for(u64 x=base+(base&1);x<hi;x+=2)s[x-base]=0;
  for(u64 n=lo;n<hi;n++){auto&Z=S[n&1];int cnt=0;size_t i=0;
   for(;i<Z.size()&&Z[i]<=W&&Z[i]<n&&n-Z[i]>=base;i++)if(s[n-Z[i]-base]){cnt++;if(!H)break;}
   if(!cnt||H){if(!cnt)sv++;for(;i<Z.size()&&Z[i]<n;i++){u64 x=n-Z[i];if((x&1)&&prime(x)){cnt++;if(!H)break;}}}
   if(!cnt){lock_guard<mutex> g(M);bad++;printf("ZERO %llu\n",n);fflush(stdout);} if(H)h[cnt]++;}}
  lock_guard<mutex> g(M);surv+=sv;for(auto&x:h)hist[x.first]+=x.second;};
 vector<thread> t;for(int i=0;i<T;i++)t.emplace_back(job);for(auto&x:t)x.join();
 printf("range [%llu,%llu) zeros %llu sieve-survivors %llu\n",A,B,bad,surv);int k=0;for(auto&x:hist){printf("%d:%llu ",x.first,x.second);if(++k>14)break;}puts("");}
