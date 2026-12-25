// Fast search for counterexamples to Sun's conjecture in OEIS A304081 (see a304081_search.cpp).
// Bit-parallel: odd-only prime bitset, OR of its shifts by all admissible 2^k+(1+n%2)*5^m <= W,
// then deterministic Miller-Rabin for the survivors. usage: a304081_fast A B threads [minm]
// minm>0 drops small m: a weakened problem that has zeros, used to compare the two programs
#include <bits/stdc++.h>
#include <thread>
#include <mutex>
#include <atomic>
using namespace std; typedef unsigned long long u64; typedef __uint128_t u128;
static u64 pw(u64 a,u64 e,u64 m){u64 r=1;a%=m;for(;e;e>>=1,a=(u128)a*a%m)if(e&1)r=(u128)r*a%m;return r;}
static bool sprp(u64 n,u64 a){u64 d=n-1;int s=__builtin_ctzll(d);d>>=s;u64 x=pw(a,d,n);if(x==1||x==n-1)return 1;
 while(--s>0){x=(u128)x*x%n;if(x==n-1)return 1;}return 0;}
static bool prime(u64 n){if(n<2)return 0;for(u64 p:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%p==0)return n==p;}
 for(u64 a:{2,3,5,7,11,13,17,19,23,29,31,37})if(!sprp(n,a))return 0;return 1;}
static bool sqfree(u64 n){for(u64 p=2;p*p*p<=n;p++)if(n%p==0){n/=p;if(n%p==0)return 0;}
 u64 r=sqrtl((long double)n);while(r*r>n)r--;while((r+1)*(r+1)<=n)r++;return n==1||r*r!=n;}
int main(int c,char**v){u64 A=strtoull(v[1],0,10),B=strtoull(v[2],0,10);int T=atoi(v[3]),MM=c>4?atoi(v[4]):0;
 const u64 SEG=1ull<<27, W=1ull<<25, SB=1ull<<21; // SEG numbers per job, W shift window, SB bits per sieve block
 A=A/128*128; if(A<2*W){puts("A must exceed 2^26");return 1;}
 vector<u64> S[2],Sm[2],Lg[2];
 for(int o=0;o<2;o++){for(u64 a=2;a<B;a*=2){int m=0;for(u64 b=1+o;a+b<B;b*=5)if(m++>=MM&&sqfree(a+b))S[o].push_back(a+b);}
  sort(S[o].begin(),S[o].end());S[o].erase(unique(S[o].begin(),S[o].end()),S[o].end());
  for(u64 s:S[o])(s<=W-128?Sm:Lg)[o].push_back(s);}
 u64 R=sqrtl((long double)B)+2;vector<char> q(R+1,1);vector<u64> P;
 for(u64 i=2;i<=R;i++)if(q[i]){if(i>2)P.push_back(i);for(u64 j=i*i;j<=R;j+=i)q[j]=0;}
 atomic<u64> next{A};mutex M;u64 bad=0,surv=0,done=0;
 auto job=[&]{u64 bits=(SEG+W)/2;vector<u64> s(bits/64+2),cov(SEG/128);vector<u64> nx(P.size());u64 sv=0;
  for(;;){u64 lo=next.fetch_add(SEG);if(lo>=B)break;u64 base=lo-W; // bit i <-> base+2i+1
   fill(s.begin(),s.end(),~0ull);
   for(size_t i=0;i<P.size();i++){u64 p=P[i],j=max(p*p,(base/p+1)*p);if(!(j&1))j+=p;nx[i]=(j-base-1)/2;}
   for(u64 e=SB;;e+=SB){u64 E=min(e,bits);for(size_t i=0;i<P.size();i++){u64 p=P[i],j=nx[i];for(;j<E;j+=p)s[j>>6]&=~(1ull<<(j&63));nx[i]=j;}if(E==bits)break;}
   for(int o=0;o<2;o++){fill(cov.begin(),cov.end(),0);
    // n=lo+2t+o ; x=n-s ; bit (x-base-1)/2 = W/2 + t - (s+1-o)/2
    for(u64 z:Sm[o]){u64 d=W/2-(z+1-o)/2,w=d>>6,r=d&63;const u64*a=s.data()+w;u64*C=cov.data();size_t n=cov.size();
     if(r)for(size_t i=0;i<n;i++)C[i]|=(a[i]>>r)|(a[i+1]<<(64-r));else for(size_t i=0;i<n;i++)C[i]|=a[i];}
    for(size_t i=0;i<cov.size();i++)for(u64 m=~cov[i];m;m&=m-1){u64 n=lo+2*(64*i+__builtin_ctzll(m))+o;if(n>=B)break;sv++;
     bool ok=0;for(u64 z:Lg[o]){if(z+3>n)break;if(prime(n-z)){ok=1;break;}}
     if(!ok){lock_guard<mutex> g(M);bad++;printf("ZERO %llu\n",n);fflush(stdout);}}}
   lock_guard<mutex> g(M);if(++done%1000==0){fprintf(stderr,"done %llu segments, about %.3Le\n",done,(long double)A+done*SEG);}}
  lock_guard<mutex> g(M);surv+=sv;};
 vector<thread> t;for(int i=0;i<T;i++)t.emplace_back(job);for(auto&x:t)x.join();
 printf("range [%llu,%llu) zeros %llu survivors %llu\n",A,B,bad,surv);}
