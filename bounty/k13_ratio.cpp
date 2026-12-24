#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef long long ll; typedef uint64_t u;
int main(int c,char**v){ ll N=atoll(v[1]); ll M=((2*N+4000)/64+2)*64; ll W=M/64+40;
 vector<u>P(W),R(W),Dp(W),Dn(W); auto set=[&](vector<u>&A,ll i){A[i>>6]|=1ull<<(i&63);}; auto get=[&](vector<u>&A,ll i){return A[i>>6]>>(i&63)&1;};
 auto win=[&](vector<u>&A,ll i){ll w=i>>6;int s=i&63;return s?(A[w]>>s)|(A[w+1]<<(64-s)):A[w];};
 // first i>=from (i<lim) with bit i of A clear and bit off+i of B clear; else -1
 auto find=[&](vector<u>&A,vector<u>&B,ll off,ll from,ll lim)->ll{
  ll b=from; 
  { u m=~win(A,b)&~win(B,off+b); if(m){ll t=b+__builtin_ctzll(m);return t<lim?t:-1;} b=(b|63)+1; }
  int s=(off+b)&63; __m128i sr=_mm_cvtsi32_si128(s),sl=_mm_cvtsi32_si128(64-s); const u*pa=&A[b>>6]; const u*pb=&B[(off+b)>>6]; __m256i ones=_mm256_set1_epi64x(-1);
  while(b<lim){ __m256i a0=_mm256_loadu_si256((__m256i*)pa),a1=_mm256_loadu_si256((__m256i*)(pa+4));
   __m256i b0=_mm256_or_si256(_mm256_srl_epi64(_mm256_loadu_si256((__m256i*)pb),sr),_mm256_sll_epi64(_mm256_loadu_si256((__m256i*)(pb+1)),sl));
   __m256i b1=_mm256_or_si256(_mm256_srl_epi64(_mm256_loadu_si256((__m256i*)(pb+4)),sr),_mm256_sll_epi64(_mm256_loadu_si256((__m256i*)(pb+5)),sl));
   __m256i t=_mm256_and_si256(_mm256_or_si256(a0,b0),_mm256_or_si256(a1,b1));
   if(!_mm256_testc_si256(t,ones)){ for(int j=0;j<8;j++){u m=~win(A,b+64*j)&~win(B,off+b+64*j); if(m){ll q=b+64*j+__builtin_ctzll(m);return q<lim?q:-1;}} }
   b+=512;pa+=8;pb+=8;}
  return -1;};
 ll x=1,ln=1,lp=1,lowP=1; auto mark=[&](ll y){set(P,y);set(R,M-y);}; mark(1); mark(0);
 int run=0,ls=0; double rmax=0,rd=0,oct=0; ll nr3=0,nd=0,near=0,ylast=0;  ll cnt[2][20]={}; ll nx=2; int trip=0;
 for(ll k=2;k<=N;k++){ while(get(Dn,ln))ln++; while(get(Dp,lp))lp++; while(get(P,lowP))lowP++;
  ll lim=x-lowP+1; if(ls>0){double r=double(x-lowP)/ln; if(r>oct)oct=r; if(r>=3)nr3++; if(r>rmax){rmax=r;if(k>1000)printf("new max r=%.4f k=%lld y=%lld low=%lld ln=%lld\n",r,k,x,lowP,ln);} ylast=x;}
  if(ls<0&&run==2){nd++; double q=double(x-lowP)/ln; if(q>rd){rd=q;printf("  double-down q=%.4f k=%lld x=%lld low=%lld ln=%lld\n",q,k,x,lowP,ln);} if(q>=1)near++;} ll h=(ln<lim)?find(Dn,R,M-x,ln,lim):-1; int g;
  if(h>0){set(Dn,h);x-=h;g=-1;} else {h=find(Dp,P,x,lp,(ll)4e18); set(Dp,h);x+=h;g=1;}
  if(x>=M-2000){printf("overflow k=%lld x=%lld\n",k,x);return 1;} mark(x);
  if(g==ls)run++; else {if(ls)cnt[ls<0][min(run,19)]++; run=1; ls=g;}
  if(run>=3&&trip++<50){printf("TRIPLE run %d sign %d at k=%lld x=%lld h=%lld lp=%lld ln=%lld lowP=%lld\n",run,g,k,x,h,lp,ln,lowP);fflush(stdout);}
  if(k==nx||k==N||k%5000000==0){if(k==nx)nx*=2; printf("[oct r=%.4f n(r>=3)=%lld doubles=%lld q>=1:%lld] ",oct,nr3,nd,near); oct=0; printf("k=%lld x=%lld lp=%lld ln=%lld lowP=%lld | + %lld %lld %lld | - %lld %lld %lld\n",k,x,lp,ln,lowP,cnt[0][1],cnt[0][2],cnt[0][3],cnt[1][1],cnt[1][2],cnt[1][3]);fflush(stdout);}
 }}
