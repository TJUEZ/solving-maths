// Kimberling 13 simulator with hierarchical bitsets: skips full regions, near-linear in practice.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long long ll;
struct BS{ // bit=1 means taken; level k+1 bit = level-k word is full
  vector<vector<u64>> L; 
  BS(ll n){ll w=n/64+2;while(1){L.emplace_back(w,0);if(w<=1)break;w=w/64+1;}}
  inline bool get(ll i)const{return L[0][i>>6]>>(i&63)&1;}
  inline void set(ll i){for(size_t l=0;l<L.size();l++){u64&w=L[l][i>>6];w|=1ull<<(i&63);if(~w)break;i>>=6;}}
  inline ll nextzero(ll i)const{ // smallest zero >= i
    size_t l=0;while(1){ll q=i>>6;u64 z=~L[l][q]&(~0ull<<(i&63));
      if(z){i=(q<<6)|__builtin_ctzll(z);while(l){l--;i=(i<<6)|__builtin_ctzll(~L[l][i]);}return i;}
      i=q+1;l++;}}
  inline u64 word(ll i)const{ll q=i>>6;int r=i&63;return r?(L[0][q]>>r)|(L[0][q+1]<<(64-r)):L[0][q];}
};
int main(int c,char**v){ll N=atoll(v[1]);double fac=c>2?atof(v[2]):2.1;ll M=(ll)(fac*N)+1000;
 BS V(M+200),R(M+200),D(M+200),U(M+200);
 auto vis=[&](ll x){V.set(x);R.set(M-x);};
 V.set(0);D.set(0);U.set(0);for(ll i=M+1;i<M+190;i++)R.set(i);R.set(M);
 ll x=1;vis(1);ll ln=1,lp=1,low=2,mx=1;int run=0;ll probes=0,maxp=0,rep=1000000;
 double best3=0;clock_t t0=clock();
 for(ll k=1;k<N;k++){
  if(D.get(ln))ln=D.nextzero(ln);if(U.get(lp))lp=U.nextzero(lp);if(V.get(low))low=V.nextzero(low);
  ll lim=x-low,s=ln,off=M-x,f=0,p=0;
  while(s<=lim){p++;s=D.nextzero(s);if(s>lim)break;ll t=R.nextzero(s+off)-off;if(t==s){f=s;break;}s=t;if(s>lim)break;
    u64 z=~(D.word(s)|R.word(s+off));if(z){s+=__builtin_ctzll(z);if(s<=lim)f=s;break;}s+=64;}
  probes+=p;maxp=max(maxp,p);
  if(f){D.set(f);x-=f;run=run<0?run-1:-1;
    if(run==-1&&ln>100){double r=double(x-low)/ln;if(r>best3){best3=r;}}
    if(run<=-2)printf("k=%lld --%d to %lld s=%lld ln=%lld lp=%lld low=%lld mx=%lld ratio2=%.4f\n",k,-run,x,f,ln,lp,low,mx,double(x-low)/ln);
    if(run<=-3){printf("COUNTEREXAMPLE (3) at k=%lld\n",k);fflush(stdout);}
  }else{ll h=lp;while(1){p++;h=U.nextzero(h);ll t=V.nextzero(x+h)-x;if(t==h)break;h=t;
      u64 z=~(U.word(h)|V.word(x+h));if(z){h+=__builtin_ctzll(z);break;}h+=64;}
    if(x+h>=M){printf("array too small k=%lld\n",k);return 1;}
    U.set(h);x+=h;run=run>0?run+1:1;
    if(run>=3){printf("COUNTEREXAMPLE (4) at k=%lld\n",k);fflush(stdout);}
    if(run>=2){vis(x);ll av=0,o=M-x,lm=x-low;for(ll s=ln;s<=lm;s+=64){u64 z=~(D.word(s)|R.word(s+o));if(lm-s<63)z&=(2ull<<(lm-s))-1;av+=__builtin_popcountll(z);}
      printf("k=%lld ++%d to %lld h=%lld ln=%lld lp=%lld low=%lld mx=%lld avail/k=%.5f x/k=%.4f\n",k,run,x,h,ln,lp,low,mx,double(av)/k,double(x)/k);}
  }
  vis(x);mx=max(mx,x);
  if(k==rep){printf("# k=%lld probes/k=%.2f maxp=%lld best3=%.5f low=%lld ln=%lld lp=%lld mx/k=%.4f t=%.1fs\n",k,double(probes)/k,maxp,best3,low,ln,lp,double(mx)/k,double(clock()-t0)/CLOCKS_PER_SEC);fflush(stdout);rep=k*5/4;maxp=0;}
 }
 printf("DONE %lld best3=%.5f low=%lld t=%.1f\n",N,best3,low,double(clock()-t0)/CLOCKS_PER_SEC);}
