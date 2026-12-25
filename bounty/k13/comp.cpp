#define main main0
#include "fast.cpp"
#undef main
int main(int c,char**v){ll N=atoll(v[1]);ll M=(ll)(1.8*N)+1000;
  BS V(M+200),R(M+200),D(M+200),U(M+200);auto vis=[&](ll x){V.set(x);R.set(M-x);};
  V.set(0);D.set(0);U.set(0);for(ll i=M+1;i<M+190;i++)R.set(i);R.set(M);
  ll x=1;vis(x);ll ln=1,lp=1,low=1;
  for(ll k=1;k<N;k++){
   if(D.get(ln))ln=D.nextzero(ln);if(U.get(lp))lp=U.nextzero(lp);if(V.get(low))low=V.nextzero(low);
   ll lim=x-low,s=ln,off=M-x,f=0;
   while(s<=lim){s=D.nextzero(s);if(s>lim)break;ll t=R.nextzero(s+off)-off;if(t==s){f=s;break;}s=t;}
   if(f){D.set(f);x-=f;}else{ll h=lp;while(1){h=U.nextzero(h);ll t=V.nextzero(x+h)-x;if(t==h)break;h=t;}U.set(h);x+=h;}
   vis(x);}
  auto dump=[&](BS&B,const char*n){string s;ll runs=0;ll last=0;map<ll,ll> gaps;for(ll i=1;i<M;i++){if(B.get(i)!=B.get(i-1)){runs++;gaps[i-last]++;last=i;}s+=B.get(i)?'1':'0';}
    ofstream(string(n)+"_"+v[1])<<s;printf("%s N=%lld runs=%lld distinct lengths=%zu\n",n,N,runs,gaps.size());};
  dump(V,"V");dump(D,"D");dump(U,"U");}
