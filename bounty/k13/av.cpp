#define main main0
#include "fast.cpp"
#undef main
int main(int c,char**v){ll N=atoll(v[1]);int seed=atoi(v[2]);double T=atof(v[3]);int SM=atoi(v[4]);mt19937_64 g(seed*7919);ll M=(ll)(3*N)+2000;clock_t t0=clock();
 ll runs=0,n2=0;map<int,ll> late;struct W{double r;ll k,x0,h1,x1,h2,x2,low,ln,lp,mD,mx,av;int run;};vector<W> ws;double mn[40];fill(mn,mn+40,9);
 while(double(clock()-t0)/CLOCKS_PER_SEC<T){runs++;
  BS V(M+200),R(M+200),D(M+200),U(M+200);auto vis=[&](ll x){V.set(x);R.set(M-x);};
  V.set(0);D.set(0);U.set(0);for(ll i=M+1;i<M+190;i++)R.set(i);R.set(M);
  ll x=1,mD=0,mx=1;int S=5+g()%SM;for(int i=1;i<=S;i++){if(g()%2)vis(i);if(g()%2)D.set(i),mD=i;if(g()%2)U.set(i);}x=1+g()%S;mx=S;
  vis(x);ll ln=1,lp=1,low=1;int run=0;ll x0=0,h1=0,lu=0;
  for(ll k=1;k<N;k++){
   if(D.get(ln))ln=D.nextzero(ln);if(U.get(lp))lp=U.nextzero(lp);if(V.get(low))low=V.nextzero(low);
   ll lim=x-low,s=ln,off=M-x,f=0;
   while(s<=lim){s=D.nextzero(s);if(s>lim)break;ll t=R.nextzero(s+off)-off;if(t==s){f=s;break;}s=t;}
   if(f){D.set(f);x-=f;run=run<0?run-1:-1;mD=max(mD,f);vis(x);}
   else{ll xo=x,h=lp;while(1){h=U.nextzero(h);ll t=V.nextzero(x+h)-x;if(t==h)break;h=t;}
    if(x+h>=M)break;U.set(h);x+=h;run=run>0?run+1:1;vis(x);if(run==1){x0=xo;h1=h;}if(run>=3)lu=k;
    if(run==2){n2++;ll l2=V.get(low)?V.nextzero(low):low;ll a=0,o=M-x,lm=x-l2;for(ll s=ln;s<=lm;s+=64){u64 z=~(D.word(s)|R.word(s+o));if(lm-s<63)z&=(2ull<<(lm-s))-1;a+=__builtin_popcountll(z);}
      double r=double(a)/k;int b=log2(k);mn[b]=min(mn[b],r);if(k>3000){ws.push_back({r,k,x0,h1,xo,h,x,l2,ln,lp,mD,mx,a,(int)runs});if(ws.size()>20000){sort(ws.begin(),ws.end(),[](const W&a,const W&b){return a.r<b.r;});ws.resize(50);}}}}
   mx=max(mx,x);}
  if(lu)late[(int)log2(lu)]++;}
 sort(ws.begin(),ws.end(),[](const W&a,const W&b){return a.r<b.r;});
 printf("RUNS %lld n2 %lld\n",runs,n2);for(auto&p:late)printf("LATE %d %lld\n",p.first,p.second);
 for(int b=0;b<30;b++)if(mn[b]<9)printf("MIN %d %.5f\n",b,mn[b]);
 for(int i=0;i<4&&i<(int)ws.size();i++){auto&w=ws[i];printf("W %.5f k=%lld x0=%lld h1=%lld x1=%lld h2=%lld x2=%lld low=%lld ln=%lld lp=%lld mD=%lld mx=%lld av=%lld seed=%d run=%d\n",w.r,w.k,w.x0,w.h1,w.x1,w.h2,w.x2,w.low,w.ln,w.lp,w.mD,w.mx,w.av,seed,w.run);}}
