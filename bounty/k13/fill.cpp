// how does the smallest unvisited position (low) get filled? standard start (or random start if seed>0)
#define main main0
#include "fast.cpp"
#undef main
int main(int c,char**v){ll N=atoll(v[1]);int seed=c>2?atoi(v[2]):0;ll M=(ll)(3*N)+2000;mt19937_64 g(seed*104729+7);
  BS V(M+200),R(M+200),D(M+200),U(M+200);auto vis=[&](ll x){V.set(x);R.set(M-x);};
  V.set(0);D.set(0);U.set(0);for(ll i=M+1;i<M+190;i++)R.set(i);R.set(M);
  ll x=1;
  if(seed>0){int S=5+g()%80;for(int i=1;i<=S;i++){if(g()%2)vis(i);if(g()%2)D.set(i);if(g()%2)U.set(i);} x=1+g()%S;}
  vis(x);ll ln=1,lp=1,low=1;ll kstart=0;
  // stats
  ll nfill=0,nfall=0,nrise=0,nfall_ln=0;double maxratio=0;map<int,ll> hist; ll maxgap_minus_ln=0; double maxu=0;
  for(ll k=1;k<N;k++){if(D.get(ln))ln=D.nextzero(ln);if(U.get(lp))lp=U.nextzero(lp);
   if(V.get(low)){low=V.nextzero(low);kstart=k;}
   ll lim=x-low,s=ln,off=M-x,f=0;
   while(s<=lim){s=D.nextzero(s);if(s>lim)break;ll t=R.nextzero(s+off)-off;if(t==s){f=s;break;}s=t;}
   ll xo=x; int typ;
   if(f){D.set(f);x-=f;typ=-1;}
   else{ll h=lp;while(1){h=U.nextzero(h);ll t=V.nextzero(x+h)-x;if(t==h)break;h=t;}
    if(x+h>=M){printf("overflow\n");break;}U.set(h);x+=h;typ=1;}
   if(x==low && k>1000){nfill++; double r=double(k)/double(kstart); if(r>maxratio)maxratio=r; hist[(int)(r*10)]++;
      if(typ<0){nfall++; if(f==ln) nfall_ln++;} else nrise++;
      if(typ<0 && (f-ln)>maxgap_minus_ln) maxgap_minus_ln=f-ln;
      double u=double(xo-low)/double(ln); if(typ<0 && u>maxu) maxu=u;}
   vis(x);}
  printf("N=%lld seed=%d fills=%lld byfall=%lld (with s=ln: %lld) byrise=%lld maxratio k_fill/k_start=%.3f max(s-ln)=%lld max (x-low)/ln at fill=%.3f\n",N,seed,nfill,nfall,nfall_ln,nrise,maxratio,maxgap_minus_ln,maxu);
  for(auto&p:hist) printf("  ratio [%.1f,%.1f): %lld\n",p.first/10.0,(p.first+1)/10.0,p.second);
}
