// random finite starts: does the smallest unvisited position (low) ever stay stuck for a long time? and how does rises-falls drift?
#define main main0
#include "fast.cpp"
#undef main
int main(int c,char**v){ll N=atoll(v[1]);int seed=atoi(v[2]);int RUNS=atoi(v[3]);int SM=atoi(v[4]);mt19937_64 g(seed*104729+7);ll M=(ll)(3*N)+2000;
 for(int run=1;run<=RUNS;run++){
  BS V(M+200),R(M+200),D(M+200),U(M+200);auto vis=[&](ll x){V.set(x);R.set(M-x);};
  V.set(0);D.set(0);U.set(0);for(ll i=M+1;i<M+190;i++)R.set(i);R.set(M);
  int S=5+g()%SM;for(int i=1;i<=S;i++){if(g()%2)vis(i);if(g()%2)D.set(i);if(g()%2)U.set(i);}
  ll x=1+g()%S;vis(x);ll ln=1,lp=1,low=1;ll rises=0,falls=0;ll lowchg=0;double worst=0;ll wk1=0,wk2=0,wlow=0;ll mindrift=0,maxdrift=0;
  for(ll k=1;k<N;k++){if(D.get(ln))ln=D.nextzero(ln);if(U.get(lp))lp=U.nextzero(lp);
   if(V.get(low)){ll nl=V.nextzero(low); if(k>1000){double r=double(k)/double(lowchg+1);if(r>worst){worst=r;wk1=lowchg;wk2=k;wlow=low;}} low=nl;lowchg=k;}
   ll lim=x-low,s=ln,off=M-x,f=0;
   while(s<=lim){s=D.nextzero(s);if(s>lim)break;ll t=R.nextzero(s+off)-off;if(t==s){f=s;break;}s=t;}
   if(f){D.set(f);x-=f;falls++;}
   else{ll h=lp;while(1){h=U.nextzero(h);ll t=V.nextzero(x+h)-x;if(t==h)break;h=t;}
    if(x+h>=M){printf("overflow\n");break;}U.set(h);x+=h;rises++;}
   vis(x);ll dr=rises-falls;if(k>1000){mindrift=min(mindrift,dr);maxdrift=max(maxdrift,dr);}}
  double cur=double(N)/double(lowchg+1);
  printf("seed %d run %d S %d: final low %lld (last change k=%lld, N/last=%.2f) worst stuck ratio %.2f (low=%lld from k=%lld to %lld) drift(r-f) final %lld min %lld max %lld\n",seed,run,S,low,lowchg,cur,worst,wlow,wk1,wk2,rises-falls,mindrift,maxdrift);
  fflush(stdout);}
}
