// random finite starts: longest time the smallest unused positive step (lp) / negative step (ln) stays the same, relative to time
#define main main0
#include "fast.cpp"
#undef main
int main(int c,char**v){ll N=atoll(v[1]);int seed=atoi(v[2]);int RUNS=atoi(v[3]);int SM=atoi(v[4]);mt19937_64 g(seed*104729+7);ll M=(ll)(3*N)+2000;
 for(int run=1;run<=RUNS;run++){
  BS V(M+200),R(M+200),D(M+200),U(M+200);auto vis=[&](ll x){V.set(x);R.set(M-x);};
  V.set(0);D.set(0);U.set(0);for(ll i=M+1;i<M+190;i++)R.set(i);R.set(M);
  int S=5+g()%SM;for(int i=1;i<=S;i++){if(g()%2)vis(i);if(g()%2)D.set(i);if(g()%2)U.set(i);}
  ll x=1+g()%S;vis(x);ll ln=1,lp=1,low=1;ll klp=0,kln=0;double wp=0,wn=0;ll wpv=0,wpk1=0,wpk2=0,wnv=0,wnk1=0,wnk2=0;
  for(ll k=1;k<N;k++){
   if(D.get(ln)){ll nl=D.nextzero(ln); if(k>1000){double r=double(k)/(kln+1);if(r>wn){wn=r;wnv=ln;wnk1=kln;wnk2=k;}} ln=nl;kln=k;}
   if(U.get(lp)){ll nl=U.nextzero(lp); if(k>1000){double r=double(k)/(klp+1);if(r>wp){wp=r;wpv=lp;wpk1=klp;wpk2=k;}} lp=nl;klp=k;}
   if(V.get(low))low=V.nextzero(low);
   ll lim=x-low,s=ln,off=M-x,f=0;
   while(s<=lim){s=D.nextzero(s);if(s>lim)break;ll t=R.nextzero(s+off)-off;if(t==s){f=s;break;}s=t;}
   if(f){D.set(f);x-=f;}
   else{ll h=lp;while(1){h=U.nextzero(h);ll t=V.nextzero(x+h)-x;if(t==h)break;h=t;}
    if(x+h>=M){printf("overflow\n");break;}U.set(h);x+=h;}
   vis(x);}
  printf("seed %d run %d S %d: lp final %lld (unchanged since k=%lld, N/k=%.2f) worst lp ratio %.2f (lp=%lld k %lld..%lld) | ln final %lld (since k=%lld, N/k=%.2f) worst ln ratio %.2f (ln=%lld k %lld..%lld)\n",
    seed,run,S,lp,klp,double(N)/(klp+1),wp,wpv,wpk1,wpk2,ln,kln,double(N)/(kln+1),wn,wnv,wnk1,wnk2);
  fflush(stdout);}
}
