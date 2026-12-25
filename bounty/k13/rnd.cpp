// random finite starts of the Kimberling-13 rule; reports late triples
#define main main0
#include "fast.cpp"
#undef main
int main(int c,char**v){ll N=atoll(v[1]);int seed=atoi(v[2]);double T=atof(v[3]);mt19937_64 g(seed);ll M=(ll)(3*N)+2000;clock_t t0=clock();
 ll runs=0;map<int,ll> hu,hd;ll early=0;double mr2=0,mav=1e9;
 while(double(clock()-t0)/CLOCKS_PER_SEC<T){runs++;
  BS V(M+200),R(M+200),D(M+200),U(M+200);auto vis=[&](ll x){V.set(x);R.set(M-x);};
  V.set(0);D.set(0);U.set(0);for(ll i=M+1;i<M+190;i++)R.set(i);R.set(M);
  int S=5+g()%80;for(int i=1;i<=S;i++){if(g()%2)vis(i);if(g()%2)D.set(i);if(g()%2)U.set(i);}
  ll x=1+g()%S;vis(x);ll ln=1,lp=1,low=1;int run=0;ll lu=0,ld=0;
  for(ll k=1;k<N;k++){if(D.get(ln))ln=D.nextzero(ln);if(U.get(lp))lp=U.nextzero(lp);if(V.get(low))low=V.nextzero(low);
   ll lim=x-low,s=ln,off=M-x,f=0;
   while(s<=lim){s=D.nextzero(s);if(s>lim)break;ll t=R.nextzero(s+off)-off;if(t==s){f=s;break;}s=t;}
   if(f){D.set(f);x-=f;run=run<0?run-1:-1;if(run<=-3)ld=k;if(run==-2&&k>5000)mr2=max(mr2,double(x-low)/ln);}
   else{ll h=lp;while(1){h=U.nextzero(h);ll t=V.nextzero(x+h)-x;if(t==h)break;h=t;}
    if(x+h>=M)break;U.set(h);x+=h;run=run>0?run+1:1;if(run>=3)lu=k;}
   vis(x);}
  if(lu>1000){hu[(int)log2(lu)]++;printf("UP3 seed %d run %lld k=%lld\n",seed,runs,lu);}
  if(ld>1000){hd[(int)log2(ld)]++;printf("DOWN3 seed %d run %lld k=%lld\n",seed,runs,ld);}}
 printf("runs %lld maxratio2 %.4f\n",runs,mr2);}
