// follow the hole with the largest k_fill/k_start ratio: summary of walk relative to the hole L
#define main main0
#include "fast.cpp"
#undef main
struct Sim{ll M;BS V,R,D,U;ll x,ln,lp,low;
 Sim(ll N,int seed):M(3*N+2000),V(M+200),R(M+200),D(M+200),U(M+200){x=1;ln=lp=low=1;mt19937_64 g(seed*104729+7);
  V.set(0);D.set(0);U.set(0);for(ll i=M+1;i<M+190;i++)R.set(i);R.set(M);
  if(seed>0){int S=5+g()%80;for(int i=1;i<=S;i++){if(g()%2)vis(i);if(g()%2)D.set(i);if(g()%2)U.set(i);} x=1+g()%S;} vis(x);}
 void vis(ll y){V.set(y);R.set(M-y);}
 // returns signed move
 ll step(){if(D.get(ln))ln=D.nextzero(ln);if(U.get(lp))lp=U.nextzero(lp);if(V.get(low))low=V.nextzero(low);
   ll lim=x-low,s=ln,off=M-x,f=0;
   while(s<=lim){s=D.nextzero(s);if(s>lim)break;ll t=R.nextzero(s+off)-off;if(t==s){f=s;break;}s=t;}
   if(f){D.set(f);x-=f;vis(x);return -f;}
   ll h=lp;while(1){h=U.nextzero(h);ll t=V.nextzero(x+h)-x;if(t==h)break;h=t;}
   U.set(h);x+=h;vis(x);return h;}
};
int main(int c,char**v){ll N=atoll(v[1]);int seed=atoi(v[2]);
 // pass 1: find hole with max ratio
 ll bestks=0,bestkf=0,bestL=0;double best=0;
 {Sim s(N,seed);ll ks=0,L=0;for(ll k=1;k<N;k++){ll lo=s.low; if(s.V.get(s.low)){}
   ll before=s.low; s.step(); if(s.low!=before){} 
   // after step, low not yet updated; check if x==low (hole filled)
   if(s.x==s.low&&k>1000){double r=double(k)/double(ks);if(r>best){best=r;bestks=ks;bestkf=k;bestL=s.low;}}
   if(s.V.get(s.low)){s.low=s.V.nextzero(s.low);ks=k;}
 }}
 printf("hole L=%lld became low at k=%lld, filled at k=%lld ratio %.3f\n",bestL,bestks,bestkf,best);
 // pass 2: replay and summarize
 Sim s(N,seed);ll falls=0,rises=0;ll lastfall_land=0;
 for(ll k=1;k<=bestkf;k++){ll mv=s.step();if(mv<0)falls++;else rises++;
   if(k>=bestks){
     ll low2=s.V.nextzero(bestL+1); // second free spot above L
     ll gL=s.x-bestL; bool gLused= gL< (ll)s.M && s.D.get(gL);
     if((k-bestks)%((bestkf-bestks)/40+1)==0 || k>bestkf-12)
       printf("k=%lld mv=%+lld x-L=%lld ln=%lld lp=%lld low2-L=%lld (x-L used? %d) (x-L)/ln=%.3f r-f=%lld maxfree-check\n",k,mv,gL,s.ln,s.lp,low2-bestL,(int)gLused,double(gL)/s.ln,rises-falls);
   }
   if(s.V.get(s.low))s.low=s.V.nextzero(s.low);
 }
}
