// simulated annealing on WOWII 177,180,182,183 slacks (n<=26)
#include <bits/stdc++.h>
using namespace std; typedef unsigned u;
#define pc __builtin_popcount
int n;u N[32],full;mt19937 rng;
int al(u P){int bv=-1,bd=0;u iso=0;for(u x=P;x;x&=x-1){int v=__builtin_ctz(x);int d=pc(N[v]&P);if(d==0)iso|=1u<<v;else if(d==1)return 1+al(P&~N[v]&~(1u<<v));else if(d>bd)bd=d,bv=v;}if(iso)return pc(iso)+al(P&~iso);if(bv<0)return 0;return max(1+al(P&~N[bv]&~(1u<<bv)),al(P&~(1u<<bv)));}
int bb;
void mis(u R,u P,u X){ // maximal indep sets
 if(!P&&!X){bb=max(bb,pc(R)+al(full&~R));return;} if(!P)return; 
 int best=-1,bc=99;for(u x=P|X;x;x&=x-1){int v=__builtin_ctz(x);int c=pc(P&(N[v]|1u<<v));if(c<bc)bc=c,best=v;}
 for(u x=P&(N[best]|1u<<best);x;x&=x-1){int v=__builtin_ctz(x);mis(R|1u<<v,P&~N[v]&~(1u<<v),X&~N[v]);P&=~(1u<<v);X|=1u<<v;}}
bool conn(){u c=1,f=1;while(f){u nx=0;for(u x=f;x;x&=x-1)nx|=N[__builtin_ctz(x)];f=nx&~c;c|=nx;}return (c&full)==full;}
// connected dominating set of size<=k : branch on undominated-with-connectivity : grow connected set
bool grow(u S,u D,u F,int k){ if(D==full)return true; if(k==0)return false; u fr=D&~S&~F; // candidates
 // bound
 int mx=0;for(u x=fr;x;x&=x-1)mx=max(mx,pc(N[__builtin_ctz(x)]&~D)); u far=0; if(mx==0&&!fr)return false; int un=pc(full&~D);int bm=0;for(int v=0;v<n;v++)bm=max(bm,pc(N[v]&~D));if(un>bm*k)return false;
 for(u x=fr;x;x&=x-1){int v=__builtin_ctz(x);if(grow(S|1u<<v,D|N[v],F,k-1))return true;F|=1u<<v;}return false;}
int gc(){ // some vertex of closed nbhd of min-degree vertex is in set
 int m=0;for(int v=1;v<n;v++)if(pc(N[v])<pc(N[m]))m=v;
 for(int k=1;k<=n;k++){u F=0;for(u x=N[m]|1u<<m;x;x&=x-1){int v=__builtin_ctz(x);if(grow(1u<<v,N[v]|1u<<v,F,k-1))return k;F|=1u<<v;}}return n;}
int sl[4];
void eval(){int dist[32][32],ecc[32],me=0;for(int v=0;v<n;v++){u c=1u<<v,f=c,ev=c;int d=0;while(f){for(u x=f;x;x&=x-1)dist[v][__builtin_ctz(x)]=d;if(d%2==0)ev|=f;u nx=0;for(u x=f;x;x&=x-1)nx|=N[__builtin_ctz(x)];f=nx&~c;c|=nx;d++;}ecc[v]=d-1;me=max(me,pc(ev));}
 int dia=*max_element(ecc,ecc+n),r2=99,D2=0,DB=0;for(int v=0;v<n;v++){int d=0;for(int w=0;w<n;w++)d+=w!=v&&dist[v][w]<=2;D2=max(D2,d);r2=min(r2,(ecc[v]+1)/2);if((ecc[v]+1)/2==(dia+1)/2)DB=max(DB,d);}
 int d1=99,s2=99;for(int v=0;v<n;v++){int d=pc(N[v]);if(d<d1)s2=d1,d1=d;else if(d<s2)s2=d;}
 int a=al(full);bb=0;mis(0,full,0);int L=n-gc();int t=L+bb;sl[0]=t-2*a-s2;sl[1]=t-1-a-me;sl[2]=t-DB-dia;sl[3]=t-D2-2*r2;}
int main(int c,char**v){int seed=atoi(v[1]);double secs=atof(v[2]);rng.seed(seed);int nm[4]={177,180,182,183};auto t0=chrono::steady_clock::now();
 int best[4]={99,99,99,99};long it=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){int w=rng()%4;n=11+rng()%8;full=(1u<<n)-1;double p=0.1+0.6*(rng()%1000)/1000;memset(N,0,sizeof N);do{memset(N,0,sizeof N);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if((rng()%10000)<p*10000)N[i]|=1u<<j,N[j]|=1u<<i;p=min(.95,p+.02);}while(!conn());
  eval();double e=sl[w];double T=0.8;for(int s=0;s<4000;s++){T=0.8*pow(0.15,s/4000.0);u S[32];memcpy(S,N,sizeof N);int k=1+rng()%3;
    int mv=rng()%5; if(mv==0){int a=rng()%n,b=rng()%n;if(a!=b){for(int x=0;x<n;x++){N[x]&=~(1u<<a);}u nb=N[b]&~(1u<<a);if(rng()%2)nb|=1u<<b;N[a]=nb;for(u x=nb;x;x&=x-1)N[__builtin_ctz(x)]|=1u<<a;}}
    else while(k--){int a=rng()%n,b=rng()%n;if(a!=b)N[a]^=1u<<b,N[b]^=1u<<a;}
    if(!conn()){memcpy(N,S,sizeof N);continue;}eval();it++;
    for(int q=0;q<4;q++){best[q]=min(best[q],sl[q]);if(sl[q]<0){printf("VIOL %d slack=%d n=%d adj",nm[q],sl[q],n);for(int x=0;x<n;x++)printf(" %x",N[x]);puts("");fflush(stdout);if(sl[w]<-2)break;}}
    double e2=sl[w];if(e2<=e||exp((e-e2)/T)*4294967296.0>rng())e=e2;else memcpy(N,S,sizeof N);}
 }
 printf("it %ld best %d %d %d %d\n",it,best[0],best[1],best[2],best[3]);}
