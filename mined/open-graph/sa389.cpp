#include <bits/stdc++.h>
using namespace std; typedef unsigned u;
#define pc __builtin_popcount
int n;u N[32],full;mt19937 rng;
bool conn(){u c=1,f=1;while(f){u nx=0;for(u x=f;x;x&=x-1)nx|=N[__builtin_ctz(x)];f=nx&~c;c|=nx;}return c==full;}
bool rec(u S,u F,int k){ // F forbidden (outside)
 // find violating vertex: outside candidate not satisfied
 int bv=-1,bo=99;int viol=0;for(int v=0;v<n;v++)if(!(S>>v&1)&&pc(N[v]&S)<2){viol++;int o=pc(N[v]&~S&~F)+!(F>>v&1);if(o<bo)bo=o,bv=v;}
 if(bv<0)return true;if(k==0)return false;
 int mx=0;for(int v=0;v<n;v++)if(!(S>>v&1)&&!(F>>v&1)){int g=2;for(u x=N[v]&~S;x;x&=x-1)if(pc(N[__builtin_ctz(x)]&S)<2)g++;mx=max(mx,g);}
 int need=0;for(int v=0;v<n;v++)if(!(S>>v&1))need+=max(0,2-pc(N[v]&S));if(need>mx*k)return false;
 u c=((N[bv]|1u<<bv)&~S&~F);for(u x=c;x;x&=x-1){int v=__builtin_ctz(x);if(rec(S|1u<<v,F,k-1))return true;F|=1u<<v;}return false;}
int g2(){for(int k=2;;k++)if(rec(0,0,k))return k;}
int s4,sc;void eval(){int d[32],s[32],A=0,m=0,cnt[32]={0};for(int v=0;v<n;v++)s[v]=pc(N[v]),A+=s[v]<=2,m=max(m,++cnt[s[v]]);sort(s,s+n);int g=g2();s4=m*(s[n/4]+A)-1-g;sc=m*(s[(n+3)/4]+A)-1-g;}
int main(int c,char**v){rng.seed(atoi(v[1]));double secs=atof(v[2]);auto t0=chrono::steady_clock::now();int best[2]={99,99};long it=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){n=12+rng()%14;bool q=rng()%2;if(q)n=n/4*4;full=(1u<<n)-1;double p=0.15+.5*(rng()%1000)/1000;do{memset(N,0,sizeof N);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if((rng()%10000)<p*10000)N[i]|=1u<<j,N[j]|=1u<<i;p=min(.95,p+.02);}while(!conn());
  eval();double e=sc;for(int k=0;k<20000;k++){double T=3*pow(.1,k/20000.);u S[32];memcpy(S,N,sizeof N);int m=1+rng()%3;while(m--){int a=rng()%n,b=rng()%n;if(a!=b)N[a]^=1u<<b,N[b]^=1u<<a;}if(!conn()){memcpy(N,S,sizeof N);continue;}eval();it++;best[0]=min(best[0],sc);if(n%4==0)best[1]=min(best[1],s4);
   if(sc<0){printf("VIOL slack=%d n=%d adj",sc,n);for(int x=0;x<n;x++)printf(" %x",N[x]);puts("");fflush(stdout);break;}
   double e2=sc;if(e2<=e||exp((e-e2)/T)*4294967296.0>rng())e=e2;else memcpy(N,S,sizeof N);}}
 printf("it %ld best ceil %d div4 %d\n",it,best[0],best[1]);}
