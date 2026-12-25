// evaluates WOWII 177,180,182,183,389a(3),392e,40,199,133  on graph6 stdin
#include <bits/stdc++.h>
using namespace std; typedef unsigned u; typedef unsigned long long U;
#define pc __builtin_popcount
int n; u N[32]; u full;
int alphaRec(u P){int best=0;/*max indep*/ if(!P)return 0; int bv=-1,bd=-1; for(u x=P;x;x&=x-1){int v=__builtin_ctz(x);int d=pc(N[v]&P);if(d>bd)bd=d,bv=v;} if(bd==0)return pc(P); if(bd==1){return pc(P)-[&]{int c=0;for(u x=P;x;x&=x-1){c+=pc(N[__builtin_ctz(x)]&P);}return c/2;}();} int a=1+alphaRec(P&~N[bv]&~(1u<<bv)); int b=alphaRec(P&~(1u<<bv)); return max(a,b);}
bool bip(u S){u seen=0;while(S&~seen){u A=(S&~seen)&-(S&~seen),B=0,fA=A,comp=A;u fr=A;bool side=0;u col[2]={A,0};while(fr){u nx=0;for(u x=fr;x;x&=x-1)nx|=N[__builtin_ctz(x)];nx&=S;if(nx&col[side])return false;u nw=nx&~col[!side];col[!side]|=nw;fr=nw;side=!side;}seen|=col[0]|col[1];}return true;}
bool conn(u S){if(!S)return false;u c=S&-S,f=c;while(f){u nx=0;for(u x=f;x;x&=x-1)nx|=N[__builtin_ctz(x)];nx&=S&~c;c|=nx;f=nx;}return c==S;}
template<class F> bool anyk(int k,F f){if(k==0)return f(0u);u s=(1u<<k)-1;while(s<=full){if(f(s))return true;u c=s&-s,r=s+c;if(!c)break;s=(((r^s)>>2)/c)|r;}return false;}
int bnum(){for(int k=n;k;k--)if(anyk(k,[](u S){return bip(S);}))return k;return 0;}
int cdom(){for(int k=1;k<=n;k++)if(anyk(k,[](u S){u c=S;for(u x=S;x;x&=x-1)c|=N[__builtin_ctz(x)];return c==full&&conn(S);}))return k;return n;}
int dom2(){for(int k=1;k<=n;k++)if(anyk(k,[](u S){for(u x=full&~S;x;x&=x-1)if(pc(N[__builtin_ctz(x)]&S)<2)return false;return true;}))return k;return n;}
int match(u S){static map<u,int>m; if(!S)return 0; int v=__builtin_ctz(S);u T=S&~(1u<<v);int b=match(T);if(b==pc(S)/2)return b;for(u x=N[v]&T;x;x&=x-1){b=max(b,1+match(T&~(x&-x)));if(b==pc(S)/2)break;}return b;}
int main(int argc,char**argv){string s;U cnt=0;map<string,int>shown;map<string,double> mn;double tight=0;
 auto rep=[&](const char*c,double slack){auto it=mn.find(c);if(it==mn.end()||slack<it->second){mn[c]=slack;}if(slack<-1e-9&&shown[c]++<5){printf("VIOL %s slack=%g n=%d %s\n",c,slack,n,s.c_str());fflush(stdout);}};
 bool h=argc>1;
 while(getline(cin,s)){ if(s.empty()||s[0]=='>')continue; n=s[0]-63;if(n<3)continue;full=n==32?~0u:(1u<<n)-1;memset(N,0,sizeof N);int k=0;for(int j=1;j<n;j++)for(int i=0;i<j;i++,k++)if((s[1+k/6]-63)>>(5-k%6)&1)N[i]|=1u<<j,N[j]|=1u<<i;
  if(!conn(full))continue;cnt++;
  int dist[32][32];int ecc[32];int maxeven=0;for(int v=0;v<n;v++){u c=1u<<v,f=c;int d=0;u ev=c;while(f){for(u x=f;x;x&=x-1)dist[v][__builtin_ctz(x)]=d;if(d%2==0)ev|=f;u nx=0;for(u x=f;x;x&=x-1)nx|=N[__builtin_ctz(x)];nx&=~c;c|=nx;f=nx;d++;}ecc[v]=d-1;maxeven=max(maxeven,pc(ev));}
  int dia=*max_element(ecc,ecc+n);int d2[32];for(int v=0;v<n;v++){d2[v]=0;for(int w=0;w<n;w++)if(w!=v&&dist[v][w]<=2)d2[v]++;}
  int D2=*max_element(d2,d2+n);int r2=99,dm2=(dia+1)/2;for(int v=0;v<n;v++)r2=min(r2,(ecc[v]+1)/2);int DB=0;for(int v=0;v<n;v++)if((ecc[v]+1)/2==dm2)DB=max(DB,d2[v]);
  vector<int>ds(n);for(int v=0;v<n;v++)ds[v]=pc(N[v]);auto sd=ds;sort(sd.begin(),sd.end());
  int al=alphaRec(full);int Ls=n-cdom();
  // lower bound b by alpha first
  int need=max(max(2*al+sd[1],1+al+maxeven),max(DB+dia,D2+2*r2));
  int b=bnum();
  rep("177",Ls+b-2*al-sd[1]);rep("180",Ls+b-1-al-maxeven);rep("182",Ls+b-DB-dia);rep("183",Ls+b-D2-2*r2);
  if(!h){int g2=dom2();int A2=0;u a2=0,ad=0;for(int v=0;v<n;v++){if(ds[v]<=2)A2++;if(ds[v]==2)a2|=1u<<v;if(ds[v]==sd[0])ad|=1u<<v;}
   int mult=0;for(int x:sd)mult=max(mult,(int)count(sd.begin(),sd.end(),x));
   if(n%4==0)rep("389a",mult*(sd[n/4]+A2)-1-g2);
   rep("389aceil",mult*(sd[(n+3)/4]+A2)-1-g2);
   u NA=0;for(u x=a2;x;x&=x-1)NA|=N[__builtin_ctz(x)];
   rep("392e",match(full)+match(NA)+pc(ad)-g2);}
 }
 printf("count %llu",cnt);for(auto&p:mn)printf(" %s:%g",p.first.c_str(),p.second);puts("");}
