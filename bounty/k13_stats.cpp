// 统计:空洞密度、扫描代价、一次下降后/两次同向后剩余可用下降步数
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){ll N=atoll(v[1]);vector<char>P(4*N+100),Dp(4*N+100),Dn(4*N+100);ll x=1,ln=1,lp=1,low=1,mxn=0,mxp=0,mxx=1;P[1]=1;P[0]=1;
 int ls=0,run=0;map<ll,ll>A1;ll nx=1000;ll minU=1e18;
 for(ll k=2;k<=N;k++){while(Dn[ln])ln++;while(Dp[lp])lp++;while(P[low])low++;ll h=0;int g;ll y=x;
  for(ll s=ln;s<=x-low;s++)if(!Dn[s]&&!P[x-s]){h=s;break;}
  if(ls<0&&run==1){ll n=0;if(h)for(ll s=h;s<=x-low;s++)n+=!Dn[s]&&!P[x-s];A1[n]++;}
  if(ls<0&&run==2&&h)printf("TRIPLE - at k=%lld\n",k);
  if(ls>0&&run==2){ll n=0;for(ll s=ln;s<=x-low;s++)n+=!Dn[s]&&!P[x-s];minU=min(minU,n*1000/k);}
  if(h){Dn[h]=1;x-=h;g=-1;mxn=max(mxn,h);}else{for(h=lp;Dp[h]||P[x+h];h++);Dp[h]=1;x+=h;g=1;mxp=max(mxp,h);}
  P[x]=1;mxx=max(mxx,x);if(g==ls)run++;else run=1,ls=g;
  if(k==nx){nx*=2;ll a=0,b=0,d=0;for(ll i=ln;i<=mxn;i++)a+=!Dn[i];for(ll i=low;i<=mxx;i++)b+=!P[i];for(ll i=lp;i<=mxp;i++)d+=!Dp[i];
   printf("k=%lld prev=%lld x=%lld | Dn[%lld,%lld] holes %lld | P[%lld,%lld] holes %lld | Dp[%lld,%lld] holes %lld\n",k,y,x,ln,mxn,a,low,mxx,b,lp,mxp,d);}}
 puts("available downs after a single down (count: times)");for(auto&p:A1)printf(" %lld:%lld",p.first,p.second);printf("\nmin(avail downs after ++)/k*1000=%lld\n",minU);}
