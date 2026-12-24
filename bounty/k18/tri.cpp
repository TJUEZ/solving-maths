// Kimberling 18: 按 1,2,3.. 的次序填格;填入非底行格子时,下方两邻恰有一个已填
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef unsigned __int128 U;
string S(U x){string s; if(!x)s="0"; while(x){s+=char('0'+(int)(x%10));x/=10;} reverse(s.begin(),s.end()); return s;}
int main(int c,char**v){int n=atoi(v[1]),N=n*(n+1)/2; bool mono=c>2; vector<int>L(N,-1),R(N,-1);
 auto id=[&](int i,int j){return i*(i+1)/2+j;};
 for(int i=0;i+1<n;i++)for(int j=0;j<=i;j++){L[id(i,j)]=id(i+1,j);R[id(i,j)]=id(i+1,j+1);}
 vector<U>f(1ull<<N); f[0]=1; // 按掩码递增顺序即为拓扑序
 for(uint64_t m=0;m<(1ull<<N);m++){U w=f[m]; if(!w)continue; for(int x=0;x<N;x++)if(!(m>>x&1)){ if(L[x]>=0){int a=m>>L[x]&1,b=m>>R[x]&1; if(mono?!(a&&!b):a==b)continue;} f[m|1ull<<x]+=w;}}
 printf("%d %s\n",n,S(f.back()).c_str());}
