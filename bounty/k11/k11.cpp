// s(1)=1, r=runlengths(s), runlengths(r)=s. 联立生成 s,r 并比较各长度片段集合
#include <bits/stdc++.h>
using namespace std; typedef uint64_t u;
int main(int c,char**v){size_t N=atoll(v[1]); vector<char>s,r; s.reserve(N+4);r.reserve(N+4);
 // s 起始 1,1,2; r 起始 2,1 (由题面给定),之后 r 的游程由 s 决定, s 的游程由 r 决定
 // 已写出 r 的游程数 = i, 已写出 s 的游程数 = j
 s={1,1,2}; r={2,1}; size_t i=0,j=0; s.clear(); r.clear(); // 从空开始重建
 s={1,1}; r={2}; /* s 首游程长 r1=2, r 首游程长 s1=1 */ i=1;j=1; 
 while(s.size()<N||r.size()<N){ bool p=false; if(i<s.size()&&r.size()<N+2){char d=(i%2==0)?2:1; for(int k=0;k<s[i];k++)r.push_back(d); i++;p=true;}
  if(j<r.size()&&s.size()<N+2){char d=(j%2==0)?1:2; for(int k=0;k<r[j];k++)s.push_back(d); j++;p=true;} if(!p)break;}
 for(int k=0;k<27;k++)printf("%d",s[k]);puts("  s");for(int k=0;k<17;k++)printf("%d",r[k]);puts("  r"); printf("len %zu %zu\n",s.size(),r.size());
 size_t n=min(min(s.size(),r.size()),N);
 for(int L=1;L<=26;L++){auto set=[&](vector<char>&a){vector<bool>b(1ull<<L);u w=0,m=(1ull<<L)-1;for(size_t k=0;k<n;k++){w=(w<<1|(a[k]-1))&m;if(k+1>=(size_t)L)b[w]=1;}return b;};
  auto A=set(s),B=set(r);u a=0,b=0,ra=0,sa=0,first=~0ull;for(u x=0;x<(1ull<<L);x++){a+=A[x];b+=B[x];if(B[x]&&!A[x]){ra++;if(first==~0ull)first=x;}sa+=A[x]&&!B[x];}
  printf("L=%d |F(s)|=%llu |F(r)|=%llu r\\s=%llu s\\r=%llu",L,(unsigned long long)a,(unsigned long long)b,(unsigned long long)ra,(unsigned long long)sa); if(ra){printf(" e.g. ");for(int k=L-1;k>=0;k--)printf("%d",int(first>>k&1)+1);} puts("");}
}
