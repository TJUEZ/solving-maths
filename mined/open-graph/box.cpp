// ties among minimal-surface boxes: DP over exponent lattice
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef __int128 L;
int main(int argc,char**argv){ int K=atoi(argv[1]); double DM=atof(argv[2]); vector<int>p,e; for(int i=3;i+1<argc;i+=2){p.push_back(atoi(argv[i]));e.push_back(atoi(argv[i+1]));}
 int m=p.size(); vector<long>st(m);long N=1;for(int i=0;i<m;i++){st[i]=N;N*=e[i]+1;}
 struct D{vector<int>x;long off;double v;U h;};vector<D>ds;mt19937_64 rng(1);
 for(long s=0;s<N;s++){vector<int>x(m);double v=1;long t=s;for(int i=0;i<m;i++){x[i]=t%(e[i]+1);t/=e[i]+1;v*=pow(p[i],x[i]);}if(v<=DM)ds.push_back({x,s,v,rng()});}
 sort(ds.begin(),ds.end(),[](const D&a,const D&b){return a.v<b.v;});
 // exact denominators: use L common = lcm of ds values if fits, else double
 vector<double>F(N*(K+1),1e18);vector<U>H(N*(K+1),0);vector<int>P(N*(K+1),-1);
 F[0]=0;long ties=0;
 vector<vector<int>>ex(N,vector<int>(m));vector<double>val(N,1);for(long s=0;s<N;s++){long t=s;for(int i=0;i<m;i++){ex[s][i]=t%(e[i]+1);t/=e[i]+1;val[s]*=pow(p[i],ex[s][i]);}}
 for(int k=1;k<=K;k++){for(long s=0;s<N;s++){double b=1e18;U h=0;int bi=-1;bool tie=false;int ti=-1;double root=pow(val[s],1.0/k);
   for(int j=0;j<(int)ds.size();j++){auto&d=ds[j]; if(d.v>root*1.0000001)break; /* smallest element <= geometric mean */ bool ok=true;for(int i=0;i<m;i++)if(d.x[i]>ex[s][i]){ok=false;break;}if(!ok)continue;long r=s-d.off;double f=F[(k-1)*N+r];if(f>1e17)continue;f+=1/d.v;U hh=H[(k-1)*N+r]+d.h;if(f<b-1e-12){b=f;h=hh;bi=j;tie=false;}else if(f<b+1e-12&&hh!=h){tie=true;ti=j;}}
   F[k*N+s]=b;H[k*N+s]=h;P[k*N+s]=bi;
   if(tie&&ties++<40){printf("TIE k=%d n=%.0f :",k,val[s]);for(int w=0;w<2;w++){long c=s;int kk=k;int j=w?ti:bi;while(kk>0){printf(" %.0f",ds[j].v);c-=ds[j].off;kk--;j=P[kk*N+c];}printf(" |");}puts("");fflush(stdout);}
 }}
 printf("ties %ld states %ld divs %zu\n",ties,N,ds.size());}
