// Search over page contents ("c[i] copies of i") for orbits that add few new numbers per stage.
// args: maxElement maxSize maxCount T ; prints orbit starts with slow growth, with parity of the page size
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
using namespace std; const int Z=8192; static int c[Z]; int B,K,A,T; long tot=0,f=0,lit=0; vector<int> b,a;
void run(){ vector<int> S(b); memset(c,0,sizeof c); int sum=0; for(size_t i=0;i<b.size();i++){c[b[i]]=a[i];sum+=a[i];}
  tot++; size_t s0=0; int hist=0;
  for(int n=0;n<T;n++){ if(n==T/2) s0=S.size(); if(n>T/2&&S.size()-s0>(size_t)(3*(n-T/2))/2+3) return;
    vector<int> w; for(int j:S) w.push_back(c[j]); for(int j:S)c[j]++; for(int v:w){ if(v>=Z)return; if(!c[v])S.push_back(v); c[v]++; } }
  bool L=sum%2==0&&sum<=2*(int)b.size(); f++; lit+=L; sort(S.begin(),S.end());
  if(f<=40||sum%2==0||L){ printf("%s sum=%d {",L?"LITERAL":"",sum); for(size_t i=0;i<b.size();i++)printf("%d:%d ",b[i],a[i]); printf("} ->"); for(size_t i=0;i<S.size()&&i<12;i++)printf(" %d",S[i]); printf(" ..%zu\n",S.size()); } }
void ra(size_t i){ if(i==b.size()){run();return;} for(int v=1;v<=A;v++){a.push_back(v);ra(i+1);a.pop_back();} }
void rb(int s){ if(!b.empty())ra(0); if((int)b.size()==K)return; for(int v=s;v<=B;v++){b.push_back(v);rb(v+1);b.pop_back();} }
int main(int n,char**v){B=atoi(v[1]);K=atoi(v[2]);A=atoi(v[3]);T=atoi(v[4]);rb(1);fprintf(stderr,"tried %ld slow %ld literal %ld\n",tot,f,lit);}
