// Other reading of the general form: the page is the array itself (a's and b's). Random starts; report those that
// still miss a number <= 20 after 60 stages, then confirm after 400 stages.   args: seed seconds
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <random>
#include <vector>
#include <algorithm>
using namespace std; const int Z=1<<16; static int c[Z]; vector<int> S,w;
int mexAfter(const vector<int>&p,int T){ for(int j:S)c[j]=0; S.clear(); for(int v:p){if(!c[v])S.push_back(v);c[v]++;}
  for(int n=0;n<T;n++){ w.clear(); for(int j:S)w.push_back(c[j]); for(int j:S)c[j]++; for(int v:w){ if(v>=Z)return -1; if(!c[v])S.push_back(v); c[v]++; } }
  int m=1; while(c[m])m++; return m; }
int main(int n,char**v){ mt19937 g(atoi(v[1])); time_t e=time(0)+atoi(v[2]); long tot=0,f=0,early=0; int worst=1<<30;
  while(time(0)<e) for(int r=0;r<2000;r++){ int K=1+g()%(g()%3?8:40), B=K+g()%(K+3), A=1+g()%(g()%4?4:2*B); 
    vector<int> all(B),p; for(int i=0;i<B;i++)all[i]=i+1; if(g()%3==0) for(int&x:all)x*=2; if(g()%2) all[0]=1; shuffle(all.begin(),all.end(),g); 
    for(int i=0;i<K;i++)p.push_back(all[i]); bool in=g()%2; for(int i=0;i<K;i++)p.push_back(in?all[g()%K]:1+g()%A);
    { vector<int>q(p.begin(),p.begin()+K); sort(q.begin(),q.end()); if(unique(q.begin(),q.end())!=q.end())continue; }
    tot++; int m=mexAfter(p,60); if(m<worst)worst=m; if(m<=20){ early++; m=mexAfter(p,400); if(m>=0&&m<=300){ f++; printf("HIT mex %d K=%d:",m,K); for(int x:p)printf(" %d",x); puts(""); } } }
  printf("tried %ld, miss<=20 at 60: %ld, confirmed %ld, smallest mex at 60: %d\n",tot,early,f,worst); }
