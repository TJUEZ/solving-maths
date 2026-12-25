// a(n) = least deficient k with k*n non-deficient. Check a(n) in {1,3,2^j} and first occurrence of 2^m.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef unsigned __int128 u128;
int N; vector<int> spf;
// sigma(k*n) via factor merge; returns compare sigma(kn) >= 2kn
static inline void fz(u64 x, vector<pair<u64,int>>&f){f.clear(); while(x>1){u64 p=spf[x];int e=0;while(x%p==0){x/=p;e++;}f.push_back({p,e});}}
int main(int c,char**v){ N=atoi(v[1]); int T=atoi(v[2]); int K=4*N+10; spf.assign(K+1,0);
 for(int i=2;i<=K;i++) if(!spf[i]) for(long long j=i;j<=K;j+=i) if(!spf[j]) spf[j]=i;
 vector<u64> sig(K+1,1); // sigma(k) for k<=K
 for(int k=2;k<=K;k++){int p=spf[k];int x=k;u64 pp=1,s=1;while(x%p==0){x/=p;pp*=p;s+=pp;} sig[k]=sig[x]*s;}
 vector<u64> A(N+1,0); atomic<int> nx(2); mutex mu;
 auto w=[&](){vector<pair<u64,int>> fn,fk; for(;;){int n=nx.fetch_add(64); if(n>N)break; for(int m=n;m<min(N+1,n+64);m++){
   fz(m,fn); u64 res=0;
   for(u64 k=1;k<=(u64)K;k++){ if(sig[k]>=2*k) continue; // k must be deficient
     fz(k,fk); // merge
     u128 s=1; size_t i=0,j=0;
     while(i<fn.size()||j<fk.size()){u64 p;int e;
       if(j>=fk.size()||(i<fn.size()&&fn[i].first<fk[j].first)){p=fn[i].first;e=fn[i].second;i++;}
       else if(i>=fn.size()||fk[j].first<fn[i].first){p=fk[j].first;e=fk[j].second;j++;}
       else {p=fn[i].first;e=fn[i].second+fk[j].second;i++;j++;}
       u128 t=1,pp=1; for(int r=0;r<e;r++){pp*=p;t+=pp;} s*=t;}
     if(s>=(u128)2*k*m){res=k;break;} }
   A[m]=res;
   if(res==0 || !(res==1||res==3||(res&(res-1))==0)){lock_guard<mutex> l(mu); printf("COUNTEREX n=%d a=%llu\n",m,res);fflush(stdout);} }}};
 vector<thread> th; for(int t=0;t<T;t++)th.emplace_back(w); for(auto&t:th)t.join();
 // conjecture 2: first occurrence of 2^m vs nextprime(2^m)
 for(int m=1;(1LL<<m)<=N;m++){ u64 v=1ULL<<m; int first=-1; for(int n=2;n<=N;n++) if(A[n]==v){first=n;break;}
   u64 q=v+1; while(true){bool pr=q>1; for(u64 d=2;d*d<=q;d++) if(q%d==0){pr=false;break;} if(pr)break; q++;}
   printf("m=%d first=%d nextprime=%llu %s\n",m,first,q,(first==(int)q)?"ok":(first<0?"(beyond N)":"MISMATCH"));}
 printf("done N=%d\n",N);}
