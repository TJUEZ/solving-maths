#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){ll N=atoll(v[1]); ll a0=0,a1=1,pos=1,neg=0,mn=LLONG_MAX,mnat=0,negcnt=0,firstneg=-1;
 for(ll n=2;n<=N;n++){ ll a2=(a1^n)-a0; a0=a1;a1=a2; if(a2>0)pos++; else if(a2<0)neg++;
   ll d=pos-neg; if(n>100){ if(d<mn){mn=d;mnat=n;} if(d<0){negcnt++; if(firstneg<0)firstneg=n;} }
   if(llabs(a2)>(1LL<<61)){printf("overflow risk at %lld\n",n);break;} }
 printf("N=%lld min(pos-neg) for n>100: %lld at %lld; #n with pos<neg: %lld first %lld\n",N,mn,mnat,negcnt,firstneg);}
