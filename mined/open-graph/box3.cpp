// segmented exhaustive search: min of ab+bc+ca over abc=n, a<=b<=c, c<=R*a ; report ties
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long U; typedef long long ll;
int main(int argc,char**argv){ U L0=strtoull(argv[1],0,10),L1=strtoull(argv[2],0,10),S=strtoull(argv[3],0,10);double R=atof(argv[4]);
 vector<U>F(S);vector<unsigned char>T(S);
 for(U L=L0;L<L1;L+=S){U H=min(L+S,L1);fill(F.begin(),F.end(),~0ull);fill(T.begin(),T.end(),0);
  U amax=cbrtl((long double)H)+1;U amin=max<U>(1,(U)(cbrtl((long double)L)/pow(R,2.0/3))-1);
  for(U a=amin;a<=amax;a++){U bmax=min<U>(sqrtl((long double)H/a)+1,(U)(R*a)+1);
   U bmin=max<U>(a,(U)((long double)L/a/(R*a))); 
   for(U b=bmin;b<=bmax;b++){U ab=a*b;U c=max<U>(b,(L+ab-1)/ab);U cm=min<U>((H-1)/ab,(U)(R*a));U s=a+b;for(U n=ab*c;c<=cm;c++,n+=ab){U f=ab+s*c;U&g=F[n-L];if(f<g)g=f,T[n-L]=0;else if(f==g)T[n-L]=1;}}}
  for(U i=0;i<H-L;i++)if(T[i]){printf("TIE n=%llu f=%llu\n",L+i,F[i]);fflush(stdout);}
 }
 puts("done");}
