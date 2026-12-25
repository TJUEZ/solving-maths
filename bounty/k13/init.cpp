// print the random start used by rnd.cpp (mul=1) / av.cpp (mul=7919): seed run mul
#include <bits/stdc++.h>
using namespace std;int main(int c,char**v){int seed=atoi(v[1]),run=atoi(v[2]),mul=atoi(v[3]);mt19937_64 g(seed*mul);
for(int r=1;r<=run;r++){vector<int>V,D,U;int S=5+g()%80;for(int i=1;i<=S;i++){if(g()%2)V.push_back(i);if(g()%2)D.push_back(i);if(g()%2)U.push_back(i);}int x=1+g()%S;
 if(r==run){printf("{\"x\":%d",x);auto p=[](const char*n,vector<int>&a){printf(",\"%s\":[",n);for(size_t i=0;i<a.size();i++)printf("%s%d",i?",":"",a[i]);printf("]");};p("V",V);p("D",D);p("U",U);puts("}");}}}
