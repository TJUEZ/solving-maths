// Check A(floor(n/m)) - A(n)/m >= (n/m) S_k(n,m) - S_k(2,2) + 1 for k=3..10.
// usage: ineq N1 N2 MMAX   : all 2<=m<=n<=N1 ; and n<=N2 with 2<=m<=MMAX
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
static const double c[11]={0,1,2,4,19.0/2,95.0/3,1763.0/12,17091.0/20,175591.0/30,14484509.0/315,114176077.0/280};
static double binom[12][12];
static double Sk(int k,double L,double lm){ // L=log n, lm=log m
  double s=0, Li=L*L;
  for(int i=2;i<=k;i++){ double inner=0, lmj=lm; for(int j=1;j<=i-1;j++){ inner+=c[i-j]*binom[i-1][j]*lmj; lmj*=lm; } s+=inner/Li; Li*=L; }
  return s;
}
int main(int argc,char**argv){
  long N1=atol(argv[1]), N2=atol(argv[2]); int MMAX=atoi(argv[3]);
  for(int i=0;i<12;i++){binom[i][0]=1; for(int j=1;j<=i;j++) binom[i][j]=binom[i-1][j-1]+(j<=i-1?binom[i-1][j]:0);}
  long NMAX = N1>N2?N1:N2;
  long X = (long)(NMAX*1.2)+1000; // composites up to X
  char *isc = calloc(X+1,1);
  for(long i=2;i*i<=X;i++) if(!isc[i]) for(long j=i*i;j<=X;j+=i) isc[j]=1;
  long *A = malloc(sizeof(long)*(NMAX+2)); long cnt=0;
  for(long x=4; x<=X && cnt<NMAX+1; x++) if(isc[x]) A[++cnt]=x;
  if(cnt<NMAX){fprintf(stderr,"not enough composites\n");return 1;}
  double l2=log(2.0);
  for(int k=3;k<=10;k++){
    double S22=Sk(k,l2,l2);
    double best=1e300; long bn=0,bm=0;
    for(long n=2;n<=N1;n++){ double L=log((double)n);
      for(long m=2;m<=n;m++){ double lm=log((double)m);
        double D=(double)A[n/m]-(double)A[n]/m-((double)n/m)*Sk(k,L,lm)+S22-1.0;
        if(D<best){best=D;bn=n;bm=m;}
      }}
    double best2=1e300; long bn2=0,bm2=0;
    for(long n=N1+1;n<=N2;n++){ double L=log((double)n);
      for(long m=2;m<=MMAX && m<=n;m++){ double lm=log((double)m);
        double D=(double)A[n/m]-(double)A[n]/m-((double)n/m)*Sk(k,L,lm)+S22-1.0;
        if(D<best2){best2=D;bn2=n;bm2=m;}
      }}
    printf("k=%d S_k(2,2)=%.4f  min D (all m, n<=%ld) = %.6f at n=%ld m=%ld ; min D (m<=%d, n<=%ld) = %.6f at n=%ld m=%ld\n",k,S22,N1,best,bn,bm,MMAX,N2,best2,bn2,bm2);
    fflush(stdout);
  }
  return 0;
}
