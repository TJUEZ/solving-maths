// MO 513021: search x^z + y^y = z^x with 2 <= z < x <= X, y >= 1  (i.e. z^x - x^z = y^y).
// (z > x gives only (2,1,3) by an elementary argument; x = z is impossible.)
// L(x) = ln(z^x - x^z) = x ln z + log1p(-exp(-gap)), gap = x ln z - z ln x (gap increases with x).
// A solution needs L = T[y] := y ln y exactly; floating error in L - T[y] is < 1e-7 for X <= 4e6,
// so every solution has |L - T[y]| < TOL = 1e-5 (gaps T[y+1]-T[y] > 1.38).  Such candidates are tested
// mod three 61-bit primes, survivors exactly with GMP.
// Phase 1 (gap < 40, a few x per z): pointer Y with T[Y] <= L < T[Y+1], test Y and Y+1.
// Phase 2 (gap >= 40, correction < 4.3e-18 dropped): loop over y, x = round(T[y]/ln z), test |x ln z - T[y]| < TOL.
// Usage: t3_xyz X threads [ZMIN] [ZMAX]   (z in [max(2,ZMIN), min(X-1,ZMAX)])
//        t3_xyz test
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>
#include <gmp.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
#define TOL 1e-5

static u64 P[3];
static inline u64 mm(u64 a,u64 b,u64 m){ return (u64)((u128)a*b%m); }
static u64 pwm(u64 a,u64 e,u64 m){ u64 r=1; a%=m; while(e){ if(e&1) r=mm(r,a,m); a=mm(a,a,m); e>>=1; } return r; }
static int isprime64(u64 n){
  static const u64 B[12]={2,3,5,7,11,13,17,19,23,29,31,37};
  if(n<2) return 0; for(int i=0;i<12;i++){ if(n%B[i]==0) return n==B[i]; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){ u64 x=pwm(B[i],d,n); if(x==1||x==n-1) continue; int ok=0; for(int r=1;r<s;r++){ x=mm(x,x,n); if(x==n-1){ok=1;break;} } if(!ok) return 0; }
  return 1;
}
static int mod_check(u64 x,u64 y,u64 z){
  for(int i=0;i<3;i++){ u64 a=pwm(z,x,P[i]), b=pwm(x,z,P[i]), c=pwm(y,y,P[i]); if((a+P[i]-b)%P[i]!=c) return 0; }
  return 1;
}
static int exact_check(u64 x,u64 y,u64 z){ // z^x - x^z == y^y ?
  if(!mod_check(x,y,z)) return 0;
  mpz_t A,B,C; mpz_inits(A,B,C,NULL);
  mpz_ui_pow_ui(A,z,x); mpz_ui_pow_ui(B,x,z); mpz_sub(A,A,B); mpz_ui_pow_ui(C,y,y);
  int r = mpz_cmp(A,C)==0; mpz_clears(A,B,C,NULL); return r;
}
static double *T, *lnv;
static u64 g_cands=0, g_modpass=0, g_sols=0;
static void candidate(u64 x,u64 y,u64 z,double d){
  int ok=mod_check(x,y,z); int ex = ok ? exact_check(x,y,z) : 0;
  #pragma omp critical
  { g_cands++; if(ok){ g_modpass++; if(ex) g_sols++;
      printf("%s x=%llu y=%llu z=%llu (d=%.3e)\n", ex?"SOLUTION":"MODPASS-ONLY",(unsigned long long)x,(unsigned long long)y,(unsigned long long)z,d); fflush(stdout); } }
}

int main(int argc,char**argv){
  { u64 q=(1ULL<<61)-1; int k=0; while(k<3){ if(isprime64(q)) P[k++]=q; q-=2; } }
  if(argc>1 && !strcmp(argv[1],"test")){
    double lx=log(2.0), lz=log(3.0); double gap=2*lz-3*lx; double L=2*lz+log1p(-exp(-gap));
    printf("test (x,z)=(2,3): L=%.3e vs T[1]=0 -> candidate=%d, exact=%d\n",L,fabs(L)<TOL,exact_check(2,1,3));
    printf("test (x,y,z)=(4,2,3) (should be 0): exact=%d\n",exact_check(4,2,3));
    return 0;
  }
  u64 X=strtoull(argv[1],0,10); int th=atoi(argv[2]);
  u64 ZMIN = argc>3 ? strtoull(argv[3],0,10) : 2, ZMAX = argc>4 ? strtoull(argv[4],0,10) : X-1;
  if(ZMIN<2) ZMIN=2; if(ZMAX>X-1) ZMAX=X-1;
  lnv=malloc((X+3)*sizeof(double)); T=malloc((X+3)*sizeof(double));
  for(u64 i=1;i<=X+2;i++){ lnv[i]=log((double)i); T[i]=(double)i*lnv[i]; }
  u64 pairs=0, ych=0;
  double t0=omp_get_wtime();
  const double MAGIC=6755399441055744.0;
  #pragma omp parallel for schedule(dynamic,8) num_threads(th) reduction(+:pairs,ych)
  for(u64 z=ZMIN; z<=ZMAX; z++){
    double lz=lnv[z], inv=1.0/lz; u64 Y=1;
    u64 x0=z+1; if(z==2) x0=5;   // 2^3<3^2, 2^4=4^2
    if(x0>X) continue;
    pairs += X-x0+1;
    u64 x=x0;
    for(; x<=X; x++){            // phase 1
      double L=(double)x*lz, gap=L-(double)z*lnv[x];
      if(gap>=40) break;
      L+=log1p(-exp(-gap));
      while(T[Y+1]<=L) Y++;
      double d1=L-T[Y], d2=T[Y+1]-L;
      if(d1<TOL) candidate(x,Y,z,d1);
      if(d2<TOL) candidate(x,Y+1,z,d2);
    }
    if(x>X) continue;
    u64 x1=x;                    // phase 2: x in [x1, X]
    double Llo=(double)x1*lz - 1.0, Lhi=(double)X*lz + 1.0;
    while(T[Y]>Llo && Y>1) Y--;
    while(T[Y+1]<=Llo) Y++;
    u64 ylo=Y, yhi;
    { u64 lo=ylo, hi=X+1; while(lo<hi){ u64 mid=(lo+hi+1)/2; if(T[mid]<=Lhi) lo=mid; else hi=mid-1; } yhi=lo; }
    ych += yhi-ylo+1;
    for(u64 yb=ylo; yb<=yhi; yb+=64){
      u64 ye=yb+64; if(ye>yhi+1) ye=yhi+1;
      int hit=0;
      _Pragma("omp simd reduction(|:hit)")
      for(u64 y=yb;y<ye;y++){ double v=T[y]*inv; double r=(v+MAGIC)-MAGIC; double f=v-r; hit|=(f<1e-4)&(f>-1e-4); }
      if(hit){
        for(u64 y=yb;y<ye;y++){
          double v=T[y]*inv; double r=(v+MAGIC)-MAGIC; double f=v-r;
          if(f<1e-4 && f>-1e-4 && r>=(double)x1 && r<=(double)X){
            u64 xc=(u64)r; double d=fabs((double)xc*lz-T[y]);
            if(d<TOL) candidate(xc,y,z,d);
          }
        }
      }
    }
  }
  printf("DONE X=%llu z in [%llu,%llu]: pairs=%llu (y-values scanned in phase 2: %llu) candidates(d<%.0e)=%llu passed-mod=%llu solutions=%llu time=%.1fs threads=%d\n",
    (unsigned long long)X,(unsigned long long)ZMIN,(unsigned long long)ZMAX,(unsigned long long)pairs,(unsigned long long)ych,TOL,
    (unsigned long long)g_cands,(unsigned long long)g_modpass,(unsigned long long)g_sols,omp_get_wtime()-t0,th);
  return 0;
}
