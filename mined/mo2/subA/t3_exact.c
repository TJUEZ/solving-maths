// MO 513021 exact brute force for small X: all 2 <= x,z <= X, x != z, with z^x > x^z:
// find exact Y with Y^Y <= z^x - x^z < (Y+1)^(Y+1) (GMP), report solutions,
// and (for z < x) compare Y with the double-precision pointer used in t3_xyz.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <gmp.h>
int main(int argc,char**argv){
  int X=atoi(argv[1]);
  mpz_t *PY=malloc(sizeof(mpz_t)*(X+3)); for(int y=0;y<=X+2;y++){ mpz_init(PY[y]); mpz_ui_pow_ui(PY[y],y,y); }
  mpz_t A,B; mpz_inits(A,B,NULL);
  long pairs=0, mism=0, sols=0, unflag=0;
  for(int z=2;z<=X;z++) for(int x=2;x<=X;x++){ if(x==z) continue;
    mpz_ui_pow_ui(A,z,x); mpz_ui_pow_ui(B,x,z); mpz_sub(A,A,B); if(mpz_sgn(A)<=0) continue;
    pairs++;
    int lo=1, hi=X+2; // largest y with y^y <= A (y^y increasing for y>=1)
    while(lo<hi){ int mid=(lo+hi+1)/2; if(mpz_cmp(PY[mid],A)<=0) lo=mid; else hi=mid-1; }
    int Y=lo;
    if(mpz_cmp(PY[Y],A)==0){ sols++; printf("SOLUTION x=%d y=%d z=%d\n",x,Y,z); }
    if(z<x){
      double lz=log((double)z), L=x*lz, gap=L-z*log((double)x); if(gap<40) L+=log1p(-exp(-gap));
      int Yd=1; while((Yd+1)*log((double)(Yd+1))<=L) Yd++;
      double d1=L-Yd*log((double)Yd), d2=(Yd+1)*log((double)(Yd+1))-L, d=d1<d2?d1:d2;
      if(Yd!=Y){ mism++; if(d>=1e-5){ unflag++; printf("UNFLAGGED pointer mismatch x=%d z=%d exactY=%d doubleY=%d d=%.3e\n",x,z,Y,Yd,d);} }
    }
  }
  printf("EXACT DONE X=%d: pairs with z^x>x^z: %ld, solutions=%ld, pointer mismatches=%ld (all flagged as candidates unless listed: unflagged=%ld)\n",X,pairs,sols,mism,unflag);
  return 0;
}
