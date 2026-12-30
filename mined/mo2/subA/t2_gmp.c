// MO 518465 independent exact check: S(n) = n^(n+1) + (n+1)^(n+2), test mpz_perfect_power_p for n in [NA, N].
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>
#include <time.h>
int main(int argc,char**argv){
  unsigned long NA=strtoul(argv[1],0,10), N=strtoul(argv[2],0,10);
  mpz_t a,b,s; mpz_inits(a,b,s,NULL); unsigned long hits=0;
  clock_t t0=clock();
  for(unsigned long n=NA;n<=N;n++){
    mpz_ui_pow_ui(a,n,n+1); mpz_ui_pow_ui(b,n+1,n+2); mpz_add(s,a,b);
    if(mpz_perfect_power_p(s)){ hits++; printf("PERFECT POWER at n=%lu (bits=%lu)\n",n,(unsigned long)mpz_sizeinbase(s,2)); fflush(stdout); }
  }
  printf("GMP DONE n in [%lu,%lu]: perfect powers found=%lu time=%.1fs\n",NA,N,hits,(double)(clock()-t0)/CLOCKS_PER_SEC);
  return 0;
}
