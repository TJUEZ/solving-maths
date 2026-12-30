// ftg.c -- MO 357133, general pairs. For odd square-free q in [QLO,QHI] and square-free p in (q, PMAX]
// with gcd(p,q)=1, test whether A=(p^q-1)/(p-1) divides B=(q^p-1)/(q-1), i.e. q^p == 1 mod A*(q-1).
// (q even is impossible for coprime p: A is even, B is odd. A | B forces A <= B, hence p > q.)
// Usage: ftg QLO QHI PMAX
#include <stdio.h>
#include <stdlib.h>
#include <gmp.h>
#include <omp.h>
static int sqf(long n) { for (long d = 2; d * d <= n; d++) if (n % (d * d) == 0) return 0; return 1; }
static long gcdl(long a, long b) { while (b) { long t = a % b; a = b; b = t; } return a; }
int main(int argc, char **argv) {
  long qlo = atol(argv[1]), qhi = atol(argv[2]), pmax = atol(argv[3]);
  int nof = (argc > 4);  // test mode: no filters
  char *sf = calloc(pmax + 1, 1);
  for (long n = 2; n <= pmax; n++) sf[n] = 1;
  for (long d = 2; d * d <= pmax; d++) for (long m = d * d; m <= pmax; m += d * d) sf[m] = 0;
  long pairs = 0, hits = 0;
  for (long q = qlo; q <= qhi; q++) {
    if (q < 2 || (!nof && (q % 2 == 0 || !sqf(q)))) continue;
    #pragma omp parallel reduction(+ : pairs, hits)
    {
      mpz_t A, M, b, r;
      mpz_inits(A, M, b, r, NULL);
      #pragma omp for schedule(dynamic, 256)
      for (long p = q + 1; p <= pmax; p++) {
        if (!nof && (!sf[p] || gcdl(p, q) != 1)) continue;
        pairs++;
        mpz_ui_pow_ui(A, p, q); mpz_sub_ui(A, A, 1); mpz_divexact_ui(A, A, p - 1);
        mpz_mul_ui(M, A, q - 1);
        mpz_set_ui(b, q);
        mpz_powm_ui(r, b, p, M);
        if (mpz_cmp_ui(r, 1) == 0) {
          hits++;
          #pragma omp critical
          { printf("HIT p=%ld q=%ld\n", p, q); fflush(stdout); }
        }
      }
      mpz_clears(A, M, b, r, NULL);
    }
  }
  printf("DONE q=[%ld,%ld] pmax=%ld pairs=%ld hits=%ld\n", qlo, qhi, pmax, pairs, hits);
  return 0;
}
