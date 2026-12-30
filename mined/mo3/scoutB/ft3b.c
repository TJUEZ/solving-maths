// ft3.c -- MO 357133 (Feit-Thompson for coprime square-free p,q), family q = 3.
// (p^3-1)/(p-1) = N = p^2+p+1 divides (3^p-1)/2  <=>  3^p == 1 (mod N)   (N is odd).
// p == 1 (mod 3) gives 3 | N, impossible; 3 | p violates coprimality. So only p == 2 (mod 3).
// Sieve (only skips p that provably cannot work, assuming p square-free):
//   * p divisible by q^2 for a prime q <= SQMAX (not square-free);
//   * a prime r == 1 (mod 3), r <= RMAX, with r | N needs ord_r(3) | p; if ord_r(3) is divisible
//     by 3 or not square-free this is impossible, otherwise it needs p == 0 (mod ord_r(3)).
// Every surviving p is tested with a Montgomery powering mod N (64-bit if N < 2^63, else 128-bit).
// Usage: ft3b LO HI   (tests LO <= p < HI). Hits are printed as "HIT p".
// ft3b additionally uses two global necessary conditions (valid for square-free p == 2 mod 3):
//   * every prime r | N has ord_r(3) | p, 3 does not divide p  =>  3 is a cube mod every r | N  =>  (cubic reciprocity,
//     supplementary law for 3 applied to the primary associate -1-(p+1)w of p-w, multiplicative in the denominator)
//     p == 8 (mod 9);
//   * p odd => ord_r(3) odd => 3 is a square mod every r | N => Jacobi (3/N) = 1 => N == 1 (mod 4) => p == 3 (mod 4);
//     p even and square-free => p == 2 (mod 4).   Together: p mod 36 in {26, 35}.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>
typedef uint64_t u64;
typedef unsigned __int128 u128;

static inline u64 inv64(u64 n) { u64 x = n; for (int i = 0; i < 5; i++) x *= 2 - n * x; return x; }
static inline u64 mm64(u64 a, u64 b, u64 n, u64 ninv) {
  u128 t = (u128)a * b; u64 m = (u64)t * ninv; u128 s = t + (u128)m * n;
  u64 u = (u64)(s >> 64); return u >= n ? u - n : u;
}
static int test64(u64 p) {  // requires N < 2^63
  u64 n = p * p + p + 1, ninv = -inv64(n);
  u64 r = (u64)((((u128)1) << 64) % n);
  u64 b = (u64)(((u128)r * 3) % n);
  u64 x = r; int top = 63 - __builtin_clzll(p);
  for (int i = top; i >= 0; i--) { x = mm64(x, x, n, ninv); if ((p >> i) & 1) x = mm64(x, b, n, ninv); }
  return x == r;
}
static inline void mul128(u128 a, u128 b, u128 *lo, u128 *hi) {
  u64 a0 = (u64)a, a1 = (u64)(a >> 64), b0 = (u64)b, b1 = (u64)(b >> 64);
  u128 p00 = (u128)a0 * b0, p01 = (u128)a0 * b1, p10 = (u128)a1 * b0, p11 = (u128)a1 * b1;
  u128 mid = (p00 >> 64) + (u64)p01 + (u64)p10;
  *lo = ((u128)(u64)mid << 64) | (u64)p00;
  *hi = p11 + (p01 >> 64) + (p10 >> 64) + (mid >> 64);
}
static inline u128 mm128(u128 a, u128 b, u128 n, u128 ninv) {  // n odd, n < 2^126
  u128 tlo, thi, mlo, mhi; mul128(a, b, &tlo, &thi);
  u128 m = tlo * ninv; mul128(m, n, &mlo, &mhi);
  u128 u = thi + mhi + (tlo != 0);
  return u >= n ? u - n : u;
}
static int test128(u64 p) {
  u128 n = (u128)p * p + p + 1;
  u128 x0 = n; for (int i = 0; i < 7; i++) x0 *= 2 - n * x0;
  u128 ninv = -x0;
  u128 r = (-n) % n;               // 2^128 mod n
  u128 b = r + r; if (b >= n) b -= n; b += r; if (b >= n) b -= n;  // 3R mod n
  u128 x = r; int top = 63 - __builtin_clzll(p);
  for (int i = top; i >= 0; i--) { x = mm128(x, x, n, ninv); if ((p >> i) & 1) x = mm128(x, b, n, ninv); }
  return x == r;
}


static void print128(u128 v){ char buf[64]; int i=63; buf[i]=0; if(!v){printf("0");return;} while(v){buf[--i]='0'+(int)(v%10); v/=10;} printf("%s",buf+i); }
static void debug(u64 p){
  if (p < 3000000000ULL) {
    u64 n = p * p + p + 1, ninv = -inv64(n);
    u64 r = (u64)((((u128)1) << 64) % n); u64 b = (u64)(((u128)r * 3) % n);
    u64 x = r; int top = 63 - __builtin_clzll(p);
    for (int i = top; i >= 0; i--) { x = mm64(x, x, n, ninv); if ((p >> i) & 1) x = mm64(x, b, n, ninv); }
    printf("p=%llu m64=%llu ", (unsigned long long)p, (unsigned long long)mm64(x, 1, n, ninv));
  }
  u128 n = (u128)p * p + p + 1;
  u128 x0 = n; for (int i = 0; i < 7; i++) x0 *= 2 - n * x0;
  u128 ninv = -x0; u128 r = (-n) % n;
  u128 b = r + r; if (b >= n) b -= n; b += r; if (b >= n) b -= n;
  u128 x = r; int top = 63 - __builtin_clzll(p);
  for (int i = top; i >= 0; i--) { x = mm128(x, x, n, ninv); if ((p >> i) & 1) x = mm128(x, b, n, ninv); }
  printf("p=%llu m128=", (unsigned long long)p); print128(mm128(x, 1, n, ninv)); printf("\n");
}

#define SQMAX 3000
#define RMAX 3000
#define BLK (1u << 20)
static int nsq; static u64 sq[1000];
static int nr; static u64 rr[1000], rho1[1000], rho2[1000], ordr[1000]; static int bad[1000];

static int is_prime_small(u64 n) { if (n < 2) return 0; for (u64 d = 2; d * d <= n; d++) if (n % d == 0) return 0; return 1; }
static int squarefree_small(u64 n) { for (u64 d = 2; d * d <= n; d++) if (n % (d * d) == 0) return 0; return 1; }

int main(int argc, char **argv) {
  if (argc >= 3 && !strcmp(argv[1], "check")) { for (int i = 2; i < argc; i++) debug(strtoull(argv[i], 0, 10)); return 0; }
  if (argc < 3) { fprintf(stderr, "usage: ft3 LO HI\n"); return 1; }
  u64 lo = strtoull(argv[1], 0, 10), hi = strtoull(argv[2], 0, 10);
  if (lo < 5) lo = 5;
  for (u64 q = 2; q <= SQMAX; q++) if (is_prime_small(q)) sq[nsq++] = q * q;
  for (u64 r = 7; r <= RMAX; r++) if (r % 3 == 1 && is_prime_small(r)) {
    int k = 0; u64 rt[2];
    for (u64 x = 0; x < r; x++) if ((x * x + x + 1) % r == 0) rt[k++] = x;
    u64 e = 1, y = 3 % r; while (y != 1) { y = y * 3 % r; e++; }
    rr[nr] = r; rho1[nr] = rt[0]; rho2[nr] = rt[1]; ordr[nr] = e;
    bad[nr] = (e % 3 == 0) || !squarefree_small(e);
    nr++;
  }
  u64 b0 = lo / BLK, b1 = (hi - 1) / BLK;
  u64 tested = 0, hits = 0;
  #pragma omp parallel for schedule(dynamic, 1) reduction(+ : tested, hits)
  for (u64 blk = b0; blk <= b1; blk++) {
    unsigned char *mark = malloc(BLK);
    memset(mark, 0, BLK);
    u64 s = blk * BLK;
    for (int i = 0; i < nsq; i++) { u64 q2 = sq[i]; u64 st = (q2 - s % q2) % q2; for (u64 j = st; j < BLK; j += q2) mark[j] = 1; }
    for (int i = 0; i < nr; i++) {
      u64 r = rr[i];
      u64 rts[2] = {rho1[i], rho2[i]};
      for (int t = 0; t < 2; t++) {
        u64 st = (rts[t] + r - s % r) % r;
        if (bad[i]) { for (u64 j = st; j < BLK; j += r) mark[j] = 1; }
        else { u64 e = ordr[i]; for (u64 j = st; j < BLK; j += r) if ((s + j) % e) mark[j] = 1; }
      }
    }
    u64 pst = s; if (pst < lo) pst = lo;
    u64 pen = s + BLK; if (pen > hi) pen = hi;
    u64 p = pst + ((2 + 3 - pst % 3) % 3);
    for (; p < pen; p += 3) {
      { u64 m36 = p % 36; if (m36 != 26 && m36 != 35) continue; }
      if (mark[p - s]) continue;
      tested++;
      int ok = (p < 3000000000ULL) ? test64(p) : test128(p);
      if (ok) { hits++;
        #pragma omp critical
        { printf("HIT %llu\n", (unsigned long long)p); fflush(stdout); }
      }
    }
    free(mark);
  }
  printf("DONE lo=%llu hi=%llu tested=%llu hits=%llu\n", (unsigned long long)lo, (unsigned long long)hi,
         (unsigned long long)tested, (unsigned long long)hits);
  return 0;
}
