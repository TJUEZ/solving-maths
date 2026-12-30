// ft3c.c -- MO 357133, family q = 3, wheel version of ft3b: only p == 26 or 35 (mod 36) can work
// (see ft3b.c for the two global necessary conditions), sieving done on t with p = 36 t + c.
// Same small-prime sieve as ft3.c (square factors q^2, q <= SQMAX; primes r == 1 mod 3, r <= RMAX with r | N
// requiring ord_r(3) | p). Every surviving p is tested: 3^p == 1 (mod p^2+p+1)?
// Usage: ft3c LO HI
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
static int test64(u64 p) {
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
static inline u128 mm128(u128 a, u128 b, u128 n, u128 ninv) {
  u128 tlo, thi, mlo, mhi; mul128(a, b, &tlo, &thi);
  u128 m = tlo * ninv; mul128(m, n, &mlo, &mhi);
  u128 u = thi + mhi + (tlo != 0);
  return u >= n ? u - n : u;
}
static int test128(u64 p) {
  u128 n = (u128)p * p + p + 1;
  u128 x0 = n; for (int i = 0; i < 7; i++) x0 *= 2 - n * x0;
  u128 ninv = -x0;
  u128 r = (-n) % n;
  u128 b = r + r; if (b >= n) b -= n; b += r; if (b >= n) b -= n;
  u128 x = r; int top = 63 - __builtin_clzll(p);
  for (int i = top; i >= 0; i--) { x = mm128(x, x, n, ninv); if ((p >> i) & 1) x = mm128(x, b, n, ninv); }
  return x == r;
}
#define SQMAX 3000
#define RMAX 3000
#define BT (1u << 18)
static int nsq; static u64 sqp[1000];
static int nr; static u64 rr[1000], rho[1000][2], ordr[1000]; static int bad[1000];
static int is_prime_small(u64 n) { if (n < 2) return 0; for (u64 d = 2; d * d <= n; d++) if (n % d == 0) return 0; return 1; }
static int squarefree_small(u64 n) { for (u64 d = 2; d * d <= n; d++) if (n % (d * d) == 0) return 0; return 1; }
static u64 invm(u64 a, u64 m) { for (u64 x = 1; x < m; x++) if (a * x % m == 1) return x; return 0; }  // small m only
static u64 invm_big(u64 a, u64 m) { // extended Euclid
  __int128 t = 0, nt = 1, r = m, nr2 = a % m;
  while (nr2) { __int128 q = r / nr2, tmp = t - q * nt; t = nt; nt = tmp; tmp = r - q * nr2; r = nr2; nr2 = tmp; }
  return (u64)(t < 0 ? t + m : t);
}
int main(int argc, char **argv) {
  u64 lo = strtoull(argv[1], 0, 10), hi = strtoull(argv[2], 0, 10);
  for (u64 q = 5; q <= SQMAX; q++) if (is_prime_small(q)) sqp[nsq++] = q;
  for (u64 r = 7; r <= RMAX; r++) if (r % 3 == 1 && is_prime_small(r)) {
    int k = 0; for (u64 x = 0; x < r; x++) if ((x * x + x + 1) % r == 0) rho[nr][k++] = x;
    u64 e = 1, y = 3 % r; while (y != 1) { y = y * 3 % r; e++; }
    rr[nr] = r; ordr[nr] = e; bad[nr] = (e % 3 == 0) || !squarefree_small(e); nr++;
  }
  u64 cs[2] = {26, 35};
  u64 tested = 0, hits = 0;
  for (int ci = 0; ci < 2; ci++) {
    u64 c = cs[ci];
    u64 t0 = (lo > c) ? (lo - c + 35) / 36 : 0;     // smallest t with 36t+c >= lo
    u64 t1 = (hi > c) ? (hi - c + 35) / 36 : 0;     // t < t1  <=> 36t+c < hi
    if (t1 <= t0) continue;
    u64 nb = (t1 - t0 + BT - 1) / BT;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+ : tested, hits)
    for (u64 bi = 0; bi < nb; bi++) {
      u64 ts = t0 + bi * BT, te = ts + BT; if (te > t1) te = t1;
      u64 len = te - ts;
      unsigned char *mark = calloc(len, 1);
      for (int i = 0; i < nsq; i++) {           // 36t + c == 0 mod q^2
        u64 q2 = sqp[i] * sqp[i];
        u64 tt = (u64)(((u128)(q2 - c % q2) % q2) * invm_big(36 % q2, q2) % q2);
        u64 st = (tt + q2 - ts % q2) % q2;
        for (u64 j = st; j < len; j += q2) mark[j] = 1;
      }
      for (int i = 0; i < nr; i++) {
        u64 r = rr[i], i36 = invm(36 % r, r);
        for (int k = 0; k < 2; k++) {
          u64 tt = ((rho[i][k] + r - c % r) % r) * i36 % r;
          u64 st = (tt + r - ts % r) % r;
          if (bad[i]) { for (u64 j = st; j < len; j += r) mark[j] = 1; }
          else { u64 e = ordr[i]; for (u64 j = st; j < len; j += r) if ((36 * (ts + j) + c) % e) mark[j] = 1; }
        }
      }
      for (u64 j = 0; j < len; j++) {
        if (mark[j]) continue;
        u64 p = 36 * (ts + j) + c;
        if (p < lo || p >= hi || p < 5) continue;
        tested++;
        int ok = (p < 3000000000ULL) ? test64(p) : test128(p);
        if (ok) { hits++;
          #pragma omp critical
          { printf("HIT %llu\n", (unsigned long long)p); fflush(stdout); }
        }
      }
      free(mark);
    }
  }
  printf("DONE lo=%llu hi=%llu tested=%llu hits=%llu\n", (unsigned long long)lo, (unsigned long long)hi,
         (unsigned long long)tested, (unsigned long long)hits);
  return 0;
}
