// cube415.c -- MO 415350: x^3+1 = (x-k) y^3 with 0<k<x, y>0.
// Equivalent: x^3+1 = d*y^3 with 1 <= d < x  (d = x-k).  We search all x < X for
//   dmin(x) := (x^3+1)/(largest cube dividing x^3+1)  <  LAM*x      (LAM=1 is the problem; LAM>1 only for testing)
// Write a = x+1, b = x^2-x+1; gcd(a,b) | 3, 3 | b <=> x == 2 (mod 3), and then 3 || b.  Let w^3 be the largest
// cube dividing b' = b / 3^[3|b] (all primes of b' are == 1 mod 3).  Then dmin >= b'/w^3, so a hit needs
// 3*LAM*w^3 >= x, and w^3 <= b' < X^2, i.e. w < X^(2/3).
// Enumeration (complete): DFS over s (primes == 1 mod 3, increasing) with s^3 <= X:
//   internal node s: candidates x == root of t^2-t+1 (mod s^3), x <= min(X-1, 3*LAM*s^3); tested assuming w = s
//     (that test is exact when s is the true w and never gives false positives);
//   leaf c = s*l^e with l^(3e) <= X < c^3: CRT roots mod c^3 that are < X, exact test;
// Phase B: prime powers l^e0 (l == 1 mod 3, e0 minimal with l^(3 e0) > X, l^e0 <= X^(2/3)): roots mod l^(3e0)
//   that are < X are the only possible x; exact test.
// Every x whose true w satisfies 3*LAM*w^3 >= x is examined exactly once in an exact or an exact-when-maximal way.
// Usage: cube415 X LAM   (X <= 1e18)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>
typedef uint64_t u64; typedef unsigned __int128 u128; typedef __int128 i128;

static u64 X, LAM;
static u64 *smallp; static int nsmall;          // all primes up to SMALLMAX (trial division)
#define SMALLMAX 1100000
static u64 *p1; static int np1;                 // primes == 1 mod 3 up to X^(1/3)
static u64 hits = 0, ntest_exact = 0, ntest_fast = 0;

static u64 icbrt(u128 n) { // floor cube root, n < 2^128
  u64 r = (u64)cbrtl((long double)n);
  while ((u128)r * r * r > n) r--;
  while ((u128)(r + 1) * (r + 1) * (r + 1) <= n) r++;
  return r;
}
static u64 mulmod(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 powmod(u64 a, u64 e, u64 m) { u64 r = 1 % m; a %= m; while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; } return r; }
static u128 mulmod128(u128 a, u128 b, u128 m) { // m < 2^126, slow shift-add
  u128 r = 0; a %= m; b %= m;
  while (b) { if (b & 1) { r += a; if (r >= m) r -= m; } a += a; if (a >= m) a -= m; b >>= 1; }
  return r;
}
static u64 invmod(u64 a, u64 m) { // a invertible mod m, m < 2^63
  int64_t t = 0, nt = 1, r = (int64_t)m, nr = (int64_t)(a % m);
  while (nr) { int64_t q = r / nr, tmp; tmp = t - q * nt; t = nt; nt = tmp; tmp = r - q * nr; r = nr; nr = tmp; }
  if (t < 0) t += (int64_t)m; return (u64)t;
}
// 64-bit Montgomery powering (m odd, m < 2^63)
static inline u64 minv64(u64 n) { u64 x = n; for (int i = 0; i < 5; i++) x *= 2 - n * x; return x; }
static inline u64 mmul(u64 a, u64 b, u64 n, u64 ninv) { u128 t = (u128)a * b; u64 m = (u64)t * ninv; u128 s = t + (u128)m * n; u64 u = (u64)(s >> 64); return u >= n ? u - n : u; }
static u64 mpow(u64 a, u64 e, u64 n) { // a^e mod n
  u64 ninv = -minv64(n); u64 R = (u64)((((u128)1) << 64) % n); u64 R2 = (u64)((u128)R * R % n);
  u64 am = mmul(a % n, R2, n, ninv), x = R;
  while (e) { if (e & 1) x = mmul(x, am, n, ninv); am = mmul(am, am, n, ninv); e >>= 1; }
  return mmul(x, 1, n, ninv);
}

// cube part (as cube root) of n restricted to trial division by primes in list up to cbrt(n); returns cube root of the
// largest cube dividing n (exact, since any prime with p^3 | n has p <= cbrt(n)).
static u64 cube_root_part_u64(u64 n) {
  u64 cr = 1; u64 lim = icbrt(n);
  for (int i = 0; i < nsmall && smallp[i] <= lim; i++) {
    u64 p = smallp[i];
    if (n % p) continue;
    int e = 0; while (n % p == 0) { n /= p; e++; }
    for (int j = 0; j < e / 3; j++) cr *= p;
    lim = icbrt(n);
  }
  return cr;
}

// exact test: is dmin(x) < LAM*x ?  K = known integer with K^3 | b' (K coprime to 3), primes of K given.
static void exact_test(u64 x, u64 K) {
  if (x < 2) return;
  __atomic_add_fetch(&ntest_exact, 1, __ATOMIC_RELAXED);
  u64 a = x + 1; u128 b = (u128)x * x - x + 1;
  int t3 = 0; u64 a3 = a; u128 b3 = b;
  if (x % 3 == 2) { while (a3 % 3 == 0) { a3 /= 3; t3++; } t3++; b3 /= 3; }
  if (b3 % ((u128)K * K * K)) { printf("BUG K does not divide x=%llu K=%llu\n", (unsigned long long)x, (unsigned long long)K); return; }
  // full cube part of b3: m = b3/K^3; primes of K may divide m further; other primes found by trial division of m
  u128 m = b3 / ((u128)K * K * K);
  // remove primes of K from m entirely but keep track: compute w with w^3 | b3 maximal
  // simple approach: factor K by trial division (K small or prime), then for each prime q | K, v = v_q(b3)
  u64 w = 1; u64 Kt = K; u128 rest = b3;
  for (int i = 0; i < nsmall && (u64)smallp[i] * smallp[i] <= Kt; i++) {
    u64 q = smallp[i]; if (Kt % q) continue;
    while (Kt % q == 0) Kt /= q;
    int e = 0; while (rest % q == 0) { rest /= q; e++; }
    for (int j = 0; j < e / 3; j++) w *= q;
  }
  if (Kt > 1) { u64 q = Kt; int e = 0; while (rest % q == 0) { rest /= q; e++; } for (int j = 0; j < e / 3; j++) w *= q; }
  // now rest = b3 with primes of K removed; rest <= m (since K^3 | b3), rest < 2^64 needed for trial division routine
  (void)m;
  if (rest >> 64) { // should not happen for leaves/phase B (rest < X); fall back to slow loop
    u64 lim = icbrt(rest);
    for (int i = 0; i < nsmall && smallp[i] <= lim; i++) { u64 q = smallp[i]; if (rest % q) continue; int e = 0; while (rest % q == 0) { rest /= q; e++; } for (int j = 0; j < e / 3; j++) w *= q; lim = icbrt(rest); }
    if (lim > SMALLMAX) printf("WARN incomplete trial division x=%llu\n", (unsigned long long)x);
  } else {
    u64 r64 = (u64)rest; if (icbrt(r64) > SMALLMAX) printf("WARN cbrt beyond table x=%llu\n", (unsigned long long)x);
    w *= cube_root_part_u64(r64);
  }
  u128 B = b3 / ((u128)w * w * w);
  if (icbrt(a3) > SMALLMAX) printf("WARN a cbrt beyond table x=%llu\n", (unsigned long long)x);
  u64 ca = cube_root_part_u64(a3);
  u64 A = a3 / (ca * ca * ca);
  u64 f = (t3 % 3 == 0) ? 1 : (t3 % 3 == 1 ? 3 : 9);
  u128 lim = (u128)LAM * x;
  u128 Bf = B * f;
  if (Bf >= lim) return;
  if ((u128)A * Bf < lim) {
    __atomic_add_fetch(&hits, 1, __ATOMIC_RELAXED);
    #pragma omp critical
    { printf("HIT x=%llu d=%llu*%llu*%llu (A*B*3^r) y-part: ca=%llu w=%llu t3=%d\n", (unsigned long long)x,
             (unsigned long long)A, (unsigned long long)B, (unsigned long long)f, (unsigned long long)ca,
             (unsigned long long)w, t3); fflush(stdout); }
  }
}

static int is_cube_u64(u64 n) { u64 r = icbrt(n); return (u128)r * r * r == n; }

// fast test at internal node s (assume w = s): s^3 | b3.
static void fast_test(u64 x, u64 s) {
  if (x < 2) return;
  __atomic_add_fetch(&ntest_fast, 1, __ATOMIC_RELAXED);
  u64 a = x + 1; u128 b = (u128)x * x - x + 1;
  int t3 = 0; u64 a3 = a; u128 b3 = b;
  if (x % 3 == 2) { while (a3 % 3 == 0) { a3 /= 3; t3++; } t3++; b3 /= 3; }
  u128 s3 = (u128)s * s * s;
  if (b3 % s3) { printf("BUG s does not divide x=%llu s=%llu\n", (unsigned long long)x, (unsigned long long)s); return; }
  u128 Bs = b3 / s3;
  u64 f = (t3 % 3 == 0) ? 1 : (t3 % 3 == 1 ? 3 : 9);
  u128 lim = (u128)LAM * x;
  u128 Bf = Bs * f;
  if (Bf >= lim) return;
  u128 Amax128 = (lim - 1) / Bf;          // need A <= Amax
  int ok = 0;
  if (Amax128 >= a3) ok = 1;
  else {
    u64 Amax = (u64)Amax128;
    if (Amax <= 200000) {
      for (u64 Ap = 1; Ap <= Amax; Ap++) if (a3 % Ap == 0 && is_cube_u64(a3 / Ap)) { ok = 1; break; }
    } else {
      u64 ca = cube_root_part_u64(a3); if ((a3 / (ca * ca * ca)) <= Amax) ok = 1;
    }
  }
  if (ok) exact_test(x, s);   // confirm (exact test prints HIT)
}

// roots of t^2-t+1 mod l^k (l prime == 1 mod 3), returns the two roots (u64) for modulus l^k <= 2^63
static void roots_mod_pk(u64 l, int k, u64 *r1, u64 *r2) {
  // root mod l: -zeta where zeta = a^((l-1)/3) != 1
  u64 z = 1; for (u64 a = 2; ; a++) { z = powmod(a, (l - 1) / 3, l); if (z != 1) break; }
  u64 r = (l - z) % l;  // -zeta
  u64 mod = l;
  for (int i = 1; i < k; i++) {
    u64 nm = mod * l;
    // r is root mod 'mod'; lift to mod*l: r' = r + mod*t, t = -(f(r)/mod) * inv(2r-1) mod l
    u128 fr = (u128)r * r - r + 1;      // r < mod <= 2^63/l, fr < 2^126
    u64 q = (u64)((fr / mod) % l);
    u64 d = (u64)(((u128)2 * r + l - 1) % l);  // 2r-1 mod l
    u64 t = (l - mulmod(q, invmod(d, l), l)) % l;
    r = r + mod * t; mod = nm;
  }
  *r1 = r; *r2 = (1 + mod - r) % mod;
}

typedef struct { u64 l; int e; u64 pe3; u64 rt[2]; } PP;   // prime power l^e with l^(3e) <= X, roots mod l^(3e)
static PP *pp; static int npp; static int *ppstart;        // for prime index i: pp entries ppstart[i]..ppstart[i+1]-1

static void dfs(u64 s, u64 s3, u64 *R, int nR, int idx);

static void process_internal(u64 c, u64 c3, u64 *R, int nR) {
  // candidates x <= min(X-1, 3*LAM*c^3)
  u128 top = (u128)3 * LAM * c3; if (top > X - 1) top = X - 1;
  for (int i = 0; i < nR; i++) for (u128 x = R[i]; x <= top; x += c3) fast_test((u64)x, c);
}

static void dfs(u64 s, u64 s3, u64 *R, int nR, int idx) {
  // children: primes index j > idx
  for (int j = idx + 1; j < np1; j++) {
    u64 l = p1[j];
    if ((u128)s3 * l * l * l > X && (u128)l * l * l > X) break;   // l^3 > X: phase B territory and beyond
    for (int k = ppstart[j]; k < ppstart[j + 1]; k++) {
      PP *P = &pp[k];
      u128 c3 = (u128)s3 * P->pe3;
      u64 c = s; for (int t = 0; t < P->e; t++) c *= l;
      // CRT roots
      u64 m2 = P->pe3;
      u64 inv = (s3 == 1) ? 0 : invmod(s3 % m2, m2);
      if (c3 <= X) {
        int nC = 0; u64 *C = malloc(sizeof(u64) * 2 * (nR ? nR : 1));
        for (int a = 0; a < nR; a++) for (int bb = 0; bb < 2; bb++) {
          u64 x;
          if (s3 == 1) x = P->rt[bb];
          else { u64 diff = (P->rt[bb] + m2 - R[a] % m2) % m2; u64 t = mulmod(diff, inv, m2); x = R[a] + s3 * t; }
          C[nC++] = x;
        }
        process_internal(c, (u64)c3, C, nC);
        dfs(c, (u64)c3, C, nC, j);
        free(C);
      } else {
        // leaf: roots < X
        for (int a = 0; a < nR; a++) for (int bb = 0; bb < 2; bb++) {
          u128 x;
          if (s3 == 1) x = P->rt[bb];
          else {
            u64 diff = (P->rt[bb] + m2 - R[a] % m2) % m2;
            u64 t = mulmod(diff, inv, m2);
            x = (u128)R[a] + (u128)s3 * t;
          }
          if (x < X) exact_test((u64)x, c);
        }
        break;   // higher exponents are subsumed
      }
    }
  }
}

int main(int argc, char **argv) {
  X = strtoull(argv[1], 0, 10); LAM = strtoull(argv[2], 0, 10);
  int phases = (argc > 3) ? atoi(argv[3]) : 3;   // bit0: phase A, bit1: phase B
  // small primes
  char *cmp = calloc(SMALLMAX + 1, 1); smallp = malloc(sizeof(u64) * 100000);
  for (u64 i = 2; i <= SMALLMAX; i++) if (!cmp[i]) { smallp[nsmall++] = i; for (u64 j = i * i; j <= SMALLMAX; j += i) cmp[j] = 1; }
  u64 X13 = icbrt(X);              // l <= X13  <=> l^3 <= X
  u64 W = icbrt((u128)X * X) + 1;  // w < X^(2/3) <= W
  if (X13 > SMALLMAX) { fprintf(stderr, "X too large for tables\n"); return 1; }
  p1 = malloc(sizeof(u64) * 100000);
  for (int i = 0; i < nsmall && smallp[i] <= X13; i++) if (smallp[i] % 3 == 1) p1[np1++] = smallp[i];
  // prime powers with l^(3e) <= X
  pp = malloc(sizeof(PP) * (np1 * 8 + 8)); ppstart = malloc(sizeof(int) * (np1 + 1));
  for (int i = 0; i < np1; i++) {
    ppstart[i] = npp; u64 l = p1[i]; u128 pe3 = (u128)l * l * l; int e = 1;
    while (pe3 <= X) {
      PP P; P.l = l; P.e = e; P.pe3 = (u64)pe3; roots_mod_pk(l, 3 * e, &P.rt[0], &P.rt[1]);
      // sanity
      for (int t = 0; t < 2; t++) if ((((u128)P.rt[t] * P.rt[t] - P.rt[t] + 1) % P.pe3) != 0) { printf("BUG root\n"); return 1; }
      pp[npp++] = P; e++; pe3 *= (u128)l * l * l;
    }
  }
  ppstart[np1] = npp;
  fprintf(stderr, "X=%llu LAM=%llu X13=%llu W=%llu np1=%d npp=%d\n", (unsigned long long)X, (unsigned long long)LAM,
          (unsigned long long)X13, (unsigned long long)W, np1, npp);
  if (phases & 1) {
    // node s=1: internal candidates x <= 3*LAM (roots mod 1: all x)
    for (u64 x = 2; x <= 3 * LAM && x < X; x++) exact_test(x, 1);
    // parallelize over first prime index
    #pragma omp parallel for schedule(dynamic, 1)
    for (int j = 0; j < np1; j++) {
      u64 l = p1[j];
      for (int k = ppstart[j]; k < ppstart[j + 1]; k++) {
        PP *P = &pp[k];
        u64 c = 1; for (int t = 0; t < P->e; t++) c *= l;
        u64 C[2] = {P->rt[0], P->rt[1]};
        process_internal(c, P->pe3, C, 2);
        dfs(c, P->pe3, C, 2, j);
      }
    }
    fprintf(stderr, "phase A done: fast=%llu exact=%llu hits=%llu\n", (unsigned long long)ntest_fast,
            (unsigned long long)ntest_exact, (unsigned long long)hits);
  }
  if (phases & 2) {
    // Phase B part 1: primes l <= X13 (l == 1 mod 3) with e0>=2: l^(3e0) > X, l^e0 <= W
    for (int i = 0; i < np1; i++) {
      u64 l = p1[i]; int e0 = 1; u128 pe3 = (u128)l * l * l; u128 pe = l;
      while (pe3 <= X) { e0++; pe3 *= (u128)l * l * l; pe *= l; }
      if (pe > W) continue;
      // roots mod l^(3 e0): may exceed 2^63; compute via lifting in u128 using generic method
      // l^(3e0) <= X * l^3 <= 1e18 * 1e18: use u128 lifting
      u64 z = 1; for (u64 a = 2;; a++) { z = powmod(a, (l - 1) / 3, l); if (z != 1) break; }
      u128 r = (l - z) % l, mod = l;
      for (int t = 1; t < 3 * e0; t++) {
        // lift root r mod 'mod' to mod*l; f(r) is computed modulo M' = mod*l (< 2^127) by a slow shift-add mulmod
        u128 M2 = mod * l;
        if (M2 >> 126) { fprintf(stderr, "skip big modulus l=%llu\n", (unsigned long long)l); goto nextl; }
        u128 fr = (mulmod128(r, r, M2) + M2 - r % M2 + 1) % M2;   // f(r) mod M2, divisible by mod
        if (fr % mod) { printf("BUG lift l=%llu\n", (unsigned long long)l); goto nextl; }
        u64 q = (u64)(fr / mod);
        u64 d = (u64)((2 * r + l - 1) % l);
        u64 tt = (l - mulmod(q, invmod(d, l), l)) % l;
        r = r + mod * tt; mod = M2;
      }
      {
        u128 chk = (mulmod128(r, r, mod) + mod - r % mod + 1) % mod;
        if (chk) { printf("BUG final root l=%llu\n", (unsigned long long)l); goto nextl; }
      }
      {
        u128 rr[2] = {r, (1 + mod - r) % mod};
        for (int t = 0; t < 2; t++) if (rr[t] < X) { u64 K = 1; for (int u = 0; u < e0; u++) K *= l; exact_test((u64)rr[t], K); }
      }
      nextl:;
    }
    // Phase B part 2: primes l in (X13, W], l == 1 mod 3, e0 = 1: roots mod l^3 below X.
    u64 lo = X13 + 1, hi = W;   // inclusive
    u64 seg = 1ULL << 23;       // numbers per segment
    u64 nseg = (hi - lo) / seg + 1;
    u64 sqrtW = (u64)sqrtl((long double)hi) + 1;
    if (sqrtW > SMALLMAX) { fprintf(stderr, "W too large\n"); return 1; }
    u64 nprimesB = 0;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+ : nprimesB)
    for (u64 sgi = 0; sgi < nseg; sgi++) {
      u64 s0 = lo + sgi * seg; u64 s1 = s0 + seg - 1; if (s1 > hi) s1 = hi;
      if (s0 > hi) continue;
      unsigned char *isc = calloc(s1 - s0 + 1, 1);
      for (int i = 0; i < nsmall && smallp[i] <= sqrtW; i++) {
        u64 p = smallp[i]; if (p * p > s1) break;
        if (p == 2) continue;
        u64 st = (s0 + p - 1) / p * p; if (st < p * p) st = p * p;
        if ((st & 1) == 0) st += p;
        for (u64 m = st; m <= s1; m += 2 * p) isc[m - s0] = 1;
      }
      for (u64 l = s0; l <= s1; l++) {
        if ((l & 1) == 0 || isc[l - s0] || l < 2 || l % 3 != 1) continue;
        nprimesB++;
        // root mod l
        u64 z = 1; for (u64 a = 2;; a++) { z = mpow(a, (l - 1) / 3, l); if (z != 1) break; }
        u64 r0 = (l - z) % l;
        u64 r0s[2] = {r0, (1 + l - r0) % l};
        u64 inv3 = (2 * l + 1) / 3;   // 3^{-1} mod l (l == 1 mod 3)
        for (int t = 0; t < 2; t++) {
          u64 r = r0s[t];
          // lift to l^2
          u128 fr = (u128)r * r - r + 1; u64 q = (u64)((fr / l) % l);
          u64 d = (u64)(((u128)2 * r + l - 1) % l);
          // (2r-1)^2 = 4 f(r) - 3 == -3 (mod l)  =>  (2r-1)^{-1} == -(2r-1)/3 (mod l)
          u64 dinv = (l - mulmod(d, inv3, l)) % l;
          u64 tt = (l - mulmod(q, dinv, l)) % l;
          u128 r1 = (u128)r + (u128)l * tt;           // root mod l^2, < l^2
          u128 l2 = (u128)l * l;
          if (l2 > X) {
            if (r1 >= X) continue;
            u128 l3 = l2 * l;
            u128 f1 = r1 * r1 - r1 + 1;               // r1 < X <= 1e18 so fits
            if (f1 % l3 == 0) exact_test((u64)r1, l);
          } else {
            // lift to l^3 (r1 < l^2 <= X <= 1e18)
            u128 f1 = r1 * r1 - r1 + 1; u64 q2 = (u64)((f1 / l2) % l);
            u64 d2 = (u64)((2 * r1 + l - 1) % l);
            u64 d2inv = (l - mulmod(d2, inv3, l)) % l;
            u64 t2 = (l - mulmod(q2, d2inv, l)) % l;
            u128 r2 = r1 + l2 * t2;
            if (r2 < X) exact_test((u64)r2, l);
          }
        }
      }
      free(isc);
    }
    fprintf(stderr, "phase B done: primes=%llu exact=%llu hits=%llu\n", (unsigned long long)nprimesB,
            (unsigned long long)ntest_exact, (unsigned long long)hits);
  }
  printf("DONE X=%llu LAM=%llu hits=%llu fast=%llu exact=%llu\n", (unsigned long long)X, (unsigned long long)LAM,
         (unsigned long long)hits, (unsigned long long)ntest_fast, (unsigned long long)ntest_exact);
  return 0;
}
