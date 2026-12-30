// chk491811.c -- numerical check of upstream Mathoverflow/491811 (all three conjectures, all branches) for small p.
// a_n(x) = sum_{i,j<=n} C(n,i)^2 C(n,j)^2 C(i+j,i) x^(i+j).
// Part 1: for primes 5 <= p <= PMAX, the mod p^2 congruences for S = sum_{k<p} a_k(x)/d^k and the weighted sum.
// Part 2: for primes 5 <= p <= P2, n <= NMAX: (W(pn) - c*p*W(n)) / (pn)^2 in Z_p  (checked mod p^(2+2 v_p(n))).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64; typedef int64_t i64; typedef unsigned __int128 u128;
static u64 M;  // modulus
static inline u64 mm(u64 a, u64 b) { return (u64)((u128)a * b % M); }
static inline u64 md(i64 a) { i64 r = a % (i64)M; return r < 0 ? (u64)(r + (i64)M) : (u64)r; }
static u64 pw(u64 a, u64 e) { u64 r = 1 % M; while (e) { if (e & 1) r = mm(r, a); a = mm(a, a); e >>= 1; } return r; }
static u64 inv_mod(u64 a, u64 m) { // a coprime to m
  i64 t = 0, nt = 1, r = (i64)m, nr = (i64)(a % m);
  while (nr) { i64 q = r / nr, tmp = t - q * nt; t = nt; nt = tmp; tmp = r - q * nr; r = nr; nr = tmp; }
  return (u64)(t < 0 ? t + (i64)m : t);
}
static int isprime(int n) { if (n < 2) return 0; for (int d = 2; d * d <= n; d++) if (n % d == 0) return 0; return 1; }
static int legendre(i64 a, int p) { // (a/p), p odd prime
  i64 r = a % p; if (r < 0) r += p; if (r == 0) return 0;
  u64 e = (p - 1) / 2, b = (u64)r, res = 1; while (e) { if (e & 1) res = res * b % p; b = b * b % p; e >>= 1; }
  return res == 1 ? 1 : -1;
}
static u64 *C;  static int CN;   // Pascal triangle mod M, rows 0..CN-1
#define CC(n, k) C[(size_t)(n) * CN + (k)]
static void build_pascal(int N) {
  CN = N; free(C); C = calloc((size_t)N * N, sizeof(u64));
  for (int n = 0; n < N; n++) { CC(n, 0) = 1 % M; for (int k = 1; k <= n; k++) CC(n, k) = (CC(n - 1, k - 1) + (k <= n - 1 ? CC(n - 1, k) : 0)) % M; }
}
static u64 a_n(int n, i64 x) {  // a_n(x) mod M (needs Pascal rows up to 2n)
  u64 xm = md(x); u64 *xp = malloc(sizeof(u64) * (2 * n + 1)); xp[0] = 1 % M; for (int s = 1; s <= 2 * n; s++) xp[s] = mm(xp[s - 1], xm);
  u64 tot = 0;
  for (int i = 0; i <= n; i++) { u64 ci = mm(CC(n, i), CC(n, i));
    for (int j = 0; j <= n; j++) { u64 cj = mm(CC(n, j), CC(n, j)); tot = (tot + mm(mm(ci, cj), mm(CC(i + j, i), xp[i + j]))) % M; } }
  free(xp); return tot;
}
int main(int argc, char **argv) {
  int PMAX = atoi(argv[1]), P2 = atoi(argv[2]), NMAX = atoi(argv[3]);
  long fails = 0, checks = 0;
  // ---------- Part 1 ----------
  for (int p = 5; p <= PMAX; p++) {
    if (!isprime(p)) continue;
    M = (u64)p * p; build_pascal(2 * p);
    i64 xs[3] = {-1, 2, -4}, ds[3] = {-3, 9, 9};
    u64 S[3], Wt[3];   // Wt: weighted sums (28k+17), (7k+3), (8k+5)
    i64 wu[3] = {28, 7, 8}, wv[3] = {17, 3, 5};
    for (int t = 0; t < 3; t++) {
      u64 dinv = inv_mod(md(ds[t]), M), dk = 1 % M; S[t] = 0; Wt[t] = 0;
      for (int k = 0; k < p; k++) { u64 ak = a_n(k, xs[t]); u64 term = mm(ak, dk); S[t] = (S[t] + term) % M; Wt[t] = (Wt[t] + mm(md(wu[t] * k + wv[t]), term)) % M; dk = mm(dk, dinv); }
    }
    // Conjecture 1
    i64 P = p;
    int found = 0;
    for (i64 x = 0; x * x <= P; x++) for (i64 y = 0; x * x + y * y <= P; y++) if (x * x + y * y == P) {
      // all sign/order variants
      i64 X4[8][2] = {{x,y},{-x,y},{x,-y},{-x,-y},{y,x},{-y,x},{y,-x},{-y,-x}};
      for (int v = 0; v < 8; v++) { i64 a = X4[v][0], b = X4[v][1];
        if (a % 3 != 0 && b % 3 == 0) { checks++; if (S[0] != md(4 * a * a - 2 * P)) { fails++; printf("FAIL C1a p=%d x=%lld y=%lld\n", p, (long long)a, (long long)b); } }
        if (((a - b) % 3 == 0) && b % 3 != 0) { checks++; if (S[0] != md(4 * a * b)) { fails++; printf("FAIL C1b p=%d x=%lld y=%lld\n", p, (long long)a, (long long)b); } }
      }
      found = 1;
    }
    if (p % 4 == 3) { checks++; if (S[0] != 0) { fails++; printf("FAIL C1c p=%d\n", p); } }
    if (p % 4 == 1 && !found) printf("WARN no rep p=%d\n", p);
    { checks++; i64 want = P * (11 + 6 * legendre(P, 3)); if (Wt[0] != md(want)) { fails++; printf("FAIL C1w p=%d\n", p); } }
    // Conjectures 2 and 3: D = 21 (x=2) and D = 33 (x=-4); D = 3*q with q = 7 or 11
    for (int t = 1; t <= 2; t++) {
      int q = (t == 1) ? 7 : 11; i64 D = 3 * q;
      int lm1 = legendre(-1, p), l3 = legendre(P, 3), lq = legendre(P, q);
      for (i64 x = 0; x * x <= 2 * P; x++) for (i64 y = 0; x * x + D * y * y <= 2 * P; y++) {
        i64 v = x * x + D * y * y, w = 3 * x * x + q * y * y;
        if (t == 1) {
          if (lm1 == 1 && l3 == 1 && lq == 1 && v == P) { checks++; if (S[1] != md(4 * x * x - 2 * P)) { fails++; printf("FAIL C2a p=%d\n", p); } }
          if (lq == 1 && lm1 == -1 && l3 == -1 && v == 2 * P) { checks++; if (S[1] != md(2 * x * x - 2 * P)) { fails++; printf("FAIL C2b p=%d\n", p); } }
          if (l3 == 1 && lm1 == -1 && lq == -1 && w == P) { checks++; if (S[1] != md(12 * x * x - 2 * P)) { fails++; printf("FAIL C2c p=%d\n", p); } }
          if (lm1 == 1 && l3 == -1 && lq == -1 && w == 2 * P) { checks++; if (S[1] != md(6 * x * x - 2 * P)) { fails++; printf("FAIL C2d p=%d\n", p); } }
        } else {
          if (lm1 == 1 && l3 == 1 && lq == 1 && v == P) { checks++; if (S[2] != md(4 * x * x - 2 * P)) { fails++; printf("FAIL C3a p=%d\n", p); } }
          if (lm1 == 1 && l3 == -1 && lq == -1 && v == 2 * P) { checks++; if (S[2] != md(2 * x * x - 2 * P)) { fails++; printf("FAIL C3b p=%d\n", p); } }
          if (lq == 1 && lm1 == -1 && l3 == -1 && w == P) { checks++; if (S[2] != md(12 * x * x - 2 * P)) { fails++; printf("FAIL C3c p=%d\n", p); } }
          if (l3 == 1 && lm1 == -1 && lq == -1 && w == 2 * P) { checks++; if (S[2] != md(6 * x * x - 2 * P)) { fails++; printf("FAIL C3d p=%d\n", p); } }
        }
      }
      if (legendre(-D, p) == -1) { checks++; if (S[t] != 0) { fails++; printf("FAIL C%d zero p=%d\n", t + 1, p); } }
    }
  }
  printf("part1 PMAX=%d checks=%ld fails=%ld\n", PMAX, checks, fails);
  // ---------- Part 2: integrality ----------
  long checks2 = 0, fails2 = 0;
  for (int p = 5; p <= P2; p++) {
    if (!isprime(p)) continue;
    u64 p4 = (u64)p * p * p * p; M = p4;
    int K = p * NMAX; build_pascal(2 * K);
    i64 xs[3] = {-1, 2, -4}, ds[3] = {-3, 9, 9}, wu[3] = {28, 7, 8}, wv[3] = {17, 3, 5};
    for (int t = 0; t < 3; t++) {
      if (t == 0 && p % 3 != 1) continue;     // conjecture 1 integrality only for p == 1 mod 3
      if (t == 2 && p == 11) continue;
      u64 *Wp = malloc(sizeof(u64) * (K + 1)); Wp[0] = 0;
      u64 dinv = inv_mod(md(ds[t]), M), dk = 1 % M;
      for (int k = 0; k < K; k++) { u64 ak = a_n(k, xs[t]); Wp[k + 1] = (Wp[k] + mm(md(wu[t] * k + wv[t]), mm(ak, dk))) % M; dk = mm(dk, dinv); }
      i64 c = 1; if (t == 2) c = legendre(33, p);
      for (int n = 1; n <= NMAX; n++) {
        int v = (n % p == 0) ? 1 : 0; if (n % ((i64)p * p) == 0) continue;  // need mod p^(2+2v) <= p^4
        u64 mod = (v == 0) ? (u64)p * p : p4;
        u64 lhs = (Wp[p * n] + M - mm(md(c * p), Wp[n])) % M;
        checks2++; if (lhs % mod) { fails2++; printf("FAIL integrality t=%d p=%d n=%d\n", t + 1, p, n); }
      }
      free(Wp);
    }
  }
  printf("part2 P2=%d NMAX=%d checks=%ld fails=%ld\n", P2, NMAX, checks2, fails2);
  return 0;
}
