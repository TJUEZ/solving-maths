// MO 432432: search integers z with z^3 + 1 powerful (|z^3+1| powerful), |z| up to X.
// z^3+1 = (z+1)(z^2-z+1), gcd | 3.  Write t = z+1 (z >= 0 branch) or t = w-1 with z = -w (z <= -2 branch):
//   z >= 0 :  z^3+1   = t * (t^2 - 3t + 3)
//   z = -w :  |z^3+1| = w^3-1 = t * (t^2 + 3t + 3)     (t = w-1)
// 3 | t  <=>  3 | (t^2 -+ 3t + 3), and then v3(t^2 -+ 3t + 3) = 1.  Every other prime divides only one factor.
// So z^3+1 is powerful iff t = 3^e * M with M powerful, 3 not dividing M, and Q = (t^2 -+ 3t + 3) / 3^[e>=1]
// is powerful.  Prime factors of Q are = 1 mod 6.  Q < B^5 after trial division by primes <= B leaves a
// cofactor c whose prime factors are > B, so c is powerful iff c is 1, a square or a cube.
// Build: gcc -O3 -march=native -fopenmp -o p432432 p432432.c -lm ; run: ./p432432 X threads
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <omp.h>
typedef unsigned __int128 u128;
typedef uint64_t u64;

static u64 *pr; static u64 (*roots_p)[2]; static u64 (*roots_m)[2]; static int npr;

static u64 isqrt64(u64 n){ u64 r = (u64)sqrtl((long double)n); while (r*r > n) r--; while ((r+1)*(r+1) <= n) r++; return r; }
static u128 isqrt128(u128 n){ if (n == 0) return 0; long double d = sqrtl((long double)n); u128 r = (u128)d;
  while (r*r > n) r--; while ((r+1)*(r+1) <= n) r++; return r; }
static u128 icbrt128(u128 n){ if (n == 0) return 0; long double d = cbrtl((long double)n); u128 r = (u128)d;
  while (r*r*r > n) r--; while ((r+1)*(r+1)*(r+1) <= n) r++; return r; }

static u64 powmod(u64 a, u64 e, u64 m){ u128 r = 1, b = a % m; while (e){ if (e & 1) r = r*b % m; b = b*b % m; e >>= 1; } return (u64)r; }
// sqrt of a mod prime q (q = 1 mod 6), Tonelli-Shanks
static u64 sqrtmod(u64 a, u64 q){
  a %= q; if (a == 0) return 0;
  if (powmod(a, (q-1)/2, q) != 1) return (u64)-1;
  u64 Q = q-1, S = 0; while (!(Q & 1)) { Q >>= 1; S++; }
  u64 z = 2; while (powmod(z, (q-1)/2, q) != q-1) z++;
  u64 M = S, c = powmod(z, Q, q), t = powmod(a, Q, q), R = powmod(a, (Q+1)/2, q);
  while (t != 1){ u64 i = 0, tt = t; while (tt != 1){ tt = (u128)tt*tt % q; i++; }
    u64 b = c; for (u64 j = 0; j + 1 < M - i; j++) b = (u128)b*b % q;
    M = i; c = (u128)b*b % q; t = (u128)t*c % q; R = (u128)R*b % q; }
  return R;
}

// is Q (coprime to 6) powerful?  sgn: +1 for t^2+3t+3, -1 for t^2-3t+3 (roots used for fast divisibility)
static int powerful_Q(u128 Q, u64 t, int sgn){
  for (int i = 0; i < npr; i++){
    u64 q = pr[i];
    if ((u128)q*q*q*q*q > Q && (u128)q*q > 0) { /* B^5 > Q: stop early */
      // remaining cofactor has all prime factors >= q; powerful iff 1, square or cube (needs q^5 > Q)
      break; }
    u64 tm = t % q; u64 r0 = sgn > 0 ? roots_p[i][0] : roots_m[i][0], r1 = sgn > 0 ? roots_p[i][1] : roots_m[i][1];
    if (tm != r0 && tm != r1) continue;
    // q | Q
    int v = 0; while (Q % q == 0){ Q /= q; v++; }
    if (v == 1) return 0;
  }
  if (Q == 1) return 1;
  u128 s = isqrt128(Q); if (s*s == Q) return 1;
  u128 c = icbrt128(Q); if (c*c*c == Q) return 1;
  return 0;
}

int main(int argc, char **argv){
  u64 X = strtoull(argv[1], 0, 10); int th = atoi(argv[2]);
  omp_set_num_threads(th);
  // primes = 1 mod 6 up to B with B^5 > max Q ~ (X+1)^2 + 3(X+1) + 3
  long double Qmax = (long double)(X+2)*(X+5);
  u64 B = (u64)powl(Qmax, 0.2L) + 2;
  char *s = calloc(B+1, 1); pr = malloc(sizeof(u64)*(B/2+10)); npr = 0;
  for (u64 i = 2; i <= B; i++) if (!s[i]) { if (i % 6 == 1) pr[npr++] = i; for (u64 j = i*i; j <= B; j += i) s[j] = 1; }
  roots_p = malloc(sizeof(u64)*2*npr); roots_m = malloc(sizeof(u64)*2*npr);
  for (int i = 0; i < npr; i++){ u64 q = pr[i];
    // x^2 + 3x + 3 = 0 : x = (-3 +- sqrt(-3)) / 2 ; x^2 - 3x + 3 = 0 : x = (3 +- sqrt(-3))/2
    u64 r = sqrtmod(q - 3, q); u64 inv2 = (q+1)/2;
    roots_p[i][0] = (u128)((q - 3 + r) % q) * inv2 % q; roots_p[i][1] = (u128)((q - 3 + q - r) % q) * inv2 % q;
    roots_m[i][0] = (u128)((3 + r) % q) * inv2 % q;     roots_m[i][1] = (u128)((3 + q - r) % q) * inv2 % q;
  }
  fprintf(stderr, "X=%llu B=%llu primes(1 mod 6)=%d\n", (unsigned long long)X, (unsigned long long)B, npr);
  // squarefree b coprime to 3 up to cbrt(X)
  u64 bmax = (u64)cbrtl((long double)X) + 2;
  char *sqf = malloc(bmax+1); for (u64 i = 0; i <= bmax; i++) sqf[i] = 1;
  for (u64 p = 2; p*p <= bmax; p++) for (u64 j = p*p; j <= bmax; j += p*p) sqf[j] = 0;
  u64 cnt = 0; int nsol = 0;
  // task list: (b, a_lo, a_hi) chunks so that b = 1 (the largest share) is split across threads
  u64 ntask = 0, cap = 1024; u64 (*task)[3] = malloc(sizeof(u64)*3*cap);
  for (u64 b = 1; b <= bmax; b++){
    if (!sqf[b] || b % 3 == 0) continue;
    u128 b3 = (u128)b*b*b; if (b3 > X) continue;
    u64 amax = isqrt64((u64)(X / (u64)b3));
    for (u64 lo = 1; lo <= amax; lo += 200000){
      if (ntask == cap){ cap *= 2; task = realloc(task, sizeof(u64)*3*cap); }
      task[ntask][0] = b; task[ntask][1] = lo; task[ntask][2] = (lo + 199999 < amax) ? lo + 199999 : amax; ntask++;
    }
  }
  #pragma omp parallel for schedule(dynamic, 1) reduction(+:cnt)
  for (u64 ti = 0; ti < ntask; ti++){
    u64 b = task[ti][0]; u128 b3 = (u128)b*b*b;
    for (u64 a = task[ti][1]; a <= task[ti][2]; a++){
      if (a % 3 == 0) continue;
      u64 M = (u64)((u128)a*a*b3);
      for (u64 t = M, e = 0; t <= X; e++){
        cnt++;
        for (int sgn = -1; sgn <= 1; sgn += 2){
          u128 Q = (u128)t*t + (sgn > 0 ? (u128)3*t + 3 : (u128)3 - (u128)3*t);
          if (e >= 1){ if (Q % 3) { fprintf(stderr, "bug v3\n"); } Q /= 3; if (Q % 3 == 0) fprintf(stderr, "bug v3b\n"); }
          if (powerful_Q(Q, t, sgn)){
            long long z = sgn < 0 ? (long long)t - 1 : -(long long)(t + 1);
            #pragma omp critical
            { printf("SOLUTION z=%lld (t=%llu, e=%llu)\n", z, (unsigned long long)t, (unsigned long long)e); fflush(stdout); nsol++; }
          }
        }
        if (t > X / 3) break;
        t *= 3;
      }
    }
  }
  printf("done X=%llu candidates t=%llu solutions printed=%d\n", (unsigned long long)X, (unsigned long long)cnt, nsol);
  return 0;
}
