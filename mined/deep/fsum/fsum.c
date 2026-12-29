// Search for perfect e-th powers among sums of distinct factorials (Erdos 1108).
// Sums use distinct i! with i in {0,1,2,...}; 0! and 1! are both allowed (as in OEIS A025494).
//
// Method, for each largest element n:
//   split the other elements into a low part {0..K} and a high part H in {K+1..n-1}.
//   For each H, T = n! + sum_{i in H} i!.  Every y with T <= y^e <= T + L_K (L_K = 1 + sum_{i=1}^K i!)
//   is tried, and d = y^e - T is tested for being a sum of distinct factorials from {0..K}.
//   Test: x is a sum of distinct factorials from {1..K} iff all its factorial-base digits are 0 or 1
//   (and x < (K+1)!, automatic here).  With 0! allowed as well, test d and d-1.
//   K is chosen so that L_K is at most a few times sqrt(n!), so the window holds about one y.
//
// Usage: fsum n_lo n_hi e1 [e2 ...]       (OpenMP; set OMP_NUM_THREADS)
#include <gmp.h>
#include <omp.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static mpz_t F[200];      // factorials
static mpz_t L[200];      // L[K] = 1 + sum_{i=1}^K i!
static const uint64_t F20 = 2432902008176640000ULL;  // 20!

// is x (>= 0) a sum of distinct factorials from {1..K}?
static int rep1(const mpz_t x, int K, mpz_t tmp) {
    if (mpz_sgn(x) < 0) return 0;
    uint64_t r = mpz_fdiv_ui(x, F20);
    int lim = K < 19 ? K : 19;
    for (int i = 1; i <= 19; i++) {
        uint64_t a = r % (uint64_t)(i + 1);
        r /= (uint64_t)(i + 1);
        if (i <= lim) { if (a > 1) return 0; }
        else if (a != 0) return 0;  // digit above K must be zero
    }
    if (K <= 19) { // x < 20! must hold for digits above 19 to vanish
        return mpz_cmp_ui(x, 0) >= 0 && mpz_cmp(x, F[20]) < 0;
    }
    // full check
    mpz_set(tmp, x);
    for (int i = 1; mpz_sgn(tmp) > 0; i++) {
        unsigned long a = mpz_fdiv_q_ui(tmp, tmp, (unsigned long)(i + 1));
        if (a > 1) return 0;
        if (a == 1 && i > K) return 0;
    }
    return 1;
}

static void print_sol(int n, int e, const mpz_t y, uint64_t Hmask, int K, const mpz_t d, int use0) {
    // reconstruct low digits
    mpz_t t; mpz_init_set(t, d);
    if (use0) mpz_sub_ui(t, t, 1);
    char buf[4096]; int pos = 0;
    pos += sprintf(buf + pos, "SOL n=%d e=%d y=", n, e);
    char *ys = mpz_get_str(NULL, 10, y);
    pos += sprintf(buf + pos, "%s S=[", ys);
    free(ys);
    if (use0) pos += sprintf(buf + pos, "0,");
    for (int i = 1; mpz_sgn(t) > 0; i++) {
        unsigned long a = mpz_fdiv_q_ui(t, t, (unsigned long)(i + 1));
        if (a) pos += sprintf(buf + pos, "%d,", i);
    }
    for (int j = 0; j < 64; j++) if (Hmask >> j & 1) pos += sprintf(buf + pos, "%d,", K + 1 + j);
    pos += sprintf(buf + pos, "%d]", n);
    #pragma omp critical
    { puts(buf); fflush(stdout); }
    mpz_clear(t);
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage\n"); return 1; }
    int nlo = atoi(argv[1]), nhi = atoi(argv[2]);
    int ne = argc - 3; int E[16];
    for (int i = 0; i < ne; i++) E[i] = atoi(argv[3 + i]);
    for (int i = 0; i < 200; i++) { mpz_init(F[i]); mpz_init(L[i]); }
    mpz_set_ui(F[0], 1);
    for (int i = 1; i < 200; i++) mpz_mul_ui(F[i], F[i - 1], i);
    mpz_set_ui(L[0], 1);
    for (int i = 1; i < 200; i++) mpz_add(L[i], L[i - 1], F[i]);

    for (int n = nlo; n <= nhi; n++) {
        // choose K: largest K <= n-1 with L[K] <= 4*sqrt(n!)
        mpz_t s; mpz_init(s); mpz_sqrt(s, F[n]); mpz_mul_ui(s, s, 4);
        int K = 0;
        while (K + 1 <= n - 1 && mpz_cmp(L[K + 1], s) <= 0) K++;
        mpz_clear(s);
        int m = n - 1 - K;  // number of high elements
        if (m > 60) { fprintf(stderr, "m too big\n"); return 1; }
        uint64_t total = 1ULL << m;
        int pb = m < 20 ? m : 20;  // prefix bits for parallel blocks
        int gb = m - pb;           // Gray bits within a block
        uint64_t nblocks = 1ULL << pb;
        double t0 = omp_get_wtime();
        unsigned long long tried = 0;
        #pragma omp parallel reduction(+:tried)
        {
            mpz_t T, y, r, d, tmp, yp;
            mpz_inits(T, y, r, d, tmp, yp, NULL);
            #pragma omp for schedule(dynamic, 1)
            for (uint64_t b = 0; b < nblocks; b++) {
                // high elements K+1+j; block prefix sets bits gb..m-1
                uint64_t mask = b << gb;
                mpz_set(T, F[n]);
                for (int j = gb; j < m; j++) if (mask >> j & 1) mpz_add(T, T, F[K + 1 + j]);
                uint64_t cnt = 1ULL << gb;
                for (uint64_t g = 0; g < cnt; g++) {
                    if (g) { // Gray step: flip bit ctz(g)
                        int j = __builtin_ctzll(g);
                        if (mask >> j & 1) mpz_sub(T, T, F[K + 1 + j]); else mpz_add(T, T, F[K + 1 + j]);
                        mask ^= 1ULL << j;
                    }
                    for (int ei = 0; ei < ne; ei++) {
                        int e = E[ei];
                        if (e == 2) mpz_sqrtrem(y, r, T); else mpz_rootrem(y, r, T, e);
                        if (mpz_sgn(r) != 0) mpz_add_ui(y, y, 1);
                        for (;;) {
                            mpz_pow_ui(d, y, e);
                            mpz_sub(d, d, T);
                            if (mpz_cmp(d, L[K]) > 0) break;
                            tried++;
                            if (rep1(d, K, tmp)) print_sol(n, e, y, mask, K, d, 0);
                            if (mpz_sgn(d) > 0) {
                                mpz_sub_ui(tmp, d, 1);
                                mpz_set(yp, tmp);
                                if (rep1(yp, K, tmp)) print_sol(n, e, y, mask, K, d, 1);
                            }
                            mpz_add_ui(y, y, 1);
                        }
                    }
                }
            }
            mpz_clears(T, y, r, d, tmp, yp, NULL);
        }
        fprintf(stderr, "done n=%d K=%d m=%d highsets=%llu windows=%llu time=%.1fs\n", n, K, m,
                (unsigned long long)total, tried, omp_get_wtime() - t0);
        fflush(stderr);
    }
    return 0;
}
